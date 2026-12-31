// Read an existing operation through the Python binding's own MLIR runtime.
#include "mlir-c/Bindings/Python/Interop.h"
#include "mlir/CAPI/IR.h"
#include "mlir/Interfaces/ControlFlowInterfaces.h"
#include "mlir/Interfaces/DestinationStyleOpInterface.h"
#include "mlir/Interfaces/LoopLikeInterface.h"
#include "mlir/Interfaces/ViewLikeInterface.h"

static PyObject *readEdges(PyObject *, PyObject *capsule) {
  auto *op = unwrap(mlirPythonCapsuleToOperation(capsule));
  if (!op)
    return nullptr;
  auto branch = mlir::dyn_cast<mlir::BranchOpInterface>(op);
  if (!branch)
    Py_RETURN_NONE;
  auto *rows = PyList_New(op->getNumSuccessors());
  if (!rows)
    return nullptr;
  for (unsigned i = 0; i < op->getNumSuccessors(); ++i) {
    auto edge = branch.getSuccessorOperands(i);
    auto operands = edge.getForwardedOperands();
    auto *row = Py_BuildValue("(III)", edge.getProducedOperandCount(),
                              operands.empty() ? 0u : operands.getBeginOperandIndex(),
                              unsigned(operands.size()));
    if (!row) {
      Py_DECREF(rows);
      return nullptr;
    }
    PyList_SET_ITEM(rows, i, row);
  }
  return rows;
}

// These are observations on an existing instance. Interpretation belongs to Lean.
template <typename Range, typename GetIndex>
static PyObject *positions(Range &&range, GetIndex index) {
  auto *items = PyList_New(range.size());
  if (!items)
    return nullptr;
  unsigned i = 0;
  for (auto &&element : range) {
    auto *value = PyLong_FromUnsignedLong(index(element));
    if (!value) {
      Py_DECREF(items);
      return nullptr;
    }
    PyList_SET_ITEM(items, i++, value);
  }
  return items;
}

static PyObject *readPositions(PyObject *, PyObject *capsule) {
  auto *op = unwrap(mlirPythonCapsuleToOperation(capsule));
  if (!op)
    return nullptr;
  auto *facts = PyDict_New();
  if (!facts)
    return nullptr;
  auto add = [&](const char *key, PyObject *value) {
    if (!value)
      return false;
    int status = PyDict_SetItemString(facts, key, value);
    Py_DECREF(value);
    return status == 0;
  };
  auto resultIndex = [](mlir::OpResult r) { return r.getResultNumber(); };
  if (auto dps = mlir::dyn_cast<mlir::DestinationStyleOpInterface>(op)) {
    if (dps.getDpsInits().size() >= op->getNumResults() &&
        !add("getTiedOpOperand", positions(op->getResults(), [&](mlir::OpResult r) {
          return dps.getTiedOpOperand(r)->getOperandNumber();
        })))
      goto fail;
  }
  if (auto loop = mlir::dyn_cast<mlir::LoopLikeOpInterface>(op)) {
    auto inits = loop.getInitsMutable();
    auto outputs = loop.getLoopResults();
    if (!add("getInitsMutable", positions(inits, [](mlir::OpOperand &o) {
          return o.getOperandNumber();
        })) ||
        !add("getLoopResults", outputs ? positions(*outputs, resultIndex)
                                       : Py_NewRef(Py_None)) ||
        !add("regionBranch", PyBool_FromLong(mlir::isa<mlir::RegionBranchOpInterface>(op))))
      goto fail;
  }
  if (auto view = mlir::dyn_cast<mlir::ViewLikeOpInterface>(op)) {
    auto matching = [&](mlir::Value value, auto range) {
      llvm::SmallVector<unsigned> indices;
      for (auto [i, member] : llvm::enumerate(range))
        if (member == value)
          indices.push_back(i);
      return positions(indices, [](unsigned i) { return i; });
    };
    if (!add("getViewSource", matching(view.getViewSource(), op->getOperands())) ||
        !add("getViewDest", matching(view.getViewDest(), op->getResults())))
      goto fail;
  }
  return facts;

fail:
  Py_DECREF(facts);
  return nullptr;
}

static PyMethodDef methods[] = {
    {"read", readEdges, METH_O, nullptr},
    {"positions", readPositions, METH_O, nullptr},
    {}};
static PyModuleDef module = {PyModuleDef_HEAD_INIT, "_successors", nullptr, -1, methods};
PyMODINIT_FUNC PyInit__successors() {
  return PyModule_Create(&module);
}
