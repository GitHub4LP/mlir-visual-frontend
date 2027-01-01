// Read an existing operation through the Python binding's own MLIR runtime.
#include "mlir-c/Bindings/Python/Interop.h"
#include "mlir/CAPI/IR.h"
#include "mlir/Interfaces/CallInterfaces.h"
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

// Enumerate the same potential edges as the RegionBranch verifier. Source 0
// denotes parent operands. Subsequent sources are terminators in region/block
// order. Target 0 denotes parent results, followed by region entry arguments.
static PyObject *readRoutes(PyObject *, PyObject *capsule) {
  auto *op = unwrap(mlirPythonCapsuleToOperation(capsule));
  if (!op)
    return nullptr;
  auto branch = mlir::dyn_cast<mlir::RegionBranchOpInterface>(op);
  if (!branch)
    Py_RETURN_NONE;
  auto *rows = PyList_New(0);
  if (!rows)
    return nullptr;
  auto points = branch.getAllRegionBranchPoints();
  auto *sites = PyList_New(points.size());
  if (!sites) {
    Py_DECREF(rows);
    return nullptr;
  }
  for (auto [i, point] : llvm::enumerate(points)) {
    auto *origin = point.isParent()
                       ? op
                       : point.getTerminatorPredecessorOrNull().getOperation();
    int ri = -1, bi = -1;
    if (!point.isParent()) {
      auto *parent = origin->getParentRegion();
      ri = parent->getRegionNumber();
      bi = std::distance(parent->begin(), origin->getBlock()->getIterator());
    }
    auto *site = Py_BuildValue("(iiI)", ri, bi, origin->getNumOperands());
    if (!site)
      goto fail;
    PyList_SET_ITEM(sites, i, site);
    llvm::SmallVector<mlir::RegionSuccessor> next;
    branch.getSuccessorRegions(point, next);
    for (auto successor : next) {
      auto *region = successor.getSuccessor();
      auto src = branch.getSuccessorOperands(point, successor);
      auto dst = branch.getSuccessorInputs(successor);
      unsigned start = src.empty() ? 0 : src.getBeginOperandIndex();
      llvm::SmallVector<unsigned> args;
      for (auto value : dst) {
        if (region) {
          auto arg = mlir::dyn_cast<mlir::BlockArgument>(value);
          if (!arg || region->empty() || arg.getOwner() != &region->front())
            goto invalid;
          args.push_back(arg.getArgNumber());
        } else {
          auto result = mlir::dyn_cast<mlir::OpResult>(value);
          if (!result || result.getOwner() != op)
            goto invalid;
          args.push_back(result.getResultNumber());
        }
      }
      {
        auto *indices = positions(args, [](unsigned j) { return j; });
        if (!indices)
          goto fail;
        auto *edge = Py_BuildValue("(IIIIN)", unsigned(i), start, unsigned(src.size()),
                                   region ? region->getRegionNumber() + 1 : 0u, indices);
        if (!edge)
          goto fail;
        int status = PyList_Append(rows, edge);
        Py_DECREF(edge);
        if (status < 0)
          goto fail;
      }
    }
  }
  return Py_BuildValue("(NN)", sites, rows);
invalid:
  PyErr_SetString(PyExc_ValueError, "successor input belongs to a different endpoint");
fail:
  Py_DECREF(sites);
  Py_DECREF(rows);
  return nullptr;
}

// A call consumes or produces positions outside the two forwarded ranges.
// Record all possible carriers of the callee, including aliases. A value
// does not identify a particular operand occurrence.
static PyObject *readCall(PyObject *, PyObject *capsule) {
  auto *op = unwrap(mlirPythonCapsuleToOperation(capsule));
  if (!op)
    return nullptr;
  auto call = mlir::dyn_cast<mlir::CallOpInterface>(op);
  if (!call)
    Py_RETURN_NONE;
  auto args = call.getArgOperands();
  auto results = call.getForwardedResults();
  auto callee = call.getCallableForCallee();
  auto *keys = PyList_New(0);
  if (!keys)
    return nullptr;
  auto append = [&](PyObject *key) {
    if (!key)
      return false;
    auto status = PyList_Append(keys, key);
    Py_DECREF(key);
    return status == 0;
  };
  if (auto ref = mlir::dyn_cast_if_present<mlir::SymbolRefAttr>(callee)) {
    for (auto attr : op->getAttrs()) {
      if (attr.getValue() != ref)
        continue;
      auto name = attr.getName().getValue();
      if (!append(PyUnicode_FromStringAndSize(name.data(), name.size()))) {
        Py_DECREF(keys);
        return nullptr;
      }
    }
  } else if (auto value = mlir::dyn_cast_if_present<mlir::Value>(callee)) {
    for (auto [i, operand] : llvm::enumerate(op->getOperands())) {
      if (operand == value && !append(PyLong_FromUnsignedLong(i))) {
        Py_DECREF(keys);
        return nullptr;
      }
    }
  }
  return Py_BuildValue("(N(II)(II))", keys,
                       args.empty() ? 0u : args.getBeginOperandIndex(), unsigned(args.size()),
                       results.empty() ? 0u : results.front().getResultNumber(), unsigned(results.size()));
}

static PyMethodDef methods[] = {
    {"call", readCall, METH_O, nullptr},
    {"read", readEdges, METH_O, nullptr},
    {"positions", readPositions, METH_O, nullptr},
    {"routes", readRoutes, METH_O, nullptr},
    {}};
static PyModuleDef module = {PyModuleDef_HEAD_INIT, "_successors", nullptr, -1, methods};
PyMODINIT_FUNC PyInit__successors() {
  return PyModule_Create(&module);
}
