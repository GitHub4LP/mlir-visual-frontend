// Read an existing operation through the Python binding's own MLIR runtime.
#include "mlir-c/Bindings/Python/Interop.h"
#include "mlir/CAPI/IR.h"
#include "mlir/Interfaces/ControlFlowInterfaces.h"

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

static PyMethodDef methods[] = {{"read", readEdges, METH_O, nullptr}, {}};
static PyModuleDef module = {PyModuleDef_HEAD_INIT, "_successors", nullptr, -1, methods};
PyMODINIT_FUNC PyInit__successors() {
  return PyModule_Create(&module);
}
