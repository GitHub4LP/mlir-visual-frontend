"""Read MLIR interface positions in the binding's runtime using matching wheels."""
from importlib import metadata, util
from pathlib import Path
import sysconfig


def _path():
    version = metadata.version("mlir-python-bindings")
    return Path(__file__).parent / "__pycache__" / ("_successors-" + version + sysconfig.get_config_var("EXT_SUFFIX"))


def _load(path=None):
    try:
        path = path or _path()
        if path.is_file():
            spec = util.spec_from_file_location("_successors", path)
            module = util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
    except (metadata.PackageNotFoundError, ImportError):
        pass
    return None


if __name__ == "__main__":
    import os
    import subprocess
    from tempfile import TemporaryDirectory
    import mlir_wheel
    import mlir._mlir_libs as libs

    if metadata.version("mlir-wheel") != metadata.version("mlir-python-bindings"):
        raise SystemExit("mlir-wheel must match the mlir-python-bindings build")
    path = _path()
    path.parent.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=path.parent) as tmp:
        candidate = Path(tmp) / path.name
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-shared", "-fPIC", "-O2",
                        "-I", sysconfig.get_path("include"), "-I", mlir_wheel.include_dir(),
                        Path(__file__).with_suffix(".cpp"), Path(libs.__file__).parent / "libMLIRPythonCAPI.so",
                        "-o", candidate], check=True)
        import mlir.ir
        if not _load(candidate):
            raise SystemExit("cannot load the successor adapter")
        candidate.replace(path)
else:
    _native = _load()
    read_call = getattr(_native, "call", None)
    read_edges = getattr(_native, "read", None)
    read_positions = getattr(_native, "positions", None)
    read_routes = getattr(_native, "routes", None)
