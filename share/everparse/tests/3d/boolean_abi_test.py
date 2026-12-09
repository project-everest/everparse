"""Execute both public Boolean ABIs, not just their generated spelling.

The Windows `BOOLEAN` ABI is exercised both with `--api lowstar` (where it is
implied) and with `--api pulse --windows_boolean`; the C `bool` ABI with plain
`--api pulse`. Under the `BOOLEAN` ABI, the C files written by 3d itself must
not include <stdbool.h> (Custard-generated files always do), and 3d must copy
the runtime EverParse.h pregenerated for that Boolean ABI, which then does not
use C bool either.

Mutable checks noncanonical Low* bytes, scalar/external Bool, in-place reads,
canonical writes after success/failure, and two parameters aliasing one cell.
Output checks record field reads and generated setters through ordinary actions.
Probes checks noncanonical callback results and failed refs, with each callback
independently rejecting validation. Including the validator headers in each C
client also makes a callback signature mismatch a compile error.
"""

import os
import re
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile


def main():
    executable, fstar = sys.argv[1:]
    executable = str(Path(executable).resolve())
    here = Path(__file__).resolve().parent
    fixture = here / "boolean"
    compiler = shlex.split(os.environ.get("CC", "cc"))
    environment = dict(os.environ)

    def run(command):
        result = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, env=environment)
        if result.returncode:
            raise AssertionError(f"{shlex.join(map(str, command))}\n{result.stdout}")

    # Keep intermediate artifacts under the test tree, never in system scratch.
    with tempfile.TemporaryDirectory(prefix="out.boolean-", dir=here) as directory:
        environment["TMPDIR"] = directory
        for name, api, options, windows_boolean in (
                ("lowstar", "lowstar", [], True),
                ("pulse", "pulse", [], False),
                ("pulse-windows-boolean", "pulse", ["--windows_boolean"], True)):
            output = Path(directory) / name
            output.mkdir()
            command = [executable, "--api", api, *options, "--odir", str(output),
                       "--batch", "--skip_c_makefiles"]
            if fstar:
                command += ["--fstar", fstar]
            run(command + [str(fixture / f"{module}.3d")
                           for module in ("Mutable", "Probes", "Output")])
            everparse_h = (output / "EverParse.h").read_text()
            signature = ("BOOLEAN" if windows_boolean else "bool") + " EverParseIsRangeOkay("
            if signature not in everparse_h:
                raise AssertionError(f"{output}/EverParse.h lacks {signature}")
            if windows_boolean and re.search(r"\bbool\b", everparse_h):
                raise AssertionError(f"{output}/EverParse.h uses bool")
            for module, client in (("Mutable", "mutable.c"), ("Probes", "probes.c"),
                                   ("Output", "output.c")):
                binary = output / module
                sources = [str(fixture / client), str(output / f"{module}.c"),
                           str(output / f"{module}Wrapper.c")]
                helpers = output / f"{module}_OutputTypes.c"
                if helpers.is_file():
                    sources.append(str(helpers))
                if windows_boolean:
                    for written in (helpers, output / f"{module}_OutputTypesDefs.h"):
                        if written.is_file() and "stdbool" in written.read_text():
                            raise AssertionError(f"{written} includes stdbool.h")
                run(compiler + ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                                "-Wno-unused-parameter", "-Wno-ignored-qualifiers",
                                "-D_DEFAULT_SOURCE", "-I", str(output),
                                *(["-DTEST_LOWSTAR"] if api == "lowstar" else []),
                                *(["-DTEST_WINDOWS_BOOLEAN"] if windows_boolean else []),
                                *sources, "-o", str(binary)])
                run([str(binary)])
    print("Boolean scalar/ref/output fields, aliasing, canonical writes and probe ABI: PASS")


if __name__ == "__main__":
    main()
