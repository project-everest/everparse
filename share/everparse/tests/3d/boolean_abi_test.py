"""Execute both public Boolean ABIs, not just their generated spelling.

The Windows `BOOLEAN` ABI is exercised both with `--api lowstar` (where it is
implied) and with `--api pulse --windows_boolean`; the C `bool` ABI with plain
`--api pulse`. Under the `BOOLEAN` ABI, no .c or .h file in the output
directory may include <stdbool.h> or use C bool: neither those written by 3d
itself, nor those Custard generates (extracted with --custard_c_bool_type
BOOLEAN), nor the runtime EverParse.h pregenerated for that Boolean ABI, which
3d must copy.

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


STDBOOL = re.compile(r"^\s*#\s*include\s*<stdbool\.h>", re.MULTILINE)
COMMENT = re.compile(r"/\*.*?\*/|//[^\n]*", re.DOTALL)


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
            if windows_boolean:
                for written in sorted(output.glob("*.[ch]")):
                    text = written.read_text()
                    if STDBOOL.search(text):
                        raise AssertionError(f"{written} includes stdbool.h")
                    if re.search(r"\b(bool|true|false)\b", COMMENT.sub("", text)):
                        raise AssertionError(f"{written} uses bool, true or false")
            for module, client in (("Mutable", "mutable.c"), ("Probes", "probes.c"),
                                   ("Output", "output.c")):
                binary = output / module
                sources = [str(fixture / client), str(output / f"{module}.c"),
                           str(output / f"{module}Wrapper.c")]
                helpers = output / f"{module}_OutputTypes.c"
                if helpers.is_file():
                    sources.append(str(helpers))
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
