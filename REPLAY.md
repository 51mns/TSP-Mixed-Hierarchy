# Reproduction

Use Lean 4.24.0 and a built mathlib checkout at commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7 with its pinned dependencies. The linked upstream projects are listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). Set both absolute paths below explicitly. Any installed architecture supported by these pins can be used; the historical replay used macOS arm64. Use Python 3.10 or later with assertions enabled and a C++20 compiler without NDEBUG.

From the directory containing this document:

~~~sh
set -eu
shasum -a 256 -c SHA256SUMS.txt
export TSP_LEAN_BIN_DIR=/absolute/path/to/lean/bin
export TSP_MATHLIB_DIR=/absolute/path/to/mathlib
test "$(git -C "$TSP_MATHLIB_DIR" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
out="$(mktemp -d)"
export TSP_BUILD_DIR="$out/lean"
sh ./verify.sh

cd witness
python3 -I verify_separation.py > "$out/instance.json"
cmp instance.json "$out/instance.json"
c++ -std=c++20 -O2 direct_cut_check.cpp -o "$out/check"
"$out/check" < instance.txt > "$out/cuts.txt"
cmp direct_cut_check.log "$out/cuts.txt"
~~~

The Lean script prints the compiler version, compiles all 65 project modules into the empty output directory, then prints the axiom dependencies for the three terminal declarations. Their expected dependencies are propext, Classical.choice and Quot.sound. Mathlib may be prebuilt; no project oleans are included.

The Python comparison verifies the generated instance, all cuts, each rooted hierarchy and the LP witness conditions. Its reference is instance.json. The C++ script directly scans the fixed edge multiplicities in instance.txt and outputs the full tight-mask list, beginning with CUTS 2097151 MIN 4 TIGHT 35. It independently checks cut sizes, not rooted quotient types or the analytic uniqueness argument. See [the example report](witness/REPORT.md).
