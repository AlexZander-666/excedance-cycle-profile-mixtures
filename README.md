# Cycle selection and the real zeros of excedance polynomials

**Script path correction (v1.2.0, 2026-12-14).** The archived statement map omits the directory `two-cycle-130`. From the repository root, run `python3 -I adjacent-129-130/formal/certificates/two-cycle-130/check_arithmetic.py` with Python 3.10 or later. The [script](adjacent-129-130/formal/certificates/two-cycle-130/check_arithmetic.py) is unchanged.

At sizes **129 and 130**, one fixed set of allowed cycle lengths produces two strict-excedance polynomials with only simple real roots whose roots fail to interlace. The set includes every length from 87 onward and the even lengths in 44–54 and 76–86. The four-page paper gives the rational sign obstruction and all contributing cycle types. [Theorem 3.1](adjacent-129-130/paper/main.pdf) · [Lean proof, certificates and reproduction](adjacent-129-130/)

## Fixed-size cycle selection

On 44 letters every cycle of length 2 through 43 has acceptance probability one half and a 44-cycle is always accepted. Drawing independently for each cycle gives 42 simple negative zeros and one simple zero at the origin. A shared draw with the same individual probabilities gives four nonreal zeros. Both conditional rows have simple real zeros. A second same-marginal example uses 34 letters.

Version 1.1.0 contains the combined paper and a standalone proof project. Its Lean theorem checks the true permutation enumerators, the independent-choice rows and nonsplitting for the shared choices. Rational Sturm computations certify the exact nonreal counts. The fresh project build and kernel replay covered 106 local modules. [Paper](dependence/main.pdf) · [Reproduction](dependence/README.md) · [Joint Lean theorem](dependence/formal/LongCycleBounds/ProfileDependence.lean) · [Certificates](dependence/certificates/)

Ma, Theorem 3.5, establishes real-rootedness of the baseline derangement row with a single positive cycle weight. The independent row in the 44-letter example adds half the full-cycle polynomial to that baseline. The paper's certificates cover this corrected row. [Ma’s paper](https://doi.org/10.1017/S0004972711002760)

The [earlier mixture paper](https://doi.org/10.5281/zenodo.24556513) and [earlier deterministic-profile paper](https://doi.org/10.5281/zenodo.24556865) document the constituent nonsplitting examples. The joint paper adds the comparison at identical one-cycle marginals and the positive certificates for the independent rows and the 39-letter predecessor. Bowen Zuo, East China University of Science and Technology. ChatGPT assisted with discovery, checking, formalization and drafting.

## Original mixture edition

On 44 letters two polynomials, each with 42 simple negative zeros and a simple zero at the origin, have an arithmetic mean with nonreal zeros. Both count permutations by strict excedances and allow the full 44-cycle. A second example on 34 letters has mixing weights one third and two thirds. [Paper](paper/main.pdf) · [Joint Lean theorem](formal/LongCycleBounds/MixedProfilesVerified.lean)

For a set of allowed cycle lengths S, an endpoint counts each permutation of n letters whose cycle lengths belong to S with the monomial t raised to the number of indices i for which π(i)>i. Each set contains every length j≥n and excludes 1. The permitted smaller lengths are as follows.

| n | First endpoint | Second endpoint |
|---|---|---|
| 34 | 3,4,7,10,13,14,16,17,20,23 | 2,3,5,6,8,9,12,15,18,21,24,27 |
| 44 | 2,4,6,9,11,13,16,18,20,23,25,27,30,32,34,36,37,39,41,43 | All integers from 2 through 43 outside the first list |

For the mixture of whole polynomials take f = A+2B at size 34 or f = A+B at size 44. The exact difference f′²−ff″ is negative at −2/15 or −1/2, respectively. The normalized mixtures divide these differences by 9 or 4. The supplied Python checker computes each coefficient by two independent methods and checks all endpoint signs with integers. Rational Sturm chains leave four nonreal zeros for each mixture. Lean starts from the weighted sum over actual permutations, proves the exact endpoint multiplicities, and shows that each mixture fails to split over the reals. [Exact replay](verification/integer-replay.log) · [Axiom inventory](verification/axioms.txt)

Alexandersson’s public conjecture varies the size while holding a hard minimum cycle length fixed. The counterexamples here concern a fixed-size convex compatibility extension. A prior size-12 positive sum already implies a nonreal equal-weight average for two real-rooted conjugacy-class polynomials. Those endpoints omit the full cycle and have a multiple zero. [Original problem](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#permutations-with-long-cycles) · [Prior work](PRIOR-ART.md)

## Reproduce

The integer and rational certificate uses Python 3 with its standard library. The printed proof checker also needs pdfLaTeX. The formal source requires Lean 4.33.1, the Lake dependencies at the nine pinned commits, and enough disk space for Mathlib. From the research archive run

~~~sh
python3 -IBu certificates/original_rows.py
python3 -IBu paper/reproduce.py
python3 formal/verify_lean.py formal MixedProfilesAudit --serial
~~~

The last command builds and independently kernel-replays 99 non-audit modules and then runs the audit source directly. To reproduce the receipt for all 100 modules (including a separate build and kernel replay of MixedProfilesAudit), first prepare the external packages with the project's lock and choose an unused local directory. From the extracted archive run

~~~sh
(cd formal && lake exe cache get)
python3 formal/verify_bounded.py formal MixedProfilesAudit ./fresh-mixed-profiles-build --packages formal/.lake/packages --jobs 1
~~~

The work directory must be new. This driver verifies the dependency revisions, starts with no project proof objects, checks every module in the original import closure, and checks the 12 axiom reports. The same closure and theorem names were used in the supplied bounded-parallel receipt.

Bowen Zuo, East China University of Science and Technology, is the sole author of the tagged releases and takes responsibility for them. Version 1.0.0 candidate, 26 November 2026. ChatGPT assisted with discovery, formalization, verification and drafting.

## Authorship

The tagged releases v1.0.0, v1.1.0 and v1.2.0 list Bowen Zuo as sole author. They remain unchanged and may be cited as they are. The manuscript prepared for journal submission lists Bowen Zuo and Xiaojuan Luo as authors and identifies Xiaojuan Luo as the corresponding author. Both authors are affiliated with East China University of Science and Technology.
