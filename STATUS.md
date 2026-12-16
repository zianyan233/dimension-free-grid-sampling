# Verification status

The [unchanged manuscript](paper/main.pdf) is an independent preprint addressing [Question 1, §2, p. 475](https://link.springer.com/content/pdf/10.1007/s00222-024-01306-9.pdf#page=7) in Becker, Klein, Slote, Volberg and Zhang. Its result is sharp in asymptotic order, not an exact finite-$K$ optimum.

**Lean gate accepted.** Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` checked nineteen proof modules and the dedicated `Probe.lean` containing the six original axiom queries serially. All twenty processes returned zero. The aggregate measured process wall time was 76.4959 s and the peak sampled resident memory was 1,420,144 KiB. The [portable receipt](lean/verification-receipt.json) hashes the exact checked source and [six-probe log](lean/axioms.log). Each probe uses only `propext`, `Classical.choice` and `Quot.sound`. The [README](README.md#what-lean-checks) lists the exact declarations and the paper-only steps.

**Exact arithmetic.** The [pinned verifier](verification/verify.py) checks 933 cyclic moments, six positivity/base instances, five witness expansions and four separated grids, using integers and rational numbers. See [its saved output](verification/verify.log).

**Scope reminder.** The manuscript handles the witness degree and rotation, the dimension limit and the Fekete/product step, the sharp $B_K^K\asymp K/\log K$ asymptotic, and the rest of the separated-grid and fixed-degree arguments. It does not claim an entirely formalized answer or a degree-$K$ witness for the lower asymptotic. The [review](REVIEW.md) is independent AI-assisted checking, not external peer review.
