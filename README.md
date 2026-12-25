# A counterexample to the Rivest–Vuillemin conjecture on monotone Boolean functions

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

A Boolean function is evasive if every decision tree computing it has to read all the coordinates on some input. Rivest and Vuillemin asked whether transitive symmetry forces evasiveness under a condition on the two constant inputs. The monotone case also has a negative answer.

For some integer $m>1$ there is a nonconstant increasing Boolean function $f$ on $m$ bits, invariant under a transitive group of coordinate permutations, with $D(f)\leq m-1$. Iterating the construction gives a fixed $\varepsilon>0$ and functions of the same kind on $n=m^j$ bits with $D(f_n)\leq (m-1)^j=n^{1-\varepsilon}$ for every $j\geq1$.

The symmetry group acts on the coordinates. The separate conjecture for monotone graph properties is outside the scope of the result.

## Main statements

| Declaration | Statement |
| --- | --- |
| `UP.theorem_one` | Theorem 1, including the bound for all powers of the same integer $m$. |
| `UP.UP0693_counterexample` | A decision tree saves at least one query in the worst case. |
| `UP.not_UP0693` | The universal evasiveness assertion for nonconstant monotone weakly symmetric functions is false. |

## Proof

[Incidence](UP0693/Incidence.lean), [Certificate](UP0693/Certificate.lean) and [Seed](UP0693/Seed.lean) verify the finite construction starting with thirty triangles on eleven points. [Rank](UP0693/Rank.lean) and [Cover](UP0693/Cover.lean) supply the families used in the decision tree. [Algorithm](UP0693/Algorithm.lean) proves that a query can be saved.

[Boolean](UP0693/Boolean.lean) identifies $D(f)$ with the least depth of a decision tree computing $f$ and proves that the minimum is attained. [Iteration](UP0693/Iteration.lean) gives the composition argument, and [UP0693](UP0693.lean) proves the exponent bound. The proof does not evaluate $m$.

## Verification

The proof uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The results have not been independently reviewed.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) states the comparison targets independently. Its `sorry` placeholders mark the statements to be proved. [Solution.lean](Solution.lean) imports the proofs and prints their axiom dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, `bash scripts/verify-comparator.sh` runs the local comparison. The [GitHub workflow](.github/workflows/preflight.yml) runs Palomar’s full preflight. See [Sources and attribution](NOTICE.md) for the original files and the changes to the proof library.

#### Preprint versions

[Zenodo v2](https://zenodo.org/records/25618304) · [Zenodo v1](https://zenodo.org/records/25133622)
