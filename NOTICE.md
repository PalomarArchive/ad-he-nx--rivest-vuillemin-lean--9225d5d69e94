# Sources and attribution

Adam Henriksson, [A counterexample to the Rivest–Vuillemin conjecture on monotone Boolean functions](paper.pdf), revised 25 December 2026.

The manuscript and the accompanying Lean development are available under [CC BY 4.0](LICENSE). The manuscript contains the references and the disclosure of AI assistance.

## Source material

The reference text is the revised PDF. The [source inventory](provenance/sources.tsv) records the source path and the SHA-256 digests of the original and submitted Lean files. The original [toolchain](provenance/original-lean-toolchain), [Lake configuration](provenance/original-lakefile.toml) and [manifest](provenance/original-lake-manifest.json) are retained for comparison.

| Reviewed input | SHA-256 |
| --- | --- |
| Non-Evasive-Transitive-Boolean-Functions.pdf | `13daf72930f75991cfbf869d4a38b8594d56d0fd72b393087dcf11f8b1204556` |
| Non-Evasive-Transitive-Boolean-Functions.zip | `1b5562b65be439100aed7ca331abb4a60205e96438a5a171f4a517d9aa74792c` |

## Changes for the comparison

The modular proof in `UP0693` was updated from Lean 4.19.0 to Lean 4.35.0. The source files use module headers, public imports and exposed definitions. [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) provide the comparison interface. The port updates the binders in the cut decomposition, the treatment of complements under duality, and the rank argument. It pins Mathlib and its dependencies in the Lake manifest. The comparison uses the modular proof. The archive also includes a single-file version and a replay program for the original toolchain.

The argument establishes existence without evaluating m or proving a smallest possible number of coordinates. Lemma 6 uses a decision-tree adversary argument by contradiction. The separate conjecture for monotone graph properties remains open in this development.
