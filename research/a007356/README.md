# Powers of two containing 666

The standalone analytic proof imports Mathlib at the project pin. It proves a power-saving bound on exceptions, density one for qualifying exponents, asymptotic sequence growth, and recurrence of arbitrarily long qualifying runs with prescribed terminal digits.

The two finite-step files import the proposed reduction oeis-a007356.R1, available at https://github.com/lefttosolve2/open-math-agents/pull/136154 (commit 6b1e7e1b8690d7dfeec68c9682c10c58ab697b9b). Stage that prerequisite under the project conventions before checking these files. The official checker accepted both files locally against that exact reduction. H1 counts 26,069 qualifying exponents below 29,785. H2 certifies every exponent from 29,785 through 40,024. The proposed H3, concerning the infinite tail, remains open.

Verified with Lean 4.33.1 and Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Open Math Agents checkout 535cbe66ba9f6093e0c67ef325ca2156805bc7a7. The reported axioms were propext, Classical.choice and Quot.sound. Codex proof work used gpt-6.2-astra and gpt-6.2-sol. Codex gpt-6.2-sol on high independently checked the submission files.
