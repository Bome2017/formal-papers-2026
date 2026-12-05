# Formalization of `arXiv:2602.08514` ("A note on cocycles in $\mathbb{T}\times SO(3)$")

## Source & Attribution

- **Title**: *A note on cocycles in $\mathbb{T}\times SO(3)$*
- **Author(s)**: Nikolaos Karaliolios
- **Copyright**: Copyright © 2026 Nikolaos Karaliolios (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.08514v1 (`arXiv:2602.08514v1`, submitted 2026-02-09); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2602_08514` and all supporting modules in `PaperLib` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero axiomatized external megatheorems, and zero open-conjecture hypothesis binders.

The formalization covers every mathematical definition, construction, proposition, theorem, corollary, Section 1 example/obstruction, and Subsection 2.3 normalization in `article.tex` (`arXiv:2602.08514v1`, submitted 2026-02-09). Four literal statement and formula discrepancies in `article.tex` are disproved via explicit counterexamples on genuine carriers and repaired cleanly in the main statements (see [Formalization Notes](#formalization-notes)):

1. Replacing the literal half-shifted Diophantine condition $\widetilde{DC}(\gamma,\tau)$ (`Dynamics.IsHalfShiftedDC`) by the dual condition `Dynamics.IsDualDC γ τ α := Dynamics.IsDiophantineDC γ τ α ∧ Dynamics.IsHalfShiftedDC γ τ α`, which is equivalent to `2 * α ∈ DC(γ/2, τ)`.
2. Replacing $\widetilde{RDC}(\gamma,\tau)$ (`Dynamics.IsHalfShiftedRDC`) by `Dynamics.IsDualRDC` in Proposition 1.2, Corollaries 1.3–1.4, and Theorem 1.1.
3. Interpreting the `SU(2)` second-iterate normal form in Corollary 1.3 with parameter `α_n` and `1`-periodic `SO(3)`-conjugator `Dynamics.su2Geodesic (1 / 2)`.
4. Using the canonical geodesic `Dynamics.su2Geodesic r x = diag(e^{2π i r x}, e^{-2π i r x})` and the exact adjoint-linearized homological equation `homologicalSolveTrunc_eq`.

Informal background remarks in Section 1 comparing the note's $C^\infty$ setting with real-analytic $C^\omega$ results of Hou–Wang–Zhou (2024) and future work in preparation on fibered rotation vectors are bibliographic commentary rather than proved claims of this note.

## Paper-to-Lean Map (`article.tex`)

| Source Location | Mathematical Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| §1, lines 186–199, eq. `(1)` | Non-null-homotopic loop $R_{2\pi x}$ and $SU(2)$ geodesic $E_{1/2}(x)$ | `Dynamics.so3RotZ`, `Dynamics.su2Geodesic`, `Dynamics.toSO3_su2Geodesic_half`, `Dynamics.not_homotopic_const_so3RotZ` |
| §1, lines 201–206 | Linear derivative growth and nonzero degree of $(\alpha, R_{2\pi\cdot})$ | `so3RotZ_cocycleIterate`, `so3RotZ_not_hasZeroDegree` |
| §1, lines 207–213 | Zero-degree non-null-homotopic anti-commuting example $(\alpha, A R_{2\pi\cdot})$ | `anticommuting_so3RotZ_example` |
| §1, lines 214–224 | $\widetilde{DC}(\gamma,\tau)$ vs $DC(\gamma,\tau)$ and dual condition repair | `Dynamics.IsDiophantineDC`, `Dynamics.IsHalfShiftedDC`, `Dynamics.IsDualDC`, `Dynamics.isDualDC_iff_two_mul`, `erratum_halfShiftedDC_one_third_counterexample`, `erratum_halfShiftedDC_irrational_counterexample` |
| §1, lines 225–229 | Gauss map $\widetilde{RDC}(\gamma,\tau)$ vs dual recurrent condition | `Dynamics.IsDualRDC`, `Dynamics.IsDualRDC.two_mul_isDiophantineDC_frequently`, `erratum_halfShiftedRDC_counterexample`, `sharp_repair_sqrt_two` |
| §1, lines 234–240 | Non-null-homotopic $1$-periodic cocycles fail $1$-periodic almost reducibility | `not_isSmoothAlmostReducible_of_nonhomotopic` |
| Theorem 1.1, lines 233–237 & 307–390 | $2$-periodic $C^\infty$ exact & almost reducibility + $\alpha = \sqrt{2}$ joint witness | `theorem1_exact_reducible_two_periodic`, `theorem1_almost_reducible_two_periodic`, `theorem1_nonvacuous_witness` |
| Proposition 1.2, lines 261–274 & §2 (415–483) | Renormalization representatives in small normal form via global gluing + local Fibonacci KAM | `prop1_renormalization_exact_model`, `prop1_renormalization_normalForm`, `localKam_exact_reducibility`, `localKam_normalForm_arbitrarily_small`, `homologicalSolveTrunc_eq` |
| Corollary 1.3, lines 281–288 | Closed form of the second iterate after $SO(3)$-periodic conjugation (plus literal disproof) | `cor1_renormalization_second_iterate`, `erratum_cor1_conjugated_second_iterate`, `erratum_cor1_literal_counterexample` |
| Corollary 1.4, lines 301–304 | Second iterate of renormalized representatives is $1$-periodic almost reducible | `cor2_second_iterate_almost_reducible` |
| §2.1–2.2, lines 457–460 & 472–473 | $E_r(\cdot)$ determinant check & linearized homological operator check | `erratum_er_matrix_not_in_su2`, `erratum_homological_display_mismatch` |
| §2.3, lines 484–492 | Codimension lowering by diagonal conjugation on degree-$1$ `SU(2)` obstructions | `subsec23_deg1_diagonal_normalization` |

## Repository Modules

### `Papers/arxiv_2602_08514/` (`namespace Papers.arxiv_2602_08514`)
- [Papers/arxiv_2602_08514.lean](Papers/arxiv_2602_08514/): root umbrella re-exporting all seven paper modules.
- [ErrataCounterexamples.lean](Papers/arxiv_2602_08514/ErrataCounterexamples.lean): counterexamples to literal $\widetilde{DC}/\widetilde{RDC}$ implications, exact `SU(2)` second-iterate formulas, and sharp $\sqrt{2}$ repair checks.
- [LocalKamStep.lean](Papers/arxiv_2602_08514/LocalKamStep.lean): `1`-periodic Fourier truncation, `su2Model`/`su2ModelAdInv`, exact truncated homological solver `homologicalSolveTrunc_eq`, and single-step KAM conjugation `localKamStep_conjugate_eq`.
- [LocalKamTameBounds.lean](Papers/arxiv_2602_08514/LocalKamTameBounds.lean): zero-loss tame $C^r$ estimates for Fourier truncation, homological solutions, updated perturbations, and matrix exponentials.
- [LocalNormalForm.lean](Papers/arxiv_2602_08514/LocalNormalForm.lean): uniform $C^r$ derivative limits, Fibonacci-exponent KAM sequence `kamSeq`, `localKam_exact_reducibility`, and `localKam_normalForm_arbitrarily_small`.
- [GlobalRenormalization.lean](Papers/arxiv_2602_08514/GlobalRenormalization.lean): fractional-part cocycle invariance, homotopy-to-antiperiodicity bridge, gluing conjugation, and Proposition 1.2 (`prop1_renormalization_exact_model`, `prop1_renormalization_normalForm`).
- [ObstructionsAndCorollaries.lean](Papers/arxiv_2602_08514/ObstructionsAndCorollaries.lean): Section 1 linear growth and anti-commuting examples, $1$-periodic almost-reducibility obstruction, Corollary 1.3 and $E_r$/homological disproofs, and Corollaries 1.3–1.4.
- [MainTheorems.lean](Papers/arxiv_2602_08514/MainTheorems.lean): continued-fraction master conjugation formula, Theorem 1.1 (`theorem1_exact_reducible_two_periodic`, `theorem1_almost_reducible_two_periodic`), joint non-vacuity/sharpness witness `theorem1_nonvacuous_witness`, and Subsection 2.3 normalization (`subsec23_deg1_diagonal_normalization`).
- [Formalization Notes](#formalization-notes): detailed account of source discrepancies and verified repairs.

### Reusable Foundations Added in `PaperLib/`
- `PaperLib/Dynamics/GaussMap/RecurrentDiophantine.lean`: `intDist`, exponential-circle lower bounds, `IsDiophantineDC`, `IsHalfShiftedDC`, `IsDualDC`, `IsRecurrentDC`, `IsHalfShiftedRDC`, `IsDualRDC`, and $\sqrt{2}$ verifications.
- `PaperLib/Dynamics/Torus/CompactCocycle/LieExponential.lean`: `su2Bracket`, `su2Exp`, `su2Geodesic`, `so3RotZ`, `su2AntiDiag`, `so3AntiDiag`, and `TauCeti.SU2.toSO3` conjugacy identities.
- `PaperLib/Dynamics/Torus/CompactCocycle/SmoothLogTame.lean`: `su2LogSeries`, `su2LogCoord`, Baker–Campbell–Hausdorff remainder `bchRemainderCoord`, and tame $C^r$ estimates.
- `PaperLib/Dynamics/Torus/CompactCocycle/Basic.lean`: `IsSmoothPeriodicSO3`, `IsSmoothPeriodicSU2`, `cocycleIterate`, `conjugateCocycle`, `IsSmoothAlmostReduciblePer`, `HasZeroDegreeSO3`, `HasTrivialSU2Lift`, `HasAntiperiodicSU2Lift`, and loop homotopy parity invariants.
- `PaperLib/Dynamics/Torus/CompactCocycle/Renormalization.lean`: `CocycleAction`, `cfScaleQ`, `renormalizedAction`, commutator-sign tracking, and convergence to commuting constant actions.
- `PaperLib/Dynamics/Torus/CompactCocycle/RenormalizationLimit.lean`: smooth local `SO(3) → SU(2)` inverse near the identity, `su2GlueNormalizer`, and $C^r$ derivative transfer along renormalization.

## Verification

All modules build with zero warnings and zero `sorry`s under standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2602_08514
lake exe module-system Papers.arxiv_2602_08514
```

## Formalization Notes

This document records discrepancies between the compiled text of `arXiv:2602.08514v1` (*"A note on cocycles in $\mathbb{T}\times SO(3)$"*, Nikolaos Karaliolios, `article.tex`, submitted 2026-02-09) and mathematically sound formulations verified in Lean 4 under standard Lean axioms. Every item below is accompanied by a compiling counterexample on genuine mathematical carriers and a sharp repair.

### 1. Literal Half-Shifted Diophantine Implication $\widetilde{DC} \implies 2\alpha \in DC$ (`article.tex`, Section 1, lines 215–223)

- **Compiled statement**: Lines 215–223 define $\widetilde{DC}(\gamma,\tau)$ as the set of $\alpha \in \mathbb{T}$ satisfying $|k\alpha - 1/2|_{\mathbb{Z}} \ge \gamma^{-1}|k|^{-\tau}$ for nonzero $k \in \mathbb{Z}$, and assert: *"A simple calculation shows that if $\alpha \in \widetilde{DC}(\gamma,\tau)$, then $2\alpha \in DC(\gamma/2,\tau)$."*
- **Discrepancy**: In general, $|2k\alpha|_{\mathbb{Z}} = 2 \min(|k\alpha|_{\mathbb{Z}}, |k\alpha - 1/2|_{\mathbb{Z}})$ (`Dynamics.intDist_two_mul`), so controlling $|k\alpha - 1/2|_{\mathbb{Z}}$ alone does not bound $|k\alpha|_{\mathbb{Z}}$ (corresponding to even multiples $2k$ in $DC$). Both rational and irrational counterexamples satisfy $\widetilde{DC}(\gamma, 1)$ while $2\alpha \notin DC(\gamma', \tau')$ for all $\gamma', \tau'$:
  - Rational counterexample: $\alpha = 1/3 \in \widetilde{DC}(6, 1)$, whereas $2/3 \notin DC(\gamma', \tau')$ for any $\gamma', \tau'$ (`Papers.arxiv_2602_08514.erratum_halfShiftedDC_one_third_counterexample` in `ErrataCounterexamples.lean`).
  - Irrational counterexample: the continued fraction `[0; liouvilleSeq]` whose convergent denominators are all odd satisfies $\widetilde{DC}(8, 1)$ by Legendre's rational approximation theorem, whereas $2\alpha$ violates $DC(\gamma', \tau')$ for every $\gamma', \tau'$ (`Papers.arxiv_2602_08514.erratum_halfShiftedDC_irrational_counterexample` in `ErrataCounterexamples.lean`; moreover `not_isHalfShiftedDC_four_of_irrational` shows $\widetilde{DC}(4,1)$ contains no irrationals).
- **Repair**: Define the dual condition `Dynamics.IsDualDC γ τ α := Dynamics.IsDiophantineDC γ τ α ∧ Dynamics.IsHalfShiftedDC γ τ α` (`PaperLib/Dynamics/GaussMap/RecurrentDiophantine.lean`). Then `Dynamics.isDualDC_iff_two_mul` proves $\alpha \in \mathrm{IsDualDC}(\gamma,\tau) \iff 2\alpha \in DC(\gamma/2, \tau)$ for all $\gamma > 0, \tau \ge 1$.

### 2. Literal Half-Shifted Recurrent Condition $\widetilde{RDC} \implies 2\alpha_n \in DC$ i.o. (`article.tex`, Section 1, lines 226–229; Section 2.2, lines 469–474)

- **Compiled statement**: Lines 226–229 define $\widetilde{RDC}(\gamma,\tau)$ as irrational $\alpha$ with $G^n(\alpha) \in \widetilde{DC}(\gamma,\tau)$ infinitely often (`Dynamics.IsHalfShiftedRDC`) and state that $\alpha \in \widetilde{RDC}(\gamma,\tau)$ implies $2\alpha_n \in DC(\gamma/2,\tau)$ infinitely often, which is then invoked to solve the diagonal homological equation on line 472.
- **Discrepancy**: Even for irrational $\alpha$, $G^n(\alpha) \in \widetilde{DC}(\gamma,\tau)$ infinitely often does not prevent every shifted iterate $2 G^n(\alpha)$ from eventually failing every $DC(\gamma', \tau')$. Concretely, the irrational number $\alpha = [0; \mathrm{rdcCounterSeq}]$ constructed from `5`-blocks $[1, 1, 1, 2^{k+5}, 1]$ satisfies `Dynamics.IsHalfShiftedRDC 16 1 α`, yet for all $\gamma', \tau' \in \mathbb{R}$ there exists $N$ such that $2 G^n(\alpha) \notin DC(\gamma',\tau')$ for all $n \ge N$ (`Papers.arxiv_2602_08514.erratum_halfShiftedRDC_counterexample` in `ErrataCounterexamples.lean`).
- **Repair**: Replace $\widetilde{RDC}(\gamma,\tau)$ by `Dynamics.IsDualRDC γ τ α` (infinitely many Gauss-map iterates $G^n(\{\alpha\})$ lie in `IsDualDC γ τ`), which satisfies `Dynamics.IsDualRDC.two_mul_isDiophantineDC_frequently` (`2 * G^n({α}) ∈ DC(γ/2, τ)` infinitely often), still has full Haar measure whenever `IsRecurrentDC` does (`Dynamics.IsRecurrentDC.isDualRDC`), and is verified explicitly at $\alpha = \sqrt{2}$ (`Dynamics.isDualRDC_sqrt_two`, `sharp_repair_sqrt_two`).

### 3. Corollary 1.3 Second-Iterate Normal Form (`article.tex`, Section 1, lines 281–288)

- **Compiled statement**: Corollary 1.3 writes the second iterate of the normal form $(\alpha_n, A E_{1/2}(\cdot)\exp(\{0,z_n\}_{su(2)}))$ as $(2\alpha_n, E_{1/2}(\alpha)\exp(\{0,\bar z_n\}_{su(2)})\exp(\{0,e^{2i\pi\cdot}z_n\}_{su(2)}))$.
- **Discrepancy**: Two issues affect the literal `SU(2)` expression: (i) the geodesic argument in the constant factor should be $\alpha_n$ rather than $\alpha$, and (ii) before conjugation in $SO(3)$, the raw second iterate at $z_n = 0$ is $E_{1/2}(1)E_{1/2}(-\alpha_n) = -E_{1/2}(-\alpha_n)$ (`erratum_cor1_raw_second_iterate_at_zero_coe`), which has negative frequency $-\alpha_n$ rather than $+\alpha_n$. On the standing witness $(\sqrt{2}, x \mapsto \mathrm{so3AntiDiag}\cdot R_{2\pi x})$, at $n = 0, z_n = 0, x = 0$ the raw $SU(2)$ second iterate differs from both $E_{1/2}(\sqrt{2})$ and $E_{1/2}(\{\sqrt{2}\})$ (`Papers.arxiv_2602_08514.erratum_cor1_literal_counterexample` in `ObstructionsAndCorollaries.lean`). Note that in $SO(3)$ (modulo $\{\pm I\}$), $-E_{1/2}(-\alpha_n)$ already projects to $R_{2\pi\alpha_n}$ (`erratum_cor1_raw_second_iterate_at_zero_toSO3`).
- **Repair**: Conjugating the $SU(2)$ second iterate over $2\alpha_n$ by `Dynamics.su2Geodesic (1 / 2)` (whose $SO(3)$ projection is smooth and $1$-periodic, `erratum_cor1_conjugator_isSmoothPeriodicSO3`) yields the closed normal form `-E_{1/2}(\alpha_n)\exp(\{0,\bar z_n\})\exp(\{0,e^{2\pi i\cdot}z_n\})` (`erratum_cor1_conjugated_second_iterate`, `cor1_renormalization_second_iterate`).

### 4. Matrix Display for $E_r(\cdot)$ and Homological Equation Conjugation (`article.tex`, Section 2.1, lines 457–460; Section 2.2, lines 472–473)

- **Compiled displays**: Lines 457–460 print $E_r(\cdot) = \mathrm{diag}(e^{2i\pi\cdot}, e^{2i\pi\cdot})$, and lines 472–473 print the linearized equations as $B_t(x+\alpha) + B_t(x) = -U_t(x)$ and $e^{-2i\pi x} B_z(x+\alpha) - \bar B_z(x) = -U_z(x)$ around the shifted model $(\alpha, A E_{1/2}(\cdot+\alpha/2)\exp(U(\cdot)))$ (line 448).
- **Discrepancies**:
  - Omitting $r$ and the minus sign on the $(2,2)$ entry in $E_r(\cdot)$ produces matrices outside $SU(2)$; for instance, at $x = 1/4$ the displayed matrix has determinant $-1 \neq 1$ (`Papers.arxiv_2602_08514.erratum_er_matrix_not_in_su2` in `ObstructionsAndCorollaries.lean`).
  - Because $\mathrm{Ad}((A E_{1/2}(x))^{-1})\{B_t, B_z\} = \{-B_t, e^{-2\pi i x}\bar B_z\}$, the complex conjugate falls on $B_z(x+\alpha)$ rather than $B_z(x)$ (or, after complex conjugation, $e^{-2i\pi x}$ becomes $e^{2i\pi x}$ and $-U_z$ becomes $-\bar U_z$, besides the $\alpha/2$ shift in line 448). Under both conjugation sign conventions $\exp(\pm B)$, the literal `(473)` operator differs from the true adjoint residual (`Papers.arxiv_2602_08514.erratum_homological_display_mismatch` in `ObstructionsAndCorollaries.lean`).
- **Repair**: Formalize $E_r(x)$ via `Dynamics.su2Geodesic r x = diag(e^{2\pi i r x}, e^{-2\pi i r x})`, work with `su2Model x = su2AntiDiag * su2Geodesic (1 / 2) x` (matching `R_{-2\pi\alpha_n/2} A_n R_{2\pi\cdot}` up to the constant phase), and solve the exact adjoint-linearized equation `su2ModelAdInv x (B (x + α)) + U x - B x = 0` (`homologicalSolveTrunc_eq` in `LocalKamStep.lean`).
