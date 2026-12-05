module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14712.Characterization
public import Papers.arxiv_2608_14712.Invariances
public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition

import Mathlib.Basic.Real.Basic

/-!
# Consequences of the Aitchison Characterization and Cross-Dimensional Calibration

Formalizes Corollary `cor:consequences` (parts (i)–(iv)) and Remark
`rem:aitchison-characterization-scope` of `arXiv:2608.14712v1` under standard Lean axioms.

## Main declarations

* `calibrationConst`, `calibratedDist`: unique positive calibration scalar $\kappa_D > 0$ with
  $\delta_D = \kappa_D d_A$ under (A1)–(A5), and compatible common-calibration family
  $\delta_m^{[\kappa]}(r, s) = \kappa d_A(r, s)$.
* `PosCone`, `posConeScale`, `posConeLift`, `posConeLift_scale`, `posConeLift_eq_zero_iff`,
  `posConeLift_two_scale_eq_zero_of_ne`: scale-invariant pseudometric lift $\bar{\delta}_D$ on
  $(0, \infty)^D$ and non-metricity on proportional rays (`cor:consequences` (i)).
* `calibratedDist_subcomp_le_of_eq_mul_dA`, `calibratedDist_subcomp_le`: subcompositional
  dominance $\delta_{|S|}^{[\kappa_D]}(p^{(S)}, q^{(S)}) \le \delta_D(p, q)$
  (`cor:consequences` (ii)).
* `calibratedBalance`, `calibratedContentDist`, `calibratedContentDisp`,
  `calibrated_sink_pythagoras`, `calibratedContentDist_eq_projContent`, `zeroedSinkClr`,
  `zeroedSinkClr_eq_projContent_iff`, `exists_zeroedSinkClr_ne_projContent`,
  `calibratedContentDist_sinkEmbed`, `calibratedContentDisp_sinkEmbed`,
  `exists_calibrated_sinkEmbed_ne`: exact scaled sink decomposition, CLR projection recentering,
  and sink coherence vs. full-distance non-invariance (`cor:consequences` (iii)).
* `softmaxLogits_bias_invariance`, `softmaxLogits_temp_equivariance`, `calibratedTotalVar`,
  `calibratedTotalVar_perturb`, `calibratedTotalVar_temp_smul`, `calibratedNorm`,
  `calibratedBilin`, `calibratedCosine`, `calibratedBilin_eq_sq_mul_inner`,
  `calibratedCosine_eq_rhoA`, `calibratedCosine_powering`, `exists_calibratedCosine_perturb_flip`:
  logit-bias invariance, temperature equivariance and ranking preservation, calibrated variance,
  and polarization cosine (`cor:consequences` (iv)).
* `cross_dim_subcomp_le`, `uncalibrated_subcomp_counterexample_three_two`,
  `indep_calibrated_sink_pythagoras`, `exists_calibratedContentDisp_perturb_ne`: cross-dimensional
  ratio inequality, explicit $D = 3, m = 2$ counterexample ($\delta_3 = d_A, \delta_2 = 100 d_A$),
  independently calibrated Pythagorean identity, and one-row bias sensitivity
  (`rem:aitchison-characterization-scope`).

## Source correspondence

Formalizes `cor:consequences` (`appendix.tex:1531-1767`) and
`rem:aitchison-characterization-scope` (`appendix.tex:1769-1813`) in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open scoped InnerProductSpace

/-! ### Calibration constant and compatible common-calibration family -/

/-- Unique calibration constant $\kappa_D > 0$ such that $\delta_D = \kappa_D d_A$ on
`OpenSimplex D` (`appendix.tex:1533-1535`). -/
noncomputable def calibrationConst {D : ℕ} (hD : 2 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) : ℝ :=
  (aitchison_characterization hD hA1 hA2 hA3 hA4 hA5).choose

/-- Strict positivity of `calibrationConst`. -/
theorem calibrationConst_pos {D : ℕ} (hD : 2 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) :
    0 < calibrationConst hD hA1 hA2 hA3 hA4 hA5 :=
  (aitchison_characterization hD hA1 hA2 hA3 hA4 hA5).choose_spec.1.1

/-- Representation $\delta_D(p, q) = \kappa_D d_A(p, q)$ via `calibrationConst`. -/
theorem eq_calibrationConst_mul_dA {D : ℕ} (hD : 2 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) (p q : OpenSimplex D) :
    δ p q = calibrationConst hD hA1 hA2 hA3 hA4 hA5 * dA p q :=
  (aitchison_characterization hD hA1 hA2 hA3 hA4 hA5).choose_spec.1.2 p q

/-- Uniqueness of `calibrationConst` on `OpenSimplex D` ($2 \le D$). -/
theorem calibrationConst_unique {D : ℕ} (hD : 2 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) {κ : ℝ}
    (hκ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) :
    κ = calibrationConst hD hA1 hA2 hA3 hA4 hA5 := by
  obtain ⟨p₀, q₀, hpq₀⟩ := exists_dA_pos hD
  exact mul_right_cancel₀ hpq₀.ne'
    ((hκ p₀ q₀).symm.trans (eq_calibrationConst_mul_dA hD hA1 hA2 hA3 hA4 hA5 p₀ q₀))

/-- Compatible common-calibration distance family $\delta_m^{[\kappa]}(r, s) = \kappa d_A(r, s)$
(`cor:consequences`, `appendix.tex:1536-1539`). -/
noncomputable def calibratedDist (κ : ℝ) {m : ℕ} (r s : OpenSimplex m) : ℝ := κ * dA r s

/-- Unfolding formula for `calibratedDist`. -/
theorem calibratedDist_def (κ : ℝ) {m : ℕ} (r s : OpenSimplex m) :
    calibratedDist κ r s = κ * dA r s := by rw [calibratedDist]

/-- At ambient dimension $D$, $\delta_D^{[\kappa_D]} = \delta_D$ (`appendix.tex:1538-1539`). -/
theorem eq_calibratedDist {D : ℕ} (hD : 2 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) (p q : OpenSimplex D) :
    calibratedDist (calibrationConst hD hA1 hA2 hA3 hA4 hA5) p q = δ p q := by
  rw [calibratedDist_def, eq_calibrationConst_mul_dA hD hA1 hA2 hA3 hA4 hA5]

/-! ### Part (i): Scale invariance on the positive cone (`appendix.tex:1541-1548`) -/

/-- Positive orthant $(0, \infty)^D$. -/
abbrev PosCone (D : ℕ) : Type := { v : Fin D → ℝ // ∀ i, 0 < v i }

/-- Positive scalar multiplication $a \cdot x \in (0, \infty)^D$ for $a > 0$. -/
def posConeScale {D : ℕ} {a : ℝ} (ha : 0 < a) (x : PosCone D) : PosCone D :=
  ⟨fun i ↦ a * x.1 i, fun i ↦ mul_pos ha (x.2 i)⟩

/-- Coordinate formula for `posConeScale`. -/
@[simp]
theorem posConeScale_apply {D : ℕ} {a : ℝ} (ha : 0 < a) (x : PosCone D) (i : Fin D) :
    (posConeScale ha x).1 i = a * x.1 i := by rw [posConeScale]

/-- Lift $\bar{\delta}_D(x, y) = \delta_D(\mathcal{C}(x), \mathcal{C}(y))$ to $(0, \infty)^D$
(`appendix.tex:1542-1543`). -/
noncomputable def posConeLift {D : ℕ} (hD : 1 ≤ D) (δ : OpenSimplex D → OpenSimplex D → ℝ)
    (x y : PosCone D) : ℝ :=
  δ (openClosure hD x.1 x.2) (openClosure hD y.1 y.2)

/-- Unfolding formula for `posConeLift`. -/
theorem posConeLift_def {D : ℕ} (hD : 1 ≤ D) (δ : OpenSimplex D → OpenSimplex D → ℝ)
    (x y : PosCone D) :
    posConeLift hD δ x y = δ (openClosure hD x.1 x.2) (openClosure hD y.1 y.2) := by
  rw [posConeLift]

/-- **Scale invariance on $(0, \infty)^D$** (`cor:consequences` (i), `appendix.tex:1544-1545`). -/
@[simp]
theorem posConeLift_scale {D : ℕ} (hD : 1 ≤ D) (δ : OpenSimplex D → OpenSimplex D → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : PosCone D) :
    posConeLift hD δ (posConeScale ha x) (posConeScale hb y) = posConeLift hD δ x y := by
  have hx : openClosure hD (posConeScale ha x).1 (posConeScale ha x).2 =
      openClosure hD x.1 x.2 := openClosure_const_mul hD ha x.1 x.2
  have hy : openClosure hD (posConeScale hb y).1 (posConeScale hb y).2 =
      openClosure hD y.1 y.2 := openClosure_const_mul hD hb y.1 y.2
  rw [posConeLift_def, posConeLift_def, hx, hy]

/-- Nonnegativity of `posConeLift` under `IsSimplexMetric`. -/
theorem posConeLift_nonneg {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (x y : PosCone D) : 0 ≤ posConeLift hD δ x y := by
  rw [posConeLift_def]; exact ((isSimplexMetric_iff δ).mp hA1).1 _ _

/-- Self-distance vanishes for `posConeLift` under `IsSimplexMetric`. -/
theorem posConeLift_self {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (x : PosCone D) : posConeLift hD δ x x = 0 := by
  rw [posConeLift_def]; exact hA1.self _

/-- Symmetry of `posConeLift` under `IsSimplexMetric`. -/
theorem posConeLift_symm {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (x y : PosCone D) :
    posConeLift hD δ x y = posConeLift hD δ y x := by
  rw [posConeLift_def, posConeLift_def]; exact ((isSimplexMetric_iff δ).mp hA1).2.2.1 _ _

/-- Triangle inequality for `posConeLift` under `IsSimplexMetric`. -/
theorem posConeLift_triangle {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (x y z : PosCone D) :
    posConeLift hD δ x z ≤ posConeLift hD δ x y + posConeLift hD δ y z := by
  rw [posConeLift_def, posConeLift_def, posConeLift_def]
  exact ((isSimplexMetric_iff δ).mp hA1).2.2.2 _ _ _

/-- Zero-distance characterization: $\bar{\delta}_D(x, y) = 0$ iff $x$ and $y$ are positively
proportional (`appendix.tex:1546-1548`). -/
theorem posConeLift_eq_zero_iff {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (x y : PosCone D) :
    posConeLift hD δ x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ ∀ i, x.1 i = c * y.1 i := by
  rw [posConeLift_def, ((isSimplexMetric_iff δ).mp hA1).2.1]
  constructor
  · intro hclo
    have hsum_x : 0 < ∑ j : Fin D, x.1 j :=
      Finset.sum_pos (fun j _ ↦ x.2 j) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
    have hsum_y : 0 < ∑ j : Fin D, y.1 j :=
      Finset.sum_pos (fun j _ ↦ y.2 j) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
    refine ⟨(∑ j, x.1 j) / (∑ j, y.1 j), div_pos hsum_x hsum_y, fun i ↦ ?_⟩
    have hi := congrArg (fun p : OpenSimplex D ↦ p.1 i) hclo
    rw [openClosure_apply, openClosure_apply] at hi
    field_simp [hsum_x.ne', hsum_y.ne'] at hi ⊢; linarith
  · rintro ⟨c, hc, hxy⟩
    have hx_eq : openClosure hD x.1 x.2 =
        openClosure hD (fun i ↦ c * y.1 i) (fun i ↦ mul_pos hc (y.2 i)) := by
      ext i; simp_rw [openClosure_apply, hxy]
    rw [hx_eq, openClosure_const_mul hD hc y.1 y.2]

/-- Non-metricity on `(0, ∞)^D`: for every $x \in (0, \infty)^D$, $2 x \ne x$ while
$\bar{\delta}_D(2 x, x) = 0$ (`cor:consequences` (i), `appendix.tex:1547-1548`). -/
theorem posConeLift_two_scale_eq_zero_of_ne {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ) (x : PosCone D) :
    posConeScale two_pos x ≠ x ∧ posConeLift hD δ (posConeScale two_pos x) x = 0 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hi := congrArg (fun v : PosCone D ↦ v.1 ⟨0, hD⟩) heq
    rw [posConeScale_apply] at hi; linarith [x.2 ⟨0, hD⟩]
  · have hx1 : posConeScale one_pos x = x := by ext i; simp [posConeScale_apply]
    conv_lhs => rhs; rw [← hx1]
    rw [posConeLift_scale hD δ two_pos one_pos x x, posConeLift_self hD hA1 x]

/-! ### Part (ii): Subcompositional dominance (`appendix.tex:1549-1556`) -/

/-- **Calibrated subcompositional dominance** (`cor:consequences` (ii),
`appendix.tex:1553-1555`). -/
theorem calibratedDist_subcomp_le_of_eq_mul_dA {D : ℕ} {δ : OpenSimplex D → OpenSimplex D → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q)
    (p q : OpenSimplex D) (S : Finset (Fin D)) (hS : S.Nonempty) :
    calibratedDist κ (subcomp p S hS) (subcomp q S hS) ≤ δ p q := by
  rw [calibratedDist_def, hδ p q]
  exact mul_le_mul_of_nonneg_left (dA_subcomp_le p q S hS) hκ

/-- **Subcompositional dominance under (A1)–(A5)** (`cor:consequences` (ii),
`appendix.tex:1549-1556`): for $3 \le D$ and $2 \le |S|$,
$\delta_{|S|}^{[\kappa_D]}(p^{(S)}, q^{(S)}) \le \delta_D(p, q)$. -/
theorem calibratedDist_subcomp_le {D : ℕ} (hD : 3 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ)
    (p q : OpenSimplex D) (S : Finset (Fin D)) (hScard : 2 ≤ S.card) :
    let hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let κ := calibrationConst (by omega : 2 ≤ D) hA1 hA2 hA3 hA4 hA5
    calibratedDist κ (subcomp p S hS) (subcomp q S hS) ≤ δ p q :=
  calibratedDist_subcomp_le_of_eq_mul_dA
    (calibrationConst_pos (by omega) hA1 hA2 hA3 hA4 hA5).le
    (eq_calibrationConst_mul_dA (by omega) hA1 hA2 hA3 hA4 hA5) p q S _

/-! ### Part (iii): Exact calibrated sink decomposition (`appendix.tex:1557-1585`) -/

/-- Calibrated sink balance $b_\delta(r) = \kappa b(r)$ (`appendix.tex:1560`). -/
noncomputable def calibratedBalance (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (r : OpenSimplex D) : ℝ :=
  κ * sinkBalance hD r

/-- Unfolding formula for `calibratedBalance`. -/
theorem calibratedBalance_def (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (r : OpenSimplex D) :
    calibratedBalance κ hD r = κ * sinkBalance hD r := by rw [calibratedBalance]

/-- Calibrated content pseudometric $\delta_D^\perp(p, q) = \delta_{D-1}^{[\kappa]}(p', q')$
(`appendix.tex:1561-1562`). -/
noncomputable def calibratedContentDist (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) : ℝ :=
  calibratedDist κ (sinkDrop hD p) (sinkDrop hD q)

/-- Unfolding formula for `calibratedContentDist`. -/
theorem calibratedContentDist_def (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    calibratedContentDist κ hD p q = calibratedDist κ (sinkDrop hD p) (sinkDrop hD q) := by
  rw [calibratedContentDist]

/-- `calibratedContentDist` equals $\kappa \, d_A^\perp(p, q)$. -/
theorem calibratedContentDist_eq_mul_dAc (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    calibratedContentDist κ hD p q = κ * dAc hD p q := by
  rw [calibratedContentDist_def, calibratedDist_def, dAc_def]

/-- Calibrated content dispersion $\mathcal{K}_\delta(r) = \delta_{D-1}^{[\kappa]}(r', e_{D-1})$
(`appendix.tex:1582`). -/
noncomputable def calibratedContentDisp (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (r : OpenSimplex D) : ℝ :=
  calibratedDist κ (sinkDrop hD r) (uniformComp (D - 1) (by omega))

/-- Unfolding formula for `calibratedContentDisp`. -/
theorem calibratedContentDisp_def (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (r : OpenSimplex D) :
    calibratedContentDisp κ hD r =
      calibratedDist κ (sinkDrop hD r) (uniformComp (D - 1) (by omega)) := by
  rw [calibratedContentDisp]

/-- `calibratedContentDisp` equals $\kappa \, C_A^\perp(r)$. -/
theorem calibratedContentDisp_eq_mul_CAc (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (r : OpenSimplex D) :
    calibratedContentDisp κ hD r = κ * CAc hD r := by
  rw [calibratedContentDisp_def, calibratedDist_def, CAc_eq_dA_uniform]

/-- **Exact calibrated sink decomposition** (`eq:aitchison-scaled-sink-decomposition`,
`appendix.tex:1564-1568`). -/
theorem calibrated_sink_pythagoras_of_eq_mul_dA {D : ℕ} (hD : 2 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} {κ : ℝ}
    (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) (p q : OpenSimplex D) :
    δ p q ^ 2 = calibratedContentDist κ hD p q ^ 2 +
      (calibratedBalance κ hD p - calibratedBalance κ hD q) ^ 2 := by
  rw [hδ p q, calibratedContentDist_eq_mul_dAc, calibratedBalance_def, calibratedBalance_def]
  linear_combination κ ^ 2 * dA_sq_eq_dAc_sq_add_balance_sq hD p q

/-- **Exact calibrated sink decomposition under (A1)–(A5)** (`cor:consequences` (iii),
`appendix.tex:1557-1569`). -/
theorem calibrated_sink_pythagoras {D : ℕ} (hD : 3 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) (p q : OpenSimplex D) :
    let κ := calibrationConst (by omega : 2 ≤ D) hA1 hA2 hA3 hA4 hA5
    δ p q ^ 2 = calibratedContentDist κ (by omega) p q ^ 2 +
      (calibratedBalance κ (by omega) p - calibratedBalance κ (by omega) q) ^ 2 :=
  calibrated_sink_pythagoras_of_eq_mul_dA (by omega)
    (eq_calibrationConst_mul_dA (by omega) hA1 hA2 hA3 hA4 hA5) p q

/-- Orthogonal-projection formula $\delta_D^\perp(p, q) = \kappa \|P_{W_c}(\mathrm{clr}_D(p) -
\mathrm{clr}_D(q))\|_2$ (`appendix.tex:1574-1577`). -/
theorem calibratedContentDist_eq_projContent (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    calibratedContentDist κ hD p q = κ * ‖(projContent hD (clr p - clr q)).1‖ := by
  rw [calibratedContentDist_eq_mul_dAc, dAc_eq_projContent]; rfl

/-- Orthogonal-projection formula for `calibratedContentDisp`. -/
theorem calibratedContentDisp_eq_projContent (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) (r : OpenSimplex D) :
    calibratedContentDisp κ hD r = κ * ‖(projContent hD (clr r)).1‖ := by
  rw [calibratedContentDisp_eq_mul_CAc, CAc_eq_projContent]; rfl

/-- Naive zeroing of the zeroth CLR coordinate without recentering (`appendix.tex:1579-1580,
1715-1717`). -/
noncomputable def zeroedSinkClr {D : ℕ} (p : OpenSimplex D) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun i ↦ if i.1 = 0 then 0 else (clr p).1 i)

/-- Coordinate evaluation of `zeroedSinkClr`. -/
@[simp]
theorem zeroedSinkClr_apply {D : ℕ} (p : OpenSimplex D) (i : Fin D) :
    zeroedSinkClr p i = if i.1 = 0 then 0 else (clr p).1 i := by
  rw [zeroedSinkClr, PiLp.toLp_apply]

private lemma clr_zero_eq_zero_iff_sinkBalance {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    (clr p).1 ⟨0, by omega⟩ = 0 ↔ sinkBalance hD p = 0 := by
  have hdec := congrArg (fun v : sumZeroHyperplane D ↦ v.1 ⟨0, by omega⟩)
    (clr_eq_balance_add_contentLift hD p)
  rw [Submodule.coe_add, Submodule.coe_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    balanceVec_apply_zero, contentLift_apply_zero, add_zero] at hdec
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD1pos : (0 : ℝ) < (D - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt (((D - 1 : ℕ) : ℝ) / D) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hD1pos hDpos)).ne'
  rw [hdec, mul_eq_zero, or_iff_left hsqrt_ne]

/-- Naive sink zeroing lies in `sumZeroHyperplane D` (equivalently, agrees with
`(projContent hD (clr p)).1`) iff `sinkBalance hD p = 0` (`appendix.tex:1579-1580, 1715-1717`). -/
theorem zeroedSinkClr_eq_projContent_iff {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    (zeroedSinkClr p ∈ sumZeroHyperplane D ↔ sinkBalance hD p = 0) ∧
      (zeroedSinkClr p = (projContent hD (clr p)).1 ↔ sinkBalance hD p = 0) := by
  have hsum_z : ∑ i : Fin D, zeroedSinkClr p i = -(clr p).1 ⟨0, by omega⟩ := by
    have hsum : ∑ i : Fin D, (clr p).1 i = 0 := (mem_sumZeroHyperplane_iff (clr p).1).mp (clr p).2
    rw [sum_fin_eq_zero_add_content hD] at hsum ⊢
    have h0 : zeroedSinkClr p ⟨0, by omega⟩ = 0 := by simp
    have hc : ∀ j : Fin (D - 1),
        zeroedSinkClr p (contentIdx hD j) = (clr p).1 (contentIdx hD j) :=
      fun j ↦ by simp [val_contentIdx]
    rw [h0, zero_add, Finset.sum_congr rfl fun j _ ↦ hc j]; linarith
  have hmem : zeroedSinkClr p ∈ sumZeroHyperplane D ↔ sinkBalance hD p = 0 := by
    rw [mem_sumZeroHyperplane_iff, hsum_z, neg_eq_zero, clr_zero_eq_zero_iff_sinkBalance hD p]
  refine ⟨hmem, ⟨fun heq ↦ hmem.mp (heq ▸ (projContent hD (clr p)).2), fun hbal ↦ ?_⟩⟩
  have hclr0 : (clr p).1 ⟨0, by omega⟩ = 0 := (clr_zero_eq_zero_iff_sinkBalance hD p).mpr hbal
  have hp_proj : projContent hD (clr p) = clr p := by
    rw [projContent_clr, clr_eq_balance_add_contentLift hD p, hbal, zero_smul, zero_add]
  rw [hp_proj]; ext i; rw [zeroedSinkClr_apply]
  split_ifs with hi
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0, hclr0]
  · rfl

/-- Explicit witness in every dimension $D \ge 2$ where naive sink zeroing leaves
`sumZeroHyperplane D` and differs from `projContent` (`appendix.tex:1579-1580, 1715-1717`). -/
theorem exists_zeroedSinkClr_ne_projContent {D : ℕ} (hD : 2 ≤ D) :
    ∃ p : OpenSimplex D, sinkBalance hD p ≠ 0 ∧ zeroedSinkClr p ∉ sumZeroHyperplane D ∧
      zeroedSinkClr p ≠ (projContent hD (clr p)).1 := by
  let p : OpenSimplex D := closureExp (by omega) (balanceVec hD).1
  have hbal : sinkBalance hD p = 1 := by
    rw [← inner_clr_balanceVec hD p, clr_closureExp, real_inner_self_eq_norm_sq,
      norm_balanceVec, one_pow]
  have hne : sinkBalance hD p ≠ 0 := by rw [hbal]; norm_num
  exact ⟨p, hne, mt (zeroedSinkClr_eq_projContent_iff hD p).1.mp hne,
    mt (zeroedSinkClr_eq_projContent_iff hD p).2.mp hne⟩

/-- Sink-mass independence of `calibratedContentDist` (`appendix.tex:1580-1583`). -/
@[simp]
theorem calibratedContentDist_sinkEmbed (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (π η : OpenSimplex (D - 1)) :
    calibratedContentDist κ hD (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD ht0 ht1 η) =
      calibratedDist κ π η := by
  rw [calibratedContentDist_def, sinkDrop_sinkEmbed, sinkDrop_sinkEmbed]

/-- Sink-mass independence of `calibratedContentDisp` (`appendix.tex:1581-1583`). -/
@[simp]
theorem calibratedContentDisp_sinkEmbed (κ : ℝ) {D : ℕ} (hD : 2 ≤ D) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (π : OpenSimplex (D - 1)) :
    calibratedContentDisp κ hD (sinkEmbed hD hs0 hs1 π) =
      calibratedDist κ π (uniformComp (D - 1) (by omega)) := by
  rw [calibratedContentDisp_def, sinkDrop_sinkEmbed]

/-- Non-invariance of $\delta_D = \kappa d_A$ ($\kappa > 0$) under varying sink mass
(`cor:consequences` (iii), `appendix.tex:1583-1585`). -/
theorem exists_calibrated_sinkEmbed_ne {D : ℕ} (hD : 2 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) (π : OpenSimplex (D - 1)) :
    ∃ (s₁ s₂ : ℝ) (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1)
      (q : OpenSimplex D),
      δ (sinkEmbed hD hs₁0 hs₁1 π) q ≠ δ (sinkEmbed hD hs₂0 hs₂1 π) q := by
  obtain ⟨h0, hpos⟩ := exists_dA_sinkEmbed_ne hD π
  refine ⟨1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    sinkEmbed hD (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π, ?_⟩
  rw [hδ, hδ, h0, mul_zero]; exact (mul_pos hκ hpos).ne

/-! ### Part (iv): Shared-bias invariance, temperature equivariance, variance, and cosine -/

/-- Shared logit-bias invariance on softmax outputs (`appendix.tex:1592-1595`). -/
theorem softmaxLogits_bias_invariance {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA2 : IsPerturbInvariant δ) (ℓ ℓ' u : Fin D → ℝ) :
    δ (softmaxLogits hD (ℓ + u)) (softmaxLogits hD (ℓ' + u)) =
      δ (softmaxLogits hD ℓ) (softmaxLogits hD ℓ') := by
  rw [softmaxLogits_add, softmaxLogits_add, perturb_comm (softmaxLogits hD ℓ),
    perturb_comm (softmaxLogits hD ℓ'), (isPerturbInvariant_iff δ).mp hA2]

/-- Positive temperature equivariance on softmax outputs (`appendix.tex:1596-1599`). -/
theorem softmaxLogits_temp_equivariance {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA3 : IsPowerHomog δ) {τ : ℝ} (hτ : 0 < τ)
    (ℓ ℓ' : Fin D → ℝ) :
    δ (softmaxLogits hD (τ⁻¹ • ℓ)) (softmaxLogits hD (τ⁻¹ • ℓ')) =
      τ⁻¹ * δ (softmaxLogits hD ℓ) (softmaxLogits hD ℓ') := by
  rw [softmaxLogits_inv_smul, softmaxLogits_inv_smul, (isPowerHomog_iff δ).mp hA3,
    abs_of_pos (inv_pos.mpr hτ)]

/-- Common positive temperature preserves weak pairwise-distance rankings
(`appendix.tex:1602-1603`). -/
theorem softmaxLogits_temp_le_iff {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA3 : IsPowerHomog δ) {τ : ℝ} (hτ : 0 < τ) (ℓ₁ ℓ₁' ℓ₂ ℓ₂' : Fin D → ℝ) :
    δ (softmaxLogits hD (τ⁻¹ • ℓ₁)) (softmaxLogits hD (τ⁻¹ • ℓ₁')) ≤
      δ (softmaxLogits hD (τ⁻¹ • ℓ₂)) (softmaxLogits hD (τ⁻¹ • ℓ₂')) ↔
      δ (softmaxLogits hD ℓ₁) (softmaxLogits hD ℓ₁') ≤
        δ (softmaxLogits hD ℓ₂) (softmaxLogits hD ℓ₂') := by
  rw [softmaxLogits_temp_equivariance hD hA3 hτ, softmaxLogits_temp_equivariance hD hA3 hτ,
    mul_le_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves strict pairwise-distance rankings
(`appendix.tex:1602-1603`). -/
theorem softmaxLogits_temp_lt_iff {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA3 : IsPowerHomog δ) {τ : ℝ} (hτ : 0 < τ) (ℓ₁ ℓ₁' ℓ₂ ℓ₂' : Fin D → ℝ) :
    δ (softmaxLogits hD (τ⁻¹ • ℓ₁)) (softmaxLogits hD (τ⁻¹ • ℓ₁')) <
      δ (softmaxLogits hD (τ⁻¹ • ℓ₂)) (softmaxLogits hD (τ⁻¹ • ℓ₂')) ↔
      δ (softmaxLogits hD ℓ₁) (softmaxLogits hD ℓ₁') <
        δ (softmaxLogits hD ℓ₂) (softmaxLogits hD ℓ₂') := by
  rw [softmaxLogits_temp_equivariance hD hA3 hτ, softmaxLogits_temp_equivariance hD hA3 hτ,
    mul_lt_mul_iff_right₀ (inv_pos.mpr hτ)]

/-- Common positive temperature preserves pairwise-distance ties (`appendix.tex:1602-1603`). -/
theorem softmaxLogits_temp_eq_iff {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA3 : IsPowerHomog δ) {τ : ℝ} (hτ : 0 < τ) (ℓ₁ ℓ₁' ℓ₂ ℓ₂' : Fin D → ℝ) :
    δ (softmaxLogits hD (τ⁻¹ • ℓ₁)) (softmaxLogits hD (τ⁻¹ • ℓ₁')) =
      δ (softmaxLogits hD (τ⁻¹ • ℓ₂)) (softmaxLogits hD (τ⁻¹ • ℓ₂')) ↔
      δ (softmaxLogits hD ℓ₁) (softmaxLogits hD ℓ₁') =
        δ (softmaxLogits hD ℓ₂) (softmaxLogits hD ℓ₂') := by
  rw [softmaxLogits_temp_equivariance hD hA3 hτ, softmaxLogits_temp_equivariance hD hA3 hτ,
    mul_right_inj' (inv_pos.mpr hτ).ne']

/-- Calibrated empirical variance
$V_\delta(P) = \frac{1}{n} \sum_j \delta_D(P_j, \mathrm{cen}(P))^2$
(`cor:consequences` (iv), `appendix.tex:1607-1610`). -/
noncomputable def calibratedTotalVar {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : OpenSimplex D → OpenSimplex D → ℝ) (P : ι → OpenSimplex D) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, δ (P j) (aitchisonCenter P) ^ 2

/-- Unfolding formula for `calibratedTotalVar`. -/
theorem calibratedTotalVar_def {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : OpenSimplex D → OpenSimplex D → ℝ) (P : ι → OpenSimplex D) :
    calibratedTotalVar δ P =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, δ (P j) (aitchisonCenter P) ^ 2 := by
  rw [calibratedTotalVar]

/-- When $\delta_D = \kappa d_A$, $V_\delta(P) = \kappa^2 \mathrm{Var}_A(P)$. -/
theorem calibratedTotalVar_eq_sq_mul {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {δ : OpenSimplex D → OpenSimplex D → ℝ} {κ : ℝ}
    (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) (P : ι → OpenSimplex D) :
    calibratedTotalVar δ P = κ ^ 2 * aitchisonTotalVar P := by
  rw [calibratedTotalVar_def, aitchisonTotalVar_def]
  simp_rw [hδ, mul_pow, ← Finset.mul_sum]; ring

/-- Shared perturbation invariance of `calibratedTotalVar` (`appendix.tex:1614-1615`). -/
theorem calibratedTotalVar_perturb {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA2 : IsPerturbInvariant δ)
    (c : OpenSimplex D) (P : ι → OpenSimplex D) :
    calibratedTotalVar δ (fun j ↦ perturb c (P j)) = calibratedTotalVar δ P := by
  rw [calibratedTotalVar_def, calibratedTotalVar_def, aitchisonCenter_perturb]
  simp_rw [(isPerturbInvariant_iff δ).mp hA2 c _ (aitchisonCenter P)]

/-- Powering homogeneity of `calibratedTotalVar`. -/
theorem calibratedTotalVar_powering {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA3 : IsPowerHomog δ) (α : ℝ)
    (P : ι → OpenSimplex D) :
    calibratedTotalVar δ (fun j ↦ powering α (P j)) = α ^ 2 * calibratedTotalVar δ P := by
  rw [calibratedTotalVar_def, calibratedTotalVar_def, aitchisonCenter_powering]
  simp_rw [(isPowerHomog_iff δ).mp hA3 α _ (aitchisonCenter P), mul_pow, sq_abs, ← Finset.mul_sum]
  ring

/-- Common-temperature scaling $V_\delta(\tau^{-1} \odot P) = \tau^{-2} V_\delta(P)$
(`appendix.tex:1617-1619`). -/
theorem calibratedTotalVar_temp_smul {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA3 : IsPowerHomog δ) (τ : ℝ)
    (P : ι → OpenSimplex D) :
    calibratedTotalVar δ (fun j ↦ powering τ⁻¹ (P j)) = (τ ^ 2)⁻¹ * calibratedTotalVar δ P := by
  rw [calibratedTotalVar_powering hA3, inv_pow]

/-- Calibrated norm $N_\delta(r) = \delta_D(r, e_D)$ (`appendix.tex:1621`). -/
noncomputable def calibratedNorm {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D)
    (r : OpenSimplex D) : ℝ := δ r (uniformComp D hD)

/-- Unfolding formula for `calibratedNorm`. -/
theorem calibratedNorm_def {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D)
    (r : OpenSimplex D) : calibratedNorm δ hD r = δ r (uniformComp D hD) := by rw [calibratedNorm]

/-- Strict positivity of `calibratedNorm` for nonuniform compositions under `IsSimplexMetric`. -/
theorem calibratedNorm_pos_of_ne_uniform {D : ℕ} {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hD : 1 ≤ D) {r : OpenSimplex D} (hr : r ≠ uniformComp D hD) :
    0 < calibratedNorm δ hD r := by
  have hm := (isSimplexMetric_iff δ).mp hA1
  rw [calibratedNorm_def]
  exact lt_of_le_of_ne (hm.1 _ _) fun h0 ↦ hr ((hm.2.1 _ _).mp h0.symm)

/-- When $\delta_D = \kappa d_A$, $N_\delta(r) = \kappa \|\mathrm{clr}_D(r)\|_2$. -/
theorem calibratedNorm_eq_mul_clr_norm {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} {κ : ℝ}
    (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) (r : OpenSimplex D) :
    calibratedNorm δ hD r = κ * ‖(clr r).1‖ := by
  rw [calibratedNorm_def, hδ, dA_def, clr_uniformComp, Submodule.coe_zero, sub_zero]

/-- Positive powering homogeneity of `calibratedNorm` (`appendix.tex:1758`). -/
theorem calibratedNorm_powering {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA3 : IsPowerHomog δ) {α : ℝ} (hα : 0 < α) (v : OpenSimplex D) :
    calibratedNorm δ hD (powering α v) = α * calibratedNorm δ hD v := by
  have hunif : powering α (uniformComp D hD) = uniformComp D hD := by
    apply clr_injective; rw [clr_powering, clr_uniformComp, smul_zero]
  rw [calibratedNorm_def, calibratedNorm_def]
  conv_lhs => rhs; rw [← hunif]
  rw [(isPowerHomog_iff δ).mp hA3 α v (uniformComp D hD), abs_of_pos hα]

/-- Polarization bilinear form
$B_\delta(v, w) = \frac{1}{4}(N_\delta(v \oplus w)^2 - N_\delta(v \ominus w)^2)$
(`appendix.tex:1624-1626`). -/
noncomputable def calibratedBilin {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D)
    (v w : OpenSimplex D) : ℝ :=
  (1 / 4 : ℝ) *
    (calibratedNorm δ hD (perturb v w) ^ 2 - calibratedNorm δ hD (perturb v (aitchisonInv w)) ^ 2)

/-- Unfolding formula for `calibratedBilin`. -/
theorem calibratedBilin_def {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D)
    (v w : OpenSimplex D) :
    calibratedBilin δ hD v w = (1 / 4 : ℝ) *
      (calibratedNorm δ hD (perturb v w) ^ 2 -
        calibratedNorm δ hD (perturb v (aitchisonInv w)) ^ 2) := by rw [calibratedBilin]

/-- Calibrated polarization cosine
$\rho_\delta(v, w) = B_\delta(v, w) / (N_\delta(v) N_\delta(w))$ (`appendix.tex:1628-1630`). -/
noncomputable def calibratedCosine {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D)
    (v w : OpenSimplex D) : ℝ :=
  calibratedBilin δ hD v w / (calibratedNorm δ hD v * calibratedNorm δ hD w)

/-- Unfolding formula for `calibratedCosine`. -/
theorem calibratedCosine_def {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D)
    (v w : OpenSimplex D) :
    calibratedCosine δ hD v w =
      calibratedBilin δ hD v w / (calibratedNorm δ hD v * calibratedNorm δ hD w) := by
  rw [calibratedCosine]

/-- Polarization identity $B_\delta(v, w) = \kappa^2 \langle \mathrm{clr}_D(v),
\mathrm{clr}_D(w) \rangle_2$ (`appendix.tex:1750-1752`). -/
theorem calibratedBilin_eq_sq_mul_inner {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} {κ : ℝ}
    (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) (v w : OpenSimplex D) :
    calibratedBilin δ hD v w = κ ^ 2 * ⟪(clr v).1, (clr w).1⟫_ℝ := by
  rw [calibratedBilin_def, calibratedNorm_eq_mul_clr_norm hD hδ,
    calibratedNorm_eq_mul_clr_norm hD hδ, clr_perturb, clr_perturb, clr_aitchisonInv,
    Submodule.coe_add, Submodule.coe_add, Submodule.coe_neg, ← sub_eq_add_neg,
    mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real]; ring

/-- Powering homogeneity $B_\delta(\alpha \odot v, \beta \odot w) = \alpha \beta B_\delta(v, w)$
(`appendix.tex:1756-1757`). -/
theorem calibratedBilin_powering {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    {κ : ℝ} (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) (α β : ℝ) (v w : OpenSimplex D) :
    calibratedBilin δ hD (powering α v) (powering β w) = α * β * calibratedBilin δ hD v w := by
  rw [calibratedBilin_eq_sq_mul_inner hD hδ, calibratedBilin_eq_sq_mul_inner hD hδ,
    clr_powering, clr_powering, Submodule.coe_smul, Submodule.coe_smul,
    real_inner_smul_left, real_inner_smul_right]; ring

/-- **Calibrated cosine equals $\rho_A$** (`cor:consequences` (iv), `appendix.tex:1633-1636`). -/
theorem calibratedCosine_eq_rhoA_of_eq_mul_dA {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) (v w : OpenSimplex D) :
    calibratedCosine δ hD v w = rhoA v w := by
  rw [calibratedCosine_def, calibratedBilin_eq_sq_mul_inner hD hδ,
    calibratedNorm_eq_mul_clr_norm hD hδ, calibratedNorm_eq_mul_clr_norm hD hδ, rhoA_def]
  have hden : κ * ‖(clr v).1‖ * (κ * ‖(clr w).1‖) = κ ^ 2 * (‖(clr v).1‖ * ‖(clr w).1‖) := by ring
  rw [hden, mul_div_mul_left _ _ (pow_ne_zero 2 hκ.ne')]

/-- **Calibrated cosine equals $\rho_A$ under (A1)–(A5)** (`cor:consequences` (iv),
`appendix.tex:1633-1636`). -/
theorem calibratedCosine_eq_rhoA {D : ℕ} (hD : 2 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) (v w : OpenSimplex D) :
    calibratedCosine δ (by omega) v w = rhoA v w :=
  calibratedCosine_eq_rhoA_of_eq_mul_dA (by omega) (calibrationConst_pos hD hA1 hA2 hA3 hA4 hA5)
    (eq_calibrationConst_mul_dA hD hA1 hA2 hA3 hA4 hA5) v w

/-- Separate positive powerings leave `calibratedCosine` invariant (`appendix.tex:1638-1641`). -/
theorem calibratedCosine_powering {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (v w : OpenSimplex D) :
    calibratedCosine δ hD (powering α v) (powering β w) = calibratedCosine δ hD v w := by
  rw [calibratedCosine_eq_rhoA_of_eq_mul_dA hD hκ hδ,
    calibratedCosine_eq_rhoA_of_eq_mul_dA hD hκ hδ, rhoA_powering hα hβ]

private lemma rhoA_of_clr_smul {D : ℕ} {y : sumZeroHyperplane D} (hy : y.1 ≠ 0)
    {v w : OpenSimplex D} {a b : ℝ} (hv : clr v = a • y) (hw : clr w = b • y) :
    rhoA v w = (a * b) / (|a| * |b|) := by
  have hyn : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [rhoA_def, hv, hw]
  simp only [Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq]
  have h1 : b * (a * ‖y.1‖ ^ 2) = (a * b) * (‖y.1‖ * ‖y.1‖) := by ring
  have h2 : |a| * ‖y.1‖ * (|b| * ‖y.1‖) = (|a| * |b|) * (‖y.1‖ * ‖y.1‖) := by ring
  rw [h1, h2, mul_div_mul_right _ _ (mul_ne_zero hyn hyn)]

private lemma ne_uniform_of_clr_smul_ne_zero {D : ℕ} (hD : 1 ≤ D)
    {y : sumZeroHyperplane D} (hy : y.1 ≠ 0) {v : OpenSimplex D} {a : ℝ} (ha : a ≠ 0)
    (hv : clr v = a • y) : v ≠ uniformComp D hD := by
  intro hu
  have hc : (clr v).1 = 0 := by rw [hu, clr_uniformComp]; rfl
  rw [hv, Submodule.coe_smul, smul_eq_zero] at hc
  exact hy (hc.resolve_left ha)

/-- **Every nonconstant shared coordinate bias flips a calibrated cosine from $-1$ to $+1$**
(`cor:consequences` (iv), `appendix.tex:1641-1642, 1761-1767`). -/
theorem exists_calibratedCosine_perturb_flip {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hδ : ∀ p q : OpenSimplex D, δ p q = κ * dA p q) {c : OpenSimplex D}
    (hc : c ≠ uniformComp D hD) :
    ∃ v w : OpenSimplex D, v ≠ uniformComp D hD ∧ w ≠ uniformComp D hD ∧
      perturb c v ≠ uniformComp D hD ∧ perturb c w ≠ uniformComp D hD ∧
      calibratedCosine δ hD v w = -1 ∧ calibratedCosine δ hD (perturb c v) (perturb c w) = 1 := by
  have hy : (clr c).1 ≠ 0 := fun h0 ↦
    hc (clr_injective (by rw [clr_uniformComp]; exact Subtype.ext h0))
  let v : OpenSimplex D := powering (1 / 2 : ℝ) c
  let w : OpenSimplex D := powering (-1 / 2 : ℝ) c
  have hv_clr : clr v = (1 / 2 : ℝ) • clr c := clr_powering (1 / 2) c
  have hw_clr : clr w = (-1 / 2 : ℝ) • clr c := clr_powering (-1 / 2) c
  have hcv_clr : clr (perturb c v) = (3 / 2 : ℝ) • clr c := by
    rw [clr_perturb, hv_clr]; conv_lhs => lhs; rw [← one_smul ℝ (clr c)]
    rw [← add_smul]; norm_num
  have hcw_clr : clr (perturb c w) = (1 / 2 : ℝ) • clr c := by
    rw [clr_perturb, hw_clr]; conv_lhs => lhs; rw [← one_smul ℝ (clr c)]
    rw [← add_smul]; norm_num
  refine ⟨v, w, ne_uniform_of_clr_smul_ne_zero hD hy (by norm_num) hv_clr,
    ne_uniform_of_clr_smul_ne_zero hD hy (by norm_num) hw_clr,
    ne_uniform_of_clr_smul_ne_zero hD hy (by norm_num) hcv_clr,
    ne_uniform_of_clr_smul_ne_zero hD hy (by norm_num) hcw_clr, ?_, ?_⟩
  · rw [calibratedCosine_eq_rhoA_of_eq_mul_dA hD hκ hδ, rhoA_of_clr_smul hy hv_clr hw_clr]
    norm_num
  · rw [calibratedCosine_eq_rhoA_of_eq_mul_dA hD hκ hδ, rhoA_of_clr_smul hy hcv_clr hcw_clr]
    norm_num

/-! ### Scope remark (`rem:aitchison-characterization-scope`, `appendix.tex:1769-1813`) -/

/-- **Cross-dimensional subcomposition ratio bound** (`rem:aitchison-characterization-scope`,
`appendix.tex:1775-1780`). -/
theorem cross_dim_subcomp_le {D : ℕ} {δ_D : OpenSimplex D → OpenSimplex D → ℝ} {κ_D κ_m : ℝ}
    (hκ_m : 0 ≤ κ_m) (hκ_D : 0 < κ_D) (hδ_D : ∀ p q : OpenSimplex D, δ_D p q = κ_D * dA p q)
    (p q : OpenSimplex D) (S : Finset (Fin D)) (hS : S.Nonempty)
    {δ_m : OpenSimplex S.card → OpenSimplex S.card → ℝ}
    (hδ_m : ∀ r s : OpenSimplex S.card, δ_m r s = κ_m * dA r s) :
    δ_m (subcomp p S hS) (subcomp q S hS) ≤ (κ_m / κ_D) * δ_D p q := by
  rw [hδ_m, hδ_D]
  have hmul : (κ_m / κ_D) * (κ_D * dA p q) = κ_m * dA p q := by field_simp [hκ_D.ne']
  rw [hmul]; exact mul_le_mul_of_nonneg_left (dA_subcomp_le p q S hS) hκ_m

/-- Sufficiency of $\kappa_m \le \kappa_D$ for cross-dimensional dominance
(`appendix.tex:1780`). -/
theorem cross_dim_subcomp_le_of_le {D : ℕ} {δ_D : OpenSimplex D → OpenSimplex D → ℝ} {κ_D κ_m : ℝ}
    (hκ_m : 0 ≤ κ_m) (hκ_D : 0 < κ_D) (hle : κ_m ≤ κ_D)
    (hδ_D : ∀ p q : OpenSimplex D, δ_D p q = κ_D * dA p q)
    (p q : OpenSimplex D) (S : Finset (Fin D)) (hS : S.Nonempty)
    {δ_m : OpenSimplex S.card → OpenSimplex S.card → ℝ}
    (hδ_m : ∀ r s : OpenSimplex S.card, δ_m r s = κ_m * dA r s) :
    δ_m (subcomp p S hS) (subcomp q S hS) ≤ δ_D p q := by
  have h1 := cross_dim_subcomp_le hκ_m hκ_D hδ_D p q S hS hδ_m
  have hratio : κ_m / κ_D ≤ 1 := (div_le_one hκ_D).mpr hle
  have hδ_nn : 0 ≤ δ_D p q := by rw [hδ_D]; exact mul_nonneg hκ_D.le (dA_nonneg p q)
  exact h1.trans ((mul_le_mul_of_nonneg_right hratio hδ_nn).trans_eq (one_mul _))

/-- **Explicit $D = 3, m = 2$ counterexample to uncalibrated cross-dimensional dominance**
(`rem:aitchison-characterization-scope`, `appendix.tex:1781-1792`). -/
theorem uncalibrated_subcomp_counterexample_three_two {a : ℝ} (ha : a ≠ 0) :
    let δ₃ : OpenSimplex 3 → OpenSimplex 3 → ℝ := fun p q ↦ 1 * dA p q
    let δ₂ : OpenSimplex 2 → OpenSimplex 2 → ℝ := fun r s ↦ 100 * dA r s
    let q : OpenSimplex 3 := uniformComp 3 (by omega)
    let p : OpenSimplex 3 := openClosure (by omega) ![Real.exp a, Real.exp (-a), 1] (by
      intro i; fin_cases i <;> simp [Real.exp_pos])
    let S : Finset (Fin 3) := {0, 1}
    let hS : S.Nonempty := ⟨0, by simp [S]⟩
    (IsSimplexMetric δ₃ ∧ IsPerturbInvariant δ₃ ∧ IsPowerHomog δ₃ ∧
      IsParallelogramLaw δ₃ (by omega) ∧ IsPermInvariant δ₃) ∧
    (IsSimplexMetric δ₂ ∧ IsPerturbInvariant δ₂ ∧ IsPowerHomog δ₂ ∧
      IsParallelogramLaw δ₂ (by omega) ∧ IsPermInvariant δ₂) ∧
    dA p q = Real.sqrt 2 * |a| ∧ dA (subcomp p S hS) (subcomp q S hS) = Real.sqrt 2 * |a| ∧
    δ₃ p q = Real.sqrt 2 * |a| ∧ δ₂ (subcomp p S hS) (subcomp q S hS) = 100 * Real.sqrt 2 * |a| ∧
    δ₃ p q < δ₂ (subcomp p S hS) (subcomp q S hS) := by
  intro δ₃ δ₂ q p S hS
  have hax₃ := scale_dA_satisfies_axioms (D := 3) (by omega) (κ := 1) one_pos
  have hax₂ := scale_dA_satisfies_axioms (D := 2) (by omega) (κ := 100) (by norm_num)
  have hdA_pq : dA p q = Real.sqrt 2 * |a| := by
    have hsq : dA p q ^ 2 = (Real.sqrt 2 * |a|) ^ 2 := by
      rw [dA_def, clr_uniformComp, Submodule.coe_zero, sub_zero, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      simp only [p, clr_openClosure, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.tail_cons, Matrix.head_cons, Real.log_exp, Real.log_one, mul_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hrhs : 0 ≤ Real.sqrt 2 * |a| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    nlinarith [dA_nonneg p q]
  have hmem_p : clr p ∈ subcompSubspace S := by
    rw [mem_subcompSubspace_iff]; intro i hi; fin_cases i
    · exact False.elim (hi (by simp [S]))
    · exact False.elim (hi (by simp [S]))
    · simp only [Fin.reduceFinMk, p, clr_openClosure, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, Real.log_exp, Real.log_one]; ring
  have hdA_sub : dA (subcomp p S hS) (subcomp q S hS) = Real.sqrt 2 * |a| := by
    have hproj_norm : dA (subcomp p S hS) (subcomp q S hS) =
        ‖(subcompSubspace S).starProjection (clr p - clr q)‖ := by
      rw [map_sub, ← subcompLift_clr_eq_starProjection p S hS,
        ← subcompLift_clr_eq_starProjection q S hS, ← map_sub, (subcompLift S).norm_map, dA_def]
      rfl
    have hq0 : clr q = 0 := clr_uniformComp (by omega)
    have hself : (subcompSubspace S).starProjection (clr p) = clr p :=
      Submodule.starProjection_eq_self_iff.mpr hmem_p
    rw [hproj_norm, hq0, sub_zero, hself, ← hdA_pq, dA_def, hq0, Submodule.coe_zero, sub_zero]
    rfl
  have hδ₃_val : δ₃ p q = Real.sqrt 2 * |a| := by dsimp only [δ₃]; rw [hdA_pq, one_mul]
  have hδ₂_val : δ₂ (subcomp p S hS) (subcomp q S hS) = 100 * Real.sqrt 2 * |a| := by
    have hdA2 : @dA 2 (subcomp p S hS) (subcomp q S hS) = Real.sqrt 2 * |a| := hdA_sub
    change 100 * @dA 2 (subcomp p S hS) (subcomp q S hS) = 100 * Real.sqrt 2 * |a|
    rw [hdA2, mul_assoc]
  have hpos : 0 < Real.sqrt 2 * |a| :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (abs_pos.mpr ha)
  exact ⟨hax₃, hax₂, hdA_pq, hdA_sub, hδ₃_val, hδ₂_val, by linarith⟩

/-- **Independently calibrated Pythagorean sink identity**
(`rem:aitchison-characterization-scope`, `appendix.tex:1800-1807`). -/
theorem indep_calibrated_sink_pythagoras {D : ℕ} (hD : 2 ≤ D)
    {δ_D : OpenSimplex D → OpenSimplex D → ℝ}
    {δ_sub : OpenSimplex (D - 1) → OpenSimplex (D - 1) → ℝ} {κ_D κ_sub : ℝ} (hκ_sub : κ_sub ≠ 0)
    (hδ_D : ∀ p q : OpenSimplex D, δ_D p q = κ_D * dA p q)
    (hδ_sub : ∀ r s : OpenSimplex (D - 1), δ_sub r s = κ_sub * dA r s) (p q : OpenSimplex D) :
    δ_D p q ^ 2 = (κ_D / κ_sub) ^ 2 * δ_sub (sinkDrop hD p) (sinkDrop hD q) ^ 2 +
      (calibratedBalance κ_D hD p - calibratedBalance κ_D hD q) ^ 2 := by
  rw [hδ_D, hδ_sub, ← dAc_def, calibratedBalance_def, calibratedBalance_def]
  have hscale : (κ_D / κ_sub) ^ 2 * (κ_sub * dAc hD p q) ^ 2 = κ_D ^ 2 * dAc hD p q ^ 2 := by
    field_simp [hκ_sub]
  rw [hscale]; linear_combination κ_D ^ 2 * dA_sq_eq_dAc_sq_add_balance_sq hD p q

/-- One-row calibrated content dispersion $\mathcal{K}_\delta(p) = \kappa d_A(p', e_{D-1})$ is not
invariant under nonconstant shared perturbations when $e_{D-1}$ is held fixed
(`rem:aitchison-characterization-scope`, `appendix.tex:1808-1813`). -/
theorem exists_calibratedContentDisp_perturb_ne {D : ℕ} (hD : 3 ≤ D) {κ : ℝ} (hκ : 0 < κ) :
    ∃ p c : OpenSimplex D,
      calibratedContentDisp κ (by omega) (perturb p c) ≠
        calibratedContentDisp κ (by omega) p := by
  obtain ⟨p, c, hne⟩ := exists_CAc_perturb_ne hD
  refine ⟨p, c, fun heq ↦ hne ?_⟩
  rw [calibratedContentDisp_eq_mul_CAc, calibratedContentDisp_eq_mul_CAc] at heq
  exact mul_left_cancel₀ hκ.ne' heq

end Papers.arxiv_2608_14712

end
