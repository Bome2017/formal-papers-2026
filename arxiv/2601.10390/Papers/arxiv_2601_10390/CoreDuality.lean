module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Khanh, V. V. H. Khoa, T. H. Mo,
   "Algebraic Farkas Lemma and Strong Duality for Perturbed Conic Linear Programming",
   arXiv:2601.10390, https://arxiv.org/abs/2601.10390. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_10390/README.md.
-/

public import PaperLib.Analysis.Convex.AlgebraicCore
public import PaperLib.Analysis.LocallyConvex.ConeBipolar
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Finsupp.Order
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Papers.arxiv_2601_10390.Duality

/-!
# Algebraic Core Sufficient Conditions for Strong Duality (`arXiv:2601.10390v1`, Section 5)

This module formalizes Section 5 of `arXiv:2601.10390v1` under standard
Lean axioms: conic linear programming over canonical algebraic dual pairs `(X, X^*)` and
`(Z, Z^*)`, the `z`-perturbed dual hypograph `\mathcal{K}_z` and `y`-perturbed primal epigraph
`\mathcal{H}_y`, their convexity and algebraic-core properties, the algebraic-core sufficient
conditions for Conditions `(D)` and `(D^*)`, finite- and infinite-dimensional witnesses, and
counterexamples showing the necessity of `Q^{**} = Q` for general inequality constraints.

## Main declarations

* `Papers.arxiv_2601_10390.algebraicConicLP`: conic LP over `(X, Module.Dual ℝ X)` and
  `(Z, Module.Dual ℝ Z)` with `A_adj := A.dualMap`.
* `Papers.arxiv_2601_10390.ConicLP.perturbedDualHypographK` (`\mathcal{K}_z`),
  `perturbedDualHypographK_nonempty_convex_and_core`, `zero_perturbedDualVal_notMem_algebraicCore`,
  `zero_perturbedDualVal_sub_mem`, `exists_abs_le_smul_mem_perturbedDualHypographK`.
* `Papers.arxiv_2601_10390.algebraicConicLP_conditionD_of_core_dualConeP` and
  `algebraicConicLP_conditionD_of_core_dualConeP_bot`.
* `Papers.arxiv_2601_10390.ConicLP.perturbedPrimalEpigraphH` (`\mathcal{H}_y`),
  `perturbedPrimalEpigraphH_nonempty_convex_and_core`,
  `zero_perturbedPrimalVal_notMem_algebraicCore`, `zero_perturbedPrimalVal_add_mem`,
  `exists_abs_le_smul_mem_perturbedPrimalEpigraphH`.
* `Papers.arxiv_2601_10390.algebraicConicLP_conditionDStar_of_core_coneQ`.
* `Papers.arxiv_2601_10390.contraKMCounterexampleLP`,
  `contraKM_counterexample_without_bidualConeQ`, `mainAlgebraCounterexampleLP`,
  `mainAlgebra_counterexample_without_bidualConeQ`, `coupled2DAlgebraicLP_conditions_hold`,
  `finsuppAlgebraicLP_conditionDStar`.

## Source correspondence

`add-motivation-N.tex`:
* `\label{lem:core}`: `Set.algebraicCore_prod` (`PaperLib.Analysis.Convex.AlgebraicCore`).
* `\label{theo:sepacore}`: `Convex.exists_ne_zero_separating_symm_iff_disjoint_algebraicCore`,
  `Convex.exists_ne_zero_separating_iff_disjoint_algebraicCore`.
* `\label{set-T}`,
  `\label{condition-core-Pstar}`: `ConicLP.perturbedDualHypographK`,
  `ConicLP.perturbedDualHypographK_eq_iUnion`,
  `ConicLP.perturbedDualHypographK_nonempty_convex_and_core`,
  `ConicLP.zero_perturbedDualVal_notMem_algebraicCore`, `ConicLP.zero_perturbedDualVal_sub_mem`,
  `ConicLP.exists_abs_le_smul_mem_perturbedDualHypographK`.
* `\label{theo:main-algebra}`: `algebraicConicLP_conditionD_of_core_dualConeP`,
  `algebraicConicLP_conditionD_of_core_dualConeP_bot`.
* `\label{U}`,
  `\label{condition-core-P}`: `ConicLP.perturbedPrimalEpigraphH`,
  `ConicLP.perturbedPrimalEpigraphH_eq_iUnion`,
  `ConicLP.perturbedPrimalEpigraphH_nonempty_convex_and_core`,
  `ConicLP.zero_perturbedPrimalVal_notMem_algebraicCore`, `ConicLP.zero_perturbedPrimalVal_add_mem`,
  `ConicLP.exists_abs_le_smul_mem_perturbedPrimalEpigraphH`.
* `\label{theo:main-algebra*}`: `algebraicConicLP_conditionDStar_of_core_coneQ`.

## Formalization Notes

In `\label{theo:main-algebra}` (`add-motivation-N.tex`, lines 848–890), passing from
`∀ w ∈ Q^*, ⟨A x̃ - b - z, w⟩ ≥ 0` on line 886 to `A x̃ - b - z ∈ Q` requires biduality of the
constraint cone `Q^{**} = Q` for general inequality-constrained problems (just as in
`\label{contra-KM}`); when `Q = ⊥`, `Q^{**} = Q` holds automatically in every separated dual pair
(`algebraicConicLP_conditionD_of_core_dualConeP_bot`). Concrete counterexamples with `Q^{**} ≠ Q`
are proved in `contraKM_counterexample_without_bidualConeQ` and
`mainAlgebra_counterexample_without_bidualConeQ`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace Papers.arxiv_2601_10390

/-! ### Algebraic-dual conic linear programming setup -/

section AlgebraicSetup

variable {X Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
  (A : X →ₗ[ℝ] Z) (P : PointedCone ℝ X) (Q : PointedCone ℝ Z) (b : Z) (c : Module.Dual ℝ X)

@[simp, grind =] lemma algebraicSeparatedDualPair_pairing (x : X) (f : Module.Dual ℝ X) :
    (algebraicSeparatedDualPair X).pairing x f = f x := rfl

/-- Conic linear program over the canonical algebraic dual pairs `(X, Module.Dual ℝ X)` and
`(Z, Module.Dual ℝ Z)` with algebraic adjoint `A_adj := A.dualMap`. -/
noncomputable def algebraicConicLP : ConicLP X (Module.Dual ℝ X) Z (Module.Dual ℝ Z) :=
  { xy := algebraicSeparatedDualPair X, zw := algebraicSeparatedDualPair Z,
    A := A, A_adj := A.dualMap, adjoint_spec := fun _ _ ↦ rfl, P := P, Q := Q, b := b, c := c }

@[simp] lemma algebraicConicLP_xy :
    (algebraicConicLP A P Q b c).xy = algebraicSeparatedDualPair X := rfl
@[simp] lemma algebraicConicLP_zw :
    (algebraicConicLP A P Q b c).zw = algebraicSeparatedDualPair Z := rfl
@[simp] lemma algebraicConicLP_A : (algebraicConicLP A P Q b c).A = A := rfl
@[simp] lemma algebraicConicLP_A_adj : (algebraicConicLP A P Q b c).A_adj = A.dualMap := rfl
@[simp] lemma algebraicConicLP_P : (algebraicConicLP A P Q b c).P = P := rfl
@[simp] lemma algebraicConicLP_Q : (algebraicConicLP A P Q b c).Q = Q := rfl
@[simp] lemma algebraicConicLP_b : (algebraicConicLP A P Q b c).b = b := rfl
@[simp] lemma algebraicConicLP_c : (algebraicConicLP A P Q b c).c = c := rfl
end AlgebraicSetup

/-! ### Perturbed dual set `\mathcal{K}_z` and perturbed primal set `\mathcal{H}_y` -/
namespace ConicLP

section PerturbedGraphicalSets

variable {X Y Z W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup W] [Module ℝ W] (lp : ConicLP X Y Z W)

/-- The `z`-perturbed dual hypograph `\mathcal{K}_z ⊆ Y × ℝ`. -/
def perturbedDualHypographK (z : Z) : Set (Y × ℝ) :=
  {p : Y × ℝ | ∃ w ∈ lp.dualConeQ, ∃ y ∈ lp.dualConeP,
    -lp.A_adj w + lp.c - y = p.1 ∧ p.2 ≤ lp.zw.pairing (lp.b + z) w}

@[simp, grind =] lemma mem_perturbedDualHypographK_iff {z : Z} {p : Y × ℝ} :
    p ∈ lp.perturbedDualHypographK z ↔ ∃ w ∈ lp.dualConeQ, ∃ y ∈ lp.dualConeP,
      -lp.A_adj w + lp.c - y = p.1 ∧ p.2 ≤ lp.zw.pairing (lp.b + z) w := .rfl

@[simp] lemma perturbedDualHypographK_zero : lp.perturbedDualHypographK 0 = lp.dualHypographK := by
  ext ⟨y, r⟩; simp [mem_perturbedDualHypographK_iff, mem_dualHypographK_iff]

/-- Union-of-products representation of `\mathcal{K}_z`. -/
theorem perturbedDualHypographK_eq_iUnion (z : Z) :
    lp.perturbedDualHypographK z =
      ⋃ w ∈ lp.dualConeQ, ((fun y ↦ -lp.A_adj w + lp.c - y) '' (lp.dualConeP : Set Y)) ×ˢ
        Set.Iic (lp.zw.pairing (lp.b + z) w) :=
  ({ lp with b := lp.b + z }).dualHypographK_eq_iUnion

/-- Convexity of `\mathcal{K}_z` in `Y × ℝ`. -/
theorem convex_perturbedDualHypographK (z : Z) : Convex ℝ (lp.perturbedDualHypographK z) :=
  ({ lp with b := lp.b + z }).convex_dualHypographK

/-- For any dual-feasible `wbar`, `(-P^*) × (-∞, ⟨b + z, wbar⟩] ⊆ \mathcal{K}_z`. -/
theorem neg_dualConeP_prod_Iic_subset_perturbedDualHypographK {wbar : W}
    (hwbar : wbar ∈ lp.dualFeasible) (z : Z) :
    (-(lp.dualConeP : Set Y)) ×ˢ Set.Iic (lp.zw.pairing (lp.b + z) wbar) ⊆
      lp.perturbedDualHypographK z := fun ⟨y, _⟩ ⟨hy, hα⟩ ↦
  ⟨wbar, hwbar.1, (-lp.A_adj wbar + lp.c) + (-y), lp.dualConeP.add_mem hwbar.2 hy,
    by change -lp.A_adj wbar + lp.c - (-lp.A_adj wbar + lp.c + -y) = y; abel, hα⟩

/-- For any dual-feasible `wbar`, `(-core P^*) × (-∞, ⟨b + z, wbar⟩) ⊆ core \mathcal{K}_z`. -/
theorem neg_algebraicCore_dualConeP_prod_Iio_subset {wbar : W}
    (hwbar : wbar ∈ lp.dualFeasible) (z : Z) :
    (-Set.algebraicCore (lp.dualConeP : Set Y)) ×ˢ Set.Iio (lp.zw.pairing (lp.b + z) wbar) ⊆
      Set.algebraicCore (lp.perturbedDualHypographK z) := by
  have hsub := Set.algebraicCore_mono
    (lp.neg_dualConeP_prod_Iic_subset_perturbedDualHypographK hwbar z)
  rwa [Set.algebraicCore_prod, Set.algebraicCore_neg, Set.algebraicCore_Iic] at hsub

/-- Nonemptiness, convexity, and algebraic-core product inclusion for `\mathcal{K}_z` under dual
consistency `F(\mathcal{D}).Nonempty`. -/
theorem perturbedDualHypographK_nonempty_convex_and_core (hD : lp.dualFeasible.Nonempty) (z : Z) :
    (lp.perturbedDualHypographK z).Nonempty ∧ Convex ℝ (lp.perturbedDualHypographK z) ∧
      ∃ wbar ∈ lp.dualConeQ,
        (-Set.algebraicCore (lp.dualConeP : Set Y)) ×ˢ Set.Iio (lp.zw.pairing (lp.b + z) wbar) ⊆
          Set.algebraicCore (lp.perturbedDualHypographK z) :=
  let ⟨wbar, hwbar⟩ := hD
  ⟨⟨(0, lp.zw.pairing (lp.b + z) wbar), wbar, hwbar.1, -lp.A_adj wbar + lp.c, hwbar.2,
    sub_self _, le_rfl⟩, lp.convex_perturbedDualHypographK z,
    wbar, hwbar.1, lp.neg_algebraicCore_dualConeP_prod_Iio_subset hwbar z⟩

/-- Under dual consistency and `z ∈ dom v_{\mathcal{D}}`, `(0, v_{\mathcal{D}}(z))` does not
belong to `Set.algebraicCore (\mathcal{K}_z)`. -/
theorem zero_perturbedDualVal_notMem_algebraicCore (hD : lp.dualFeasible.Nonempty)
    {z : Z} (hz : z ∈ lp.domPerturbedDualVal) :
    ((0 : Y), (lp.perturbedDualVal z).toReal) ∉
      Set.algebraicCore (lp.perturbedDualHypographK z) := by
  intro hmem
  obtain ⟨t₀, ht₀, ht⟩ := (Set.mem_algebraicCore_iff.mp hmem) (0, 1)
  obtain ⟨w, hwQ, y, hyP, hy_eq, hval_le⟩ :
      ((0 : Y), (lp.perturbedDualVal z).toReal + t₀) ∈ lp.perturbedDualHypographK z := by
    simpa using ht t₀ ht₀.le le_rfl
  have hw_feas : w ∈ lp.dualFeasible := ⟨hwQ, (sub_eq_zero.mp hy_eq).symm ▸ hyP⟩
  have hbot : ⊥ < lp.perturbedDualVal z := lp.bot_lt_perturbedDualVal_of_nonempty hD z
  have hle_ereal : (lp.zw.pairing (lp.b + z) w : EReal) ≤
      (((lp.perturbedDualVal z).toReal : ℝ) : EReal) := by
    rw [EReal.coe_toReal hz.ne hbot.ne']; exact lp.le_perturbedDualVal_of_mem hw_feas
  linarith [EReal.coe_le_coe_iff.mp hle_ereal]

/-- Under dual consistency and `z ∈ dom v_{\mathcal{D}}`, for every `ε > 0` we have
`(0, v_{\mathcal{D}}(z) - ε) ∈ \mathcal{K}_z`. -/
theorem zero_perturbedDualVal_sub_mem (hD : lp.dualFeasible.Nonempty)
    {z : Z} (hz : z ∈ lp.domPerturbedDualVal) {ε : ℝ} (hε : 0 < ε) :
    ((0 : Y), (lp.perturbedDualVal z).toReal - ε) ∈ lp.perturbedDualHypographK z := by
  let v : ℝ := (lp.perturbedDualVal z).toReal
  have hbot : ⊥ < lp.perturbedDualVal z := lp.bot_lt_perturbedDualVal_of_nonempty hD z
  have hv_eq : lp.perturbedDualVal z = (v : EReal) := (EReal.coe_toReal hz.ne hbot.ne').symm
  have hnot_le : ¬ lp.perturbedDualVal z ≤ ((v - ε : ℝ) : EReal) := by
    rw [hv_eq, EReal.coe_le_coe_iff]; linarith
  rw [lp.perturbedDualVal_le_iff] at hnot_le; push Not at hnot_le
  obtain ⟨w, hw_feas, hlt⟩ := hnot_le
  exact ⟨w, hw_feas.1, -lp.A_adj w + lp.c, hw_feas.2, sub_self _,
    (EReal.coe_lt_coe_iff.mp hlt).le⟩

/-- If `wbar ∈ Q^*` satisfies `-A^* wbar + c ∈ Set.algebraicCore P^*`, then along every direction
`y ∈ Y` the segment `(δ • y, ⟨b + z, wbar⟩)` lies in `\mathcal{K}_z` for small `|δ|`. -/
theorem exists_abs_le_smul_mem_perturbedDualHypographK {wbar : W} (hwbar : wbar ∈ lp.dualConeQ)
    (hcore : -lp.A_adj wbar + lp.c ∈ Set.algebraicCore (lp.dualConeP : Set Y)) (z : Z) (y : Y) :
    ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, |δ| ≤ δ₀ →
      (δ • y, lp.zw.pairing (lp.b + z) wbar) ∈ lp.perturbedDualHypographK z := by
  obtain ⟨δ₀, hδ₀, hmem⟩ := (Set.mem_algebraicCore_iff_abs.mp hcore) (-y)
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨wbar, hwbar, -lp.A_adj wbar + lp.c + δ • (-y), hmem δ hδ, ?_,
    le_rfl⟩⟩
  change -lp.A_adj wbar + lp.c - (-lp.A_adj wbar + lp.c + δ • (-y)) = δ • y; simp [smul_neg]

/-- The `y`-perturbed primal epigraph `\mathcal{H}_y ⊆ Z × ℝ`. -/
def perturbedPrimalEpigraphH (y : Y) : Set (Z × ℝ) :=
  {p : Z × ℝ | ∃ x ∈ lp.P, ∃ q ∈ lp.Q,
    lp.A x - lp.b - q = p.1 ∧ lp.xy.pairing x (lp.c - y) ≤ p.2}

@[simp, grind =] lemma mem_perturbedPrimalEpigraphH_iff {y : Y} {p : Z × ℝ} :
    p ∈ lp.perturbedPrimalEpigraphH y ↔ ∃ x ∈ lp.P, ∃ q ∈ lp.Q,
      lp.A x - lp.b - q = p.1 ∧ lp.xy.pairing x (lp.c - y) ≤ p.2 := .rfl

@[simp] lemma perturbedPrimalEpigraphH_zero : lp.perturbedPrimalEpigraphH 0 = lp.primalEpigraphH :=
  by ext ⟨z, r⟩; simp [mem_perturbedPrimalEpigraphH_iff, mem_primalEpigraphH_iff]

/-- Union-of-products representation of `\mathcal{H}_y`. -/
theorem perturbedPrimalEpigraphH_eq_iUnion (y : Y) :
    lp.perturbedPrimalEpigraphH y =
      ⋃ x ∈ lp.P, ((fun q ↦ lp.A x - lp.b - q) '' (lp.Q : Set Z)) ×ˢ
        Set.Ici (lp.xy.pairing x (lp.c - y)) :=
  ({ lp with c := lp.c - y }).primalEpigraphH_eq_iUnion

/-- Convexity of `\mathcal{H}_y` in `Z × ℝ`. -/
theorem convex_perturbedPrimalEpigraphH (y : Y) : Convex ℝ (lp.perturbedPrimalEpigraphH y) :=
  ({ lp with c := lp.c - y }).convex_primalEpigraphH

/-- For any primal-feasible `xbar`, `(-Q) × [⟨xbar, c - y⟩, ∞) ⊆ \mathcal{H}_y`. -/
theorem neg_coneQ_prod_Ici_subset_perturbedPrimalEpigraphH {xbar : X}
    (hxbar : xbar ∈ lp.primalFeasible) (y : Y) :
    (-(lp.Q : Set Z)) ×ˢ Set.Ici (lp.xy.pairing xbar (lp.c - y)) ⊆
      lp.perturbedPrimalEpigraphH y := by
  rintro ⟨z, α⟩ ⟨hz, hα⟩
  refine ⟨xbar, hxbar.1, (lp.A xbar - lp.b) + (-z), lp.Q.add_mem hxbar.2 hz, ?_, hα⟩
  change lp.A xbar - lp.b - (lp.A xbar - lp.b + -z) = z; abel

/-- For any primal-feasible `xbar`, `(-core Q) × (⟨xbar, c - y⟩, ∞) ⊆ core \mathcal{H}_y`. -/
theorem neg_algebraicCore_coneQ_prod_Ioi_subset {xbar : X}
    (hxbar : xbar ∈ lp.primalFeasible) (y : Y) :
    (-Set.algebraicCore (lp.Q : Set Z)) ×ˢ Set.Ioi (lp.xy.pairing xbar (lp.c - y)) ⊆
      Set.algebraicCore (lp.perturbedPrimalEpigraphH y) := by
  have hsub := Set.algebraicCore_mono
    (lp.neg_coneQ_prod_Ici_subset_perturbedPrimalEpigraphH hxbar y)
  rwa [Set.algebraicCore_prod, Set.algebraicCore_neg, Set.algebraicCore_Ici] at hsub

/-- Nonemptiness, convexity, and product/core inclusions for `\mathcal{H}_y` under primal
consistency `F(\mathcal{P}).Nonempty`. -/
theorem perturbedPrimalEpigraphH_nonempty_convex_and_core (hP : lp.primalFeasible.Nonempty)
    (y : Y) :
    (lp.perturbedPrimalEpigraphH y).Nonempty ∧ Convex ℝ (lp.perturbedPrimalEpigraphH y) ∧
      ∃ xbar ∈ lp.P,
        (-(lp.Q : Set Z)) ×ˢ Set.Ici (lp.xy.pairing xbar (lp.c - y)) ⊆
          lp.perturbedPrimalEpigraphH y ∧
        (-Set.algebraicCore (lp.Q : Set Z)) ×ˢ Set.Ioi (lp.xy.pairing xbar (lp.c - y)) ⊆
          Set.algebraicCore (lp.perturbedPrimalEpigraphH y) := by
  obtain ⟨xbar, hxbar⟩ := hP
  exact ⟨⟨(0, lp.xy.pairing xbar (lp.c - y)), xbar, hxbar.1, lp.A xbar - lp.b, hxbar.2,
      sub_self _, le_rfl⟩, lp.convex_perturbedPrimalEpigraphH y,
    xbar, hxbar.1, lp.neg_coneQ_prod_Ici_subset_perturbedPrimalEpigraphH hxbar y,
    lp.neg_algebraicCore_coneQ_prod_Ioi_subset hxbar y⟩

/-- Under primal consistency and `y ∈ dom v_{\mathcal{P}}`, `(0, v_{\mathcal{P}}(y))` does not
belong to `Set.algebraicCore (\mathcal{H}_y)`. -/
theorem zero_perturbedPrimalVal_notMem_algebraicCore (hP : lp.primalFeasible.Nonempty)
    {y : Y} (hy : y ∈ lp.domPerturbedPrimalVal) :
    ((0 : Z), (lp.perturbedPrimalVal y).toReal) ∉
      Set.algebraicCore (lp.perturbedPrimalEpigraphH y) := by
  intro hmem
  obtain ⟨t₀, ht₀, ht⟩ := (Set.mem_algebraicCore_iff.mp hmem) (0, -1)
  have hpt : ((0 : Z), (lp.perturbedPrimalVal y).toReal - t₀) ∈ lp.perturbedPrimalEpigraphH y := by
    simpa [sub_eq_add_neg] using ht t₀ ht₀.le le_rfl
  obtain ⟨x, hxP, q, hqQ, hq_eq, hval_ge⟩ := hpt
  have hx_feas : x ∈ lp.primalFeasible := ⟨hxP, (sub_eq_zero.mp hq_eq).symm ▸ hqQ⟩
  have htop : lp.perturbedPrimalVal y < ⊤ := lp.perturbedPrimalVal_lt_top_of_nonempty hP y
  have hge_ereal : (((lp.perturbedPrimalVal y).toReal : ℝ) : EReal) ≤
      (lp.xy.pairing x (lp.c - y) : EReal) := by
    rw [EReal.coe_toReal htop.ne hy.ne']; exact lp.perturbedPrimalVal_le_of_mem hx_feas
  linarith [EReal.coe_le_coe_iff.mp hge_ereal]

/-- Under primal consistency and `y ∈ dom v_{\mathcal{P}}`, for every `ε > 0` we have
`(0, v_{\mathcal{P}}(y) + ε) ∈ \mathcal{H}_y`. -/
theorem zero_perturbedPrimalVal_add_mem (hP : lp.primalFeasible.Nonempty)
    {y : Y} (hy : y ∈ lp.domPerturbedPrimalVal) {ε : ℝ} (hε : 0 < ε) :
    ((0 : Z), (lp.perturbedPrimalVal y).toReal + ε) ∈ lp.perturbedPrimalEpigraphH y := by
  let v : ℝ := (lp.perturbedPrimalVal y).toReal
  have htop : lp.perturbedPrimalVal y < ⊤ := lp.perturbedPrimalVal_lt_top_of_nonempty hP y
  have hv_eq : lp.perturbedPrimalVal y = (v : EReal) := (EReal.coe_toReal htop.ne hy.ne').symm
  have hnot_ge : ¬ ((v + ε : ℝ) : EReal) ≤ lp.perturbedPrimalVal y := by
    rw [hv_eq, EReal.coe_le_coe_iff]; linarith
  rw [lp.le_perturbedPrimalVal_iff] at hnot_ge; push Not at hnot_ge
  obtain ⟨x, hx_feas, hlt⟩ := hnot_ge
  exact ⟨x, hx_feas.1, lp.A x - lp.b, hx_feas.2, sub_self _, (EReal.coe_lt_coe_iff.mp hlt).le⟩

/-- If `xbar ∈ P` satisfies `A xbar - b ∈ Set.algebraicCore Q`, then along every direction `z ∈ Z`
the segment `(δ • z, ⟨xbar, c - y⟩)` lies in `\mathcal{H}_y` for sufficiently small `|δ|`. -/
theorem exists_abs_le_smul_mem_perturbedPrimalEpigraphH {xbar : X} (hxbar : xbar ∈ lp.P)
    (hcore : lp.A xbar - lp.b ∈ Set.algebraicCore (lp.Q : Set Z)) (y : Y) (z : Z) :
    ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, |δ| ≤ δ₀ →
      (δ • z, lp.xy.pairing xbar (lp.c - y)) ∈ lp.perturbedPrimalEpigraphH y := by
  obtain ⟨δ₀, hδ₀, hmem⟩ := (Set.mem_algebraicCore_iff_abs.mp hcore) (-z)
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨xbar, hxbar, lp.A xbar - lp.b + δ • (-z), hmem δ hδ, ?_, le_rfl⟩⟩
  change lp.A xbar - lp.b - (lp.A xbar - lp.b + δ • (-z)) = δ • z; simp [smul_neg]

end PerturbedGraphicalSets

end ConicLP

/-! ### Algebraic core sufficient conditions for `(D)` and `(D^*)` -/

section MainAlgebraicTheorems

private lemma nonneg_of_forall_pos_sub_mul_le {a b d : ℝ}
    (h : ∀ t : ℝ, 0 < t → b - t * a ≤ d) : 0 ≤ a := by
  by_contra! hlt
  let t : ℝ := (|d - b| + 1) / (-a)
  have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
  have hle := h t ht
  have hmul : t * a = -(|d - b| + 1) := by dsimp [t]; field_simp [hlt.ne]
  linarith [le_abs_self (d - b)]

private lemma exists_separating_prod_point {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set (E × ℝ)} {v : ℝ} (hC : Convex ℝ C) (hCcore : (Set.algebraicCore C).Nonempty)
    (hnot : ((0 : E), v) ∉ Set.algebraicCore C) :
    ∃ (f : Module.Dual ℝ E) (α : ℝ), (f ≠ 0 ∨ α ≠ 0) ∧
      ∀ e r, (e, r) ∈ C → f e + α * r ≤ α * v := by
  have hdisj : Disjoint ({((0 : E), v)} : Set (E × ℝ)) (Set.algebraicCore C) :=
    disjoint_singleton_left.mpr hnot
  obtain ⟨Φ, γ, hΦ_ne, hΦ_le, hγ_le⟩ :=
    hC.exists_ne_zero_separating_of_disjoint_algebraicCore (convex_singleton ((0 : E), v))
      hCcore (singleton_nonempty _) hdisj
  let f : Module.Dual ℝ E := Φ.comp (LinearMap.inl ℝ E ℝ)
  let α : ℝ := Φ (0, 1)
  have hdecomp : ∀ e r, Φ (e, r) = f e + α * r := fun e r ↦ by
    have heq : (e, r) = (e, (0 : ℝ)) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [heq, map_add, map_smul, smul_eq_mul]
    change f e + r * α = f e + α * r; ring
  refine ⟨f, α, ?_, fun e r hmem ↦ ?_⟩
  · by_contra! hzero
    exact hΦ_ne (LinearMap.ext fun ⟨e, r⟩ ↦ by simp [hdecomp e r, hzero.1, hzero.2])
  · have h1 : Φ (e, r) ≤ Φ (0, v) := (hΦ_le (e, r) hmem).trans (hγ_le (0, v) rfl)
    rw [hdecomp e r, hdecomp 0 v, map_zero, zero_add] at h1; exact h1

variable {X Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]

/-- Algebraic-core sufficient condition for Condition `(D)` (`\mathcal{H} = \mathcal{N}`):
for `lp := algebraicConicLP A P Q b c`, if `∃ wbar ∈ Q^*, -A^* wbar + c ∈ Set.algebraicCore P^*`,
`(P^*)^* = i_X(P)`, and `Q^{**} = Q`, then `lp.ConditionD` holds. -/
theorem algebraicConicLP_conditionD_of_core_dualConeP (A : X →ₗ[ℝ] Z) (P : PointedCone ℝ X)
    (Q : PointedCone ℝ Z) (b : Z) (c : Module.Dual ℝ X)
    (hcore : ∃ wbar ∈ (algebraicConicLP A P Q b c).dualConeQ,
      -(algebraicConicLP A P Q b c).A_adj wbar + c ∈
        Set.algebraicCore ((algebraicConicLP A P Q b c).dualConeP : Set (Module.Dual ℝ X)))
    (hbidualP :
      (PointedCone.dual (Module.Dual.eval ℝ (Module.Dual ℝ X))
        ((algebraicConicLP A P Q b c).dualConeP : Set (Module.Dual ℝ X)) :
          Set (Module.Dual ℝ (Module.Dual ℝ X))) =
        Module.Dual.eval ℝ X '' (P : Set X))
    (hbidualQ : ((algebraicConicLP A P Q b c).bidualConeQ : Set Z) = (Q : Set Z)) :
    (algebraicConicLP A P Q b c).ConditionD := by
  let lp := algebraicConicLP A P Q b c
  refine Subset.antisymm lp.primalEpigraphH_subset_epigraphN ?_
  rintro ⟨z, r⟩ hzrN
  obtain ⟨hz, hr_ge⟩ := lp.mem_epigraphN_iff_mem_dom.mp hzrN
  obtain ⟨wbar, hwbarQ, hwbar_core⟩ := hcore
  have hwbar_feas : wbar ∈ lp.dualFeasible := ⟨hwbarQ, Set.algebraicCore_subset _ hwbar_core⟩
  have hD : lp.dualFeasible.Nonempty := ⟨wbar, hwbar_feas⟩
  have hbot : ⊥ < lp.perturbedDualVal z := lp.bot_lt_perturbedDualVal_of_nonempty hD z
  let v : ℝ := (lp.perturbedDualVal z).toReal
  have hv_eq : lp.perturbedDualVal z = (v : EReal) := (EReal.coe_toReal hz.ne hbot.ne').symm
  have hvr : v ≤ r := EReal.coe_le_coe_iff.mp (hv_eq ▸ hr_ge)
  have hcore_ne : (Set.algebraicCore (lp.perturbedDualHypographK z)).Nonempty :=
    ⟨(-(-lp.A_adj wbar + c), lp.zw.pairing (lp.b + z) wbar - 1),
      lp.neg_algebraicCore_dualConeP_prod_Iio_subset hwbar_feas z
        ⟨Set.mem_neg.mpr (by rw [neg_neg]; exact hwbar_core), sub_one_lt _⟩⟩
  obtain ⟨xbar, αbar, hne_zero, hsep⟩ := exists_separating_prod_point
    (lp.convex_perturbedDualHypographK z) hcore_ne
    (lp.zero_perturbedDualVal_notMem_algebraicCore hD hz)
  have hα_nonneg : 0 ≤ αbar := by
    have h1 := hsep 0 (v - 1) (lp.zero_perturbedDualVal_sub_mem hD hz zero_lt_one)
    simp only [map_zero, zero_add] at h1; linarith
  have hα_pos : 0 < αbar := by
    refine lt_of_le_of_ne hα_nonneg fun hα0 ↦ ?_
    have hα_eq : αbar = 0 := hα0.symm
    have hxbar_zero : xbar = 0 := LinearMap.ext fun y' ↦ by
      obtain ⟨δ₀, hδ₀, hδ_mem⟩ :=
        lp.exists_abs_le_smul_mem_perturbedDualHypographK hwbarQ hwbar_core z y'
      have h1 := hsep (δ₀ • y') _ (hδ_mem δ₀ (by rw [abs_of_pos hδ₀]))
      have h2 := hsep ((-δ₀) • y') _ (hδ_mem (-δ₀) (by rw [abs_neg, abs_of_pos hδ₀]))
      rw [hα_eq, map_smul, smul_eq_mul] at h1 h2
      simp only [zero_mul, add_zero, neg_mul] at h1 h2
      exact (mul_eq_zero.mp (le_antisymm h1 (neg_nonpos.mp h2))).resolve_left hδ₀.ne'
    exact hne_zero.elim (fun h ↦ h hxbar_zero) (fun h ↦ h hα_eq)
  let xhat : Module.Dual ℝ (Module.Dual ℝ X) := αbar⁻¹ • xbar
  have hsep1 : ∀ y α, (y, α) ∈ lp.perturbedDualHypographK z → xhat y + α ≤ v := fun y α hmem ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hsep y α hmem) (inv_pos.mpr hα_pos).le
    have hcalc : αbar⁻¹ * (xbar y + αbar * α) = xhat y + α := by
      change αbar⁻¹ * (xbar y + αbar * α) = αbar⁻¹ * xbar y + α
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
    rwa [hcalc, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at h1
  have hmain : ∀ y ∈ lp.dualConeP, ∀ w ∈ lp.dualConeQ, ∀ lam : ℝ, 0 ≤ lam →
      ∀ eta : ℝ, 0 ≤ eta →
        xhat (-A.dualMap (eta • w) + c - lam • y) + (eta • w) (b + z) ≤ v :=
    fun y hy w hw lam hlam eta heta ↦ hsep1 _ _
      ⟨eta • w, lp.dualConeQ.smul_mem heta hw, lam • y, lp.dualConeP.smul_mem hlam hy, rfl, le_rfl⟩
  have hxhat_bidual : xhat ∈ PointedCone.dual (Module.Dual.eval ℝ (Module.Dual ℝ X))
      (lp.dualConeP : Set (Module.Dual ℝ X)) := fun y hy ↦
    nonneg_of_forall_pos_sub_mul_le (b := xhat c) (d := v) fun lam hlam ↦ by
      simpa [map_sub, map_smul, smul_eq_mul] using
        hmain y hy 0 lp.dualConeQ.zero_mem lam hlam.le 0 le_rfl
  have hxhat_mem : xhat ∈ Module.Dual.eval ℝ X '' (P : Set X) := by
    rw [← hbidualP]; exact hxhat_bidual
  obtain ⟨xtilde, hxtildeP, hxtilde_eq⟩ := hxhat_mem
  have hxhat_apply : ∀ f : Module.Dual ℝ X, xhat f = f xtilde := fun f ↦ by
    rw [← hxtilde_eq]; rfl
  have hAx_bidualQ : A xtilde - b - z ∈ lp.bidualConeQ := by
    rw [lp.mem_bidualConeQ_iff]; intro w hw; change 0 ≤ w (A xtilde - b - z)
    refine nonneg_of_forall_pos_sub_mul_le (b := c xtilde) (d := v) fun eta heta ↦ ?_
    have h := hmain 0 lp.dualConeP.zero_mem w hw 0 le_rfl eta heta.le
    simp only [zero_smul, sub_zero, hxhat_apply, map_smul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.dualMap_apply, map_add,
      smul_eq_mul] at h
    have hlin : -(eta * w (A xtilde)) + c xtilde + (eta * w b + eta * w z) =
        c xtilde - eta * (w (A xtilde) - w b - w z) := by ring
    rw [← map_sub, ← map_sub] at hlin; linarith
  have hAx_Q : A xtilde - b - z ∈ Q := by
    change A xtilde - b - z ∈ (Q : Set Z); rwa [← hbidualQ]
  have hc_le_v : c xtilde ≤ v := by
    simpa [hxhat_apply] using hmain 0 lp.dualConeP.zero_mem 0 lp.dualConeQ.zero_mem 0 le_rfl 0
      le_rfl
  exact ⟨xtilde, hxtildeP, A xtilde - b - z, hAx_Q, sub_sub_cancel _ _, hc_le_v.trans hvr⟩

/-- Equality-constrained specialization (`Q = ⊥`): if `-A^* wbar + c ∈ Set.algebraicCore P^*` for
some `wbar` and `(P^*)^* = i_X(P)`, then `(algebraicConicLP A P ⊥ b c).ConditionD` holds without
any separate hypothesis on `Q`. -/
theorem algebraicConicLP_conditionD_of_core_dualConeP_bot (A : X →ₗ[ℝ] Z) (P : PointedCone ℝ X)
    (b : Z) (c : Module.Dual ℝ X)
    (hcore : ∃ wbar ∈ (algebraicConicLP A P ⊥ b c).dualConeQ,
      -(algebraicConicLP A P ⊥ b c).A_adj wbar + c ∈
        Set.algebraicCore ((algebraicConicLP A P ⊥ b c).dualConeP : Set (Module.Dual ℝ X)))
    (hbidualP : (PointedCone.dual (Module.Dual.eval ℝ (Module.Dual ℝ X))
      ((algebraicConicLP A P ⊥ b c).dualConeP : Set (Module.Dual ℝ X)) :
        Set (Module.Dual ℝ (Module.Dual ℝ X))) = Module.Dual.eval ℝ X '' (P : Set X)) :
    (algebraicConicLP A P ⊥ b c).ConditionD :=
  algebraicConicLP_conditionD_of_core_dualConeP A P ⊥ b c hcore hbidualP
    (algebraicSeparatedDualPair Z).bidual_bot_eq_bot

/-- Algebraic-core sufficient condition for Condition `(D^*)` (`\mathcal{K} = \mathcal{M}`):
for `lp := algebraicConicLP A P Q b c`, if `∃ xbar ∈ P, A xbar - b ∈ Set.algebraicCore Q`, then
`lp.ConditionDStar` holds with no biduality hypothesis on `P` or `Q`. -/
theorem algebraicConicLP_conditionDStar_of_core_coneQ (A : X →ₗ[ℝ] Z) (P : PointedCone ℝ X)
    (Q : PointedCone ℝ Z) (b : Z) (c : Module.Dual ℝ X)
    (hcore : ∃ xbar ∈ P, A xbar - b ∈ Set.algebraicCore (Q : Set Z)) :
    (algebraicConicLP A P Q b c).ConditionDStar := by
  let lp := algebraicConicLP A P Q b c
  refine Subset.antisymm lp.dualHypographK_subset_hypographM ?_
  rintro ⟨y, r⟩ hyrM
  obtain ⟨hy, hr_le⟩ := lp.mem_hypographM_iff_mem_dom.mp hyrM
  obtain ⟨xbar, hxbarP, hxbar_core⟩ := hcore
  have hxbar_feas : xbar ∈ lp.primalFeasible := ⟨hxbarP, Set.algebraicCore_subset _ hxbar_core⟩
  have hP : lp.primalFeasible.Nonempty := ⟨xbar, hxbar_feas⟩
  have htop : lp.perturbedPrimalVal y < ⊤ := lp.perturbedPrimalVal_lt_top_of_nonempty hP y
  let v : ℝ := (lp.perturbedPrimalVal y).toReal
  have hv_eq : lp.perturbedPrimalVal y = (v : EReal) := (EReal.coe_toReal htop.ne hy.ne').symm
  have hrv : r ≤ v := EReal.coe_le_coe_iff.mp (hv_eq ▸ hr_le)
  have hcore_ne : (Set.algebraicCore (lp.perturbedPrimalEpigraphH y)).Nonempty :=
    ⟨(-(A xbar - b), lp.xy.pairing xbar (lp.c - y) + 1),
      lp.neg_algebraicCore_coneQ_prod_Ioi_subset hxbar_feas y
        ⟨Set.mem_neg.mpr (by rw [neg_neg]; exact hxbar_core), lt_add_one _⟩⟩
  obtain ⟨zbarStar, αbar, hne_zero, hsep⟩ := exists_separating_prod_point
    (lp.convex_perturbedPrimalEpigraphH y) hcore_ne
    (lp.zero_perturbedPrimalVal_notMem_algebraicCore hP hy)
  have hα_nonpos : αbar ≤ 0 := by
    have h1 := hsep 0 (v + 1) (lp.zero_perturbedPrimalVal_add_mem hP hy zero_lt_one)
    simp only [map_zero, zero_add] at h1; linarith
  have hα_neg : αbar < 0 := by
    refine lt_of_le_of_ne hα_nonpos fun hα0 ↦ ?_
    have hz_zero : zbarStar = 0 := LinearMap.ext fun z' ↦ by
      obtain ⟨δ₀, hδ₀, hδ_mem⟩ :=
        lp.exists_abs_le_smul_mem_perturbedPrimalEpigraphH hxbarP hxbar_core y z'
      have h1 := hsep (δ₀ • z') _ (hδ_mem δ₀ (by rw [abs_of_pos hδ₀]))
      have h2 := hsep ((-δ₀) • z') _ (hδ_mem (-δ₀) (by rw [abs_neg, abs_of_pos hδ₀]))
      rw [hα0, map_smul, smul_eq_mul] at h1 h2
      simp only [zero_mul, add_zero, neg_mul] at h1 h2
      exact (mul_eq_zero.mp (le_antisymm h1 (neg_nonpos.mp h2))).resolve_left hδ₀.ne'
    exact hne_zero.elim (fun h ↦ h hz_zero) (fun h ↦ h hα0)
  have hnegα_pos : 0 < -αbar := neg_pos.mpr hα_neg
  let what : Module.Dual ℝ Z := (-αbar)⁻¹ • zbarStar
  have hsep1 : ∀ z α, (z, α) ∈ lp.perturbedPrimalEpigraphH y → v ≤ -what z + α := fun z α hmem ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hsep z α hmem) (inv_pos.mpr hnegα_pos).le
    have hcalc : (-αbar)⁻¹ * (zbarStar z + αbar * α) - (-αbar)⁻¹ * (αbar * v) =
        what z - α + v := by
      change (-αbar)⁻¹ * (zbarStar z + αbar * α) - (-αbar)⁻¹ * (αbar * v) =
        (-αbar)⁻¹ * zbarStar z - α + v
      have hne : αbar ≠ 0 := hα_neg.ne
      field_simp [hne]; ring
    linarith
  have hwhatQ : what ∈ lp.dualConeQ := by
    rw [lp.mem_dualConeQ_iff]; intro z hzQ; change 0 ≤ what z
    refine nonneg_of_forall_pos_sub_mul_le (b := v) (d := (c - y) xbar) fun eta heta ↦ ?_
    have hmem : (-(eta • z), lp.xy.pairing xbar (lp.c - y)) ∈ lp.perturbedPrimalEpigraphH y :=
      lp.neg_coneQ_prod_Ici_subset_perturbedPrimalEpigraphH hxbar_feas y
        ⟨Set.mem_neg.mpr (by rw [neg_neg]; exact Q.smul_mem heta.le hzQ), le_rfl⟩
    have h := hsep1 (-(eta • z)) _ hmem
    simp only [map_neg, map_smul, smul_eq_mul, neg_neg] at h
    change v ≤ eta * what z + (c - y) xbar at h; linarith
  have hwhatP : -lp.A_adj what + c - y ∈ lp.dualConeP := by
    rw [lp.mem_dualConeP_iff]; intro x hxP; change 0 ≤ (-A.dualMap what + c - y) x
    refine nonneg_of_forall_pos_sub_mul_le (b := v) (d := what b) fun lam hlam ↦ ?_
    have h := hsep1 (A (lam • x) - b) ((c - y) (lam • x))
      ⟨lam • x, P.smul_mem hlam.le hxP, 0, Q.zero_mem, sub_zero _, le_rfl⟩
    have hlin : -what (A (lam • x) - b) + (c - y) (lam • x) =
        what b + lam * ((-A.dualMap what + c - y) x) := by
      change -what (A (lam • x) - b) + (c - y) (lam • x) =
        what b + lam * (-what (A x) + c x - y x)
      simp only [map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]; ring
    linarith
  have hv_le_b : v ≤ what b := by
    simpa [lp] using hsep1 (-b) 0 ⟨0, P.zero_mem, 0, Q.zero_mem, by simp [lp], by simp [lp]⟩
  exact ⟨what, hwhatQ, -lp.A_adj what + c - y, hwhatP, sub_sub_cancel _ _, hrv.trans hv_le_b⟩

end MainAlgebraicTheorems

/-! ### Errata counterexamples without `Q^{**} = Q` and non-vacuity witnesses -/

section CounterexamplesAndWitnesses

private lemma coe_positive_prod_eq_nonnegProd :
    (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
  ext ⟨x₁, x₂⟩
  rfl

private lemma dual_rightOpenHalfspaceCone_snd_eq_zero {w : Module.Dual ℝ (ℝ × ℝ)}
    (hw : ∀ z ∈ PointedCone.rightOpenHalfspaceCone, 0 ≤ w z) : w ((0 : ℝ), (1 : ℝ)) = 0 := by
  let a : ℝ := w ((1 : ℝ), (0 : ℝ))
  let b : ℝ := w ((0 : ℝ), (1 : ℝ))
  have hline : ∀ t : ℝ, 0 ≤ a + t * b := fun t ↦ by
    have h := hw ((1 : ℝ), t) (Or.inr zero_lt_one)
    have hdec : ((1 : ℝ), t) = ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rwa [hdec, map_add, map_smul, smul_eq_mul] at h
  by_contra hne
  rcases lt_or_gt_of_ne (show b ≠ 0 from hne) with hlt | hgt
  · have h := hline ((|a| + 1) / (-b))
    have hdiv : (|a| + 1) / (-b) * b = -(|a| + 1) := by field_simp [hlt.ne]
    linarith [le_abs_self a]
  · have h := hline (-(|a| + 1) / b)
    have hdiv : -(|a| + 1) / b * b = -(|a| + 1) := by field_simp [hgt.ne']
    linarith [le_abs_self a]

private lemma dual_r2_apply (g : Module.Dual ℝ (ℝ × ℝ)) (x : ℝ × ℝ) :
    g x = x.1 * g (1, 0) + x.2 * g (0, 1) := by
  conv_lhs =>
    rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Concrete conic linear program on separated dual pairs `(ℝ, ℝ)` and `(ℝ × ℝ, ℝ × ℝ)` with
`P = PointedCone.positive ℝ ℝ` (`P^{**} = P`) and non-closed constraint cone
`Q = rightOpenHalfspaceCone` (`Q^{**} ≠ Q`). -/
def contraKMCounterexampleLP : ConicLP ℝ ℝ (ℝ × ℝ) (ℝ × ℝ) :=
  { xy := realSeparatedDualPair, zw := realSeparatedDualPair.prod realSeparatedDualPair,
    A := LinearMap.inr ℝ ℝ ℝ, A_adj := LinearMap.snd ℝ ℝ ℝ, adjoint_spec := fun _ _ ↦ by simp,
    P := PointedCone.positive ℝ ℝ, Q := PointedCone.rightOpenHalfspaceCone, b := (0, 1), c := 1 }

/-- Without `Q^{**} = Q`, strict hyperplane separation of `(y, r)` from `\mathcal{K}` does not
imply `(y, r) ∉ \mathcal{M}` even when both primal and dual problems are consistent and
`P^{**} = P`: `(0, 1) ∈ \mathcal{M}`, yet `(0, 1)` is strictly separated from `\mathcal{K}`. -/
theorem contraKM_counterexample_without_bidualConeQ :
    contraKMCounterexampleLP.primalFeasible.Nonempty ∧
      contraKMCounterexampleLP.dualFeasible.Nonempty ∧
      (contraKMCounterexampleLP.bidualConeP : Set ℝ) = (contraKMCounterexampleLP.P : Set ℝ) ∧
      ((0 : ℝ), (1 : ℝ)) ∈ contraKMCounterexampleLP.hypographM ∧
      ∃ (x : ℝ) (β γ : ℝ),
        (∀ y' r', (y', r') ∈ contraKMCounterexampleLP.dualHypographK →
          contraKMCounterexampleLP.xy.pairing x y' + β * r' ≤ γ) ∧
          γ < contraKMCounterexampleLP.xy.pairing x 0 + β * 1 := by
  refine ⟨⟨1, by simp [contraKMCounterexampleLP]⟩,
    ⟨(0, 0), contraKMCounterexampleLP.dualConeQ.zero_mem, ?_⟩, ?_, ?_, 0, 1, 0, ?_, by
      simp [contraKMCounterexampleLP]⟩
  · rw [ConicLP.mem_dualConeP_iff]; intro x hx; simpa [contraKMCounterexampleLP] using hx
  · refine Subset.antisymm (fun x hx ↦ ?_) PointedCone.subset_dual_dual
    rw [SetLike.mem_coe, ConicLP.mem_bidualConeP_iff] at hx
    have h1 : (1 : ℝ) ∈ contraKMCounterexampleLP.dualConeP := by
      rw [ConicLP.mem_dualConeP_iff]; intro u hu; simpa [contraKMCounterexampleLP] using hu
    simpa [contraKMCounterexampleLP] using hx 1 h1
  · rw [ConicLP.mem_hypographM_iff_forall_primalFeasible]; rintro x ⟨_, hAx⟩
    simp only [contraKMCounterexampleLP, LinearMap.inr_apply, Prod.mk_sub_mk, sub_zero,
      PointedCone.mem_rightOpenHalfspaceCone_iff, Prod.mk.injEq, true_and, lt_self_iff_false,
      or_false] at hAx
    simp [contraKMCounterexampleLP, sub_eq_zero.mp hAx]
  · rintro y' r' ⟨w, hwQ, _, _, _, hr'⟩
    have hw2 : w.2 = 0 := by
      let wf : Module.Dual ℝ (ℝ × ℝ) := PointedCone.r2DotBilin.flip w
      have hwf : ∀ z ∈ PointedCone.rightOpenHalfspaceCone, 0 ≤ wf z := fun z hz ↦ by
        simpa [contraKMCounterexampleLP, wf] using
          (contraKMCounterexampleLP.mem_dualConeQ_iff.mp hwQ) z hz
      simpa [wf] using dual_rightOpenHalfspaceCone_snd_eq_zero hwf
    simp only [contraKMCounterexampleLP, SeparatedDualPair.prod_pairing_apply,
      realSeparatedDualPair_pairing_apply, hw2, zero_mul, mul_zero, one_mul, zero_add] at hr' ⊢
    exact hr'

/-- Algebraic-dual conic linear program on `X = ℝ` and `Z = ℝ × ℝ` with
`P = PointedCone.positive ℝ ℝ` and `Q = rightOpenHalfspaceCone`, satisfying
`-A^* wbar + c ∈ Set.algebraicCore P^*` and `(P^*)^* = i_X(P)` while `Q^{**} ≠ Q`. -/
noncomputable def mainAlgebraCounterexampleLP :
    ConicLP ℝ (Module.Dual ℝ ℝ) (ℝ × ℝ) (Module.Dual ℝ (ℝ × ℝ)) :=
  algebraicConicLP 0 (PointedCone.positive ℝ ℝ) PointedCone.rightOpenHalfspaceCone
    (0, 0) LinearMap.id

/-- Without `Q^{**} = Q`, the algebraic-core condition on `P^*` and `(P^*)^* = i_X(P)` do not
imply Condition `(D)` (`\mathcal{H} = \mathcal{N}`). -/
theorem mainAlgebra_counterexample_without_bidualConeQ :
    mainAlgebraCounterexampleLP.primalFeasible.Nonempty ∧
      mainAlgebraCounterexampleLP.dualFeasible.Nonempty ∧
      (∃ wbar ∈ mainAlgebraCounterexampleLP.dualConeQ,
        -mainAlgebraCounterexampleLP.A_adj wbar + LinearMap.id ∈
          Set.algebraicCore (mainAlgebraCounterexampleLP.dualConeP : Set (Module.Dual ℝ ℝ))) ∧
      (PointedCone.dual (Module.Dual.eval ℝ (Module.Dual ℝ ℝ))
        (mainAlgebraCounterexampleLP.dualConeP : Set (Module.Dual ℝ ℝ)) :
          Set (Module.Dual ℝ (Module.Dual ℝ ℝ))) =
        Module.Dual.eval ℝ ℝ '' (PointedCone.positive ℝ ℝ : Set ℝ) ∧
      ¬ mainAlgebraCounterexampleLP.ConditionD := by
  have hid_core : (LinearMap.id : Module.Dual ℝ ℝ) ∈
      Set.algebraicCore (mainAlgebraCounterexampleLP.dualConeP : Set (Module.Dual ℝ ℝ)) := by
    rw [Set.mem_algebraicCore_iff]; intro g
    refine ⟨1 / (|g 1| + 1), by positivity, fun t ht0 htt ↦ ?_⟩
    rw [SetLike.mem_coe, ConicLP.mem_dualConeP_iff]; intro x hx; change 0 ≤ x + t * g x
    have hgx : g x = x * g 1 := by
      conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
    rw [hgx, show x + t * (x * g 1) = x * (1 + t * g 1) by ring]
    have hbd1 : t * (-g 1) ≤ t * |g 1| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht0
    have hbd2 : t * |g 1| ≤ t * (|g 1| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0
    have hbd3 : t * (|g 1| + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_right htt (by positivity)).trans_eq (one_div_mul_cancel (by positivity))
    exact mul_nonneg hx (by linarith)
  have hid_mem : (LinearMap.id : Module.Dual ℝ ℝ) ∈ mainAlgebraCounterexampleLP.dualConeP :=
    Set.algebraicCore_subset _ hid_core
  refine ⟨⟨0, by simp [mainAlgebraCounterexampleLP]⟩,
    ⟨0, mainAlgebraCounterexampleLP.dualConeQ.zero_mem, by
      rw [map_zero, neg_zero, zero_add]; exact hid_mem⟩,
    ⟨0, mainAlgebraCounterexampleLP.dualConeQ.zero_mem, by
      rw [map_zero, neg_zero, zero_add]; exact hid_core⟩, ?_, ?_⟩
  · ext φ; simp only [SetLike.mem_coe, PointedCone.mem_dual, mem_image]
    refine ⟨fun hφ ↦ ⟨φ LinearMap.id, hφ hid_mem, LinearMap.ext fun f ↦ ?_⟩,
      fun ⟨x, hx, hxeq⟩ f hf ↦ hxeq ▸ (ConicLP.mem_dualConeP_iff _).mp hf x hx⟩
    have hf : f = f 1 • (LinearMap.id : Module.Dual ℝ ℝ) := LinearMap.ext_ring (by simp)
    calc f (φ LinearMap.id) = (f 1 • (LinearMap.id : Module.Dual ℝ ℝ)) (φ LinearMap.id) := by
          rw [← hf]
      _ = φ (f 1 • LinearMap.id) := by simp
      _ = φ f := by rw [← hf]
  · rw [ConicLP.conditionD_iff]; intro heq
    have hmemN : (((0 : ℝ), (-1 : ℝ)), (0 : ℝ)) ∈ mainAlgebraCounterexampleLP.epigraphN := by
      rw [ConicLP.mem_epigraphN_iff_forall_dualFeasible]; rintro w ⟨hwQ, _⟩
      have hw2 : w (0, 1) = 0 := dual_rightOpenHalfspaceCone_snd_eq_zero fun z hz ↦
        (mainAlgebraCounterexampleLP.mem_dualConeQ_iff.mp hwQ) z hz
      have hneg : ((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      change w (((0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (-1 : ℝ))) ≤ 0
      rw [hneg, map_neg, hw2, neg_zero]
    rw [← heq] at hmemN; obtain ⟨_, _, q, hq, hq_eq, _⟩ := hmemN
    have hq01 : q = (0, 1) := by
      change (0 : ℝ × ℝ) - (0, 0) - q = (0, -1) at hq_eq
      exact Prod.ext (by have := congrArg Prod.fst hq_eq; dsimp at this; linarith)
        (by have := congrArg Prod.snd hq_eq; dsimp at this; linarith)
    rw [hq01] at hq; change (0, 1) ∈ PointedCone.rightOpenHalfspaceCone at hq; simp at hq

/-- Coupled 2D linear operator `A (x₁, x₂) = (x₁ + x₂, 2 x₁ + x₂)` on `ℝ × ℝ`. -/
def coupled2DOp : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod
    (2 • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

/-- Coupled 2D algebraic-dual conic LP on `X = ℝ × ℝ`, `Z = ℝ × ℝ` with
`P = Q = PointedCone.positive ℝ (ℝ × ℝ)`, `b = (1, 1)`, and `c (x₁, x₂) = 3 x₁ + 4 x₂`. -/
noncomputable def coupled2DAlgebraicLP :
    ConicLP (ℝ × ℝ) (Module.Dual ℝ (ℝ × ℝ)) (ℝ × ℝ) (Module.Dual ℝ (ℝ × ℝ)) :=
  algebraicConicLP coupled2DOp (PointedCone.positive ℝ (ℝ × ℝ)) (PointedCone.positive ℝ (ℝ × ℝ))
    (1, 1) (3 • LinearMap.fst ℝ ℝ ℝ + 4 • LinearMap.snd ℝ ℝ ℝ)

/-- Intended-domain 2D non-vacuity witness: `coupled2DAlgebraicLP` simultaneously satisfies all
hypotheses of both algebraic-core theorems and therefore satisfies both `ConditionD` and
`ConditionDStar`. -/
theorem coupled2DAlgebraicLP_conditions_hold :
    (∃ wbar ∈ coupled2DAlgebraicLP.dualConeQ,
      -coupled2DAlgebraicLP.A_adj wbar + coupled2DAlgebraicLP.c ∈
        Set.algebraicCore (coupled2DAlgebraicLP.dualConeP : Set (Module.Dual ℝ (ℝ × ℝ)))) ∧
      (PointedCone.dual (Module.Dual.eval ℝ (Module.Dual ℝ (ℝ × ℝ)))
        (coupled2DAlgebraicLP.dualConeP : Set (Module.Dual ℝ (ℝ × ℝ))) :
          Set (Module.Dual ℝ (Module.Dual ℝ (ℝ × ℝ)))) =
        Module.Dual.eval ℝ (ℝ × ℝ) '' (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) ∧
      (coupled2DAlgebraicLP.bidualConeQ : Set (ℝ × ℝ)) =
        (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) ∧
      (∃ xbar ∈ PointedCone.positive ℝ (ℝ × ℝ),
        coupled2DOp xbar - (1, 1) ∈
          Set.algebraicCore (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ))) ∧
      coupled2DAlgebraicLP.ConditionD ∧ coupled2DAlgebraicLP.ConditionDStar := by
  have hfstP : LinearMap.fst ℝ ℝ ℝ ∈ coupled2DAlgebraicLP.dualConeP := fun x hx ↦ hx.1
  have hsndP : LinearMap.snd ℝ ℝ ℝ ∈ coupled2DAlgebraicLP.dualConeP := fun x hx ↦ hx.2
  have hfstQ : LinearMap.fst ℝ ℝ ℝ ∈ coupled2DAlgebraicLP.dualConeQ := fun z hz ↦ hz.1
  have hsndQ : LinearMap.snd ℝ ℝ ℝ ∈ coupled2DAlgebraicLP.dualConeQ := fun z hz ↦ hz.2
  have hcoreP : ∃ wbar ∈ coupled2DAlgebraicLP.dualConeQ,
      -coupled2DAlgebraicLP.A_adj wbar + coupled2DAlgebraicLP.c ∈
        Set.algebraicCore (coupled2DAlgebraicLP.dualConeP : Set (Module.Dual ℝ (ℝ × ℝ))) := by
    refine ⟨LinearMap.fst ℝ ℝ ℝ, hfstQ, Set.mem_algebraicCore_iff.mpr fun g ↦ ?_⟩
    let d : ℝ := |g (1, 0)| + |g (0, 1)| + 1
    have hd : 0 < d := by positivity
    refine ⟨1 / d, div_pos zero_lt_one hd, fun t ht0 htt ↦ ?_⟩
    rw [SetLike.mem_coe, ConicLP.mem_dualConeP_iff]; rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    have htd : t * d ≤ 1 :=
      (mul_le_mul_of_nonneg_right htt hd.le).trans_eq (one_div_mul_cancel hd.ne')
    have hbd : ∀ u : ℝ, |u| ≤ d → -1 ≤ t * u := fun u hu ↦ by
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs u) ht0, mul_le_mul_of_nonneg_left hu ht0]
    have hc1 : 0 ≤ 2 + t * g (1, 0) := by
      linarith [hbd (g (1, 0)) (by dsimp [d]; linarith [abs_nonneg (g (0, 1))])]
    have hc2 : 0 ≤ 3 + t * g (0, 1) := by
      linarith [hbd (g (0, 1)) (by dsimp [d]; linarith [abs_nonneg (g (1, 0))])]
    have hval : coupled2DAlgebraicLP.xy.pairing (x₁, x₂)
        (-coupled2DAlgebraicLP.A_adj (LinearMap.fst ℝ ℝ ℝ) + coupled2DAlgebraicLP.c + t • g) =
        x₁ * (2 + t * g (1, 0)) + x₂ * (3 + t * g (0, 1)) := by
      simp [coupled2DAlgebraicLP, coupled2DOp, dual_r2_apply g (x₁, x₂)]; ring
    rw [hval]; exact add_nonneg (mul_nonneg hx₁ hc1) (mul_nonneg hx₂ hc2)
  have hbidualP : (PointedCone.dual (Module.Dual.eval ℝ (Module.Dual ℝ (ℝ × ℝ)))
      (coupled2DAlgebraicLP.dualConeP : Set (Module.Dual ℝ (ℝ × ℝ))) :
        Set (Module.Dual ℝ (Module.Dual ℝ (ℝ × ℝ)))) =
      Module.Dual.eval ℝ (ℝ × ℝ) '' (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) := by
    ext φ; simp only [SetLike.mem_coe, PointedCone.mem_dual, mem_image]
    refine ⟨fun hφ ↦ ⟨(φ (LinearMap.fst ℝ ℝ ℝ), φ (LinearMap.snd ℝ ℝ ℝ)), ⟨hφ hfstP, hφ hsndP⟩,
      LinearMap.ext fun g ↦ ?_⟩,
      fun ⟨x, hx, hxeq⟩ g hg ↦ hxeq ▸ (ConicLP.mem_dualConeP_iff _).mp hg x hx⟩
    have hg : g = g (1, 0) • LinearMap.fst ℝ ℝ ℝ + g (0, 1) • LinearMap.snd ℝ ℝ ℝ :=
      LinearMap.ext fun x ↦ by rw [dual_r2_apply g x]; simp [mul_comm]
    calc g (φ (LinearMap.fst ℝ ℝ ℝ), φ (LinearMap.snd ℝ ℝ ℝ))
        = φ (LinearMap.fst ℝ ℝ ℝ) * g (1, 0) + φ (LinearMap.snd ℝ ℝ ℝ) * g (0, 1) :=
          dual_r2_apply g _
      _ = φ (g (1, 0) • LinearMap.fst ℝ ℝ ℝ + g (0, 1) • LinearMap.snd ℝ ℝ ℝ) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      _ = φ g := by rw [← hg]
  have hbidualQ :
      (coupled2DAlgebraicLP.bidualConeQ : Set (ℝ × ℝ)) =
        (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) :=
    Subset.antisymm (fun _ hz ↦ ⟨(ConicLP.mem_bidualConeQ_iff _).mp hz _ hfstQ,
      (ConicLP.mem_bidualConeQ_iff _).mp hz _ hsndQ⟩) PointedCone.subset_dual_dual
  have hcoreQ : ∃ xbar ∈ PointedCone.positive ℝ (ℝ × ℝ),
      coupled2DOp xbar - (1, 1) ∈
        Set.algebraicCore (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) := by
    refine ⟨(1, 1), ⟨zero_le_one, zero_le_one⟩, ?_⟩
    rw [coe_positive_prod_eq_nonnegProd, Set.algebraicCore_nonnegProd]
    simp [coupled2DOp]
  exact ⟨hcoreP, hbidualP, hbidualQ, hcoreQ,
    algebraicConicLP_conditionD_of_core_dualConeP _ _ _ _ _ hcoreP hbidualP hbidualQ,
    algebraicConicLP_conditionDStar_of_core_coneQ _ _ _ _ _ hcoreQ⟩

/-- Infinite-dimensional algebraic-dual conic LP on `X = ℕ →₀ ℝ` and `Z = ℝ × ℝ`. -/
noncomputable def finsuppAlgebraicLP :
    ConicLP (ℕ →₀ ℝ) (Module.Dual ℝ (ℕ →₀ ℝ)) (ℝ × ℝ) (Module.Dual ℝ (ℝ × ℝ)) :=
  algebraicConicLP
    ((Finsupp.lapply (R := ℝ) 0 + Finsupp.lapply (R := ℝ) 1).prod
      (Finsupp.lapply (R := ℝ) 0 + 2 • Finsupp.lapply (R := ℝ) 2))
    (PointedCone.positive ℝ (ℕ →₀ ℝ)) (PointedCone.positive ℝ (ℝ × ℝ)) (1, 1)
    (Finsupp.lapply (R := ℝ) 0 + Finsupp.lapply (R := ℝ) 1 + Finsupp.lapply (R := ℝ) 2)

/-- Infinite-dimensional non-vacuity witness on `X = ℕ →₀ ℝ`: `finsuppAlgebraicLP` satisfies the
primal algebraic-core Slater condition and hence satisfies `ConditionDStar`. -/
theorem finsuppAlgebraicLP_conditionDStar :
    (∃ xbar ∈ PointedCone.positive ℝ (ℕ →₀ ℝ), finsuppAlgebraicLP.A xbar - finsuppAlgebraicLP.b ∈
      Set.algebraicCore (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ))) ∧
      finsuppAlgebraicLP.ConditionDStar := by
  have hcore : ∃ xbar ∈ PointedCone.positive ℝ (ℕ →₀ ℝ),
      finsuppAlgebraicLP.A xbar - finsuppAlgebraicLP.b ∈
        Set.algebraicCore (PointedCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) := by
    refine ⟨Finsupp.single 0 (2 : ℝ), Finsupp.single_nonneg.mpr (by norm_num), ?_⟩
    rw [coe_positive_prod_eq_nonnegProd, Set.algebraicCore_nonnegProd]
    simp [finsuppAlgebraicLP]
  exact ⟨hcore, algebraicConicLP_conditionDStar_of_core_coneQ _ _ _ _ _ hcore⟩
end CounterexamplesAndWitnesses
end Papers.arxiv_2601_10390
