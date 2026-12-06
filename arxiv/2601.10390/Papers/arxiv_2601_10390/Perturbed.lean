module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Khanh, V. V. H. Khoa, T. H. Mo,
   "Algebraic Farkas Lemma and Strong Duality for Perturbed Conic Linear Programming",
   arXiv:2601.10390, https://arxiv.org/abs/2601.10390. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.AlgebraicCore
public import Papers.arxiv_2601_10390.Prelims
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Algebraic Perturbed Conic Linear Programming (`arXiv:2601.10390v1`, Section 3)

This module formalizes Section 3 of `arXiv:2601.10390v1` under standard Lean axioms: the perturbed
dual and primal optimal value functions `v_{\mathcal{D}}` and `v_{\mathcal{P}}`, their epigraph
`\mathcal{N}` and hypograph `\mathcal{M}`, radial semicontinuity, separation characterizations of
points outside `\mathcal{N}` and `\mathcal{M}`, the algebraic-closure inclusion
`acl(\mathcal{H}) ⊆ \mathcal{N}`, and Conditions `(D)` and `(D^*)`.

## Main declarations

* `Papers.arxiv_2601_10390.ConicLP.perturbedDualVal` (`v_D`) and `perturbedPrimalVal` (`v_P`).
* `Papers.arxiv_2601_10390.ConicLP.domPerturbedDualVal` and `domPerturbedPrimalVal`.
* `Papers.arxiv_2601_10390.ConicLP.epigraphN` (`\mathcal{N}`) and `hypographM` (`\mathcal{M}`).
* `Papers.arxiv_2601_10390.ConicLP.radiallyLsc_perturbedDualVal` and
  `radiallyUsc_perturbedPrimalVal`.
* `Papers.arxiv_2601_10390.ConicLP.primalEpigraphH_subset_epigraphN`,
  `dualHypographK_subset_hypographM`, `convex_epigraphN`, `convex_hypographM`,
  `zero_primalVal_mem_epigraphN`, `zero_dualVal_mem_hypographM`.
* `Papers.arxiv_2601_10390.mem_dualCone_and_nonpos_of_forall_pairing_ge`.
* `Papers.arxiv_2601_10390.ConicLP.notMem_epigraphN_iff_exists_sep_strict`,
  `notMem_epigraphN_iff_exists_sep`, `notMem_hypographM_implies_exists_sep`,
  `exists_sep_implies_exists_sep_strict_hypographM`,
  `exists_sep_strict_implies_notMem_hypographM`,
  `exists_sep_strict_implies_notMem_hypographM_of_eq_bot`.
* `Papers.arxiv_2601_10390.ConicLP.algebraicClosure_primalEpigraphH_subset_epigraphN`.
* `Papers.arxiv_2601_10390.ConicLP.ConditionD` and `ConditionDStar`.

## Source correspondence

`add-motivation-N.tex` (Section 3):
* Eqs. (3.4) and (3.6): `perturbedDualVal`, `perturbedPrimalVal`.
* Eqs. (3.3) and (3.5): `epigraphN`, `hypographM`.
* Proposition 3.1: `radiallyLsc_perturbedDualVal`, `perturbedDualVal_le_liminf_segment`,
  `radiallyUsc_perturbedPrimalVal`, `limsup_segment_le_perturbedPrimalVal`.
* Proposition 3.2: `primalEpigraphH_subset_epigraphN`, `dualHypographK_subset_hypographM`,
  `convex_epigraphN`, `convex_hypographM`, `zero_primalVal_mem_epigraphN`,
  `zero_dualVal_mem_hypographM`.
* Lemma 3.1: `mem_dualCone_and_nonpos_of_forall_pairing_ge`.
* Theorem 3.1:
  `notMem_epigraphN_implies_exists_sep`, `exists_sep_strict_implies_notMem_epigraphN`,
  `notMem_epigraphN_iff_exists_sep`, `notMem_epigraphN_iff_exists_sep_strict`.
* Theorem 3.2: `notMem_hypographM_implies_exists_sep`,
  `exists_sep_implies_exists_sep_strict_hypographM`,
  `exists_sep_strict_implies_notMem_hypographM`,
  `exists_sep_strict_implies_notMem_hypographM_of_eq_bot`,
  `notMem_hypographM_iff_exists_sep_strict`, `notMem_hypographM_iff_exists_sep`.
* Proposition 3.3: `algebraicClosure_primalEpigraphH_subset_epigraphN`.
* Conditions `(D)` and `(D^*)`: `ConditionD`, `ConditionDStar`.

## Formalization Notes

In Theorem 3.2 (`add-motivation-N.tex`, lines 501–514), the reverse implication
`[(iii) ⟹ (i)]` for general inequality-constrained problems requires biduality of the constraint
cone `Q^{**} = Q` in addition to `P^{**} = P` (whereas in the equality-constrained specialization
`Q = ⊥`, `Q^{**} = Q` holds automatically in every separated dual pair; see
`exists_sep_strict_implies_notMem_hypographM_of_eq_bot`). A concrete counterexample on separated
dual pairs satisfying all standing consistency assumptions and `P^{**} = P` with `Q^{**} ≠ Q` is
formalized in `Papers/arxiv_2601_10390/CoreDuality.lean` and documented in
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2601_10390

/-! ### Auxiliary cone separation lemma -/

/-- If `(X, Y)` is a dual pair and `C ⊆ X` is a nonempty strict cone (closed under scaling by
positive scalars) such that `⟨x, y⟩ ≥ α` for all `x ∈ C`, then `y ∈ C^*` and `α ≤ 0`. -/
theorem mem_dualCone_and_nonpos_of_forall_pairing_ge {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (p : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {C : Set X} (hCne : C.Nonempty)
    (hCcone : ∀ x ∈ C, ∀ β : ℝ, 0 < β → β • x ∈ C) {y : Y} {α : ℝ}
    (hge : ∀ x ∈ C, α ≤ p x y) :
    y ∈ PointedCone.dual p C ∧ α ≤ 0 := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · by_contra! hlt
    let M : ℝ := (|α| + 1) / (-(p x y))
    have hMpos : 0 < M := div_pos (by positivity) (neg_pos.mpr hlt)
    have hgeM := hge (M • x) (hCcone x hx M hMpos)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hgeM
    have hmul : M * p x y = -(|α| + 1) := by
      dsimp [M]
      have hne : p x y ≠ 0 := hlt.ne
      field_simp
    linarith [neg_le_abs α]
  · obtain ⟨x₀, hx₀⟩ := hCne
    by_contra! hpos
    let ε : ℝ := α / (2 * (|p x₀ y| + 1))
    have hεpos : 0 < ε := div_pos hpos (by positivity)
    have hgeε := hge (ε • x₀) (hCcone x₀ hx₀ ε hεpos)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hgeε
    have h1 : ε * p x₀ y ≤ ε * |p x₀ y| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hεpos.le
    have h2 : ε * |p x₀ y| ≤ ε * (|p x₀ y| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hεpos.le
    have h3 : ε * (|p x₀ y| + 1) = α / 2 := by
      dsimp [ε]
      field_simp
    linarith

namespace ConicLP

section Perturbed

variable {X Y Z W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup W] [Module ℝ W]
  (lp : ConicLP X Y Z W)

/-! ### Perturbed optimal value functions `v_D`, `v_P` and sets `\mathcal{N}`, `\mathcal{M}` -/

/-- Perturbed dual optimal value function `v_{\mathcal{D}}(z) := sup {⟨b + z, w⟩ | w ∈ F(D)}` in
`EReal`. -/
@[expose] noncomputable def perturbedDualVal (z : Z) : EReal :=
  sSup ((fun w : W ↦ (lp.zw.pairing (lp.b + z) w : EReal)) '' lp.dualFeasible)

/-- Perturbed primal optimal value function `v_{\mathcal{P}}(y) := inf {⟨x, c - y⟩ | x ∈ F(P)}` in
`EReal`. -/
@[expose] noncomputable def perturbedPrimalVal (y : Y) : EReal :=
  sInf ((fun x : X ↦ (lp.xy.pairing x (lp.c - y) : EReal)) '' lp.primalFeasible)

lemma perturbedDualVal_def (z : Z) :
    lp.perturbedDualVal z =
      sSup ((fun w : W ↦ (lp.zw.pairing (lp.b + z) w : EReal)) '' lp.dualFeasible) := rfl

lemma perturbedPrimalVal_def (y : Y) :
    lp.perturbedPrimalVal y =
      sInf ((fun x : X ↦ (lp.xy.pairing x (lp.c - y) : EReal)) '' lp.primalFeasible) := rfl

@[simp, grind =] lemma perturbedDualVal_zero : lp.perturbedDualVal 0 = lp.dualVal := by
  simp [perturbedDualVal_def, dualVal_def]

@[simp, grind =] lemma perturbedPrimalVal_zero : lp.perturbedPrimalVal 0 = lp.primalVal := by
  simp [perturbedPrimalVal_def, primalVal_def]

lemma perturbedDualVal_le_iff {z : Z} {r : EReal} :
    lp.perturbedDualVal z ≤ r ↔
      ∀ w ∈ lp.dualFeasible, (lp.zw.pairing (lp.b + z) w : EReal) ≤ r := by
  rw [perturbedDualVal_def, sSup_le_iff, Set.forall_mem_image]

lemma le_perturbedDualVal_of_mem {z : Z} {w : W} (hw : w ∈ lp.dualFeasible) :
    (lp.zw.pairing (lp.b + z) w : EReal) ≤ lp.perturbedDualVal z :=
  le_sSup (Set.mem_image_of_mem (fun w : W ↦ (lp.zw.pairing (lp.b + z) w : EReal)) hw)

lemma le_perturbedPrimalVal_iff {y : Y} {r : EReal} :
    r ≤ lp.perturbedPrimalVal y ↔
      ∀ x ∈ lp.primalFeasible, r ≤ (lp.xy.pairing x (lp.c - y) : EReal) := by
  rw [perturbedPrimalVal_def, le_sInf_iff, Set.forall_mem_image]

lemma perturbedPrimalVal_le_of_mem {y : Y} {x : X} (hx : x ∈ lp.primalFeasible) :
    lp.perturbedPrimalVal y ≤ (lp.xy.pairing x (lp.c - y) : EReal) :=
  sInf_le (Set.mem_image_of_mem (fun x : X ↦ (lp.xy.pairing x (lp.c - y) : EReal)) hx)

lemma bot_lt_perturbedDualVal_of_nonempty (hD : lp.dualFeasible.Nonempty) (z : Z) :
    ⊥ < lp.perturbedDualVal z :=
  let ⟨w, hw⟩ := hD
  (EReal.bot_lt_coe (lp.zw.pairing (lp.b + z) w)).trans_le (lp.le_perturbedDualVal_of_mem hw)

lemma perturbedPrimalVal_lt_top_of_nonempty (hP : lp.primalFeasible.Nonempty) (y : Y) :
    lp.perturbedPrimalVal y < ⊤ :=
  let ⟨x, hx⟩ := hP
  (lp.perturbedPrimalVal_le_of_mem hx).trans_lt (EReal.coe_lt_top (lp.xy.pairing x (lp.c - y)))

/-- Effective domain `dom v_{\mathcal{D}} := {z ∈ Z | v_{\mathcal{D}}(z) < ⊤}`. -/
@[expose] def domPerturbedDualVal : Set Z := {z : Z | lp.perturbedDualVal z < ⊤}

/-- Effective domain `dom v_{\mathcal{P}} := {y ∈ Y | ⊥ < v_{\mathcal{P}}(y)}`. -/
@[expose] def domPerturbedPrimalVal : Set Y := {y : Y | ⊥ < lp.perturbedPrimalVal y}

@[simp, grind =] lemma mem_domPerturbedDualVal_iff {z : Z} :
    z ∈ lp.domPerturbedDualVal ↔ lp.perturbedDualVal z < ⊤ := .rfl

@[simp, grind =] lemma mem_domPerturbedPrimalVal_iff {y : Y} :
    y ∈ lp.domPerturbedPrimalVal ↔ ⊥ < lp.perturbedPrimalVal y := .rfl

/-- Under primal consistency, `0 ∈ dom v_{\mathcal{D}}`. -/
lemma zero_mem_domPerturbedDualVal (hP : lp.primalFeasible.Nonempty) :
    0 ∈ lp.domPerturbedDualVal := by
  rw [mem_domPerturbedDualVal_iff, perturbedDualVal_zero]
  exact lp.dualVal_lt_top_of_primalFeasible_nonempty hP

/-- Under dual consistency, `0 ∈ dom v_{\mathcal{P}}`. -/
lemma zero_mem_domPerturbedPrimalVal (hD : lp.dualFeasible.Nonempty) :
    0 ∈ lp.domPerturbedPrimalVal := by
  rw [mem_domPerturbedPrimalVal_iff, perturbedPrimalVal_zero]
  exact lp.bot_lt_primalVal_of_dualFeasible_nonempty hD

/-- Epigraph `\mathcal{N} := epi(v_{\mathcal{D}}) ⊆ Z × ℝ`:
`{(z, r) | v_{\mathcal{D}}(z) ≤ (r : EReal)}`. -/
@[expose] def epigraphN : Set (Z × ℝ) := {p : Z × ℝ | lp.perturbedDualVal p.1 ≤ (p.2 : EReal)}

/-- Hypograph `\mathcal{M} := hypo(v_{\mathcal{P}}) ⊆ Y × ℝ`:
`{(y, r) | (r : EReal) ≤ v_{\mathcal{P}}(y)}`. -/
@[expose] def hypographM : Set (Y × ℝ) := {p : Y × ℝ | (p.2 : EReal) ≤ lp.perturbedPrimalVal p.1}

lemma epigraphN_def : lp.epigraphN = {p : Z × ℝ | lp.perturbedDualVal p.1 ≤ (p.2 : EReal)} := rfl
lemma hypographM_def :
    lp.hypographM = {p : Y × ℝ | (p.2 : EReal) ≤ lp.perturbedPrimalVal p.1} := rfl

@[simp, grind =] lemma mem_epigraphN_iff {p : Z × ℝ} :
    p ∈ lp.epigraphN ↔ lp.perturbedDualVal p.1 ≤ (p.2 : EReal) := .rfl

@[simp, grind =] lemma mem_hypographM_iff {p : Y × ℝ} :
    p ∈ lp.hypographM ↔ (p.2 : EReal) ≤ lp.perturbedPrimalVal p.1 := .rfl

lemma mem_epigraphN_iff_forall_dualFeasible {z : Z} {r : ℝ} :
    (z, r) ∈ lp.epigraphN ↔ ∀ w ∈ lp.dualFeasible, lp.zw.pairing (lp.b + z) w ≤ r := by
  simp only [mem_epigraphN_iff, perturbedDualVal_le_iff, EReal.coe_le_coe_iff]

lemma mem_hypographM_iff_forall_primalFeasible {y : Y} {r : ℝ} :
    (y, r) ∈ lp.hypographM ↔
      ∀ x ∈ lp.primalFeasible, r ≤ lp.xy.pairing x (lp.c - y) := by
  simp only [mem_hypographM_iff, le_perturbedPrimalVal_iff, EReal.coe_le_coe_iff]

/-- Domain-explicit membership characterization for `\mathcal{N}`:
`(z, r) ∈ \mathcal{N}` iff `z ∈ dom v_{\mathcal{D}}` and `v_{\mathcal{D}}(z) ≤ (r : EReal)`. -/
theorem mem_epigraphN_iff_mem_dom {z : Z} {r : ℝ} :
    (z, r) ∈ lp.epigraphN ↔
      z ∈ lp.domPerturbedDualVal ∧ lp.perturbedDualVal z ≤ (r : EReal) :=
  ⟨fun h ↦ ⟨h.trans_lt (EReal.coe_lt_top r), h⟩, fun h ↦ h.2⟩

theorem mem_hypographM_iff_mem_dom {y : Y} {r : ℝ} :
    (y, r) ∈ lp.hypographM ↔
      y ∈ lp.domPerturbedPrimalVal ∧ (r : EReal) ≤ lp.perturbedPrimalVal y :=
  ⟨fun h ↦ ⟨(EReal.bot_lt_coe r).trans_le h, h⟩, fun h ↦ h.2⟩

private lemma exists_le_coe_of_lt_top {x : EReal} (hx : x < ⊤) : ∃ r : ℝ, x ≤ (r : EReal) := by
  rcases eq_or_ne x ⊥ with rfl | hbot
  · exact ⟨0, bot_le⟩
  · exact ⟨x.toReal, (EReal.coe_toReal hx.ne hbot).symm.le⟩

private lemma exists_coe_le_of_bot_lt {x : EReal} (hx : ⊥ < x) : ∃ r : ℝ, (r : EReal) ≤ x := by
  rcases eq_or_ne x ⊤ with rfl | htop
  · exact ⟨0, le_top⟩
  · exact ⟨x.toReal, (EReal.coe_toReal htop hx.ne').le⟩

/-- Convexity of `dom v_{\mathcal{D}}`. -/
theorem convex_domPerturbedDualVal : Convex ℝ lp.domPerturbedDualVal := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
  obtain ⟨r₁, hr₁⟩ := exists_le_coe_of_lt_top hz₁
  obtain ⟨r₂, hr₂⟩ := exists_le_coe_of_lt_top hz₂
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top (a * r₁ + b * r₂))
  rw [lp.perturbedDualVal_le_iff]
  intro w hw
  have h1 : lp.zw.pairing (lp.b + z₁) w ≤ r₁ :=
    EReal.coe_le_coe_iff.mp ((lp.le_perturbedDualVal_of_mem hw).trans hr₁)
  have h2 : lp.zw.pairing (lp.b + z₂) w ≤ r₂ :=
    EReal.coe_le_coe_iff.mp ((lp.le_perturbedDualVal_of_mem hw).trans hr₂)
  rw [EReal.coe_le_coe_iff]
  have hlin : lp.zw.pairing (lp.b + (a • z₁ + b • z₂)) w =
      a * lp.zw.pairing (lp.b + z₁) w + b * lp.zw.pairing (lp.b + z₂) w := by
    have hbadd : lp.b = (a + b) • lp.b := by rw [hab, one_smul]
    have hvec : lp.b + (a • z₁ + b • z₂) = a • (lp.b + z₁) + b • (lp.b + z₂) := by
      conv_lhs => rw [hbadd]
      module
    rw [hvec, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Convexity of `dom v_{\mathcal{P}}`. -/
theorem convex_domPerturbedPrimalVal : Convex ℝ lp.domPerturbedPrimalVal := by
  rintro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨r₁, hr₁⟩ := exists_coe_le_of_bot_lt hy₁
  obtain ⟨r₂, hr₂⟩ := exists_coe_le_of_bot_lt hy₂
  refine lt_of_lt_of_le (EReal.bot_lt_coe (a * r₁ + b * r₂)) ?_
  rw [lp.le_perturbedPrimalVal_iff]
  intro x hx
  have h1 : r₁ ≤ lp.xy.pairing x (lp.c - y₁) :=
    EReal.coe_le_coe_iff.mp (hr₁.trans (lp.perturbedPrimalVal_le_of_mem hx))
  have h2 : r₂ ≤ lp.xy.pairing x (lp.c - y₂) :=
    EReal.coe_le_coe_iff.mp (hr₂.trans (lp.perturbedPrimalVal_le_of_mem hx))
  rw [EReal.coe_le_coe_iff]
  have hlin : lp.xy.pairing x (lp.c - (a • y₁ + b • y₂)) =
      a * lp.xy.pairing x (lp.c - y₁) + b * lp.xy.pairing x (lp.c - y₂) := by
    have hcadd : lp.c = (a + b) • lp.c := by rw [hab, one_smul]
    have hvec : lp.c - (a • y₁ + b • y₂) = a • (lp.c - y₁) + b • (lp.c - y₂) := by
      conv_lhs => rw [hcadd]
      module
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-! ### Radial semicontinuity -/

/-- Radial lower semicontinuity of `v_{\mathcal{D}}`: along every affine line segment
`λ ↦ (1 - λ) • z₀ + λ • z`, `v_{\mathcal{D}}` is lower semicontinuous in `λ : ℝ`. -/
theorem radiallyLsc_perturbedDualVal (z₀ z : Z) :
    LowerSemicontinuous (fun t : ℝ ↦ lp.perturbedDualVal ((1 - t) • z₀ + t • z)) := by
  have heq : (fun t : ℝ ↦ lp.perturbedDualVal ((1 - t) • z₀ + t • z)) =
      fun t : ℝ ↦ ⨆ w : lp.dualFeasible,
        (lp.zw.pairing (lp.b + ((1 - t) • z₀ + t • z)) w.1 : EReal) := by
    ext t
    rw [perturbedDualVal_def, sSup_image']
  rw [heq]
  refine lowerSemicontinuous_iSup fun w ↦ ?_
  refine (EReal.continuous_coe_iff.mpr ?_).lowerSemicontinuous
  have hlin : (fun t : ℝ ↦ lp.zw.pairing (lp.b + ((1 - t) • z₀ + t • z)) w.1) =
      fun t : ℝ ↦ lp.zw.pairing (lp.b + z₀) w.1 +
        t * (lp.zw.pairing z w.1 - lp.zw.pairing z₀ w.1) := by
    ext t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  fun_prop

theorem perturbedDualVal_le_liminf_segment (z₀ z : Z) :
    lp.perturbedDualVal z₀ ≤
      Filter.liminf (fun t : ℝ ↦ lp.perturbedDualVal ((1 - t) • z₀ + t • z)) (𝓝 0) := by
  have hlsc := (lp.radiallyLsc_perturbedDualVal z₀ z).lowerSemicontinuousAt 0
  simpa using hlsc.le_liminf

/-- Radial upper semicontinuity of `v_{\mathcal{P}}`: along every affine line segment
`λ ↦ (1 - λ) • y₀ + λ • y`, `v_{\mathcal{P}}` is upper semicontinuous in `λ : ℝ`. -/
theorem radiallyUsc_perturbedPrimalVal (y₀ y : Y) :
    UpperSemicontinuous (fun t : ℝ ↦ lp.perturbedPrimalVal ((1 - t) • y₀ + t • y)) := by
  have heq : (fun t : ℝ ↦ lp.perturbedPrimalVal ((1 - t) • y₀ + t • y)) =
      fun t : ℝ ↦ ⨅ x : lp.primalFeasible,
        (lp.xy.pairing x.1 (lp.c - ((1 - t) • y₀ + t • y)) : EReal) := by
    ext t
    rw [perturbedPrimalVal_def, sInf_image']
  rw [heq]
  refine upperSemicontinuous_iInf fun x ↦ ?_
  refine (EReal.continuous_coe_iff.mpr ?_).upperSemicontinuous
  have hlin : (fun t : ℝ ↦ lp.xy.pairing x.1 (lp.c - ((1 - t) • y₀ + t • y))) =
      fun t : ℝ ↦ lp.xy.pairing x.1 (lp.c - y₀) +
        t * (lp.xy.pairing x.1 y₀ - lp.xy.pairing x.1 y) := by
    ext t
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    ring
  rw [hlin]
  fun_prop

theorem limsup_segment_le_perturbedPrimalVal (y₀ y : Y) :
    Filter.limsup (fun t : ℝ ↦ lp.perturbedPrimalVal ((1 - t) • y₀ + t • y)) (𝓝 0) ≤
      lp.perturbedPrimalVal y₀ := by
  have husc := (lp.radiallyUsc_perturbedPrimalVal y₀ y).upperSemicontinuousAt 0
  simpa using husc.limsup_le

/-! ### Inclusion, convexity, and Conditions (D) and (D^*) -/

/-- Inclusion `\mathcal{H} ⊆ \mathcal{N}`. -/
theorem primalEpigraphH_subset_epigraphN : lp.primalEpigraphH ⊆ lp.epigraphN := by
  rintro ⟨z, r⟩ ⟨x, hx, q, hq, hz, hr⟩
  rw [mem_epigraphN_iff_forall_dualFeasible]
  intro w hw
  have h1 : 0 ≤ lp.zw.pairing q w := (lp.mem_dualConeQ_iff.mp hw.1) q hq
  have h2 : 0 ≤ lp.xy.pairing x (-lp.adjoint w + lp.c) := (lp.mem_dualConeP_iff.mp hw.2) x hx
  have hzq : lp.b + z = lp.A x - q := by
    calc lp.b + z = lp.b + (lp.A x - lp.b - q) := by rw [hz]
      _ = lp.A x - q := by abel
  rw [hzq, map_sub, LinearMap.sub_apply, ← lp.adjoint_spec x w]
  have hcx : lp.xy.pairing x (lp.adjoint w) ≤ lp.xy.pairing x lp.c := by
    rw [map_add, map_neg] at h2
    linarith
  linarith

/-- Inclusion `\mathcal{K} ⊆ \mathcal{M}`. -/
theorem dualHypographK_subset_hypographM : lp.dualHypographK ⊆ lp.hypographM := by
  rintro ⟨y, r⟩ ⟨w, hw, p, hp, hy, hr⟩
  rw [mem_hypographM_iff_forall_primalFeasible]
  intro x hx
  have h1 : 0 ≤ lp.zw.pairing (lp.A x - lp.b) w := (lp.mem_dualConeQ_iff.mp hw) (lp.A x - lp.b) hx.2
  have h2 : 0 ≤ lp.xy.pairing x p := (lp.mem_dualConeP_iff.mp hp) x hx.1
  have hyp : lp.c - y = lp.adjoint w + p := by
    calc lp.c - y = lp.c - (-lp.adjoint w + lp.c - p) := by rw [hy]
      _ = lp.adjoint w + p := by abel
  rw [hyp, map_add, lp.adjoint_spec x w]
  rw [map_sub, LinearMap.sub_apply] at h1
  linarith

/-- Convexity of `\mathcal{N}`. -/
theorem convex_epigraphN : Convex ℝ lp.epigraphN := by
  rintro ⟨z₁, r₁⟩ hz₁ ⟨z₂, r₂⟩ hz₂ a b ha hb hab
  rw [mem_epigraphN_iff_forall_dualFeasible] at hz₁ hz₂ ⊢
  intro w hw
  have hlin : lp.zw.pairing (lp.b + (a • z₁ + b • z₂)) w =
      a * lp.zw.pairing (lp.b + z₁) w + b * lp.zw.pairing (lp.b + z₂) w := by
    have hbadd : lp.b = (a + b) • lp.b := by rw [hab, one_smul]
    have hvec : lp.b + (a • z₁ + b • z₂) = a • (lp.b + z₁) + b • (lp.b + z₂) := by
      conv_lhs => rw [hbadd]
      module
    rw [hvec, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  change lp.zw.pairing (lp.b + (a • z₁ + b • z₂)) w ≤ a * r₁ + b * r₂
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (hz₁ w hw) ha)
    (mul_le_mul_of_nonneg_left (hz₂ w hw) hb)

/-- Convexity of `\mathcal{M}`. -/
theorem convex_hypographM : Convex ℝ lp.hypographM := by
  rintro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
  rw [mem_hypographM_iff_forall_primalFeasible] at hy₁ hy₂ ⊢
  intro x hx
  have hlin : lp.xy.pairing x (lp.c - (a • y₁ + b • y₂)) =
      a * lp.xy.pairing x (lp.c - y₁) + b * lp.xy.pairing x (lp.c - y₂) := by
    have hcadd : lp.c = (a + b) • lp.c := by rw [hab, one_smul]
    have hvec : lp.c - (a • y₁ + b • y₂) = a • (lp.c - y₁) + b • (lp.c - y₂) := by
      conv_lhs => rw [hcadd]
      module
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change a * r₁ + b * r₂ ≤ lp.xy.pairing x (lp.c - (a • y₁ + b • y₂))
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (hy₁ x hx) ha)
    (mul_le_mul_of_nonneg_left (hy₂ x hx) hb)

/-- If `val(\mathcal{P})` is finite (`⊥ < val(\mathcal{P}) < ⊤`), then
`(0_Z, val(\mathcal{P}).toReal) ∈ \mathcal{N}`. -/
theorem zero_primalVal_mem_epigraphN (hbot : ⊥ < lp.primalVal) (htop : lp.primalVal < ⊤) :
    ((0 : Z), lp.primalVal.toReal) ∈ lp.epigraphN := by
  rw [mem_epigraphN_iff, perturbedDualVal_zero, EReal.coe_toReal htop.ne hbot.ne']
  exact lp.dualVal_le_primalVal

/-- If `val(\mathcal{D})` is finite (`⊥ < val(\mathcal{D}) < ⊤`), then
`(0_Y, val(\mathcal{D}).toReal) ∈ \mathcal{M}`. -/
theorem zero_dualVal_mem_hypographM (hbot : ⊥ < lp.dualVal) (htop : lp.dualVal < ⊤) :
    ((0 : Y), lp.dualVal.toReal) ∈ lp.hypographM := by
  rw [mem_hypographM_iff, perturbedPrimalVal_zero, EReal.coe_toReal htop.ne hbot.ne']
  exact lp.dualVal_le_primalVal

/-- Condition `(D)`: `\mathcal{H} = \mathcal{N}`. -/
@[expose] def ConditionD : Prop := lp.primalEpigraphH = lp.epigraphN

/-- Condition `(D^*)`: `\mathcal{K} = \mathcal{M}`. -/
@[expose] def ConditionDStar : Prop := lp.dualHypographK = lp.hypographM

@[simp, grind =] lemma conditionD_iff : lp.ConditionD ↔ lp.primalEpigraphH = lp.epigraphN := .rfl
@[simp, grind =] lemma conditionDStar_iff :
    lp.ConditionDStar ↔ lp.dualHypographK = lp.hypographM := .rfl

/-! ### Separation characterizations of `\mathcal{N}` and `\mathcal{M}` -/

/-- Forward separation outside `\mathcal{N}`: if `(z, r) ∉ \mathcal{N}`, then there exist
`(w, β) ∈ W × ℝ` and `γ : ℝ` strictly separating `\mathcal{H}` from `(z, r)`. -/
theorem notMem_epigraphN_implies_exists_sep {z : Z} {r : ℝ} (hzr : (z, r) ∉ lp.epigraphN) :
    ∃ (w : W) (β γ : ℝ),
      (∀ z' r', (z', r') ∈ lp.primalEpigraphH → lp.zw.pairing z' w + r' * β ≤ γ) ∧
        γ < lp.zw.pairing z w + r * β := by
  rw [mem_epigraphN_iff_forall_dualFeasible] at hzr
  push Not at hzr
  obtain ⟨w, hw, hlt⟩ := hzr
  refine ⟨w, -1, -lp.zw.pairing lp.b w, fun z' r' hz' ↦ ?_, ?_⟩
  · obtain ⟨x, hx, q, hq, hz'eq, hr'⟩ := hz'
    have hAxq : z' = lp.A x - lp.b - q := hz'eq.symm
    have h1 : 0 ≤ lp.zw.pairing q w := (lp.mem_dualConeQ_iff.mp hw.1) q hq
    have h2 : 0 ≤ lp.xy.pairing x (-lp.adjoint w + lp.c) := (lp.mem_dualConeP_iff.mp hw.2) x hx
    rw [map_add, map_neg] at h2
    have hzw : lp.zw.pairing z' w =
        lp.xy.pairing x (lp.adjoint w) - lp.zw.pairing lp.b w - lp.zw.pairing q w := by
      rw [hAxq, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, lp.adjoint_spec x w]
    linarith
  · rw [map_add, LinearMap.add_apply] at hlt
    linarith

/-- Converse strict separation from `\mathcal{H}`: pointwise strict separation implies
`(z, r) ∉ \mathcal{N}` under dual consistency `F(\mathcal{D}).Nonempty`. -/
theorem exists_sep_strict_implies_notMem_epigraphN (hD : lp.dualFeasible.Nonempty)
    {z : Z} {r : ℝ}
    (hsep : ∃ (w : W) (β : ℝ),
      ∀ z' r', (z', r') ∈ lp.primalEpigraphH →
        lp.zw.pairing (z' - z) w + (r' - r) * β < 0) :
    (z, r) ∉ lp.epigraphN := by
  obtain ⟨w, β, hsep⟩ := hsep
  intro hN
  rw [mem_epigraphN_iff_forall_dualFeasible] at hN
  have hkey : ∀ x ∈ lp.P, ∀ q ∈ lp.Q, ∀ α : ℝ, 0 ≤ α →
      -(lp.zw.pairing (lp.b + z) w + r * β) <
        lp.xy.pairing x (-lp.adjoint w - β • lp.c) + lp.zw.pairing q w + α * (-β) := by
    intro x hx q hq α hα
    have hmem : (lp.A x - lp.b - q, lp.xy.pairing x lp.c + α) ∈ lp.primalEpigraphH :=
      ⟨x, hx, q, hq, rfl, by linarith⟩
    have hlt := hsep _ _ hmem
    have h1 : lp.zw.pairing (lp.A x - lp.b - q - z) w =
        lp.xy.pairing x (lp.adjoint w) - lp.zw.pairing q w - lp.zw.pairing (lp.b + z) w := by
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, lp.adjoint_spec]
      ring
    have h2 : lp.xy.pairing x (-lp.adjoint w - β • lp.c) =
        -lp.xy.pairing x (lp.adjoint w) - β * lp.xy.pairing x lp.c := by
      rw [map_sub, map_neg, map_smul, smul_eq_mul]
    linarith
  have hβ : β ≤ 0 := by
    have hα : ∀ α : ℝ, α ∈ Set.Ici (0 : ℝ) →
        -(lp.zw.pairing (lp.b + z) w + r * β) ≤ α * (-β) := fun α hα ↦
      (hkey 0 lp.P.zero_mem 0 lp.Q.zero_mem α hα).le.trans_eq (by simp)
    have ⟨hdual, _⟩ := mem_dualCone_and_nonpos_of_forall_pairing_ge (LinearMap.mul ℝ ℝ)
      ⟨0, le_rfl⟩ (fun x hx c hc ↦ mul_nonneg hc.le hx) hα
    have hpos := hdual (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    change 0 ≤ (1 : ℝ) * (-β) at hpos
    linarith
  have hq_pair : ∀ q ∈ lp.Q, -(lp.zw.pairing (lp.b + z) w + r * β) ≤ lp.zw.pairing q w :=
    fun q hq ↦ by simpa using (hkey 0 lp.P.zero_mem q hq 0 le_rfl).le
  have ⟨hwQ, _⟩ := mem_dualCone_and_nonpos_of_forall_pairing_ge lp.zw.pairing ⟨0, lp.Q.zero_mem⟩
    (fun q hq c hc ↦ lp.Q.smul_mem hc.le hq) hq_pair
  have hstrict0 : -(lp.zw.pairing (lp.b + z) w + r * β) < 0 := by
    simpa using hkey 0 lp.P.zero_mem 0 lp.Q.zero_mem 0 le_rfl
  have hx_pair : ∀ x ∈ lp.P, -(lp.zw.pairing (lp.b + z) w + r * β) ≤
      lp.xy.pairing x (-lp.adjoint w - β • lp.c) :=
    fun x hx ↦ by simpa using (hkey x hx 0 lp.Q.zero_mem 0 le_rfl).le
  have ⟨hPstar, _⟩ := mem_dualCone_and_nonpos_of_forall_pairing_ge lp.xy.pairing ⟨0, lp.P.zero_mem⟩
    (fun x hx c hc ↦ lp.P.smul_mem hc.le hx) hx_pair
  obtain ⟨what, hwhat⟩ := hD
  have hbound : ∀ γ : ℝ, 0 < γ → lp.zw.pairing (lp.b + z) w + r * β ≤
      γ * (r - lp.zw.pairing (lp.b + z) what) := by
    intro γ hγ
    have hpos : 0 < -β + γ := by linarith
    let wcomb : W := (-β + γ)⁻¹ • (w + γ • what)
    have hwcombQ : wcomb ∈ lp.dualConeQ :=
      lp.dualConeQ.smul_mem (inv_nonneg.mpr hpos.le)
        (lp.dualConeQ.add_mem hwQ (lp.dualConeQ.smul_mem hγ.le hwhat.1))
    have hwcombP : -lp.adjoint wcomb + lp.c ∈ lp.dualConeP := by
      have hcomb_eq : -lp.adjoint wcomb + lp.c =
          (-β + γ)⁻¹ • ((-lp.adjoint w - β • lp.c) + γ • (-lp.adjoint what + lp.c)) := by
        have hne : -β + γ ≠ 0 := hpos.ne'
        have hc : lp.c = (-β + γ)⁻¹ • ((-β + γ) • lp.c) := (inv_smul_smul₀ hne lp.c).symm
        dsimp [wcomb]
        rw [map_smul, map_add, map_smul]
        conv_lhs => rhs; rw [hc]
        module
      rw [hcomb_eq]
      exact lp.dualConeP.smul_mem (inv_nonneg.mpr hpos.le)
        (lp.dualConeP.add_mem hPstar (lp.dualConeP.smul_mem hγ.le hwhat.2))
    have hle := hN wcomb ⟨hwcombQ, hwcombP⟩
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    have hpair : (-β + γ) * lp.zw.pairing (lp.b + z) wcomb =
        lp.zw.pairing (lp.b + z) w + γ * lp.zw.pairing (lp.b + z) what := by
      simp only [wcomb, map_smul, smul_eq_mul, map_add]
      have hne : -β + γ ≠ 0 := hpos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hpair] at hmul
    linarith
  let C : ℝ := |r - lp.zw.pairing (lp.b + z) what| + 1
  have hCpos : 0 < C := by positivity
  let γ₀ : ℝ := (lp.zw.pairing (lp.b + z) w + r * β) / (2 * C)
  have hpos_num : 0 < lp.zw.pairing (lp.b + z) w + r * β := by linarith
  have hγ₀ : 0 < γ₀ := div_pos hpos_num (by positivity)
  have hbγ := hbound γ₀ hγ₀
  have h1 : γ₀ * (r - lp.zw.pairing (lp.b + z) what) ≤ γ₀ * C :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by dsimp [C]; linarith)) hγ₀.le
  have h2 : γ₀ * C = (lp.zw.pairing (lp.b + z) w + r * β) / 2 := by
    dsimp [γ₀]
    field_simp
  linarith

/-- Pointwise strict separation characterization of `(z, r) ∉ \mathcal{N}` under dual consistency
`F(\mathcal{D}).Nonempty`. -/
theorem notMem_epigraphN_iff_exists_sep_strict (hD : lp.dualFeasible.Nonempty)
    (z : Z) (r : ℝ) :
    (z, r) ∉ lp.epigraphN ↔
      ∃ (w : W) (β : ℝ),
        ∀ z' r', (z', r') ∈ lp.primalEpigraphH →
          lp.zw.pairing (z' - z) w + (r' - r) * β < 0 := by
  refine ⟨fun h ↦ ?_, lp.exists_sep_strict_implies_notMem_epigraphN hD⟩
  obtain ⟨w, β, γ, hle, hgt⟩ := lp.notMem_epigraphN_implies_exists_sep h
  refine ⟨w, β, fun z' r' hz' ↦ ?_⟩
  have hsub : lp.zw.pairing (z' - z) w + (r' - r) * β =
      (lp.zw.pairing z' w + r' * β) - (lp.zw.pairing z w + r * β) := by
    rw [map_sub, LinearMap.sub_apply]
    ring
  linarith [hle z' r' hz']

/-- Uniform strict hyperplane separation characterization of `(z, r) ∉ \mathcal{N}` under dual
consistency `F(\mathcal{D}).Nonempty`. -/
theorem notMem_epigraphN_iff_exists_sep (hD : lp.dualFeasible.Nonempty) (z : Z) (r : ℝ) :
    (z, r) ∉ lp.epigraphN ↔
      ∃ (w : W) (β γ : ℝ),
        (∀ z' r', (z', r') ∈ lp.primalEpigraphH → lp.zw.pairing z' w + r' * β ≤ γ) ∧
          γ < lp.zw.pairing z w + r * β := by
  refine ⟨lp.notMem_epigraphN_implies_exists_sep, fun ⟨w, β, γ, hle, hgt⟩ ↦ ?_⟩
  refine lp.exists_sep_strict_implies_notMem_epigraphN hD ⟨w, β, fun z' r' hz' ↦ ?_⟩
  have hsub : lp.zw.pairing (z' - z) w + (r' - r) * β =
      (lp.zw.pairing z' w + r' * β) - (lp.zw.pairing z w + r * β) := by
    rw [map_sub, LinearMap.sub_apply]
    ring
  linarith [hle z' r' hz']

/-- Forward separation outside `\mathcal{M}`: if `(y, r) ∉ \mathcal{M}`, then there exist
`(x, β) ∈ X × ℝ` and `γ : ℝ` strictly separating `\mathcal{K}` from `(y, r)`. -/
theorem notMem_hypographM_implies_exists_sep {y : Y} {r : ℝ} (hyr : (y, r) ∉ lp.hypographM) :
    ∃ (x : X) (β γ : ℝ),
      (∀ y' r', (y', r') ∈ lp.dualHypographK → lp.xy.pairing x y' + β * r' ≤ γ) ∧
        γ < lp.xy.pairing x y + β * r := by
  rw [mem_hypographM_iff_forall_primalFeasible] at hyr
  push Not at hyr
  obtain ⟨x, hx, hlt⟩ := hyr
  refine ⟨x, 1, lp.xy.pairing x lp.c, fun y' r' hy' ↦ ?_, ?_⟩
  · obtain ⟨w, hw, p, hp, hy'eq, hr'⟩ := hy'
    have hAwp : y' = -lp.adjoint w + lp.c - p := hy'eq.symm
    have h1 : 0 ≤ lp.zw.pairing (lp.A x - lp.b) w := (lp.mem_dualConeQ_iff.mp hw) _ hx.2
    have h2 : 0 ≤ lp.xy.pairing x p := (lp.mem_dualConeP_iff.mp hp) x hx.1
    rw [map_sub, LinearMap.sub_apply] at h1
    have hxy' : lp.xy.pairing x y' =
        -lp.zw.pairing (lp.A x) w + lp.xy.pairing x lp.c - lp.xy.pairing x p := by
      rw [hAwp, map_sub, map_add, map_neg, lp.adjoint_spec x w]
    linarith
  · rw [map_sub] at hlt
    linarith

/-- Uniform strict separation from `\mathcal{K}` implies pointwise strict separation without any
biduality assumption. -/
theorem exists_sep_implies_exists_sep_strict_hypographM {y : Y} {r : ℝ}
    (hsep : ∃ (x : X) (β γ : ℝ),
      (∀ y' r', (y', r') ∈ lp.dualHypographK → lp.xy.pairing x y' + β * r' ≤ γ) ∧
        γ < lp.xy.pairing x y + β * r) :
    ∃ (x : X) (β : ℝ),
      ∀ y' r', (y', r') ∈ lp.dualHypographK →
        lp.xy.pairing x (y' - y) + β * (r' - r) < 0 := by
  obtain ⟨x, β, γ, hle, hgt⟩ := hsep
  refine ⟨x, β, fun y' r' hy' ↦ ?_⟩
  have hsub : lp.xy.pairing x (y' - y) + β * (r' - r) =
      (lp.xy.pairing x y' + β * r') - (lp.xy.pairing x y + β * r) := by
    rw [map_sub]
    ring
  linarith [hle y' r' hy']

/-- Converse strict separation from `\mathcal{K}`: pointwise strict separation implies
`(y, r) ∉ \mathcal{M}` under primal consistency `F(\mathcal{P}).Nonempty` and biduality of both
cones `P^{**} = P` and `Q^{**} = Q`. -/
theorem exists_sep_strict_implies_notMem_hypographM (hP : lp.primalFeasible.Nonempty)
    (hPbidual : (lp.bidualConeP : Set X) = (lp.P : Set X))
    (hQbidual : (lp.bidualConeQ : Set Z) = (lp.Q : Set Z)) {y : Y} {r : ℝ}
    (hsep : ∃ (x : X) (β : ℝ),
      ∀ y' r', (y', r') ∈ lp.dualHypographK →
        lp.xy.pairing x (y' - y) + β * (r' - r) < 0) :
    (y, r) ∉ lp.hypographM := by
  obtain ⟨x, β, hsep⟩ := hsep
  intro hM
  rw [mem_hypographM_iff_forall_primalFeasible] at hM
  have hkey : ∀ w ∈ lp.dualConeQ, ∀ p ∈ lp.dualConeP, ∀ α : ℝ, 0 ≤ α →
      lp.xy.pairing x (lp.c - y) - β * r <
        lp.zw.pairing (lp.A x - β • lp.b) w + lp.xy.pairing x p + α * β := by
    intro w hw p hp α hα
    have hmem : (-lp.adjoint w + lp.c - p, lp.zw.pairing lp.b w - α) ∈ lp.dualHypographK :=
      ⟨w, hw, p, hp, rfl, by linarith⟩
    have hlt := hsep _ _ hmem
    have h1 : lp.xy.pairing x (-lp.adjoint w + lp.c - p - y) =
        -lp.zw.pairing (lp.A x) w + lp.xy.pairing x (lp.c - y) - lp.xy.pairing x p := by
      simp only [map_sub, map_add, map_neg, lp.adjoint_spec]
      ring
    have h2 : lp.zw.pairing (lp.A x - β • lp.b) w =
        lp.zw.pairing (lp.A x) w - β * lp.zw.pairing lp.b w := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have hβ : 0 ≤ β := by
    have hα : ∀ α : ℝ, α ∈ Set.Ici (0 : ℝ) →
        lp.xy.pairing x (lp.c - y) - β * r ≤ α * β := fun α hα ↦
      (hkey 0 lp.dualConeQ.zero_mem 0 lp.dualConeP.zero_mem α hα).le.trans_eq (by simp)
    have ⟨hdual, _⟩ := mem_dualCone_and_nonpos_of_forall_pairing_ge (LinearMap.mul ℝ ℝ)
      ⟨0, le_rfl⟩ (fun x hx c hc ↦ mul_nonneg hc.le hx) hα
    have hpos := hdual (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    change 0 ≤ (1 : ℝ) * β at hpos
    linarith
  have hp_pair : ∀ p ∈ lp.dualConeP, lp.xy.pairing x (lp.c - y) - β * r ≤
      lp.xy.pairing x p :=
    fun p hp ↦ by simpa using (hkey 0 lp.dualConeQ.zero_mem p hp 0 le_rfl).le
  have ⟨hxPbid, _⟩ := mem_dualCone_and_nonpos_of_forall_pairing_ge lp.xy.pairing.flip
    ⟨0, lp.dualConeP.zero_mem⟩ (fun p hp c hc ↦ lp.dualConeP.smul_mem hc.le hp) hp_pair
  have hxP : x ∈ lp.P := by
    have : x ∈ (lp.bidualConeP : Set X) := hxPbid
    rwa [hPbidual] at this
  have hw_pair : ∀ w ∈ lp.dualConeQ, lp.xy.pairing x (lp.c - y) - β * r ≤
      lp.zw.pairing (lp.A x - β • lp.b) w :=
    fun w hw ↦ by simpa using (hkey w hw 0 lp.dualConeP.zero_mem 0 le_rfl).le
  have ⟨hwQ, _⟩ := mem_dualCone_and_nonpos_of_forall_pairing_ge lp.zw.pairing.flip
    ⟨0, lp.dualConeQ.zero_mem⟩ (fun w hw c hc ↦ lp.dualConeQ.smul_mem hc.le hw) hw_pair
  have hstrict0 : lp.xy.pairing x (lp.c - y) - β * r < 0 := by
    simpa using hkey 0 lp.dualConeQ.zero_mem 0 lp.dualConeP.zero_mem 0 le_rfl
  obtain ⟨xhat, hxhat⟩ := hP
  have hbound : ∀ γ : ℝ, 0 < γ →
      -(lp.xy.pairing x (lp.c - y) - β * r) ≤
        γ * (lp.xy.pairing xhat (lp.c - y) - r) := by
    intro γ hγ
    have hpos : 0 < β + γ := by linarith
    let xcomb : X := (β + γ)⁻¹ • (x + γ • xhat)
    have hxcombP : xcomb ∈ lp.P :=
      lp.P.smul_mem (inv_nonneg.mpr hpos.le)
        (lp.P.add_mem hxP (lp.P.smul_mem hγ.le hxhat.1))
    have hxcombQ : lp.A xcomb - lp.b ∈ lp.Q := by
      have hcomb_eq : lp.A xcomb - lp.b =
          (β + γ)⁻¹ • ((lp.A x - β • lp.b) + γ • (lp.A xhat - lp.b)) := by
        have hne : β + γ ≠ 0 := hpos.ne'
        have hb : lp.b = (β + γ)⁻¹ • ((β + γ) • lp.b) := (inv_smul_smul₀ hne lp.b).symm
        dsimp [xcomb]
        rw [map_smul, map_add, map_smul]
        conv_lhs => rhs; rw [hb]
        module
      have hbidualQ : lp.A xcomb - lp.b ∈ lp.bidualConeQ := by
        rw [hcomb_eq]
        refine lp.bidualConeQ.smul_mem (inv_nonneg.mpr hpos.le)
          (lp.bidualConeQ.add_mem hwQ
            (lp.bidualConeQ.smul_mem hγ.le (PointedCone.subset_dual_dual hxhat.2)))
      have : lp.A xcomb - lp.b ∈ (lp.bidualConeQ : Set Z) := hbidualQ
      rwa [hQbidual] at this
    have hle := hM xcomb ⟨hxcombP, hxcombQ⟩
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    have hpair : (β + γ) * lp.xy.pairing xcomb (lp.c - y) =
        lp.xy.pairing x (lp.c - y) + γ * lp.xy.pairing xhat (lp.c - y) := by
      simp only [xcomb, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      have hne : β + γ ≠ 0 := hpos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hpair] at hmul
    linarith
  let C : ℝ := |lp.xy.pairing xhat (lp.c - y) - r| + 1
  have hCpos : 0 < C := by positivity
  let γ₀ : ℝ := (-(lp.xy.pairing x (lp.c - y) - β * r)) / (2 * C)
  have hpos_rhs : 0 < -(lp.xy.pairing x (lp.c - y) - β * r) := by linarith
  have hγ₀ : 0 < γ₀ := div_pos hpos_rhs (by positivity)
  have hbγ := hbound γ₀ hγ₀
  have h1 : γ₀ * (lp.xy.pairing xhat (lp.c - y) - r) ≤ γ₀ * C :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by dsimp [C]; linarith)) hγ₀.le
  have h2 : γ₀ * C = -(lp.xy.pairing x (lp.c - y) - β * r) / 2 := by
    dsimp [γ₀]
    field_simp
  linarith

/-- In the equality-constrained case `Q = ⊥`, `Q^{**} = Q` holds automatically in the separated
dual pair `(Z, W)`, so `P^{**} = P` and `F(\mathcal{P}).Nonempty` alone suffice for converse
separation outside `\mathcal{M}`. -/
theorem exists_sep_strict_implies_notMem_hypographM_of_eq_bot
    (hP : lp.primalFeasible.Nonempty) (hPbidual : (lp.bidualConeP : Set X) = (lp.P : Set X))
    (hQbot : lp.Q = ⊥) {y : Y} {r : ℝ}
    (hsep : ∃ (x : X) (β : ℝ),
      ∀ y' r', (y', r') ∈ lp.dualHypographK →
        lp.xy.pairing x (y' - y) + β * (r' - r) < 0) :
    (y, r) ∉ lp.hypographM := by
  refine lp.exists_sep_strict_implies_notMem_hypographM hP hPbidual ?_ hsep
  rw [bidualConeQ_def, dualConeQ_def, hQbot]
  exact lp.zw.bidual_bot_eq_bot

/-- Full pointwise strict separation characterization of `(y, r) ∉ \mathcal{M}` under
`F(\mathcal{P}).Nonempty`, `P^{**} = P`, and `Q^{**} = Q`. -/
theorem notMem_hypographM_iff_exists_sep_strict (hP : lp.primalFeasible.Nonempty)
    (hPbidual : (lp.bidualConeP : Set X) = (lp.P : Set X))
    (hQbidual : (lp.bidualConeQ : Set Z) = (lp.Q : Set Z)) (y : Y) (r : ℝ) :
    (y, r) ∉ lp.hypographM ↔
      ∃ (x : X) (β : ℝ),
        ∀ y' r', (y', r') ∈ lp.dualHypographK →
          lp.xy.pairing x (y' - y) + β * (r' - r) < 0 :=
  ⟨fun h ↦ lp.exists_sep_implies_exists_sep_strict_hypographM
      (lp.notMem_hypographM_implies_exists_sep h),
   lp.exists_sep_strict_implies_notMem_hypographM hP hPbidual hQbidual⟩

/-- Full uniform strict hyperplane separation characterization of `(y, r) ∉ \mathcal{M}` under
`F(\mathcal{P}).Nonempty`, `P^{**} = P`, and `Q^{**} = Q`. -/
theorem notMem_hypographM_iff_exists_sep (hP : lp.primalFeasible.Nonempty)
    (hPbidual : (lp.bidualConeP : Set X) = (lp.P : Set X))
    (hQbidual : (lp.bidualConeQ : Set Z) = (lp.Q : Set Z)) (y : Y) (r : ℝ) :
    (y, r) ∉ lp.hypographM ↔
      ∃ (x : X) (β γ : ℝ),
        (∀ y' r', (y', r') ∈ lp.dualHypographK → lp.xy.pairing x y' + β * r' ≤ γ) ∧
          γ < lp.xy.pairing x y + β * r :=
  ⟨lp.notMem_hypographM_implies_exists_sep, fun h ↦
    lp.exists_sep_strict_implies_notMem_hypographM hP hPbidual hQbidual
      (lp.exists_sep_implies_exists_sep_strict_hypographM h)⟩

/-! ### Algebraic closure containment `acl(\mathcal{H}) ⊆ \mathcal{N}` -/

/-- The algebraic closure `acl(\mathcal{H})` is contained in `\mathcal{N}` in `Z × ℝ`. -/
theorem algebraicClosure_primalEpigraphH_subset_epigraphN :
    Set.algebraicClosure lp.primalEpigraphH ⊆ lp.epigraphN := by
  rintro ⟨z, r⟩ (hmem | ⟨⟨z₀, r₀⟩, ⟨hmem₀, _⟩, hseg⟩)
  · exact lp.primalEpigraphH_subset_epigraphN hmem
  · rw [mem_epigraphN_iff]
    have hlsc : (lp.perturbedDualVal z : EReal) ≤
        Filter.liminf (fun t : ℝ ↦ lp.perturbedDualVal ((1 - t) • z + t • z₀)) (𝓝 0) :=
      lp.perturbedDualVal_le_liminf_segment z z₀
    have hupper : Filter.liminf
        (fun t : ℝ ↦ lp.perturbedDualVal ((1 - t) • z + t • z₀)) (𝓝 0) ≤ (r : EReal) := by
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          lp.perturbedDualVal ((1 - t) • z + t • z₀) ≤
            (((1 - t) * r + t * r₀ : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have h1t : (1 - t) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hpt := lp.primalEpigraphH_subset_epigraphN (hseg (1 - t) h1t)
        rw [mem_epigraphN_iff] at hpt
        have hcomb : (1 - (1 - t)) • (z₀, r₀) + (1 - t) • (z, r) =
            ((1 - t) • z + t • z₀, (1 - t) * r + t * r₀) := by
          refine Prod.ext ?_ ?_
          · simp only [Prod.smul_fst, Prod.fst_add, sub_sub_cancel]
            exact add_comm _ _
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            ring
        rw [hcomb] at hpt
        exact hpt
      have htend : Filter.Tendsto (fun t : ℝ ↦ (((1 - t) * r + t * r₀ : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 (r : EReal)) := by
        refine (EReal.continuous_coe_iff.mpr (by fun_prop)).tendsto' 0 (r : ℝ)
          (by simp) |>.mono_left nhdsWithin_le_nhds
      have hlim : Filter.liminf (fun t : ℝ ↦ lp.perturbedDualVal ((1 - t) • z + t • z₀))
          (𝓝[>] (0 : ℝ)) ≤ (r : EReal) := by
        calc Filter.liminf (fun t : ℝ ↦ lp.perturbedDualVal ((1 - t) • z + t • z₀))
              (𝓝[>] (0 : ℝ))
            ≤ Filter.liminf (fun t : ℝ ↦ (((1 - t) * r + t * r₀ : ℝ) : EReal))
                (𝓝[>] (0 : ℝ)) := Filter.liminf_le_liminf hev
          _ = (r : EReal) := htend.liminf_eq
      exact (Filter.liminf_le_liminf_of_le (f := 𝓝[>] (0 : ℝ)) (g := 𝓝 (0 : ℝ))
        nhdsWithin_le_nhds).trans hlim
    exact hlsc.trans hupper

end Perturbed

end ConicLP

end Papers.arxiv_2601_10390
