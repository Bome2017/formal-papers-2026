module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Belcheva, N. Zlateva, "Perturbation
   method for non-convex variational problems", arXiv:2606.09053,
   https://arxiv.org/abs/2606.09053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09053.Defs
public import Papers.arxiv_2606_09053.TauCompactness
public import Papers.arxiv_2606_09053.PerturbationSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Perturbation Property of `(𝒫, ρ)` on `L²([0, 1], X)`

This module formalizes Proposition  of Section 4 of
H. Belcheva and N. Zlateva, *Perturbation method for non-convex variational problems*
(`arXiv:2606.09053`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_09053.smulSquaredSeminorm`: Nonnegative scalar multiplication `c • p` in
  the cone `SquaredSeminorm X` for `0 ≤ c`.
- `Papers.arxiv_2606_09053.sqNorm`: The squared norm `x ↦ ‖x‖ ^ 2` as an element of
  `SquaredSeminorm X`.
- `Papers.arxiv_2606_09053.sqInfDistSubspace`: The squared distance `x ↦ d²(x, X₁)` to a
  linear subspace `X₁ ⊆ X` as an element of `SquaredSeminorm X`.
- `Papers.arxiv_2606_09053.sInf_liftedSquaredSeminorm_image_univ`: The infimum of any lifted
  perturbation `𝔭 : LiftedSquaredSeminorm X` over `L²([0, 1], X)` is `0`.
- `Papers.arxiv_2606_09053.exists_perturbation_small_deltaArgmin`: For every `ε > 0` there is
  `δ > 0` such that for each `v₀ ∈ L²([0, 1], X)` there exists `𝔭 ∈ 𝒫` with `ρ(𝔭, 0) < ε`,
  `v₀ ∈ δ-argmin 𝔭`, and `μ((3δ)-argmin 𝔭) < ε`.

## Source correspondence

- `PetrurbMethod_v2.tex`, Section 4,
  Proposition  (lines 544–611).
-/

public section

namespace Papers.arxiv_2606_09053

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section SquaredSeminormConstructions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nonnegative scalar multiple `x ↦ c * p x` in the cone `SquaredSeminorm X` for `0 ≤ c`. -/
@[expose]
def smulSquaredSeminorm {c : ℝ} (hc : 0 ≤ c) (p : SquaredSeminorm X) : SquaredSeminorm X where
  toFun x := c * p x
  nonneg' x := mul_nonneg hc (p.nonneg x)
  convex' := ⟨convex_univ, fun x hx y hy a b ha hb hab => by
    have h := p.convex.2 hx hy ha hb hab
    dsimp only at h ⊢
    simp only [smul_eq_mul] at h ⊢
    nlinarith⟩
  continuous' := continuous_const.mul p.continuous
  homog' t x := by
    simp only [p.map_smul]
    ring

@[simp]
theorem smulSquaredSeminorm_apply {c : ℝ} (hc : 0 ≤ c) (p : SquaredSeminorm X) (x : X) :
    smulSquaredSeminorm hc p x = c * p x := rfl

theorem dist_smulSquaredSeminorm_zero_le {c : ℝ} (hc : 0 ≤ c) (p : SquaredSeminorm X) :
    dist (smulSquaredSeminorm hc p) 0 ≤ c * dist p 0 := by
  refine csSup_le (squaredSeminormDist_nonempty (smulSquaredSeminorm hc p) 0) ?_
  rintro r ⟨x, hx, rfl⟩
  have hpx : p x ≤ dist p 0 := by
    have h1 := p.abs_sub_le_dist 0 hx
    simpa [abs_of_nonneg (p.nonneg x)] using h1
  have hnonneg : 0 ≤ c * p x := mul_nonneg hc (p.nonneg x)
  simp only [smulSquaredSeminorm_apply, SquaredSeminorm.zero_apply, sub_zero,
    abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left hpx hc

/-- The squared norm `x ↦ ‖x‖ ^ 2` as an element of `SquaredSeminorm X`. -/
@[expose]
noncomputable def sqNorm : SquaredSeminorm X :=
  SquaredSeminorm.ofSeminorm (normSeminorm ℝ X) continuous_norm

@[simp]
theorem sqNorm_apply (x : X) : (sqNorm : SquaredSeminorm X) x = ‖x‖ ^ 2 := rfl

theorem dist_sqNorm_zero_le_one :
    dist (sqNorm : SquaredSeminorm X) 0 ≤ 1 := by
  refine csSup_le (squaredSeminormDist_nonempty (sqNorm : SquaredSeminorm X) 0) ?_
  rintro r ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  simp only [sqNorm_apply, SquaredSeminorm.zero_apply, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
  calc ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    _ = 1 := one_pow 2

private theorem infDist_subspace_convex_le (X₁ : Submodule ℝ X) (x y : X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Metric.infDist (a • x + b • y) (X₁ : Set X) ≤
      a * Metric.infDist x (X₁ : Set X) + b * Metric.infDist y (X₁ : Set X) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hne : (X₁ : Set X).Nonempty := ⟨0, X₁.zero_mem⟩
      refine le_of_forall_pos_le_add fun η hη => ?_
      set η₁ : ℝ := η / (2 * a)
      set η₂ : ℝ := η / (2 * b)
      have hη₁ : 0 < η₁ := div_pos hη (by linarith)
      have hη₂ : 0 < η₂ := div_pos hη (by linarith)
      obtain ⟨x₁, hx₁, hdist_x⟩ :=
        (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (Metric.infDist x (X₁ : Set X)) hη₁)
      obtain ⟨y₁, hy₁, hdist_y⟩ :=
        (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (Metric.infDist y (X₁ : Set X)) hη₂)
      have hmem : a • x₁ + b • y₁ ∈ (X₁ : Set X) :=
        X₁.add_mem (X₁.smul_mem a hx₁) (X₁.smul_mem b hy₁)
      calc Metric.infDist (a • x + b • y) (X₁ : Set X)
          ≤ dist (a • x + b • y) (a • x₁ + b • y₁) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖a • (x - x₁) + b • (y - y₁)‖ := by
            rw [dist_eq_norm]
            congr 1
            module
        _ ≤ ‖a • (x - x₁)‖ + ‖b • (y - y₁)‖ := norm_add_le _ _
        _ = a * dist x x₁ + b * dist y y₁ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
              Real.norm_eq_abs, abs_of_nonneg hb, dist_eq_norm, dist_eq_norm]
        _ ≤ a * (Metric.infDist x (X₁ : Set X) + η₁) +
              b * (Metric.infDist y (X₁ : Set X) + η₂) := by
            nlinarith
        _ = a * Metric.infDist x (X₁ : Set X) + b * Metric.infDist y (X₁ : Set X) + η := by
            dsimp only [η₁, η₂]
            field_simp [ha0, hb0]
            ring

private theorem infDist_subspace_smul_le (X₁ : Submodule ℝ X) {t : ℝ} (ht : t ≠ 0) (x : X) :
    Metric.infDist (t • x) (X₁ : Set X) ≤ |t| * Metric.infDist x (X₁ : Set X) := by
  have hne : (X₁ : Set X).Nonempty := ⟨0, X₁.zero_mem⟩
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  refine le_of_forall_pos_le_add fun η hη => ?_
  set η' : ℝ := η / |t|
  have hη' : 0 < η' := div_pos hη ht_abs
  obtain ⟨y, hy, hdist⟩ :=
    (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (Metric.infDist x (X₁ : Set X)) hη')
  calc Metric.infDist (t • x) (X₁ : Set X)
      ≤ dist (t • x) (t • y) := Metric.infDist_le_dist_of_mem (X₁.smul_mem t hy)
    _ = |t| * dist x y := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ |t| * (Metric.infDist x (X₁ : Set X) + η') :=
        mul_le_mul_of_nonneg_left hdist.le ht_abs.le
    _ = |t| * Metric.infDist x (X₁ : Set X) + η := by
        dsimp only [η']
        rw [mul_add, mul_div_cancel₀ _ ht_abs.ne']

private theorem infDist_subspace_smul (X₁ : Submodule ℝ X) (t : ℝ) (x : X) :
    Metric.infDist (t • x) (X₁ : Set X) = |t| * Metric.infDist x (X₁ : Set X) := by
  by_cases ht : t = 0
  · subst ht
    simp [Metric.infDist_zero_of_mem X₁.zero_mem]
  · refine le_antisymm (infDist_subspace_smul_le X₁ ht x) ?_
    have hinv := infDist_subspace_smul_le X₁ (inv_ne_zero ht) (t • x)
    rw [inv_smul_smul₀ ht, abs_inv] at hinv
    have ht_abs : 0 < |t| := abs_pos.mpr ht
    calc |t| * Metric.infDist x (X₁ : Set X)
        ≤ |t| * (|t|⁻¹ * Metric.infDist (t • x) (X₁ : Set X)) :=
          mul_le_mul_of_nonneg_left hinv ht_abs.le
      _ = Metric.infDist (t • x) (X₁ : Set X) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht_abs.ne', one_mul]

/-- The squared distance `x ↦ (Metric.infDist x X₁) ^ 2` to a linear subspace `X₁ : Submodule ℝ X`
as an element of `SquaredSeminorm X`. -/
@[expose]
noncomputable def sqInfDistSubspace (X₁ : Submodule ℝ X) : SquaredSeminorm X where
  toFun x := (Metric.infDist x (X₁ : Set X)) ^ 2
  nonneg' _ := sq_nonneg _
  convex' := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have htri := infDist_subspace_convex_le X₁ x y ha hb hab
    have hsq_mono : (Metric.infDist (a • x + b • y) (X₁ : Set X)) ^ 2 ≤
        (a * Metric.infDist x (X₁ : Set X) + b * Metric.infDist y (X₁ : Set X)) ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg htri 2
    have hconv_sq :
        (a * Metric.infDist x (X₁ : Set X) + b * Metric.infDist y (X₁ : Set X)) ^ 2 ≤
          a * (Metric.infDist x (X₁ : Set X)) ^ 2 + b * (Metric.infDist y (X₁ : Set X)) ^ 2 := by
      have hid :
          a * (Metric.infDist x (X₁ : Set X)) ^ 2 + b * (Metric.infDist y (X₁ : Set X)) ^ 2 -
              (a * Metric.infDist x (X₁ : Set X) + b * Metric.infDist y (X₁ : Set X)) ^ 2 =
            a * b * (Metric.infDist x (X₁ : Set X) - Metric.infDist y (X₁ : Set X)) ^ 2 := by
        calc a * (Metric.infDist x (X₁ : Set X)) ^ 2 + b * (Metric.infDist y (X₁ : Set X)) ^ 2 -
                (a * Metric.infDist x (X₁ : Set X) + b * Metric.infDist y (X₁ : Set X)) ^ 2
            = (a + b) * (a * (Metric.infDist x (X₁ : Set X)) ^ 2 +
                  b * (Metric.infDist y (X₁ : Set X)) ^ 2) -
                (a * Metric.infDist x (X₁ : Set X) + b * Metric.infDist y (X₁ : Set X)) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (Metric.infDist x (X₁ : Set X) - Metric.infDist y (X₁ : Set X)) ^ 2 := by
              ring
      have hnonneg : 0 ≤
          a * b * (Metric.infDist x (X₁ : Set X) - Metric.infDist y (X₁ : Set X)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    simpa [smul_eq_mul] using hsq_mono.trans hconv_sq
  continuous' := (Metric.continuous_infDist_pt (X₁ : Set X)).pow 2
  homog' t x := by
    rw [infDist_subspace_smul, mul_pow, sq_abs]

@[simp]
theorem sqInfDistSubspace_apply (X₁ : Submodule ℝ X) (x : X) :
    sqInfDistSubspace X₁ x = (Metric.infDist x (X₁ : Set X)) ^ 2 := rfl

theorem dist_sqInfDistSubspace_zero_le_one (X₁ : Submodule ℝ X) :
    dist (sqInfDistSubspace X₁) 0 ≤ 1 := by
  refine csSup_le (squaredSeminormDist_nonempty (sqInfDistSubspace X₁) 0) ?_
  rintro r ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  simp only [sqInfDistSubspace_apply, SquaredSeminorm.zero_apply, sub_zero,
    abs_of_nonneg (sq_nonneg (Metric.infDist x (X₁ : Set X)))]
  have hle : Metric.infDist x (X₁ : Set X) ≤ 1 := by
    calc Metric.infDist x (X₁ : Set X) ≤ dist x 0 := Metric.infDist_le_dist_of_mem X₁.zero_mem
      _ = ‖x‖ := dist_zero_right x
      _ ≤ 1 := hx
  calc (Metric.infDist x (X₁ : Set X)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hle 2
    _ = 1 := one_pow 2

private theorem dist_squaredSeminorm_add_zero_le (p₁ p₂ : SquaredSeminorm X) :
    dist (p₁ + p₂) 0 ≤ dist p₁ 0 + dist p₂ 0 := by
  calc dist (p₁ + p₂) 0 ≤ dist (p₁ + p₂) (p₁ + 0) + dist (p₁ + 0) 0 := dist_triangle _ _ _
    _ = dist p₂ 0 + dist p₁ 0 := by rw [SquaredSeminorm.dist_add_left, add_zero]
    _ = dist p₁ 0 + dist p₂ 0 := add_comm _ _

end SquaredSeminormConstructions

section PerturbationProperty

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For every `𝔭 : LiftedSquaredSeminorm X`, the infimum of `v ↦ (𝔭 v : EReal)` over `univ`
is `0`. -/
theorem sInf_liftedSquaredSeminorm_image_univ (𝔭 : LiftedSquaredSeminorm X) :
    sInf ((fun v => (𝔭 v : EReal)) '' univ) = 0 := by
  apply le_antisymm
  · calc sInf ((fun v => (𝔭 v : EReal)) '' univ)
        ≤ (𝔭 0 : EReal) := sInf_le ⟨0, mem_univ 0, rfl⟩
      _ = 0 := by simp
  · refine le_sInf ?_
    rintro _ ⟨v, _, rfl⟩
    exact EReal.coe_nonneg.mpr (𝔭.nonneg v)

/-- Membership in `deltaArgmin (fun w => (𝔭 w : EReal)) univ δ` reduces to `𝔭 v ≤ δ`. -/
theorem mem_deltaArgmin_liftedSquaredSeminorm_iff (𝔭 : LiftedSquaredSeminorm X)
    {δ : ℝ} {v : L2Unit X} :
    v ∈ deltaArgmin (fun w => (𝔭 w : EReal)) univ δ ↔ 𝔭 v ≤ δ := by
  rw [mem_deltaArgmin_iff, sInf_liftedSquaredSeminorm_image_univ, zero_add, EReal.coe_le_coe_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ v, h⟩⟩

private theorem lifted_sqNorm_apply (v : L2Unit X) :
    (⟨sqNorm⟩ : LiftedSquaredSeminorm X) v = ‖v‖ ^ 2 := by
  have h0 := kinetic_eq_norm_sq_add_lifted (0 : SquaredSeminorm X) v
  simp only [kinetic_def, SquaredSeminorm.zero_apply, intervalIntegral.integral_zero,
    add_zero] at h0
  have hlift0 : (⟨(0 : SquaredSeminorm X)⟩ : LiftedSquaredSeminorm X) v = 0 :=
    LiftedSquaredSeminorm.zero_apply v
  rw [hlift0, add_zero] at h0
  rw [LiftedSquaredSeminorm.apply_def]
  exact h0

private theorem lifted_sqInfDistSubspace_apply (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁]
    (v : L2Unit X) :
    (⟨sqInfDistSubspace X₁⟩ : LiftedSquaredSeminorm X) v =
      (Metric.infDist v (subspaceL2 X₁)) ^ 2 := by
  rw [LiftedSquaredSeminorm.apply_def]
  exact (infDist_sq_subspaceL2 X₁ v).symm

private theorem lifted_smulSquaredSeminorm_apply {c : ℝ} (hc : 0 ≤ c) (p : SquaredSeminorm X)
    (v : L2Unit X) :
    (⟨smulSquaredSeminorm hc p⟩ : LiftedSquaredSeminorm X) v =
      c * (⟨p⟩ : LiftedSquaredSeminorm X) v := by
  simp only [LiftedSquaredSeminorm.apply_def, smulSquaredSeminorm_apply,
    intervalIntegral.integral_const_mul]

/-- **Perturbation property of `(𝒫, ρ)`**: For every `ε > 0` there exists
`δ > 0` such that for each `v₀ ∈ L²([0, 1], X)` there exists `𝔭 ∈ 𝒫` satisfying:
(a) `ρ(𝔭, 0) < ε`,
(b) `v₀ ∈ δ-argmin 𝔭`, and
(c) `μ((3δ)-argmin 𝔭) < ε`. -/
theorem exists_perturbation_small_deltaArgmin
    [CompleteSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v₀ : L2Unit X, ∃ 𝔭 : LiftedSquaredSeminorm X,
      dist 𝔭 0 < ε ∧
      v₀ ∈ deltaArgmin (fun v => (𝔭 v : EReal)) univ δ ∧
      seqNoncompactness (tauTopology X) dist
        (deltaArgmin (fun v => (𝔭 v : EReal)) univ (3 * δ)) < ENNReal.ofReal ε := by
  let δ : ℝ := ε ^ 3 / 24
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  refine ⟨δ, hδ, fun v₀ => ?_⟩
  let a : ℝ := 3 * ε / 8
  have ha : 0 < a := by
    dsimp only [a]
    linarith
  have ha_lt : a < ε / 2 := by
    dsimp only [a]
    linarith
  have h3δ_div_a : 3 * δ / a < ε ^ 2 := by
    have hε0 : ε ≠ 0 := hε.ne'
    have hε3 : 0 < ε ^ 3 := pow_pos hε 3
    have heq : 3 * δ / a = ε ^ 2 / 3 := by
      dsimp only [δ, a]
      field_simp [hε0]
      ring
    rw [heq]
    nlinarith [sq_pos_of_pos hε]
  let b : ℝ := min (ε / 4) ((δ / 4) / (‖v₀‖ ^ 2 + 1))
  have hb : 0 < b := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hb_lt : b < ε / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hb_v₀ : b * ‖v₀‖ ^ 2 < δ / 2 := by
    have h1 : b ≤ (δ / 4) / (‖v₀‖ ^ 2 + 1) := min_le_right _ _
    have hden : (0 : ℝ) < ‖v₀‖ ^ 2 + 1 := by positivity
    calc b * ‖v₀‖ ^ 2
        ≤ ((δ / 4) / (‖v₀‖ ^ 2 + 1)) * ‖v₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ ((δ / 4) / (‖v₀‖ ^ 2 + 1)) * (‖v₀‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hden.le)
      _ = δ / 4 := div_mul_cancel₀ _ hden.ne'
      _ < δ / 2 := by linarith
  have hrad_v₀ : 0 < Real.sqrt (δ / (2 * a)) :=
    Real.sqrt_pos.mpr (div_pos hδ (by linarith))
  obtain ⟨X₁, hfin, hv₀_dist⟩ := exists_finDim_infDist_lt hrad_v₀ v₀
  let p : SquaredSeminorm X :=
    smulSquaredSeminorm ha.le (sqInfDistSubspace X₁) + smulSquaredSeminorm hb.le sqNorm
  let 𝔭 : LiftedSquaredSeminorm X := ⟨p⟩
  have h𝔭_eval : ∀ v : L2Unit X,
      𝔭 v = a * (Metric.infDist v (subspaceL2 X₁)) ^ 2 + b * ‖v‖ ^ 2 := by
    intro v
    have hadd := LiftedSquaredSeminorm.add_apply
      ⟨smulSquaredSeminorm ha.le (sqInfDistSubspace X₁)⟩
      ⟨smulSquaredSeminorm hb.le sqNorm⟩ v
    change 𝔭 v = _ at hadd
    rw [hadd, lifted_smulSquaredSeminorm_apply, lifted_smulSquaredSeminorm_apply,
      lifted_sqInfDistSubspace_apply, lifted_sqNorm_apply]
  refine ⟨𝔭, ?_, ?_, ?_⟩
  · have hdist_p : dist p 0 ≤ a + b := by
      calc dist p 0
          ≤ dist (smulSquaredSeminorm ha.le (sqInfDistSubspace X₁)) 0 +
              dist (smulSquaredSeminorm hb.le sqNorm) 0 :=
            dist_squaredSeminorm_add_zero_le _ _
        _ ≤ a * dist (sqInfDistSubspace X₁) 0 + b * dist (sqNorm : SquaredSeminorm X) 0 :=
            add_le_add (dist_smulSquaredSeminorm_zero_le ha.le _)
              (dist_smulSquaredSeminorm_zero_le hb.le _)
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (dist_sqInfDistSubspace_zero_le_one X₁) ha.le)
              (mul_le_mul_of_nonneg_left dist_sqNorm_zero_le_one hb.le)
        _ = a + b := by ring
    calc dist 𝔭 0 = dist p 0 := rfl
      _ ≤ a + b := hdist_p
      _ < ε / 2 + ε / 2 := add_lt_add ha_lt hb_lt
      _ = ε := add_halves ε
  · rw [mem_deltaArgmin_liftedSquaredSeminorm_iff, h𝔭_eval]
    have hv₀_sq : (Metric.infDist v₀ (subspaceL2 X₁)) ^ 2 < δ / (2 * a) := by
      calc (Metric.infDist v₀ (subspaceL2 X₁)) ^ 2
          < (Real.sqrt (δ / (2 * a))) ^ 2 :=
            pow_lt_pow_left₀ hv₀_dist Metric.infDist_nonneg (by norm_num)
        _ = δ / (2 * a) := Real.sq_sqrt (div_nonneg hδ.le (by linarith))
    have ha_term : a * (Metric.infDist v₀ (subspaceL2 X₁)) ^ 2 < δ / 2 := by
      calc a * (Metric.infDist v₀ (subspaceL2 X₁)) ^ 2
          < a * (δ / (2 * a)) := mul_lt_mul_of_pos_left hv₀_sq ha
        _ = δ / 2 := by
            field_simp [ha.ne']
    linarith
  · let r₀ : ℝ := Real.sqrt (3 * δ / b)
    let R : ℝ := 2 * r₀
    let C : Set (L2Unit X) := subspaceL2 X₁ ∩ Metric.closedBall (0 : L2Unit X) R
    have hC_compact : @IsSeqCompact _ (tauTopology X) C :=
      isSeqCompact_tauTopology_closedBall_subspaceL2 X₁ R
    let η : ℝ := Real.sqrt (3 * δ / a)
    have hη_nonneg : 0 ≤ η := Real.sqrt_nonneg _
    have hη_lt : η < ε := by
      have h1 : Real.sqrt (3 * δ / a) < Real.sqrt (ε ^ 2) :=
        (Real.sqrt_lt_sqrt_iff (div_nonneg (by linarith) ha.le)).mpr h3δ_div_a
      rwa [Real.sqrt_sq hε.le] at h1
    have hsub : deltaArgmin (fun v => (𝔭 v : EReal)) univ (3 * δ) ⊆
        metricThickening dist C η := by
      intro v hv
      rw [mem_deltaArgmin_liftedSquaredSeminorm_iff, h𝔭_eval] at hv
      have ha_le : a * (Metric.infDist v (subspaceL2 X₁)) ^ 2 ≤ 3 * δ := by
        nlinarith [sq_nonneg ‖v‖]
      have hb_le : b * ‖v‖ ^ 2 ≤ 3 * δ := by
        nlinarith [sq_nonneg (Metric.infDist v (subspaceL2 X₁))]
      have hdist_le_η : Metric.infDist v (subspaceL2 X₁) ≤ η := by
        have hsq : (Metric.infDist v (subspaceL2 X₁)) ^ 2 ≤ 3 * δ / a :=
          (le_div_iff₀' ha).mpr ha_le
        exact Real.le_sqrt_of_sq_le hsq
      have hv_norm : ‖v‖ ≤ r₀ := by
        have hsq : ‖v‖ ^ 2 ≤ 3 * δ / b := (le_div_iff₀' hb).mpr hb_le
        exact Real.le_sqrt_of_sq_le hsq
      obtain ⟨w₀, hw₀_sub, hw₀_dist⟩ := exists_nearest_subspaceL2 X₁ v
      have hvw₀_le : dist v w₀ ≤ r₀ := by
        calc dist v w₀ = Metric.infDist v (subspaceL2 X₁) := hw₀_dist
          _ ≤ dist v 0 := Metric.infDist_le_dist_of_mem (zero_mem_subspaceL2 X₁)
          _ = ‖v‖ := dist_zero_right v
          _ ≤ r₀ := hv_norm
      have hw₀_ball : w₀ ∈ Metric.closedBall (0 : L2Unit X) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖w₀‖ = ‖v - (v - w₀)‖ := by simp
          _ ≤ ‖v‖ + ‖v - w₀‖ := norm_sub_le _ _
          _ = ‖v‖ + dist v w₀ := by rw [dist_eq_norm]
          _ ≤ r₀ + r₀ := add_le_add hv_norm hvw₀_le
          _ = R := by simp only [R]; ring
      refine ⟨w₀, ⟨hw₀_sub, hw₀_ball⟩, ?_⟩
      rwa [hw₀_dist]
    calc seqNoncompactness (tauTopology X) dist
          (deltaArgmin (fun v => (𝔭 v : EReal)) univ (3 * δ))
        ≤ ENNReal.ofReal η := seqNoncompactness_le hη_nonneg hC_compact hsub
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hη_lt

end PerturbationProperty

end Papers.arxiv_2606_09053
