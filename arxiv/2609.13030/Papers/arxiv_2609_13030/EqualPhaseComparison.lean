module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import Papers.arxiv_2609_13030.EqualPhase
public import Papers.arxiv_2609_13030.RadauExtrema

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Global Damping Comparison, Continuous Equal-Phase Monotonicity, and Extrema

Formalizes Sections 4.2–4.3 (`\ref{lem:q-local}`, `\ref{lem:q-comparison}`, `\ref{thm:equal-phase}`,
and `\ref{cor:extrema}`) of K. Castillo and P.-C. Hang, *Equal-Phase Monotonicity for Weighted
Jacobi--Radau Functions and Jacobi Lebesgue Constants* (`arXiv:2609.13030`).

## Main declarations and source correspondence

All declarations live in `namespace Papers.arxiv_2609_13030` and correspond to Section 4
(`\ref{sec:comparison}`) of `JacobiLebesgue.tex`:

* Local and global ordering of the normalised damping (`\ref{lem:q-local}`,
  `\ref{lem:q-comparison}`, `\eqref{eq:inverse-left-expansion}`--`\eqref{eq:q-comparison}`):
  `exists_delta_normDamping_succ_lt`, `normDamping_succ_lt`.
* Equal-phase amplitude comparison and interior extrema monotonicity (`\eqref{eq:R-definition}`,
  `\ref{thm:equal-phase}`, `\ref{cor:extrema}`): `equalPhaseAmp`, `equalPhaseAmp_def`,
  `equalPhaseAmp_zero`, `equalPhaseAmp_terminal`, `equalPhaseAmp_pos`, `equalPhaseComparison`,
  `radauExtremum_succ_gt`, `abs_jacobiRadau_radauExtremum_succ_gt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

section LocalDampingComparison

private lemma isBigO_pruferPhase_three_of_five {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun θ : ℝ ↦ pruferPhase β m θ - radauFreq β m / 2 * θ) =O[𝓝[>] 0] (fun θ ↦ θ ^ 3) :=
  isBigO_sub_of_taylor ((isBigO_pruferPhase_five hβ hm).trans (isBigO_pow_of_le (by norm_num)))
    ((isBigO_pow_of_le (n := 3) (k := 3) (le_refl 3)).const_mul_left
      (radauFreq β m * (radauFreq β m ^ 2 - 3 * β - 1) / 48) |>.congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)

private lemma exists_local_inv_bounds {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    ∃ s₁ : ℝ, 0 < s₁ ∧
      (∀ s ∈ Set.Ioo 0 s₁, pruferPhaseInv β m s ∈ Set.Ioo 0 (Real.pi / 2) ∧
        pruferPhase β m (pruferPhaseInv β m s) = s ∧
        radauFreq β m / 4 * pruferPhaseInv β m s ≤ s ∧
        s ≤ radauFreq β m * pruferPhaseInv β m s) ∧
      Tendsto (pruferPhaseInv β m) (𝓝[>] 0) (𝓝[>] 0) := by
  obtain ⟨η, s₀, hη_pos, hη_lt, hs₀_pos, hmono, hinv⟩ := exists_local_inv_pruferPhase hβ hm
  have hω : 0 < radauFreq β m := radauFreq_pos hβ hm
  have h3 := isBigO_pruferPhase_three_of_five hβ hm
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp h3
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
  let θ_cap : ℝ := min (min (η / 2) (δ₁ / 2)) (Real.sqrt (radauFreq β m / (4 * max C 1)))
  have hθ_cap_pos : 0 < θ_cap :=
    lt_min (lt_min (half_pos hη_pos) (half_pos hδ₁_pos)) (Real.sqrt_pos.mpr (by positivity))
  have hθ_cap_lt_η : θ_cap < η :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos))
  have hθ_cap_lt_δ₁ : θ_cap < δ₁ :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos))
  have hϕ_cap_pos : 0 < pruferPhase β m θ_cap := by
    simpa [pruferPhase_zero] using hmono ⟨le_rfl, hη_pos.le⟩ ⟨hθ_cap_pos.le, hθ_cap_lt_η.le⟩
      hθ_cap_pos
  let s₁ : ℝ := min s₀ (pruferPhase β m θ_cap)
  have hs₁_pos : 0 < s₁ := lt_min hs₀_pos hϕ_cap_pos
  have hInv_pos : ∀ s ∈ Set.Ioo 0 s₁, 0 < pruferPhaseInv β m s := by
    intro s hs
    have hs_s₀ : s ∈ Set.Ico 0 s₀ := ⟨hs.1.le, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hmem := (hinv s hs_s₀).1
    refine lt_of_le_of_ne hmem.1 fun heq ↦ ?_
    have h0 := (hinv s hs_s₀).2
    rw [← heq, pruferPhase_zero] at h0
    linarith [hs.1]
  have hInv_lt_cap : ∀ s ∈ Set.Ioo 0 s₁, pruferPhaseInv β m s < θ_cap := by
    intro s hs
    have hs_s₀ : s ∈ Set.Ico 0 s₀ := ⟨hs.1.le, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hmem := (hinv s hs_s₀).1
    by_contra hge
    push Not at hge
    have hle := hmono.monotoneOn ⟨hθ_cap_pos.le, hθ_cap_lt_η.le⟩ ⟨hmem.1, hmem.2.le⟩ hge
    rw [(hinv s hs_s₀).2] at hle
    linarith [hs.2, min_le_right s₀ (pruferPhase β m θ_cap)]
  have hmain : ∀ s ∈ Set.Ioo 0 s₁, pruferPhaseInv β m s ∈ Set.Ioo 0 (Real.pi / 2) ∧
      pruferPhase β m (pruferPhaseInv β m s) = s ∧
      radauFreq β m / 4 * pruferPhaseInv β m s ≤ s ∧
      s ≤ radauFreq β m * pruferPhaseInv β m s := by
    intro s hs
    have hs_s₀ : s ∈ Set.Ico 0 s₀ := ⟨hs.1.le, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hθ_pos : 0 < pruferPhaseInv β m s := hInv_pos s hs
    have hθ_lt : pruferPhaseInv β m s < θ_cap := hInv_lt_cap s hs
    have hθ_lt_η : pruferPhaseInv β m s < η := lt_trans hθ_lt hθ_cap_lt_η
    have hθ_lt_δ₁ : pruferPhaseInv β m s < δ₁ := lt_trans hθ_lt hθ_cap_lt_δ₁
    have hrem := hδ₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; exact hθ_lt_δ₁) hθ_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hθ_pos 3), (hinv s hs_s₀).2]
      at hrem
    have hθ_sq : pruferPhaseInv β m s ^ 2 ≤ radauFreq β m / (4 * max C 1) := by
      have h1 : pruferPhaseInv β m s ≤ Real.sqrt (radauFreq β m / (4 * max C 1)) :=
        le_trans hθ_lt.le (min_le_right _ _)
      have h2 := pow_le_pow_left₀ hθ_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hC_le : C ≤ max C 1 := le_max_left C 1
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hCθ3 : C * pruferPhaseInv β m s ^ 3 ≤ radauFreq β m / 4 * pruferPhaseInv β m s := by
      have h1 : C * pruferPhaseInv β m s ^ 2 ≤ max C 1 * (radauFreq β m / (4 * max C 1)) :=
        mul_le_mul hC_le hθ_sq (sq_nonneg _) hmax_pos.le
      have h2 : max C 1 * (radauFreq β m / (4 * max C 1)) = radauFreq β m / 4 := by
        field_simp [hmax_pos.ne']
      calc C * pruferPhaseInv β m s ^ 3
          = (C * pruferPhaseInv β m s ^ 2) * pruferPhaseInv β m s := by ring
        _ ≤ (radauFreq β m / 4) * pruferPhaseInv β m s :=
            mul_le_mul_of_nonneg_right (h2 ▸ h1) hθ_pos.le
    have habs_neg := neg_abs_le (s - radauFreq β m / 2 * pruferPhaseInv β m s)
    have habs_pos := le_abs_self (s - radauFreq β m / 2 * pruferPhaseInv β m s)
    have hωθ_pos : 0 < radauFreq β m * pruferPhaseInv β m s := mul_pos hω hθ_pos
    refine ⟨⟨hθ_pos, lt_trans hθ_lt_η hη_lt⟩, (hinv s hs_s₀).2, by linarith, by linarith⟩
  have htend : Tendsto (pruferPhaseInv β m) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      let θ_ε : ℝ := min (θ_cap / 2) (ε / 2)
      have hθε_pos : 0 < θ_ε := lt_min (half_pos hθ_cap_pos) (half_pos hε)
      have hθε_lt_η : θ_ε < η := lt_trans (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hθ_cap_pos)) hθ_cap_lt_η
      have hϕ_ε_pos : 0 < pruferPhase β m θ_ε := by
        simpa [pruferPhase_zero] using hmono ⟨le_rfl, hη_pos.le⟩ ⟨hθε_pos.le, hθε_lt_η.le⟩
          hθε_pos
      filter_upwards [Ioo_mem_nhdsGT (lt_min hs₁_pos hϕ_ε_pos)] with s hs
      have hs₁ : s ∈ Set.Ioo 0 s₁ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have hpos := (hmain s hs₁).1.1
      have hlt_ε : pruferPhaseInv β m s < θ_ε := by
        have hs_s₀ : s ∈ Set.Ico 0 s₀ := ⟨hs.1.le, lt_of_lt_of_le hs₁.2 (min_le_left _ _)⟩
        by_contra hge
        push Not at hge
        have hle := hmono.monotoneOn ⟨hθε_pos.le, hθε_lt_η.le⟩
          ⟨(hinv s hs_s₀).1.1, (hinv s hs_s₀).1.2.le⟩ hge
        rw [(hinv s hs_s₀).2] at hle
        linarith [hs.2, min_le_right s₁ (pruferPhase β m θ_ε)]
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact lt_of_lt_of_le hlt_ε (le_trans (min_le_right _ _) (half_lt_self hε).le)
    · filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
      exact (hmain s hs).1.1
  exact ⟨s₁, hs₁_pos, hmain, htend⟩

private lemma isBigO_pruferPhaseInv_id {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    pruferPhaseInv β m =O[𝓝[>] 0] (fun s : ℝ ↦ s) := by
  obtain ⟨s₁, hs₁_pos, hmain, _⟩ := exists_local_inv_bounds hβ hm
  have hω : 0 < radauFreq β m := radauFreq_pos hβ hm
  refine isBigO_iff.mpr ⟨4 / radauFreq β m, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
  obtain ⟨hθ_mem, _, hbound, _⟩ := hmain s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hθ_mem.1, abs_of_pos hs.1]
  have hmul : pruferPhaseInv β m s ≤ 4 / radauFreq β m * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hω]
    linarith
  exact hmul

private lemma isBigO_inv_pruferPhaseInv {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ (pruferPhaseInv β m s)⁻¹) =O[𝓝[>] 0] (fun s : ℝ ↦ s⁻¹) := by
  obtain ⟨s₁, hs₁_pos, hmain, _⟩ := exists_local_inv_bounds hβ hm
  have hω : 0 < radauFreq β m := radauFreq_pos hβ hm
  refine isBigO_iff.mpr ⟨radauFreq β m, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
  obtain ⟨hθ_mem, _, _, hlow⟩ := hmain s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ_mem.1),
    abs_of_pos (inv_pos.mpr hs.1),
    inv_le_comm₀ hθ_mem.1 (mul_pos hω (inv_pos.mpr hs.1))]
  have heq : (radauFreq β m * s⁻¹)⁻¹ = (radauFreq β m)⁻¹ * s := by
    field_simp [hω.ne', hs.1.ne']
  have hmul : (radauFreq β m)⁻¹ * s ≤ pruferPhaseInv β m s := by
    rw [inv_mul_eq_div, div_le_iff₀ hω]
    linarith
  linarith

private lemma isBigO_pruferPhaseInv_three {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ pruferPhaseInv β m s - 2 / radauFreq β m * s) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ 3) := by
  obtain ⟨s₁, hs₁_pos, hmain, htend⟩ := exists_local_inv_bounds hβ hm
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
  have hcomp := ((isBigO_pruferPhase_three_of_five hβ hm).comp_tendsto htend).trans
    ((isBigO_pruferPhaseInv_id hβ hm).pow 3)
  refine (hcomp.const_mul_left (-2 / radauFreq β m)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
  dsimp only [Function.comp_def]
  rw [(hmain s hs).2.1]
  field_simp [hω]; ring

private lemma isBigO_pruferPhaseInv_five {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ pruferPhaseInv β m s -
        (2 / radauFreq β m * s -
          (radauFreq β m ^ 2 - 3 * β - 1) / (3 * radauFreq β m ^ 3) * s ^ 3))
      =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ 5) := by
  obtain ⟨s₁, hs₁_pos, hmain, htend⟩ := exists_local_inv_bounds hβ hm
  let ω := radauFreq β m
  have hω : ω ≠ 0 := (radauFreq_pos hβ hm).ne'
  let a₁ : ℝ := ω / 2
  let a₃ : ℝ := ω * (ω ^ 2 - 3 * β - 1) / 48
  let b₁ : ℝ := 2 / ω
  let b₃ : ℝ := -(ω ^ 2 - 3 * β - 1) / (3 * ω ^ 3)
  have hϕ5 := ((isBigO_pruferPhase_five hβ hm).comp_tendsto htend).trans
    ((isBigO_pruferPhaseInv_id hβ hm).pow 5)
  have hθ_id := isBigO_pruferPhaseInv_id hβ hm
  have hθ3 := isBigO_pruferPhaseInv_three hβ hm
  have hb1 : (fun s : ℝ ↦ b₁ * s) =O[𝓝[>] 0] (fun s ↦ s) :=
    (isBigO_refl (fun s : ℝ ↦ s) (𝓝[>] 0)).const_mul_left b₁
  have hquad : (fun s : ℝ ↦ pruferPhaseInv β m s ^ 2 + pruferPhaseInv β m s * (b₁ * s) +
      (b₁ * s) ^ 2) =O[𝓝[>] 0] (fun s ↦ s ^ 2) :=
    ((hθ_id.pow 2).add ((hθ_id.mul hb1).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by ring))).add (hb1.pow 2)
  have hcube : (fun s : ℝ ↦ pruferPhaseInv β m s ^ 3 - b₁ ^ 3 * s ^ 3)
      =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
    refine (hθ3.mul hquad).congr' ?_ ?_
    · filter_upwards with s; dsimp only [b₁, ω]; ring
    · filter_upwards with s; ring
  have hcomb : (fun s : ℝ ↦
      (pruferPhase β m (pruferPhaseInv β m s) -
          (a₁ * pruferPhaseInv β m s + a₃ * pruferPhaseInv β m s ^ 3)) +
        a₃ * (pruferPhaseInv β m s ^ 3 - b₁ ^ 3 * s ^ 3))
      =O[𝓝[>] 0] (fun s ↦ s ^ 5) :=
    hϕ5.add (hcube.const_mul_left a₃)
  refine (hcomb.const_mul_left (-b₁)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
  rw [(hmain s hs).2.1]
  have hω' : radauFreq β m ≠ 0 := hω
  dsimp only [a₁, a₃, b₁, b₃, ω]
  field_simp [hω']; ring

private lemma isBigO_pruferPhaseInv_boundary_seven {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s -
        (2 / radauFreq (-1 / 3) m * s - s ^ 3 / (3 * radauFreq (-1 / 3) m) +
          (1 / (10 * radauFreq (-1 / 3) m) + 4 / (135 * radauFreq (-1 / 3) m ^ 5)) * s ^ 5))
      =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ 7) := by
  have hβ : (-1 : ℝ) < -1 / 3 := by norm_num
  obtain ⟨s₁, hs₁_pos, hmain, htend⟩ := exists_local_inv_bounds hβ hm
  let ω := radauFreq (-1 / 3) m
  have hω : ω ≠ 0 := (radauFreq_pos hβ hm).ne'
  have hω' : radauFreq (-1 / 3) m ≠ 0 := hω
  let a₁ : ℝ := ω / 2
  let a₃ : ℝ := ω ^ 3 / 48
  let a₅ : ℝ := ω ^ 5 / 960 - ω / 2160
  let b₁ : ℝ := 2 / ω
  let b₃ : ℝ := -1 / (3 * ω)
  let b₅ : ℝ := 1 / (10 * ω) + 4 / (135 * ω ^ 5)
  have hϕ7 := ((isBigO_pruferPhase_boundary_seven hm).comp_tendsto htend).trans
    ((isBigO_pruferPhaseInv_id hβ hm).pow 7)
  have hθ_id := isBigO_pruferPhaseInv_id hβ hm
  have hθ3 := isBigO_pruferPhaseInv_three hβ hm
  have hθ5 : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s - (b₁ * s + b₃ * s ^ 3))
      =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
    refine (isBigO_pruferPhaseInv_five hβ hm).congr_left fun s ↦ ?_
    change pruferPhaseInv (-1 / 3) m s - (2 / ω * s - (ω ^ 2 - 3 * (-1 / 3) - 1) /
      (3 * ω ^ 3) * s ^ 3) = pruferPhaseInv (-1 / 3) m s - (b₁ * s + b₃ * s ^ 3)
    dsimp only [b₁, b₃]
    field_simp [hω]; ring
  have hb_id : (fun s : ℝ ↦ b₁ * s) =O[𝓝[>] 0] (fun s ↦ s) :=
    (isBigO_refl (fun s : ℝ ↦ s) (𝓝[>] 0)).const_mul_left b₁
  have hP3_id : (fun s : ℝ ↦ b₁ * s + b₃ * s ^ 3) =O[𝓝[>] 0] (fun s ↦ s) :=
    hb_id.add (((isBigO_pow_of_le (n := 1) (k := 3) (by norm_num)).const_mul_left b₃).congr'
      (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by ring))
  have hquad : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s ^ 2 +
      pruferPhaseInv (-1 / 3) m s * (b₁ * s + b₃ * s ^ 3) + (b₁ * s + b₃ * s ^ 3) ^ 2)
      =O[𝓝[>] 0] (fun s ↦ s ^ 2) :=
    ((hθ_id.pow 2).add ((hθ_id.mul hP3_id).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by ring))).add (hP3_id.pow 2)
  have hcube_P : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s ^ 3 - (b₁ * s + b₃ * s ^ 3) ^ 3)
      =O[𝓝[>] 0] (fun s ↦ s ^ 7) := by
    refine (hθ5.mul hquad).congr' ?_ ?_
    · filter_upwards with s; ring
    · filter_upwards with s; ring
  have hcube_poly : (fun s : ℝ ↦ (b₁ * s + b₃ * s ^ 3) ^ 3 -
      (b₁ ^ 3 * s ^ 3 + 3 * b₁ ^ 2 * b₃ * s ^ 5)) =O[𝓝[>] 0] (fun s ↦ s ^ 7) := by
    refine (isBigO_mul_pow_of_bounded 7 ⟨|3 * b₁ * b₃ ^ 2| + |b₃ ^ 3| + |0|,
      fun _ hs ↦ abs_poly4_le (3 * b₁ * b₃ ^ 2) (b₃ ^ 3) 0 hs⟩).congr' ?_ EventuallyEq.rfl
    filter_upwards with s; ring
  have hcube : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s ^ 3 -
      (b₁ ^ 3 * s ^ 3 + 3 * b₁ ^ 2 * b₃ * s ^ 5)) =O[𝓝[>] 0] (fun s ↦ s ^ 7) :=
    isBigO_sub_of_taylor hcube_P hcube_poly
  have h4 : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s ^ 4 +
      pruferPhaseInv (-1 / 3) m s ^ 3 * (b₁ * s) +
      pruferPhaseInv (-1 / 3) m s ^ 2 * (b₁ * s) ^ 2 +
      pruferPhaseInv (-1 / 3) m s * (b₁ * s) ^ 3 + (b₁ * s) ^ 4)
      =O[𝓝[>] 0] (fun s ↦ s ^ 4) :=
    ((((hθ_id.pow 4).add ((hθ_id.pow 3).mul hb_id |>.congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by ring))).add ((hθ_id.pow 2).mul (hb_id.pow 2) |>.congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring))).add
      (hθ_id.mul (hb_id.pow 3) |>.congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ by ring))).add (hb_id.pow 4)
  have hfifth : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s ^ 5 - b₁ ^ 5 * s ^ 5)
      =O[𝓝[>] 0] (fun s ↦ s ^ 7) := by
    refine (hθ3.mul h4).congr' ?_ ?_
    · filter_upwards with s; dsimp only [b₁, ω]; ring
    · filter_upwards with s; ring
  have hcomb := (hϕ7.add (hcube.const_mul_left a₃)).add (hfifth.const_mul_left a₅)
  refine (hcomb.const_mul_left (-b₁)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
  dsimp only [Function.comp_def]
  rw [(hmain s hs).2.1]
  dsimp only [a₁, a₃, a₅, b₁, b₃, b₅, ω]
  simp only [neg_div]
  have hW : radauFreq (-(1 / 3)) m ≠ 0 := by convert hω using 2; norm_num
  set W := radauFreq (-(1 / 3)) m
  field_simp [hW]; ring

/-- Small-phase expansion of the normalised damping coefficient `q_m(s)` to order `O(s^3)`
as `s → 0+` for `-1 < β` and `1 ≤ m`. -/
lemma isBigO_normDamping_three {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ normDamping β m s -
        (1 / (2 * s) + (1 / 12 + (3 * β + 1) / (4 * radauFreq β m ^ 2)) * s))
      =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ 3) := by
  obtain ⟨s₁, hs₁_pos, hmain, htend⟩ := exists_local_inv_bounds hβ hm
  let ω := radauFreq β m
  have hω : ω ≠ 0 := (radauFreq_pos hβ hm).ne'
  let b₁ : ℝ := 2 / ω
  let b₃ : ℝ := -(ω ^ 2 - 3 * β - 1) / (3 * ω ^ 3)
  let c₁ : ℝ := (ω ^ 2 - 3 * β - 1) / (12 * ω)
  have hθ_inv := isBigO_inv_pruferPhaseInv hβ hm
  have hθ5 := isBigO_pruferPhaseInv_five hβ hm
  have hQ_inv : (fun s : ℝ ↦ ω / (2 * s) + c₁ * s) =O[𝓝[>] 0] (fun s ↦ s⁻¹) := by
    refine isBigO_iff.mpr ⟨|ω| / 2 + |c₁|, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs.1)]
    have hs_le : s ≤ s⁻¹ := by
      have := (one_le_inv₀ hs.1).mpr hs.2.le
      linarith [hs.2]
    calc |ω / (2 * s) + c₁ * s|
        ≤ |ω / (2 * s)| + |c₁ * s| := abs_add_le _ _
      _ = |ω| / 2 * s⁻¹ + |c₁| * s := by
          rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hs.1, abs_mul,
            abs_of_pos hs.1]
          ring
      _ ≤ (|ω| / 2 + |c₁|) * s⁻¹ := by nlinarith [abs_nonneg c₁]
  have hprod1 : (fun x : ℝ ↦
      (pruferPhaseInv β m x -
        (2 / radauFreq β m * x -
          (radauFreq β m ^ 2 - 3 * β - 1) / (3 * radauFreq β m ^ 3) * x ^ 3)) *
        (ω / (2 * x) + c₁ * x)) =O[𝓝[>] 0] (fun s ↦ s ^ 4) := by
    refine (hθ5.mul hQ_inv).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    field_simp [hs']
  have hprod2 : (fun s : ℝ ↦ (b₁ * s + b₃ * s ^ 3) * (ω / (2 * s) + c₁ * s) - 1)
      =O[𝓝[>] 0] (fun s ↦ s ^ 4) := by
    refine ((isBigO_pow_of_le (n := 4) (k := 4) (le_refl 4)).const_mul_left (b₃ * c₁)).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    dsimp only [b₁, b₃, c₁]
    field_simp [hs', hω]; ring
  have h1_sub : (fun s : ℝ ↦ 1 - pruferPhaseInv β m s * (ω / (2 * s) + c₁ * s))
      =O[𝓝[>] 0] (fun s ↦ s ^ 4) := by
    refine ((hprod1.add hprod2).neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards with s; ring
  have hrecip : (fun s : ℝ ↦ (pruferPhaseInv β m s)⁻¹ - (ω / (2 * s) + c₁ * s))
      =O[𝓝[>] 0] (fun s ↦ s ^ 3) := by
    refine (hθ_inv.mul h1_sub).congr' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
      have hθ' : pruferPhaseInv β m s ≠ 0 := (hmain s hs).1.1.ne'
      field_simp [hθ']
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      field_simp [hs']
  have hH3 := ((isBigO_radauDamping_three β).comp_tendsto htend).trans
    ((isBigO_pruferPhaseInv_id hβ hm).pow 3)
  have hlin : (fun s : ℝ ↦ (3 * β + 1) / 6 * (pruferPhaseInv β m s - b₁ * s))
      =O[𝓝[>] 0] (fun s ↦ s ^ 3) :=
    (isBigO_pruferPhaseInv_three hβ hm).const_mul_left ((3 * β + 1) / 6)
  have htot := ((hH3.add hrecip).add hlin).const_mul_left (1 / ω)
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
  have hs' : s ≠ 0 := hs.1.ne'
  have hθ' : pruferPhaseInv β m s ≠ 0 := (hmain s hs).1.1.ne'
  dsimp only [Function.comp_def]
  rw [normDamping_def]
  change 1 / ω * ((radauDamping β (pruferPhaseInv β m s) -
      (1 / pruferPhaseInv β m s + (3 * β + 1) / 6 * pruferPhaseInv β m s)) +
      ((pruferPhaseInv β m s)⁻¹ - (ω / (2 * s) + c₁ * s)) +
      (3 * β + 1) / 6 * (pruferPhaseInv β m s - b₁ * s)) =
    radauDamping β (pruferPhaseInv β m s) / ω -
      (1 / (2 * s) + (1 / 12 + (3 * β + 1) / (4 * ω ^ 2)) * s)
  dsimp only [b₁, c₁]
  rw [one_div]
  field_simp [hs', hθ', hω]; ring

private lemma isBigO_normDamping_boundary_five {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ normDamping (-1 / 3) m s -
        (1 / (2 * s) + s / 12 + (-1 / 90 + 1 / (27 * radauFreq (-1 / 3) m ^ 4)) * s ^ 3))
      =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
  have hβ : (-1 : ℝ) < -1 / 3 := by norm_num
  obtain ⟨s₁, hs₁_pos, hmain, htend⟩ := exists_local_inv_bounds hβ hm
  let ω := radauFreq (-1 / 3) m
  have hω : ω ≠ 0 := (radauFreq_pos hβ hm).ne'
  let b₁ : ℝ := 2 / ω
  let b₃ : ℝ := -1 / (3 * ω)
  let b₅ : ℝ := 1 / (10 * ω) + 4 / (135 * ω ^ 5)
  let c₁ : ℝ := ω / 12
  let c₃ : ℝ := -ω / 90 - 1 / (135 * ω ^ 3)
  have hθ_inv := isBigO_inv_pruferPhaseInv hβ hm
  have hθ7 := isBigO_pruferPhaseInv_boundary_seven hm
  have hQ_inv : (fun s : ℝ ↦ ω / (2 * s) + c₁ * s + c₃ * s ^ 3) =O[𝓝[>] 0] (fun s ↦ s⁻¹) := by
    refine isBigO_iff.mpr ⟨|ω| / 2 + |c₁| + |c₃|, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs.1)]
    have hs_le : s ≤ s⁻¹ := by
      have := (one_le_inv₀ hs.1).mpr hs.2.le
      linarith [hs.2]
    have hs3_le : s ^ 3 ≤ s⁻¹ := le_trans (by nlinarith [hs.1, hs.2, sq_nonneg s]) hs_le
    calc |ω / (2 * s) + c₁ * s + c₃ * s ^ 3|
        ≤ |ω / (2 * s) + c₁ * s| + |c₃ * s ^ 3| := abs_add_le _ _
      _ ≤ |ω / (2 * s)| + |c₁ * s| + |c₃ * s ^ 3| := by linarith [abs_add_le (ω / (2 * s)) (c₁ * s)]
      _ = |ω| / 2 * s⁻¹ + |c₁| * s + |c₃| * s ^ 3 := by
          rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hs.1, abs_mul,
            abs_of_pos hs.1, abs_mul, abs_of_pos (pow_pos hs.1 3)]
          ring
      _ ≤ (|ω| / 2 + |c₁| + |c₃|) * s⁻¹ := by nlinarith [abs_nonneg c₁, abs_nonneg c₃]
  have hprod1 : (fun x : ℝ ↦
      (pruferPhaseInv (-1 / 3) m x -
        (2 / radauFreq (-1 / 3) m * x - x ^ 3 / (3 * radauFreq (-1 / 3) m) +
          (1 / (10 * radauFreq (-1 / 3) m) + 4 / (135 * radauFreq (-1 / 3) m ^ 5)) * x ^ 5)) *
        (ω / (2 * x) + c₁ * x + c₃ * x ^ 3)) =O[𝓝[>] 0] (fun s ↦ s ^ 6) := by
    refine (hθ7.mul hQ_inv).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    field_simp [hs']
  have hprod2 : (fun s : ℝ ↦
      (b₁ * s + b₃ * s ^ 3 + b₅ * s ^ 5) * (ω / (2 * s) + c₁ * s + c₃ * s ^ 3) - 1)
      =O[𝓝[>] 0] (fun s ↦ s ^ 6) := by
    refine (isBigO_mul_pow_of_bounded 6 ⟨|b₃ * c₃ + b₅ * c₁| + |b₅ * c₃| + |0|,
      fun _ hs ↦ abs_poly4_le (b₃ * c₃ + b₅ * c₁) (b₅ * c₃) 0 hs⟩).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    dsimp only [b₁, b₃, b₅, c₁, c₃]
    field_simp [hs', hω]; ring
  have h1_sub : (fun s : ℝ ↦
      1 - pruferPhaseInv (-1 / 3) m s * (ω / (2 * s) + c₁ * s + c₃ * s ^ 3))
      =O[𝓝[>] 0] (fun s ↦ s ^ 6) := by
    refine ((hprod1.add hprod2).neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards with s; ring
  have hrecip : (fun s : ℝ ↦
      (pruferPhaseInv (-1 / 3) m s)⁻¹ - (ω / (2 * s) + c₁ * s + c₃ * s ^ 3))
      =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
    refine (hθ_inv.mul h1_sub).congr' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
      have hθ' : pruferPhaseInv (-1 / 3) m s ≠ 0 := (hmain s hs).1.1.ne'
      set θ := pruferPhaseInv (-1 / 3) m s
      field_simp [hθ']
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      field_simp [hs']
  have hH5 := ((isBigO_radauDamping_five (-1 / 3)).comp_tendsto htend).trans
    ((isBigO_pruferPhaseInv_id hβ hm).pow 5)
  have hθ_id := isBigO_pruferPhaseInv_id hβ hm
  have hθ3 := isBigO_pruferPhaseInv_three hβ hm
  have hb_id : (fun s : ℝ ↦ b₁ * s) =O[𝓝[>] 0] (fun s ↦ s) :=
    (isBigO_refl (fun s : ℝ ↦ s) (𝓝[>] 0)).const_mul_left b₁
  have hquad : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s ^ 2 +
      pruferPhaseInv (-1 / 3) m s * (b₁ * s) + (b₁ * s) ^ 2) =O[𝓝[>] 0] (fun s ↦ s ^ 2) :=
    ((hθ_id.pow 2).add ((hθ_id.mul hb_id).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by ring))).add (hb_id.pow 2)
  have hcube : (fun s : ℝ ↦ pruferPhaseInv (-1 / 3) m s ^ 3 - b₁ ^ 3 * s ^ 3)
      =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
    refine (hθ3.mul hquad).congr' ?_ ?_
    · filter_upwards with s; dsimp only [b₁, ω]; ring
    · filter_upwards with s; ring
  have htot := ((hH5.add hrecip).add (hcube.const_mul_left (1 / 180))).const_mul_left (1 / ω)
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
  have hs' : s ≠ 0 := hs.1.ne'
  have hθ' : pruferPhaseInv (-1 / 3) m s ≠ 0 := (hmain s hs).1.1.ne'
  dsimp only [Function.comp_def]
  rw [normDamping_def]
  change 1 / ω * ((radauDamping (-1 / 3) (pruferPhaseInv (-1 / 3) m s) -
      (1 / pruferPhaseInv (-1 / 3) m s + (3 * (-1 / 3) + 1) / 6 * pruferPhaseInv (-1 / 3) m s +
        (15 * (-1 / 3) + 7) / 360 * pruferPhaseInv (-1 / 3) m s ^ 3)) +
      ((pruferPhaseInv (-1 / 3) m s)⁻¹ - (ω / (2 * s) + c₁ * s + c₃ * s ^ 3)) +
      1 / 180 * (pruferPhaseInv (-1 / 3) m s ^ 3 - b₁ ^ 3 * s ^ 3)) =
    radauDamping (-1 / 3) (pruferPhaseInv (-1 / 3) m s) / ω -
      (1 / (2 * s) + s / 12 + (-1 / 90 + 1 / (27 * ω ^ 4)) * s ^ 3)
  dsimp only [b₁, c₁, c₃]
  set θ := pruferPhaseInv (-1 / 3) m s
  rw [one_div]
  field_simp [hs', hθ', hω]; ring

/-- **Local ordering of the normalised damping coefficient** (`\ref{lem:q-local}`):
for `-1 / 3 ≤ β` and `1 ≤ m`, there exists `δ > 0` such that
`q_{m+1}(s) < q_m(s)` for all `s ∈ (0, δ)`. -/
theorem exists_delta_normDamping_succ_lt {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioo 0 δ, normDamping β (m + 1) s < normDamping β m s := by
  have hβ1 : -1 < β := by linarith
  have hω_pos : 0 < radauFreq β m := radauFreq_pos hβ1 hm
  have hω1_pos : 0 < radauFreq β (m + 1) := radauFreq_pos hβ1 (by omega)
  have hω_lt : radauFreq β m < radauFreq β (m + 1) := by
    have hsq : radauFreq β m ^ 2 < radauFreq β (m + 1) ^ 2 := by
      rw [radauFreq_sq hβ1 m, radauFreq_sq hβ1 (m + 1)]
      push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    nlinarith [radauFreq_def β m ▸ Real.sqrt_nonneg ((m : ℝ) * ((m : ℝ) + β)),
      radauFreq_def β (m + 1) ▸ Real.sqrt_nonneg (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + β))]
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · let c : ℝ := 1 / 27 * (1 / radauFreq (-1 / 3) m ^ 4 - 1 / radauFreq (-1 / 3) (m + 1) ^ 4)
    have hc_pos : 0 < c := by
      have hpow : radauFreq (-1 / 3) m ^ 4 < radauFreq (-1 / 3) (m + 1) ^ 4 :=
        pow_lt_pow_left₀ hω_lt hω_pos.le (by norm_num)
      have hdiv : 1 / radauFreq (-1 / 3) (m + 1) ^ 4 < 1 / radauFreq (-1 / 3) m ^ 4 :=
        one_div_lt_one_div_of_lt (pow_pos hω_pos 4) hpow
      dsimp only [c]; linarith
    have hdiff : (fun s : ℝ ↦ normDamping (-1 / 3) (m + 1) s - normDamping (-1 / 3) m s -
        (-c * s ^ 3)) =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
      refine ((isBigO_normDamping_boundary_five (by omega : 1 ≤ m + 1)).sub
        (isBigO_normDamping_boundary_five hm)).congr_left fun s ↦ ?_
      dsimp only [c]; ring
    obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hdiff
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
    let δ : ℝ := min (δ₀ / 2) (Real.sqrt (c / (2 * max C 1)))
    refine ⟨δ, lt_min (half_pos hδ₀_pos) (Real.sqrt_pos.mpr (by positivity)), fun s hs ↦ ?_⟩
    have hs_δ₀ : s < δ₀ :=
      lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (half_lt_self hδ₀_pos).le)
    have hrem := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs_δ₀) hs.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs.1 5)] at hrem
    have hs_sq : s ^ 2 ≤ c / (2 * max C 1) := by
      have h1 := pow_le_pow_left₀ hs.1.le (le_trans hs.2.le (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hCs5 : C * s ^ 5 ≤ c / 2 * s ^ 3 := by
      have h1 : C * s ^ 2 ≤ max C 1 * (c / (2 * max C 1)) :=
        mul_le_mul (le_max_left C 1) hs_sq (sq_nonneg s) hmax_pos.le
      have h2 : max C 1 * (c / (2 * max C 1)) = c / 2 := by field_simp [hmax_pos.ne']
      calc C * s ^ 5 = (C * s ^ 2) * s ^ 3 := by ring
        _ ≤ (c / 2) * s ^ 3 := mul_le_mul_of_nonneg_right (h2 ▸ h1) (pow_nonneg hs.1.le 3)
    have habs :=
      le_abs_self (normDamping (-1 / 3) (m + 1) s - normDamping (-1 / 3) m s - -c * s ^ 3)
    have hs3_pos : 0 < s ^ 3 := pow_pos hs.1 3
    have hc_s3 : c / 2 * s ^ 3 < c * s ^ 3 := by nlinarith
    linarith
  · let c : ℝ := (3 * β + 1) / 4 * (1 / radauFreq β m ^ 2 - 1 / radauFreq β (m + 1) ^ 2)
    have hc_pos : 0 < c := by
      have h3β : 0 < 3 * β + 1 := by linarith
      have hpow : radauFreq β m ^ 2 < radauFreq β (m + 1) ^ 2 :=
        pow_lt_pow_left₀ hω_lt hω_pos.le (by norm_num)
      have hdiv : 1 / radauFreq β (m + 1) ^ 2 < 1 / radauFreq β m ^ 2 :=
        one_div_lt_one_div_of_lt (pow_pos hω_pos 2) hpow
      exact mul_pos (by positivity) (sub_pos.mpr hdiv)
    have hdiff : (fun s : ℝ ↦ normDamping β (m + 1) s - normDamping β m s - (-c * s))
        =O[𝓝[>] 0] (fun s ↦ s ^ 3) := by
      refine ((isBigO_normDamping_three hβ1 (by omega : 1 ≤ m + 1)).sub
        (isBigO_normDamping_three hβ1 hm)).congr_left fun s ↦ ?_
      dsimp only [c]; ring
    obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hdiff
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
    let δ : ℝ := min (δ₀ / 2) (Real.sqrt (c / (2 * max C 1)))
    refine ⟨δ, lt_min (half_pos hδ₀_pos) (Real.sqrt_pos.mpr (by positivity)), fun s hs ↦ ?_⟩
    have hs_δ₀ : s < δ₀ :=
      lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (half_lt_self hδ₀_pos).le)
    have hrem := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs_δ₀) hs.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs.1 3)] at hrem
    have hs_sq : s ^ 2 ≤ c / (2 * max C 1) := by
      have h1 := pow_le_pow_left₀ hs.1.le (le_trans hs.2.le (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hCs3 : C * s ^ 3 ≤ c / 2 * s := by
      have h1 : C * s ^ 2 ≤ max C 1 * (c / (2 * max C 1)) :=
        mul_le_mul (le_max_left C 1) hs_sq (sq_nonneg s) hmax_pos.le
      have h2 : max C 1 * (c / (2 * max C 1)) = c / 2 := by field_simp [hmax_pos.ne']
      calc C * s ^ 3 = (C * s ^ 2) * s := by ring
        _ ≤ (c / 2) * s := mul_le_mul_of_nonneg_right (h2 ▸ h1) hs.1.le
    have habs := le_abs_self (normDamping β (m + 1) s - normDamping β m s - -c * s)
    have hc_s : c / 2 * s < c * s := by nlinarith [hs.1]
    linarith

end LocalDampingComparison

section GlobalDampingComparison

private def dampingLogRatio (β θ : ℝ) : ℝ :=
  -(deriv (radauDamping β) θ) / radauDamping β θ ^ 2

private lemma hasDerivAt_radauDamping {β θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (radauDamping β)
      ((β * Real.sin θ ^ 2 - (β + 1 - β * Real.cos θ) * Real.cos θ) / Real.sin θ ^ 2) θ := by
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ β + 1 - β * Real.cos x) (β * Real.sin θ) θ := by
    refine (((Real.hasDerivAt_cos θ).const_mul β).const_sub (β + 1)).congr_deriv ?_
    ring
  refine (hnum.div (Real.hasDerivAt_sin θ) hsin_ne).congr_deriv ?_
  ring

private lemma radauDamping_half_angle {β θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    radauDamping β θ =
      (1 + (2 * β + 1) * Real.tan (θ / 2) ^ 2) / (2 * Real.tan (θ / 2)) := by
  have hθ_half : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hcos_half_ne : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ_half).ne'
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hcos_eq : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := congrArg Real.cos (by ring)
    rw [h1, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ / 2)
  rw [radauDamping_def, hsin_eq, hcos_eq, Real.tan_eq_sin_div_cos]
  field_simp [hsin_ne, hcos_half_ne, hsin_half_pos.ne']
  linear_combination -(β + 1) * hsc

private lemma dampingLogRatio_half_angle {β θ : ℝ} (hβ : -1 / 3 ≤ β)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    dampingLogRatio β θ =
      ((1 - (2 * β + 1) * Real.tan (θ / 2) ^ 2) * (1 + Real.tan (θ / 2) ^ 2)) /
        (1 + (2 * β + 1) * Real.tan (θ / 2) ^ 2) ^ 2 := by
  have hθ_half : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hcos_half_ne : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo hθ_half).ne'
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hH_pos : 0 < radauDamping β θ := radauDamping_pos (by linarith) hθ
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hcos_eq : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := congrArg Real.cos (by ring)
    rw [h1, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ / 2)
  have htan : Real.tan (θ / 2) = Real.sin (θ / 2) / Real.cos (θ / 2) :=
    Real.tan_eq_sin_div_cos (θ / 2)
  have h1a : 1 + (2 * β + 1) * Real.tan (θ / 2) ^ 2 ≠ 0 := by
    have : 0 ≤ (2 * β + 1) * Real.tan (θ / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hnum_eq : β * Real.sin θ ^ 2 - (β + 1 - β * Real.cos θ) * Real.cos θ =
      (2 * β + 1) * Real.sin (θ / 2) ^ 4 +
        2 * β * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 - Real.cos (θ / 2) ^ 4 := by
    rw [hsin_eq, hcos_eq]
    linear_combination (β + 1) * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) * hsc
  dsimp only [dampingLogRatio]
  rw [(hasDerivAt_radauDamping (β := β) hθ).deriv, hnum_eq, radauDamping_half_angle hθ,
    hsin_eq, htan]
  field_simp [hsin_ne, hH_pos.ne', hcos_half_ne, hsin_half_pos.ne', h1a]; ring

private lemma dampingLogRatio_gt_of_lt_of_damping_gt {β θ₁ θ₂ : ℝ} (hβ : -1 / 3 ≤ β)
    (hθ₁ : θ₁ ∈ Set.Ioo 0 Real.pi) (hθ₂ : θ₂ ∈ Set.Ioo 0 Real.pi)
    (hlt : θ₁ < θ₂) (hH : radauDamping β θ₂ < radauDamping β θ₁) :
    dampingLogRatio β θ₂ < dampingLogRatio β θ₁ := by
  let a : ℝ := 2 * β + 1
  have ha : 1 / 3 ≤ a := by dsimp only [a]; linarith
  have ha_pos : 0 < a := by linarith
  let t₁ : ℝ := Real.tan (θ₁ / 2)
  let t₂ : ℝ := Real.tan (θ₂ / 2)
  have ht₁_pos : 0 < t₁ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ₁.1) (by linarith [hθ₁.2])
  have ht₂_pos : 0 < t₂ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ₂.1) (by linarith [hθ₂.2])
  have ht_lt : t₁ < t₂ :=
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (half_pos hθ₁.1).le (by linarith [hθ₂.2])
      (by linarith)
  rw [radauDamping_half_angle hθ₁, radauDamping_half_angle hθ₂] at hH
  dsimp only [a] at ha ha_pos
  change (1 + a * t₂ ^ 2) / (2 * t₂) < (1 + a * t₁ ^ 2) / (2 * t₁) at hH
  have hH_diff : (1 + a * t₁ ^ 2) / (2 * t₁) - (1 + a * t₂ ^ 2) / (2 * t₂) =
      (t₂ - t₁) * (1 - a * t₁ * t₂) / (2 * t₁ * t₂) := by
    field_simp [ht₁_pos.ne', ht₂_pos.ne']; ring
  have h1a_prod : 0 < 1 - a * t₁ * t₂ := by
    rw [← sub_pos] at hH
    rw [hH_diff, div_pos_iff_of_pos_right (by positivity)] at hH
    exact pos_of_mul_pos_right hH (sub_pos.mpr ht_lt).le
  rw [dampingLogRatio_half_angle hβ hθ₁, dampingLogRatio_half_angle hβ hθ₂]
  change (1 - a * t₂ ^ 2) * (1 + t₂ ^ 2) / (1 + a * t₂ ^ 2) ^ 2 <
    (1 - a * t₁ ^ 2) * (1 + t₁ ^ 2) / (1 + a * t₁ ^ 2) ^ 2
  have hd₁ : 0 < 1 + a * t₁ ^ 2 := by positivity
  have hd₂ : 0 < 1 + a * t₂ ^ 2 := by positivity
  rw [div_lt_div_iff₀ (sq_pos_of_pos hd₂) (sq_pos_of_pos hd₁)]
  have hdiff_num : (1 - a * t₁ ^ 2) * (1 + t₁ ^ 2) * (1 + a * t₂ ^ 2) ^ 2 -
      (1 - a * t₂ ^ 2) * (1 + t₂ ^ 2) * (1 + a * t₁ ^ 2) ^ 2 =
      (t₂ - t₁) * (t₁ + t₂) *
        ((3 * a - 1) + a * (a + 1) * (t₁ ^ 2 + t₂ ^ 2) +
          a ^ 2 * (3 - a) * (t₁ * t₂) ^ 2) := by
    ring
  rw [← sub_pos, hdiff_num]
  have hbracket : 0 < (3 * a - 1) + a * (a + 1) * (t₁ ^ 2 + t₂ ^ 2) +
      a ^ 2 * (3 - a) * (t₁ * t₂) ^ 2 := by
    have h1 : 0 ≤ 3 * a - 1 := by linarith
    have h2 : 0 < a * (a + 1) * (t₁ ^ 2 + t₂ ^ 2) := by positivity
    rcases le_or_gt a 3 with ha3 | ha3
    · have h3 : 0 ≤ a ^ 2 * (3 - a) * (t₁ * t₂) ^ 2 := by positivity
      linarith
    · have hat_pos : 0 < a * (t₁ * t₂) := by positivity
      have hat_lt : a * (t₁ * t₂) < 1 := by linarith
      have hsq_lt : a ^ 2 * (t₁ * t₂) ^ 2 < a * (t₁ * t₂) := by
        have hmul := mul_lt_mul_of_pos_left hat_lt hat_pos
        nlinarith [show a ^ 2 * (t₁ * t₂) ^ 2 = a * (t₁ * t₂) * (a * (t₁ * t₂)) by ring]
      have hneg : 3 - a < 0 := by linarith
      have h3 : (3 - a) * (a * (t₁ * t₂)) < a ^ 2 * (3 - a) * (t₁ * t₂) ^ 2 := by
        have := mul_lt_mul_of_neg_left hsq_lt hneg
        linarith [show a ^ 2 * (3 - a) * (t₁ * t₂) ^ 2 = (3 - a) * (a ^ 2 * (t₁ * t₂) ^ 2) by ring]
      have h2_ge : 2 * (a * (a + 1)) * (t₁ * t₂) ≤ a * (a + 1) * (t₁ ^ 2 + t₂ ^ 2) := by
        have : 0 ≤ a * (a + 1) * (t₁ - t₂) ^ 2 := by positivity
        linarith [show a * (a + 1) * (t₁ ^ 2 + t₂ ^ 2) - 2 * (a * (a + 1)) * (t₁ * t₂) =
          a * (a + 1) * (t₁ - t₂) ^ 2 by ring]
      have hpos_comb : 0 < (2 * (a * (a + 1)) + (3 - a) * a) * (t₁ * t₂) := by
        have : 0 < 2 * (a * (a + 1)) + (3 - a) * a := by nlinarith
        exact mul_pos this (mul_pos ht₁_pos ht₂_pos)
      linarith [show (2 * (a * (a + 1)) + (3 - a) * a) * (t₁ * t₂) =
        2 * (a * (a + 1)) * (t₁ * t₂) + (3 - a) * (a * (t₁ * t₂)) by ring]
  exact mul_pos (mul_pos (sub_pos.mpr ht_lt) (by positivity)) hbracket

private lemma pruferPhaseInv_mem_Ioo {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hmem, heq⟩ := pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs)
  exact ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ by rw [← h0, pruferPhase_zero] at heq; linarith [hs.1],
    lt_of_le_of_ne hmem.2 fun hpi ↦ by rw [hpi, pruferPhase_pi] at heq; linarith [hs.2]⟩

private lemma hasDerivAt_normDamping {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    HasDerivAt (normDamping β m)
      (-(dampingLogRatio β (pruferPhaseInv β m s) * normDamping β m s ^ 2) /
        phaseSpeedFactor β m s) s := by
  have hθ : pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi :=
    pruferPhaseInv_mem_Ioo hβ hm hs
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos (by linarith) hm).ne'
  have hH : radauDamping β (pruferPhaseInv β m s) ≠ 0 :=
    (radauDamping_pos (by linarith) hθ).ne'
  have hD : phaseSpeedFactor β m s ≠ 0 := (phaseSpeedFactor_pos hβ hm hs).ne'
  have hcomp :=
    (hasDerivAt_radauDamping (β := β) hθ).comp s (hasDerivAt_pruferPhaseInv_eq hβ hm hs)
  have hdiv := hcomp.div_const (radauFreq β m)
  refine hdiv.congr_deriv ?_
  dsimp only [Function.comp_def, dampingLogRatio]
  rw [normDamping_def, (hasDerivAt_radauDamping (β := β) hθ).deriv]
  field_simp [hω, hH, hD]

private lemma deriv_le_zero_of_pos_left' {f : ℝ → ℝ} {a s₀ c : ℝ} (ha : a < s₀)
    (hf : HasDerivAt f c s₀) (hf0 : f s₀ = 0) (hpos : ∀ x ∈ Set.Ico a s₀, 0 < f x) : c ≤ 0 := by
  refine le_of_tendsto_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt (Set.mem_Iio.mp hx))) tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with x hx
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos x ⟨hx.1.le, hx.2⟩).le (sub_nonpos.mpr hx.2.le)

/-- **Global ordering of the normalised damping coefficient** (`\ref{lem:q-comparison}`,
`\eqref{eq:q-comparison}`): for `-1 / 3 ≤ β`, `1 ≤ m`, and `s ∈ (0, S_m)`,
`q_{m+1}(s) < q_m(s)`. -/
theorem normDamping_succ_lt {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    normDamping β (m + 1) s < normDamping β m s := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_delta_normDamping_succ_lt hβ hm
  let δ : ℝ := min (δ₀ / 2) (s / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hs.1)
  have hδ_lt_s : δ < s := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs.1)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hSm_lt : pruferTerminalPhase m < pruferTerminalPhase (m + 1) := by
    rw [pruferTerminalPhase_def, pruferTerminalPhase_def]
    push_cast; nlinarith [Real.pi_pos]
  let f : ℝ → ℝ := fun u ↦ normDamping β m u - normDamping β (m + 1) u
  have hf_cont : ContinuousOn f (Set.Icc δ s) := by
    have h1 : ContinuousOn (pruferPhaseInv β m) (Set.Icc δ s) :=
      (continuousOn_pruferPhaseInv hβ hm).mono fun u hu ↦
        ⟨le_trans hδ_pos.le hu.1, le_trans hu.2 hs.2.le⟩
    have h2 : ContinuousOn (pruferPhaseInv β (m + 1)) (Set.Icc δ s) :=
      (continuousOn_pruferPhaseInv hβ (by omega : 1 ≤ m + 1)).mono fun u hu ↦
        ⟨le_trans hδ_pos.le hu.1, le_trans hu.2 (le_trans hs.2.le hSm_lt.le)⟩
    have hH1 : ContinuousOn (fun u ↦ radauDamping β (pruferPhaseInv β m u)) (Set.Icc δ s) :=
      ContinuousOn.comp (fun θ hθ ↦
        (hasDerivAt_radauDamping hθ).continuousAt.continuousWithinAt) h1 fun u hu ↦
        pruferPhaseInv_mem_Ioo hβ hm ⟨lt_of_lt_of_le hδ_pos hu.1,
          lt_of_le_of_lt hu.2 hs.2⟩
    have hH2 : ContinuousOn (fun u ↦ radauDamping β (pruferPhaseInv β (m + 1) u)) (Set.Icc δ s) :=
      ContinuousOn.comp (fun θ hθ ↦
        (hasDerivAt_radauDamping hθ).continuousAt.continuousWithinAt) h2 fun u hu ↦
        pruferPhaseInv_mem_Ioo hβ (by omega : 1 ≤ m + 1) ⟨lt_of_lt_of_le hδ_pos hu.1,
          lt_of_le_of_lt hu.2 (lt_trans hs.2 hSm_lt)⟩
    exact (hH1.div_const _).sub (hH2.div_const _)
  by_contra hle
  push Not at hle
  have hf_le : f s ≤ 0 := sub_nonpos.mpr hle
  have hfδ_pos : 0 < f δ := sub_pos.mpr (hδ₀ δ ⟨hδ_pos, hδ_lt_δ₀⟩)
  let Z : Set ℝ := Set.Icc δ s ∩ f ⁻¹' {0}
  obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hδ_lt_s.le hf_cont ⟨hf_le, hfδ_pos.le⟩
  have hZ_bdd : BddBelow Z := ⟨δ, fun _ hz ↦ hz.1.1⟩
  have hs₀_mem : sInf Z ∈ Z :=
    (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
      ⟨c, hc_mem, hc0⟩ hZ_bdd
  set s₀ := sInf Z
  have hδ_lt_s₀ : δ < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun heq ↦ by
    have h0 : f s₀ = 0 := hs₀_mem.2
    rw [← heq] at h0
    linarith
  have hs₀_Ioo : s₀ ∈ Set.Ioo 0 (pruferTerminalPhase m) :=
    ⟨lt_trans hδ_pos hδ_lt_s₀, lt_of_le_of_lt hs₀_mem.1.2 hs.2⟩
  have hs₀_Ioo1 : s₀ ∈ Set.Ioo 0 (pruferTerminalPhase (m + 1)) :=
    ⟨hs₀_Ioo.1, lt_trans hs₀_Ioo.2 hSm_lt⟩
  have hq_eq : normDamping β m s₀ = normDamping β (m + 1) s₀ :=
    sub_eq_zero.mp hs₀_mem.2
  have hD_eq : phaseSpeedFactor β m s₀ = phaseSpeedFactor β (m + 1) s₀ := by
    simp only [phaseSpeedFactor_def, hq_eq]
  have hpos_left : ∀ u ∈ Set.Ico δ s₀, 0 < f u := by
    intro u hu
    by_contra hu_le
    push Not at hu_le
    obtain ⟨e, he_mem, he0⟩ := intermediate_value_Icc' hu.1
      (hf_cont.mono fun _ hz ↦ ⟨hz.1, le_trans hz.2 (le_trans hu.2.le hs₀_mem.1.2)⟩)
      ⟨hu_le, hfδ_pos.le⟩
    linarith [csInf_le hZ_bdd (⟨⟨he_mem.1, le_trans he_mem.2 (le_trans hu.2.le hs₀_mem.1.2)⟩,
      he0⟩ : e ∈ Z), he_mem.2, hu.2]
  have hf_deriv := (hasDerivAt_normDamping hβ hm hs₀_Ioo).sub
    (hasDerivAt_normDamping hβ (by omega : 1 ≤ m + 1) hs₀_Ioo1)
  have hc_le := deriv_le_zero_of_pos_left' hδ_lt_s₀ hf_deriv hs₀_mem.2 hpos_left
  have hθ_lt : pruferPhaseInv β (m + 1) s₀ < pruferPhaseInv β m s₀ :=
    pruferPhaseInv_succ_lt hβ hm ⟨hs₀_Ioo.1, hs₀_Ioo.2.le⟩
  have hθ_m := pruferPhaseInv_mem_Ioo hβ hm hs₀_Ioo
  have hθ_m1 := pruferPhaseInv_mem_Ioo hβ (by omega : 1 ≤ m + 1) hs₀_Ioo1
  have hω_lt : radauFreq β m < radauFreq β (m + 1) := by
    have hsq : radauFreq β m ^ 2 < radauFreq β (m + 1) ^ 2 := by
      rw [radauFreq_sq (by linarith) m, radauFreq_sq (by linarith) (m + 1)]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [radauFreq_def β m ▸ Real.sqrt_nonneg ((m : ℝ) * ((m : ℝ) + β)),
      radauFreq_def β (m + 1) ▸ Real.sqrt_nonneg (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + β))]
  have hq_pos : 0 < normDamping β m s₀ := normDamping_pos hβ hm hs₀_Ioo
  have hH_gt : radauDamping β (pruferPhaseInv β m s₀) <
      radauDamping β (pruferPhaseInv β (m + 1) s₀) := by
    have h1 : radauDamping β (pruferPhaseInv β m s₀) =
        normDamping β m s₀ * radauFreq β m := by
      rw [normDamping_def, div_mul_cancel₀ _ (radauFreq_pos (by linarith) hm).ne']
    have h2 : radauDamping β (pruferPhaseInv β (m + 1) s₀) =
        normDamping β (m + 1) s₀ * radauFreq β (m + 1) := by
      rw [normDamping_def,
        div_mul_cancel₀ _ (radauFreq_pos (by linarith) (by omega : 1 ≤ m + 1)).ne']
    rw [h1, h2, hq_eq]
    exact mul_lt_mul_of_pos_left hω_lt (hq_eq ▸ hq_pos)
  have hL_gt := dampingLogRatio_gt_of_lt_of_damping_gt hβ hθ_m1 hθ_m hθ_lt hH_gt
  have hD_pos : 0 < phaseSpeedFactor β m s₀ := phaseSpeedFactor_pos hβ hm hs₀_Ioo
  have hderiv_pos : 0 < -(dampingLogRatio β (pruferPhaseInv β m s₀) * normDamping β m s₀ ^ 2) /
      phaseSpeedFactor β m s₀ -
      -(dampingLogRatio β (pruferPhaseInv β (m + 1) s₀) * normDamping β (m + 1) s₀ ^ 2) /
      phaseSpeedFactor β (m + 1) s₀ := by
    rw [← hq_eq, ← hD_eq, ← sub_div, div_pos_iff_of_pos_right hD_pos]
    have hnum : -(dampingLogRatio β (pruferPhaseInv β m s₀) * normDamping β m s₀ ^ 2) -
        -(dampingLogRatio β (pruferPhaseInv β (m + 1) s₀) * normDamping β m s₀ ^ 2) =
        (dampingLogRatio β (pruferPhaseInv β (m + 1) s₀) -
          dampingLogRatio β (pruferPhaseInv β m s₀)) * normDamping β m s₀ ^ 2 := by ring
    rw [hnum]
    exact mul_pos (sub_pos.mpr hL_gt) (sq_pos_of_pos hq_pos)
  have heq_neg :
      (-(dampingLogRatio β (pruferPhaseInv β m s₀) * normDamping β m s₀ ^ 2)) /
          phaseSpeedFactor β m s₀ -
        (-(dampingLogRatio β (pruferPhaseInv β (m + 1) s₀) *
          normDamping β (m + 1) s₀ ^ 2)) / phaseSpeedFactor β (m + 1) s₀ =
      -(dampingLogRatio β (pruferPhaseInv β m s₀) * normDamping β m s₀ ^ 2) /
          phaseSpeedFactor β m s₀ -
        -(dampingLogRatio β (pruferPhaseInv β (m + 1) s₀) *
          normDamping β (m + 1) s₀ ^ 2) / phaseSpeedFactor β (m + 1) s₀ := by ring
  rw [← heq_neg] at hderiv_pos
  linarith

end GlobalDampingComparison

section ContinuousEqualPhaseComparison

/-- Equal-phase Prüfer amplitude `R_m(s) = r_m(Θ_m(s))` (`\eqref{eq:R-definition}`). -/
@[expose] def equalPhaseAmp (β : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  radauRadius β m (pruferPhaseInv β m s)

/-- Definitional expansion of `equalPhaseAmp`. -/
theorem equalPhaseAmp_def (β : ℝ) (m : ℕ) (s : ℝ) :
    equalPhaseAmp β m s = radauRadius β m (pruferPhaseInv β m s) :=
  rfl

/-- Initial value `R_m(0) = 1` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem equalPhaseAmp_zero {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    equalPhaseAmp β m 0 = 1 := by
  rw [equalPhaseAmp_def, pruferPhaseInv_zero hβ hm, radauRadius_zero]

/-- Terminal value `R_m(S_m) = 0` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem equalPhaseAmp_terminal {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    equalPhaseAmp β m (pruferTerminalPhase m) = 0 := by
  rw [equalPhaseAmp_def, pruferPhaseInv_terminal hβ hm, radauRadius_pi (by linarith)]

/-- Positivity `0 < R_m(s)` on `[0, S_m)` for `-1 / 3 ≤ β` and `1 ≤ m`. -/
theorem equalPhaseAmp_pos {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (pruferTerminalPhase m)) :
    0 < equalPhaseAmp β m s := by
  rw [equalPhaseAmp_def]
  refine radauRadius_pos (by linarith) hm ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [pruferPhaseInv_zero hβ hm]
    exact ⟨le_rfl, Real.pi_pos⟩
  · exact Set.Ioo_subset_Ico_self (pruferPhaseInv_mem_Ioo hβ hm ⟨hs_pos, hs.2⟩)

private lemma hasDerivAt_equalPhaseAmp_local {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hθ_mem : pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi)
    (hinv_deriv : HasDerivAt (pruferPhaseInv β m)
      (1 / (radauFreq β m * phaseSpeedFactor β m s)) s)
    (hϕ_eq : pruferPhase β m (pruferPhaseInv β m s) = s) :
    HasDerivAt (equalPhaseAmp β m)
      (-(normDamping β m s * Real.sin s ^ 2) / phaseSpeedFactor β m s *
        equalPhaseAmp β m s) s := by
  have hcomp := (hasDerivAt_radauRadius hβ hm hθ_mem).comp s hinv_deriv
  refine hcomp.congr_deriv ?_
  have hr_pos : 0 < equalPhaseAmp β m s :=
    radauRadius_pos hβ hm (Set.Ioo_subset_Ico_self hθ_mem)
  have hdiv := deriv_radauRadius_div hβ hm hθ_mem
  rw [hϕ_eq, ← equalPhaseAmp_def] at hdiv
  have hr_eq : -radauDamping β (pruferPhaseInv β m s) *
      deriv (radauAngular β m) (pruferPhaseInv β m s) ^ 2 /
      (radauFreq β m ^ 2 * radauRadius β m (pruferPhaseInv β m s)) =
      -radauDamping β (pruferPhaseInv β m s) * Real.sin s ^ 2 * equalPhaseAmp β m s := by
    rw [(hasDerivAt_radauRadius hβ hm hθ_mem).deriv, div_eq_iff hr_pos.ne'] at hdiv
    exact hdiv
  rw [normDamping_def, hr_eq]
  have hω : radauFreq β m ≠ 0 := (radauFreq_pos hβ hm).ne'
  by_cases hD : phaseSpeedFactor β m s = 0
  · simp only [hD, div_zero, mul_zero, zero_mul]
  · field_simp [hω, hD]

private lemma hasDerivAt_log_equalPhaseAmp_local {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hθ_mem : pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi)
    (hinv_deriv : HasDerivAt (pruferPhaseInv β m)
      (1 / (radauFreq β m * phaseSpeedFactor β m s)) s)
    (hϕ_eq : pruferPhase β m (pruferPhaseInv β m s) = s) :
    HasDerivAt (fun u ↦ Real.log (equalPhaseAmp β m u))
      (-(normDamping β m s * Real.sin s ^ 2) / phaseSpeedFactor β m s) s := by
  have hr_pos : 0 < equalPhaseAmp β m s :=
    radauRadius_pos hβ hm (Set.Ioo_subset_Ico_self hθ_mem)
  refine ((hasDerivAt_equalPhaseAmp_local hβ hm hθ_mem hinv_deriv hϕ_eq).log
    hr_pos.ne').congr_deriv ?_
  field_simp [hr_pos.ne']

private lemma hasDerivAt_log_equalPhaseAmp {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m)) :
    HasDerivAt (fun u ↦ Real.log (equalPhaseAmp β m u))
      (-(normDamping β m s * Real.sin s ^ 2) / phaseSpeedFactor β m s) s :=
  hasDerivAt_log_equalPhaseAmp_local (by linarith) hm
    (pruferPhaseInv_mem_Ioo hβ hm hs)
    (hasDerivAt_pruferPhaseInv_eq hβ hm hs)
    (pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs)).2

lemma log_ratio_deriv_eq {β : ℝ} {m : ℕ} {s : ℝ}
    (hD1 : phaseSpeedFactor β m s ≠ 0) (hD2 : phaseSpeedFactor β (m + 1) s ≠ 0) :
    -(normDamping β (m + 1) s * Real.sin s ^ 2) / phaseSpeedFactor β (m + 1) s -
      -(normDamping β m s * Real.sin s ^ 2) / phaseSpeedFactor β m s =
      (normDamping β m s - normDamping β (m + 1) s) * Real.sin s ^ 2 /
        (phaseSpeedFactor β m s * phaseSpeedFactor β (m + 1) s) := by
  have hcancel : normDamping β m s * phaseSpeedFactor β (m + 1) s -
      normDamping β (m + 1) s * phaseSpeedFactor β m s =
      normDamping β m s - normDamping β (m + 1) s := by
    rw [phaseSpeedFactor_def, phaseSpeedFactor_def]; ring
  field_simp [hD1, hD2]
  linear_combination Real.sin s ^ 2 * hcancel

lemma isBigO_sin_mul_cos_sub_id :
    (fun s : ℝ ↦ Real.sin s * Real.cos s - s) =O[𝓝[>] 0] (fun s ↦ s ^ 3) := by
  have h2s : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_id.const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0)),
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hs ↦
          Set.mem_Ioi.mpr (mul_pos (two_pos : (0 : ℝ) < 2) (Set.mem_Ioi.mp hs)))⟩
  have h3_scale : ((fun u : ℝ ↦ u ^ 3) ∘ fun s : ℝ ↦ 2 * s) =O[𝓝[>] 0] (fun s ↦ s ^ 3) :=
    isBigO_iff.mpr ⟨8, Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [show (2 * |s|) ^ 3 = 8 * |s| ^ 3 by ring]⟩
  have hsin5 : (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6)) =O[𝓝[>] 0] (fun u : ℝ ↦ u ^ 5) := by
    refine isBigO_iff.mpr ⟨1 / 100, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
    have habs : |u| ≤ 1 := by rw [abs_of_pos hu.1]; exact hu.2.le
    have hsb := Real.sin_bound habs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hu.1]
    rw [abs_of_pos hu.1] at hsb
    linarith
  have hmain := ((hsin5.comp_tendsto h2s).const_mul_left (1 / 2 : ℝ)).trans
    (((isBigO_pow_of_le (n := 3) (k := 5) (by norm_num)).comp_tendsto h2s).trans h3_scale)
  refine (hmain.add ((isBigO_refl (fun s : ℝ ↦ s ^ 3) (𝓝[>] 0)).const_mul_left
    (-(2 / 3 : ℝ)))).congr_left fun s ↦ ?_
  dsimp only [Function.comp_def]
  have h2 := Real.sin_two_mul s
  linarith

lemma isBigO_phaseSpeedFactor_sub_half {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    (fun s : ℝ ↦ phaseSpeedFactor β m s - 1 / 2) =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
  let c_q : ℝ := 1 / 12 + (3 * β + 1) / (4 * radauFreq β m ^ 2)
  have hq_exp := isBigO_normDamping_three hβ hm
  have hp1 : (fun s : ℝ ↦ (normDamping β m s - (1 / (2 * s) + c_q * s)) *
      (Real.sin s * Real.cos s)) =O[𝓝[>] 0] (fun s ↦ s ^ 4) := by
    have hsc1 : (fun s : ℝ ↦ Real.sin s * Real.cos s) =O[𝓝[>] 0] (fun s ↦ s) :=
      isBigO_iff.mpr ⟨1, Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg _))
          (by simpa using Real.abs_sin_le_abs (x := s))⟩
    exact (hq_exp.mul hsc1).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
  have hlead : (fun s : ℝ ↦ 1 / (2 * s) + c_q * s) =O[𝓝[>] 0] (fun s ↦ s⁻¹) := by
    refine isBigO_iff.mpr ⟨1 / 2 + |c_q|, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs.1)]
    have hs_le : s ≤ s⁻¹ := by
      have := (one_le_inv₀ hs.1).mpr hs.2.le; linarith [hs.2]
    calc |1 / (2 * s) + c_q * s| ≤ |1 / (2 * s)| + |c_q * s| := abs_add_le _ _
      _ = 1 / 2 * s⁻¹ + |c_q| * s := by
          rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hs.1, abs_mul,
            abs_of_pos hs.1, abs_one]; ring
      _ ≤ (1 / 2 + |c_q|) * s⁻¹ := by nlinarith [abs_nonneg c_q]
  have hp2 : (fun s : ℝ ↦ (1 / (2 * s) + c_q * s) * (Real.sin s * Real.cos s - s))
      =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
    refine (hlead.mul isBigO_sin_mul_cos_sub_id).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    field_simp [hs']
  have hp3 : (fun s : ℝ ↦ (1 / (2 * s) + c_q * s) * s - 1 / 2) =O[𝓝[>] 0] (fun s ↦ s ^ 2) := by
    refine ((isBigO_pow_of_le (n := 2) (k := 2) (le_refl 2)).const_mul_left c_q).congr' ?_
      EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    field_simp [hs']; ring
  refine (((hp1.trans (isBigO_pow_of_le (n := 2) (k := 4) (by norm_num))).add hp2).add
    hp3).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards with s
  rw [phaseSpeedFactor_def]; ring

lemma exists_phaseSpeedFactor_ge_quarter {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    ∃ s₃ : ℝ, 0 < s₃ ∧ ∀ s ∈ Set.Ioo 0 s₃, 1 / 4 ≤ phaseSpeedFactor β m s := by
  obtain ⟨C₀, hC₀_ev⟩ := isBigO_iff.mp (isBigO_phaseSpeedFactor_sub_half hβ hm)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC₀_ev)
  let s₃ : ℝ := min (δ₀ / 2) (Real.sqrt (1 / (4 * max C₀ 1)))
  refine ⟨s₃, lt_min (half_pos hδ₀_pos) (Real.sqrt_pos.mpr (by positivity)), fun s hs ↦ ?_⟩
  have hs_lt_δ₀ : s < δ₀ :=
    lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (half_lt_self hδ₀_pos).le)
  have hrem := hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs_lt_δ₀) hs.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hs.1)] at hrem
  have hs_sq : s ^ 2 ≤ 1 / (4 * max C₀ 1) := by
    have h1 := pow_le_pow_left₀ hs.1.le (le_trans hs.2.le (min_le_right _ _)) 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hmax_pos : 0 < max C₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hCs2 : C₀ * s ^ 2 ≤ 1 / 4 := by
    have h1 : C₀ * s ^ 2 ≤ max C₀ 1 * (1 / (4 * max C₀ 1)) :=
      mul_le_mul (le_max_left C₀ 1) hs_sq (sq_nonneg s) hmax_pos.le
    have h2 : max C₀ 1 * (1 / (4 * max C₀ 1)) = 1 / 4 := by field_simp [hmax_pos.ne']
    exact h2 ▸ h1
  have habs := neg_abs_le (phaseSpeedFactor β m s - 1 / 2)
  linarith

lemma isBigO_log_equalPhaseAmp_local {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    ∃ s₂ : ℝ, 0 < s₂ ∧
      ContinuousOn (fun u ↦ Real.log (equalPhaseAmp β m u)) (Set.Icc 0 s₂) ∧
      (∀ s ∈ Set.Ioo 0 s₂, 0 < equalPhaseAmp β m s ∧
        HasDerivAt (fun u ↦ Real.log (equalPhaseAmp β m u))
          (-(normDamping β m s * Real.sin s ^ 2) / phaseSpeedFactor β m s) s) ∧
      (fun s : ℝ ↦ Real.log (equalPhaseAmp β m s) - (-1 / 2 * s ^ 2))
        =O[𝓝[>] 0] (fun s ↦ s ^ 4) := by
  obtain ⟨η, s₀, hη_pos, hη_lt, hs₀_pos, hmono, hinv⟩ := exists_local_inv_pruferPhase hβ hm
  obtain ⟨s₁, hs₁_pos, hmain, _⟩ := exists_local_inv_bounds hβ hm
  obtain ⟨s₃, hs₃_pos, hD_ge⟩ := exists_phaseSpeedFactor_ge_quarter hβ hm
  have hω : 0 < radauFreq β m := radauFreq_pos hβ hm
  let s₂ : ℝ := min (s₀ / 2) (min s₁ (min s₃ (min (Real.pi / 4) 1)))
  have hs₂_pos : 0 < s₂ := lt_min (half_pos hs₀_pos)
    (lt_min hs₁_pos (lt_min hs₃_pos (lt_min (by positivity) zero_lt_one)))
  have hmem_s₀ : ∀ s ∈ Set.Icc 0 s₂, s ∈ Set.Ico 0 s₀ := fun s hs ↦
    ⟨hs.1, lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₀_pos))⟩
  have hmem_s₁ : ∀ s ∈ Set.Ioo 0 s₂, s ∈ Set.Ioo 0 s₁ := fun s hs ↦
    ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hmem_s₃ : ∀ s ∈ Set.Ioo 0 s₂, s ∈ Set.Ioo 0 s₃ := fun s hs ↦
    ⟨hs.1, lt_of_lt_of_le hs.2
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
  have hinv_zero : pruferPhaseInv β m 0 = 0 := by
    obtain ⟨h0_mem, h0_eq⟩ := hinv 0 (hmem_s₀ 0 ⟨le_rfl, hs₂_pos.le⟩)
    exact hmono.injOn (Set.Ico_subset_Icc_self h0_mem) ⟨le_rfl, hη_pos.le⟩
      (h0_eq.trans (pruferPhase_zero β m).symm)
  have hinv_cont : ContinuousOn (pruferPhaseInv β m) (Set.Icc 0 s₂) := by
    intro t ht
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨hθt_mem, heqt⟩ := hinv t (hmem_s₀ t ht)
    set θt := pruferPhaseInv β m t
    let a : ℝ := max 0 (θt - ε / 2)
    let b : ℝ := min η (θt + ε / 2)
    have ha_mem : a ∈ Set.Icc 0 η := ⟨le_max_left _ _, max_le hη_pos.le (by linarith [hθt_mem.2])⟩
    have hb_mem : b ∈ Set.Icc 0 η := ⟨le_min hη_pos.le (by linarith [hθt_mem.1]), min_le_left _ _⟩
    let u₁ : ℝ := if θt = 0 then -1 else pruferPhase β m a
    let u₂ : ℝ := if θt = η then s₂ + 1 else pruferPhase β m b
    have hu₁_lt : u₁ < t := by
      dsimp only [u₁]; split_ifs with h0
      · linarith [ht.1]
      · rw [← heqt]; exact hmono ha_mem (Set.Ico_subset_Icc_self hθt_mem)
          (max_lt (lt_of_le_of_ne hθt_mem.1 (Ne.symm h0)) (by linarith))
    have hu₂_gt : t < u₂ := by
      dsimp only [u₂]; split_ifs with hηeq
      · linarith [ht.2]
      · rw [← heqt]; exact hmono (Set.Ico_subset_Icc_self hθt_mem) hb_mem
          (lt_min (lt_of_le_of_ne hθt_mem.2.le hηeq) (by linarith))
    refine ⟨min (t - u₁) (u₂ - t), lt_min (sub_pos.mpr hu₁_lt) (sub_pos.mpr hu₂_gt),
      fun u hu hd ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hd ⊢
    have hu_gt : u₁ < u := by linarith [hd.1, min_le_left (t - u₁) (u₂ - t)]
    have hu_lt : u < u₂ := by linarith [hd.2, min_le_right (t - u₁) (u₂ - t)]
    have hlower : a ≤ pruferPhaseInv β m u := by
      dsimp only [u₁] at hu_gt; split_ifs at hu_gt with h0
      · dsimp only [a]; rw [h0]
        exact max_le (hinv u (hmem_s₀ u hu)).1.1 (by linarith [(hinv u (hmem_s₀ u hu)).1.1])
      · exact le_of_not_gt fun hlt ↦ by
          have := hmono (Set.Ico_subset_Icc_self (hinv u (hmem_s₀ u hu)).1) ha_mem hlt
          rw [(hinv u (hmem_s₀ u hu)).2] at this; linarith
    have hupper : pruferPhaseInv β m u ≤ b := by
      dsimp only [u₂] at hu_lt; split_ifs at hu_lt with hηeq
      · dsimp only [b]; rw [hηeq]
        exact le_min (hinv u (hmem_s₀ u hu)).1.2.le (by linarith [(hinv u (hmem_s₀ u hu)).1.2])
      · exact le_of_not_gt fun hlt ↦ by
          have := hmono hb_mem (Set.Ico_subset_Icc_self (hinv u (hmem_s₀ u hu)).1) hlt
          rw [(hinv u (hmem_s₀ u hu)).2] at this; linarith
    exact ⟨by linarith [le_max_right (0 : ℝ) (θt - ε / 2)],
      by linarith [min_le_right η (θt + ε / 2)]⟩
  have hinv_deriv : ∀ s ∈ Set.Ioo 0 s₂,
      HasDerivAt (pruferPhaseInv β m) (1 / (radauFreq β m * phaseSpeedFactor β m s)) s := by
    intro s hs
    obtain ⟨hθ_mem, hϕ_eq, _⟩ := hmain s (hmem_s₁ s hs)
    have hθ_pi : pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi :=
      ⟨hθ_mem.1, by linarith [hθ_mem.2, Real.pi_pos]⟩
    have hθ_Ioo : pruferPhaseInv β m s ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_pi.2⟩
    have hD : phaseSpeedFactor β m s =
        deriv (pruferPhase β m) (pruferPhaseInv β m s) / radauFreq β m := by
      rw [deriv_pruferPhase_eq hβ hm hθ_pi, hϕ_eq, phaseSpeedFactor_def, normDamping_def]
      field_simp [hω.ne']
    have hD_pos : 0 < phaseSpeedFactor β m s := by linarith [hD_ge s (hmem_s₃ s hs)]
    have hderiv_pos : 0 < deriv (pruferPhase β m) (pruferPhaseInv β m s) := by
      have : deriv (pruferPhase β m) (pruferPhaseInv β m s) =
          radauFreq β m * phaseSpeedFactor β m s := by
        rw [hD]; field_simp [hω.ne']
      rw [this]; exact mul_pos hω hD_pos
    have hϕ_d : HasDerivAt (pruferPhase β m) (deriv (pruferPhase β m) (pruferPhaseInv β m s))
        (pruferPhaseInv β m (pruferPhase β m (pruferPhaseInv β m s))) := by
      rw [hϕ_eq]
      have hd := hasDerivAt_pruferPhase hβ hm hθ_Ioo
      rwa [hd.deriv]
    have hg_cont : ContinuousAt (pruferPhaseInv β m)
        (pruferPhase β m (pruferPhaseInv β m s)) := by
      rw [hϕ_eq]; exact hinv_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hfg_ev : ∀ᶠ y in 𝓝 (pruferPhase β m (pruferPhaseInv β m s)),
        pruferPhase β m (pruferPhaseInv β m y) = y := by
      rw [hϕ_eq]
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      exact (hinv u (hmem_s₀ u hu)).2
    have h1 := HasDerivAt.of_local_left_inverse hg_cont hϕ_d hderiv_pos.ne' hfg_ev
    rw [hϕ_eq] at h1
    refine h1.congr_deriv ?_
    rw [hD]; field_simp [hω.ne']
  have hlocal : ∀ s ∈ Set.Ioo 0 s₂, 0 < equalPhaseAmp β m s ∧
      HasDerivAt (fun u ↦ Real.log (equalPhaseAmp β m u))
        (-(normDamping β m s * Real.sin s ^ 2) / phaseSpeedFactor β m s) s := by
    intro s hs
    obtain ⟨hθ_mem, hϕ_eq, _⟩ := hmain s (hmem_s₁ s hs)
    have hθ_pi : pruferPhaseInv β m s ∈ Set.Ioo 0 Real.pi :=
      ⟨hθ_mem.1, by linarith [hθ_mem.2, Real.pi_pos]⟩
    exact ⟨radauRadius_pos hβ hm (Set.Ioo_subset_Ico_self hθ_pi),
      hasDerivAt_log_equalPhaseAmp_local hβ hm hθ_pi (hinv_deriv s hs) hϕ_eq⟩
  have hR_cont : ContinuousOn (equalPhaseAmp β m) (Set.Icc 0 s₂) := by
    have hrad_cont : ContinuousOn (radauRadius β m) (Set.Icc 0 η) := by
      have hsq : ContinuousOn (fun θ ↦ radauAngular β m θ ^ 2 +
          deriv (radauAngular β m) θ ^ 2 / radauFreq β m ^ 2) (Set.Icc 0 η) := by
        refine (((contDiffOn_radauAngular β m).continuousOn).pow 2).add
          ((((contDiffOn_radauAngular β m).deriv_of_isOpen isOpen_Ioo (m := ⊤)
            (by simp)).continuousOn).pow 2 |>.div_const _) |>.mono fun θ hθ ↦
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hη_lt, Real.pi_pos]⟩
      exact hsq.sqrt
    exact hrad_cont.comp hinv_cont fun s hs ↦ Set.Ico_subset_Icc_self (hinv s (hmem_s₀ s hs)).1
  have hR_pos_Icc : ∀ s ∈ Set.Icc 0 s₂, 0 < equalPhaseAmp β m s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [equalPhaseAmp_def, hinv_zero, radauRadius_zero]
      exact zero_lt_one
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · have hθ := (hinv s₂ (hmem_s₀ s₂ ⟨hs₂_pos.le, le_rfl⟩)).1
        exact radauRadius_pos hβ hm
          ⟨hθ.1, lt_trans hθ.2 (lt_trans hη_lt (half_lt_self Real.pi_pos))⟩
      · exact (hlocal s ⟨hs_pos, hs_lt⟩).1
  let g : ℝ → ℝ := fun s ↦ Real.log (equalPhaseAmp β m s) - (-1 / 2 * s ^ 2)
  let g' : ℝ → ℝ := fun s ↦
    -(normDamping β m s * Real.sin s ^ 2) / phaseSpeedFactor β m s + s
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [equalPhaseAmp_def, hinv_zero, radauRadius_zero, Real.log_one]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 s₂) :=
    (hR_cont.log fun s hs ↦ (hR_pos_Icc s hs).ne').sub
      (continuousOn_const.mul (continuousOn_pow 2))
  have hg_deriv : ∀ s ∈ Set.Ioo 0 s₂, HasDerivAt g (g' s) s := fun s hs ↦ by
    refine ((hlocal s hs).2.sub (((hasDerivAt_id s).pow 2).const_mul (-1 / 2 : ℝ))).congr_deriv ?_
    dsimp only [g', id_eq]; ring
  have hg'_big : g' =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ 3) := by
    let c_q : ℝ := 1 / 12 + (3 * β + 1) / (4 * radauFreq β m ^ 2)
    have hq_exp : (fun s : ℝ ↦ normDamping β m s - (1 / (2 * s) + c_q * s))
        =O[𝓝[>] 0] (fun s ↦ s ^ 3) := isBigO_normDamping_three hβ hm
    have hD_half := isBigO_phaseSpeedFactor_sub_half hβ hm
    have hD_inv : (fun s : ℝ ↦ (phaseSpeedFactor β m s)⁻¹) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
      refine isBigO_iff.mpr ⟨4, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hs₃_pos] with s hs
      have hge := hD_ge s hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_pos (inv_pos.mpr (by linarith)),
        inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hnum : (fun s : ℝ ↦ s * phaseSpeedFactor β m s - normDamping β m s * Real.sin s ^ 2)
        =O[𝓝[>] 0] (fun s ↦ s ^ 3) := by
      have ht1 : (fun s : ℝ ↦ s * (phaseSpeedFactor β m s - 1 / 2)) =O[𝓝[>] 0] (fun s ↦ s ^ 3) :=
        ((isBigO_refl (fun s : ℝ ↦ s) (𝓝[>] 0)).mul hD_half).congr' EventuallyEq.rfl
          (Eventually.of_forall fun _ ↦ by ring)
      have ht2 : (fun s : ℝ ↦ (normDamping β m s - (1 / (2 * s) + c_q * s)) * Real.sin s ^ 2)
          =O[𝓝[>] 0] (fun s ↦ s ^ 5) := by
        have hsin2 : (fun s : ℝ ↦ Real.sin s ^ 2) =O[𝓝[>] 0] (fun s ↦ s ^ 2) :=
          isBigO_iff.mpr ⟨1, Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := s)) 2⟩
        exact (hq_exp.mul hsin2).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
      have ht3 : (fun s : ℝ ↦ (1 / (2 * s) + c_q * s) * (Real.sin s ^ 2 - s ^ 2))
          =O[𝓝[>] 0] (fun s ↦ s ^ 3) := by
        have hlead : (fun s : ℝ ↦ 1 / (2 * s) + c_q * s) =O[𝓝[>] 0] (fun s ↦ s⁻¹) := by
          refine isBigO_iff.mpr ⟨1 / 2 + |c_q|, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs.1)]
          have hs_le : s ≤ s⁻¹ := by
            have := (one_le_inv₀ hs.1).mpr hs.2.le; linarith [hs.2]
          calc |1 / (2 * s) + c_q * s| ≤ |1 / (2 * s)| + |c_q * s| := abs_add_le _ _
            _ = 1 / 2 * s⁻¹ + |c_q| * s := by
                rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hs.1, abs_mul,
                  abs_of_pos hs.1, abs_one]; ring
            _ ≤ (1 / 2 + |c_q|) * s⁻¹ := by nlinarith [abs_nonneg c_q]
        refine (hlead.mul isBigO_sin_sq_quadratic).congr' EventuallyEq.rfl ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
        field_simp [hs']
      have ht4 : (fun s : ℝ ↦ (1 / (2 * s) + c_q * s) * s ^ 2 - 1 / 2 * s)
          =O[𝓝[>] 0] (fun s ↦ s ^ 3) := by
        refine ((isBigO_pow_of_le (n := 3) (k := 3) (le_refl 3)).const_mul_left c_q).congr' ?_
          EventuallyEq.rfl
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
        field_simp [hs']; ring
      refine (ht1.sub (((ht2.trans (isBigO_pow_of_le (n := 3) (k := 5) (by norm_num))).add ht3).add
        ht4)).congr' ?_ EventuallyEq.rfl
      filter_upwards with s; ring
    refine (hnum.mul hD_inv).congr' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hs₃_pos] with s hs
      have hD_ne : phaseSpeedFactor β m s ≠ 0 := by linarith [hD_ge s hs]
      dsimp only [g']; field_simp [hD_ne]; ring
    · filter_upwards with s; ring
  exact ⟨s₂, hs₂_pos, hR_cont.log fun s hs ↦ (hR_pos_Icc s hs).ne', hlocal,
    isBigO_of_deriv_le_pow hs₂_pos hg0 hg_cont hg_deriv hg'_big⟩

lemma tendsto_log_equalPhaseAmp_nhdsGT_zero {β : ℝ} (hβ : -1 < β) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℝ ↦ Real.log (equalPhaseAmp β m s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, _, _, _, hbig⟩ := isBigO_log_equalPhaseAmp_local hβ hm
  have h0_tend : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0_pow4 : Tendsto (fun s : ℝ ↦ s ^ 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0_tend.pow 4
  have hsub_tend : Tendsto (fun s : ℝ ↦ Real.log (equalPhaseAmp β m s) - (-1 / 2 * s ^ 2))
      (𝓝[>] 0) (𝓝 0) := hbig.trans_tendsto h0_pow4
  have hquad_tend : Tendsto (fun s : ℝ ↦ -1 / 2 * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h0_tend.pow 2).const_mul (-1 / 2 : ℝ)
  simpa using hsub_tend.add hquad_tend

/-- **Continuous equal-phase comparison** (`\ref{thm:equal-phase}`):
for `-1 / 3 ≤ β`, `1 ≤ m`, and `s ∈ (0, S_m]`,
`Θ_{m+1}(s) < Θ_m(s)` and `R_{m+1}(s) > R_m(s)`. -/
theorem equalPhaseComparison {β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 (pruferTerminalPhase m)) :
    pruferPhaseInv β (m + 1) s < pruferPhaseInv β m s ∧
      equalPhaseAmp β m s < equalPhaseAmp β (m + 1) s := by
  refine ⟨pruferPhaseInv_succ_lt hβ hm hs, ?_⟩
  have hSm_lt : pruferTerminalPhase m < pruferTerminalPhase (m + 1) := by
    rw [pruferTerminalPhase_def, pruferTerminalPhase_def]
    push_cast; nlinarith [Real.pi_pos]
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · rw [equalPhaseAmp_terminal hβ hm]
    exact equalPhaseAmp_pos hβ (by omega) ⟨hs.1.le, hSm_lt⟩
  · have hβ1 : -1 < β := by linarith
    let L : ℝ → ℝ := fun u ↦
      Real.log (equalPhaseAmp β (m + 1) u) - Real.log (equalPhaseAmp β m u)
    let L' : ℝ → ℝ := fun u ↦
      (normDamping β m u - normDamping β (m + 1) u) * Real.sin u ^ 2 /
        (phaseSpeedFactor β m u * phaseSpeedFactor β (m + 1) u)
    have hL_tend : Tendsto L (𝓝[>] 0) (𝓝 0) := by
      simpa [L] using (tendsto_log_equalPhaseAmp_nhdsGT_zero hβ1 (by omega : 1 ≤ m + 1)).sub
        (tendsto_log_equalPhaseAmp_nhdsGT_zero hβ1 hm)
    have hL_deriv : ∀ u ∈ Set.Ioo 0 (pruferTerminalPhase m), HasDerivAt L (L' u) u := by
      intro u hu
      have hu1 : u ∈ Set.Ioo 0 (pruferTerminalPhase (m + 1)) := ⟨hu.1, lt_trans hu.2 hSm_lt⟩
      refine ((hasDerivAt_log_equalPhaseAmp hβ (by omega) hu1).sub
        (hasDerivAt_log_equalPhaseAmp hβ hm hu)).congr_deriv ?_
      dsimp only [L']
      exact log_ratio_deriv_eq (phaseSpeedFactor_pos hβ hm hu).ne'
        (phaseSpeedFactor_pos hβ (by omega) hu1).ne'
    have hL'_nonneg : ∀ u ∈ Set.Ioo 0 (pruferTerminalPhase m), 0 ≤ L' u := by
      intro u hu
      have hu1 : u ∈ Set.Ioo 0 (pruferTerminalPhase (m + 1)) := ⟨hu.1, lt_trans hu.2 hSm_lt⟩
      have hq := sub_pos.mpr (normDamping_succ_lt hβ hm hu)
      have hD1 := phaseSpeedFactor_pos hβ hm hu
      have hD2 := phaseSpeedFactor_pos hβ (by omega) hu1
      dsimp only [L']
      positivity
    have hL_cont_on : ∀ ε : ℝ, 0 < ε → ε < s → ContinuousOn L (Set.Icc ε s) := by
      intro ε hε hεs u hu
      exact (hL_deriv u ⟨lt_of_lt_of_le hε hu.1,
        lt_of_le_of_lt hu.2 hs_lt⟩).continuousAt.continuousWithinAt
    have hL_mono : ∀ ε : ℝ, 0 < ε → ε < s → MonotoneOn L (Set.Icc ε s) := by
      intro ε hε hεs
      refine monotoneOn_of_deriv_nonneg (convex_Icc ε s) (hL_cont_on ε hε hεs)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hL_deriv u ⟨lt_trans hε hu.1,
            lt_trans hu.2 hs_lt⟩).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ ?_)
      rw [interior_Icc] at hu
      have hu_Ioo : u ∈ Set.Ioo 0 (pruferTerminalPhase m) :=
        ⟨lt_trans hε hu.1, lt_trans hu.2 hs_lt⟩
      rw [(hL_deriv u hu_Ioo).deriv]
      exact hL'_nonneg u hu_Ioo
    have hL_nonneg : ∀ u ∈ Set.Ioo 0 s, 0 ≤ L u := by
      intro u hu
      refine le_of_tendsto_of_tendsto hL_tend tendsto_const_nhds ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
      exact hL_mono ε hε.1 (lt_trans hε.2 hu.2)
        ⟨le_rfl, (lt_trans hε.2 hu.2).le⟩ ⟨hε.2.le, hu.2.le⟩ hε.2.le
    let u₀ : ℝ := min (s / 2) (Real.pi / 2)
    have hu₀_pos : 0 < u₀ := lt_min (half_pos hs.1) (by positivity)
    have hu₀_lt_s : u₀ < s := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs.1)
    have hu₀_lt_pi : u₀ < Real.pi :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
    have hu₀_Ioo : u₀ ∈ Set.Ioo 0 (pruferTerminalPhase m) := ⟨hu₀_pos, lt_trans hu₀_lt_s hs_lt⟩
    have hL'_u₀_pos : 0 < L' u₀ := by
      have hu₀1 : u₀ ∈ Set.Ioo 0 (pruferTerminalPhase (m + 1)) :=
        ⟨hu₀_Ioo.1, lt_trans hu₀_Ioo.2 hSm_lt⟩
      have hq := sub_pos.mpr (normDamping_succ_lt hβ hm hu₀_Ioo)
      have hD1 := phaseSpeedFactor_pos hβ hm hu₀_Ioo
      have hD2 := phaseSpeedFactor_pos hβ (by omega) hu₀1
      have hsin := Real.sin_pos_of_pos_of_lt_pi hu₀_pos hu₀_lt_pi
      dsimp only [L']
      positivity
    obtain ⟨δ_s, hδs_pos, hδs⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp (hL_deriv u₀ hu₀_Ioo)).eventually
        (Ioi_mem_nhds (a := 0) (b := L' u₀) hL'_u₀_pos)))
    let u₁ : ℝ := u₀ + min (δ_s / 2) ((s - u₀) / 2)
    have hu₀_lt_u₁ : u₀ < u₁ := by
      have : 0 < min (δ_s / 2) ((s - u₀) / 2) :=
        lt_min (half_pos hδs_pos) (half_pos (sub_pos.mpr hu₀_lt_s))
      linarith
    have hu₁_lt_s : u₁ < s := by
      have : min (δ_s / 2) ((s - u₀) / 2) ≤ (s - u₀) / 2 := min_le_right _ _
      linarith
    have hslope := hδs (by
      rw [Real.dist_eq, show u₁ - u₀ = min (δ_s / 2) ((s - u₀) / 2) by dsimp only [u₁]; ring,
        abs_of_pos (lt_min (half_pos hδs_pos) (half_pos (sub_pos.mpr hu₀_lt_s)))]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδs_pos)) hu₀_lt_u₁.ne'
    rw [slope_def_field] at hslope
    have hLu₀_lt_Lu₁ : L u₀ < L u₁ := by
      have := (div_pos_iff_of_pos_right (sub_pos.mpr hu₀_lt_u₁)).mp hslope
      linarith
    have hLu₁_le_Ls : L u₁ ≤ L s :=
      hL_mono u₀ hu₀_pos hu₀_lt_s ⟨hu₀_lt_u₁.le, hu₁_lt_s.le⟩ ⟨hu₀_lt_s.le, le_rfl⟩ hu₁_lt_s.le
    have hLs_pos : 0 < L s := lt_of_le_of_lt (hL_nonneg u₀ ⟨hu₀_pos, hu₀_lt_s⟩)
      (lt_of_lt_of_le hLu₀_lt_Lu₁ hLu₁_le_Ls)
    dsimp only [L] at hLs_pos
    have hR1_pos := equalPhaseAmp_pos hβ hm ⟨hs.1.le, hs_lt⟩
    have hR2_pos := equalPhaseAmp_pos hβ (by omega) ⟨hs.1.le, lt_trans hs_lt hSm_lt⟩
    exact (Real.log_lt_log_iff hR1_pos hR2_pos).mp (sub_pos.mp hLs_pos)

/-- **Monotonicity of interior extremum positions** (`\ref{cor:extrema}`, first inequality):
for `-1 / 3 ≤ β`, `2 ≤ m`, and `1 ≤ k ≤ m - 1`, `ξ_{k,m}^{(β)} < ξ_{k,m+1}^{(β)}`. -/
theorem radauExtremum_succ_gt {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ} (hm : 2 ≤ m)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    radauExtremum β m k < radauExtremum β (m + 1) k := by
  let s : ℝ := (k : ℝ) * Real.pi
  have hs_pos : 0 < s := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
  have hs_lt : s < pruferTerminalPhase m := by
    rw [pruferTerminalPhase_def]
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
    nlinarith [Real.pi_pos]
  have hs_lt1 : s < pruferTerminalPhase (m + 1) := by
    rw [pruferTerminalPhase_def]
    have : (k : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ m + 1 by omega)
    nlinarith [Real.pi_pos]
  have hθ_lt := (equalPhaseComparison hβ (by omega : 1 ≤ m) ⟨hs_pos, hs_lt.le⟩).1
  have hθ1 := pruferPhaseInv_mem_Ioo hβ (by omega : 1 ≤ m) ⟨hs_pos, hs_lt⟩
  have hθ2 := pruferPhaseInv_mem_Ioo hβ (by omega : 1 ≤ m + 1) ⟨hs_pos, hs_lt1⟩
  rw [radauExtremum_def, radauExtremum_def]
  exact Real.strictAntiOn_cos ⟨hθ2.1.le, hθ2.2.le⟩ ⟨hθ1.1.le, hθ1.2.le⟩ hθ_lt

/-- **Monotonicity of interior local maxima** (`\ref{cor:extrema}`, second inequality):
for `-1 / 3 ≤ β`, `2 ≤ m`, and `1 ≤ k ≤ m - 1`,
`|Q_m^{(β)}(ξ_{k,m}^{(β)})| < |Q_{m+1}^{(β)}(ξ_{k,m+1}^{(β)})|`. -/
theorem abs_jacobiRadau_radauExtremum_succ_gt {β : ℝ} (hβ : -1 / 3 ≤ β) {m k : ℕ} (hm : 2 ≤ m)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    |jacobiRadau β m (radauExtremum β m k)| <
      |jacobiRadau β (m + 1) (radauExtremum β (m + 1) k)| := by
  let s : ℝ := (k : ℝ) * Real.pi
  have hs_pos : 0 < s := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
  have hs_lt : s < pruferTerminalPhase m := by
    rw [pruferTerminalPhase_def]
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
    nlinarith [Real.pi_pos]
  rw [abs_jacobiRadau_radauExtremum hβ hk1 hkm,
    abs_jacobiRadau_radauExtremum hβ hk1 (by omega : k ≤ m + 1 - 1)]
  exact (equalPhaseComparison hβ (by omega : 1 ≤ m) ⟨hs_pos, hs_lt.le⟩).2

end ContinuousEqualPhaseComparison

end Papers.arxiv_2609_13030
