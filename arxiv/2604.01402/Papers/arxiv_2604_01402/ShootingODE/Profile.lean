module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2604_01402.HJB
public import Papers.arxiv_2604_01402.ShootingODE.System

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Papers.arxiv_2604_01402.ShootingODE.Bounds

/-!
# Optimal Shooting Parameter and HJB Solution Profile on `[0, 1]`

This module constructs the optimal shooting parameter `optShootParam` (`k*`), establishes the
positivity, monotonicity, `C²([0, 1])` regularity, and boundary behavior of `(Y_{k*}, W_{k*})`,
and proves existence and uniqueness of the formal HJB solution (`prop: solution profile for Y_k^*`
and `prop: solution to HJB`) for Bowen Xie and Yijin Gao, *Joint Pricing and Innovation Control in
Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`), in the bounded-price regime
`0 < a₁ ≤ 1`, `cᵥ ≤ p₀`, under standard Lean axioms.

## Main declarations

* `optShootParam`, `optShootParam_def`: repaired shooting parameter `k* = sInf {k | 0 ≤ W_k(1)}`
  (omitting the invalid local-maximum filter of `(eq: k^*)`).
* `shootW_optShootParam_one_eq_zero`, `shootW_one_eq_zero_iff`: boundary characterization
  `W_k(1) = 0 ↔ k = k*`.
* `shootW_optShootParam_pos`, `shootWDeriv_optShootParam_one_lt_zero`,
  `exists_pos_mul_one_sub_le_shootW_opt`: positivity on `[0, 1)`, nontangential slope at `1`, and
  linear lower barrier near `1` used for Lipschitz feedback drift.
* `contDiffOn_two_shootY`, `solution_profile_shooting`, `exists_hjb_solution`,
  `isHJBSolution_eq_shootY`: `C²([0, 1])` regularity, solution profile
  (`prop: solution profile for Y_k^*`), HJB existence (`prop: solution to HJB`), and uniqueness of
  HJB solutions on `[0, 1]`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`):
  * Section 4: Proposition 2 (`prop: solution to HJB`).
  * Appendix A: `(eq: k^*)` (repaired), Proposition 8 (`prop: solution profile for Y_k^*`),
    and Proof of Proposition 2.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2604_01402

section ShootingProfile

/-- Optimal shooting parameter `k* = sInf {k : ℝ | 0 ≤ shootW ... k 1}` solving `W_{k*}(1) = 0`.
This repairs `(eq: k^*)` by omitting the invalid local-maximum condition. -/
def optShootParam (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ) : ℝ :=
  sInf {k : ℝ | 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1}

/-- Unfolding identity for `optShootParam`. -/
theorem optShootParam_def (σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ) :
    optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ =
      sInf {k : ℝ | 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1} := rfl

private lemma shootParamSet_bddBelow {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) :
    BddBelow {k : ℝ | 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1} := by
  obtain ⟨k₁, _, hsmall⟩ := shoot_small_k_neg_one (C_L := C_L) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
  refine ⟨k₁, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := (hsmall k hlt).2
  change 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1 at hk
  linarith

private lemma shootParamSet_nonempty {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 ≤ C_L) :
    {k : ℝ | 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1}.Nonempty := by
  obtain ⟨k₂, _, hlarge⟩ := shoot_large_k (C_L := C_L) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  exact ⟨k₂ + 1, (hlarge (k₂ + 1) (by linarith)).2.le⟩

/-- Boundary condition `W_{k*}(1) = 0` at the optimal shooting parameter `k*`. -/
theorem shootW_optShootParam_one_eq_zero {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 ≤ C_L) :
    shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ (optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀) 1 = 0 := by
  let S : Set ℝ := {k : ℝ | 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1}
  let k_star : ℝ := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
  have hcont : Continuous (fun k : ℝ ↦ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1) :=
    continuous_shootW_eval hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα ⟨zero_le_one, le_rfl⟩
  have hS_closed : IsClosed S := isClosed_Ici.preimage hcont
  have hS_ne : S.Nonempty := shootParamSet_nonempty hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  have hS_bdd : BddBelow S := shootParamSet_bddBelow hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
  have hk_mem : k_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  change 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star 1 at hk_mem
  refine le_antisymm ?_ hk_mem
  by_contra hgt
  push Not at hgt
  obtain ⟨δ₀, hδ₀_pos, hδ₀_mem⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star 1 / 2) (half_pos hgt)
  let k' : ℝ := k_star - δ₀ / 2
  have hk'_dist : dist k' k_star < δ₀ := by
    rw [Real.dist_eq, show k' - k_star = -(δ₀ / 2) by dsimp [k']; ring, abs_neg,
      abs_of_pos (half_pos hδ₀_pos)]
    exact half_lt_self hδ₀_pos
  have hk'_val := hδ₀_mem hk'_dist
  rw [Real.dist_eq] at hk'_val
  have hk'_pos : 0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k' 1 := by
    linarith [(abs_lt.mp hk'_val).1]
  have hk_le : k_star ≤ k' := csInf_le hS_bdd hk'_pos
  dsimp only [k'] at hk_le
  linarith

/-- Uniqueness of the root `k` solving `W_k(1) = 0`: `W_k(1) = 0 ↔ k = optShootParam`. -/
theorem shootW_one_eq_zero_iff {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 ≤ C_L) :
    shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1 = 0 ↔
      k = optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ := by
  let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
  have hstar : shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star 1 = 0 :=
    shootW_optShootParam_one_eq_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  refine ⟨fun hk ↦ ?_, fun h ↦ by subst h; exact hstar⟩
  rcases lt_trichotomy k k_star with hlt | rfl | hgt
  · have hcomp := (shoot_comparison (C_L := C_L) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hlt).1 1
      ⟨zero_lt_one, le_rfl⟩
    linarith
  · rfl
  · have hcomp := (shoot_comparison (C_L := C_L) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hgt).1 1
      ⟨zero_lt_one, le_rfl⟩
    linarith

/-- Strict positivity `0 < W_{k*}(x)` on `[0, 1)` when `0 < C_L`. -/
theorem shootW_optShootParam_pos {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    ∀ x ∈ Ico (0 : ℝ) 1,
      0 < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ (optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀) x := by
  let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  have hW_cont : ContinuousOn W (Icc 0 1) := continuousOn_shootW hγ ha₁_le ha₂ k_star
  have hW0 : W 0 = C_L := shootW_zero _ _ _ _ _ _ _ _ _ _ k_star
  have hW1 : W 1 = 0 :=
    shootW_optShootParam_one_eq_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL.le
  intro x hx
  by_contra hle
  push Not at hle
  let S : Set ℝ := {t ∈ Icc 0 1 | W t ≤ 0}
  have hx_ne0 : x ≠ 0 := fun h ↦ by subst h; linarith [hW0]
  have hS_ne : S.Nonempty := ⟨x, ⟨hx.1, hx.2.le⟩, hle⟩
  have hS_closed : IsClosed S := hW_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let c : ℝ := sInf S
  have hc_mem : c ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hc_ne0 : c ≠ 0 := fun h ↦ by
    have := hc_mem.2; rw [h, hW0] at this; linarith
  have hc_le : c ≤ x := csInf_le hS_bdd ⟨⟨hx.1, hx.2.le⟩, hle⟩
  have hc_ioo : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hc_mem.1.1 hc_ne0.symm, hc_le.trans_lt hx.2⟩
  have hpos_before : ∀ s ∈ Ico (0 : ℝ) c, 0 < W s := fun s hs ↦ by
    by_contra hs_le
    push Not at hs_le
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hc_ioo.2.le⟩, hs_le⟩
    exact (csInf_le hS_bdd hs_mem).not_gt hs.2
  have hc_nonneg : 0 ≤ W c := by
    have htend : ContinuousWithinAt W (Ico 0 c) c :=
      (hW_cont c hc_mem.1).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hc_ioo.2.le⟩
    have : (𝓝[Ico (0 : ℝ) c] c).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hc_ioo.1.ne]
      exact ⟨hc_ioo.1.le, le_rfl⟩
    exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
      (hpos_before s hs).le)
  have hc_zero : W c = 0 := le_antisymm hc_mem.2 hc_nonneg
  have hW1_neg := shootW_neg_after_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
    hc_ioo hpos_before hc_zero 1 ⟨hc_ioo.2, le_rfl⟩
  linarith

/-- Nonnegativity `0 ≤ W_{k*}(x)` on `[0, 1]` when `0 < C_L`. -/
theorem shootW_optShootParam_nonneg {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ (optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀) x := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [shootW_optShootParam_one_eq_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL.le]
  · exact (shootW_optShootParam_pos hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL x ⟨hx.1, hlt⟩).le

/-- Strict negative slope `W_{k*}'(1) < 0` at the upper reflection barrier `x = 1`. -/
theorem shootWDeriv_optShootParam_one_lt_zero {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ (optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀) 1 < 0 :=
  shootW_nontangential_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα ⟨zero_lt_one, le_rfl⟩
    (shootW_optShootParam_pos hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL)
    (shootW_optShootParam_one_eq_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL.le)

/-- Linear lower barrier `c * (1 - x) ≤ W_{k*}(x)` on `[0, 1]` for some `c > 0`, ensuring
Lipschitzness of the optimal feedback innovation drift `R(u*(x), x)` for every `γ > 1`. -/
theorem exists_pos_mul_one_sub_le_shootW_opt {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      c * (1 - x) ≤
        shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ (optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀) x := by
  let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  have hW_cont : ContinuousOn W (Icc 0 1) := continuousOn_shootW hγ ha₁_le ha₂ k_star
  have hW'_cont : ContinuousOn W' (Icc 0 1) := continuousOn_shootWDeriv hγ ha₁_le ha₂ k_star
  have hW1 : W 1 = 0 :=
    shootW_optShootParam_one_eq_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL.le
  have hW'1_neg : W' 1 < 0 :=
    shootWDeriv_optShootParam_one_lt_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  let d : ℝ := -W' 1
  have hd_pos : 0 < d := neg_pos.mpr hW'1_neg
  have hcont1 : ContinuousWithinAt W' (Icc 0 1) 1 := hW'_cont 1 ⟨zero_le_one, le_rfl⟩
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, W' t < -(d / 2) :=
    hcont1.eventually (Iio_mem_nhds (by dsimp [d]; linarith))
  obtain ⟨η, hη_pos, hη_mem⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ₀ : ℝ := min (1 / 2) (η / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hη_pos)
  have hδ₀_lt_one : δ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hnear1 : ∀ x ∈ Icc (1 - δ₀) 1, (d / 2) * (1 - x) ≤ W x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · rw [hW1]; simp
    · have hx_nn : 0 ≤ x := by linarith [hx.1, hδ₀_lt_one]
      have hsub_icc : Icc x 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx_nn le_rfl
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W W' hx_lt
        (hW_cont.mono hsub_icc)
        (fun s hs ↦ hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
          ⟨hx_nn.trans_lt hs.1, hs.2⟩)
      have hξ_dist : dist ξ 1 < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
        have h1 : 1 - ξ < 1 - x := by linarith [hξ.1]
        have h2 : 1 - x ≤ δ₀ := by linarith [hx.1]
        have h3 : δ₀ ≤ η / 2 := min_le_right _ _
        linarith
      have hξ_icc : ξ ∈ Icc (0 : ℝ) 1 := hsub_icc (Ioo_subset_Icc_self hξ)
      have hW'ξ : W' ξ < -(d / 2) := hη_mem ⟨hξ_dist, hξ_icc⟩
      rw [hW1, zero_sub] at hslope
      have hmul : -W x = W' ξ * (1 - x) := by
        have h1x_ne : (1 - x) ≠ 0 := (sub_pos.mpr hx_lt).ne'
        field_simp [h1x_ne] at hslope
        linarith
      have hle : W' ξ * (1 - x) ≤ -(d / 2) * (1 - x) :=
        mul_le_mul_of_nonneg_right hW'ξ.le (sub_pos.mpr hx_lt).le
      linarith
  have hne_left : (Icc (0 : ℝ) (1 - δ₀)).Nonempty := ⟨0, ⟨le_rfl, by linarith [hδ₀_lt_one]⟩⟩
  obtain ⟨m_pt, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn hne_left
    (hW_cont.mono (Icc_subset_Icc_right (by linarith [hδ₀_pos])))
  have hm_pos : 0 < W m_pt :=
    shootW_optShootParam_pos hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL m_pt
      ⟨hm_mem.1, hm_mem.2.trans_lt (by linarith [hδ₀_pos])⟩
  refine ⟨min (d / 2) (W m_pt), lt_min (half_pos hd_pos) hm_pos, fun x hx ↦ ?_⟩
  rcases le_total x (1 - δ₀) with hxl | hxr
  · calc
      min (d / 2) (W m_pt) * (1 - x) ≤ W m_pt * (1 - x) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hx.2)
      _ ≤ W m_pt * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hm_pos.le
      _ = W m_pt := mul_one _
      _ ≤ W x := hm_min ⟨hx.1, hxl⟩
  · calc
      min (d / 2) (W m_pt) * (1 - x) ≤ (d / 2) * (1 - x) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hx.2)
      _ ≤ W x := hnear1 x ⟨hxr, hx.2⟩

/-- `Y_k` is `C²([0, 1])` (`ContDiffOn ℝ 2 (shootY ... k) (Icc 0 1)`) for every `k : ℝ`. -/
theorem contDiffOn_two_shootY {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (k : ℝ) :
    ContDiffOn ℝ 2 (shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k) (Icc 0 1) := by
  let Y := shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k
  have hd1_eq : EqOn (iteratedDerivWithin 1 Y (Icc 0 1)) W (Icc 0 1) := fun x hx ↦ by
    rw [iteratedDerivWithin_one]
    exact (hasDerivWithinAt_shootY hγ ha₁_le ha₂ hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have hd2_eq : EqOn (iteratedDerivWithin 2 Y (Icc 0 1)) W' (Icc 0 1) := fun x hx ↦ by
    rw [iteratedDerivWithin_eq_iterate, Function.iterate_succ', Function.iterate_one,
      Function.comp_apply]
    have hcon : derivWithin (derivWithin Y (Icc 0 1)) (Icc 0 1) x =
        derivWithin W (Icc 0 1) x :=
      derivWithin_congr (fun y hy ↦ by
        rw [← iteratedDerivWithin_one]; exact hd1_eq hy) (by
        rw [← iteratedDerivWithin_one]; exact hd1_eq hx)
    rw [hcon]
    exact (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx).derivWithin
      (uniqueDiffOn_Icc_zero_one x hx)
  refine (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2)
    uniqueDiffOn_Icc_zero_one).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi2 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi2 with rfl | rfl | rfl
    · simpa [iteratedDerivWithin_zero] using continuousOn_shootY hγ ha₁_le ha₂ k
    · exact (continuousOn_shootW hγ ha₁_le ha₂ k).congr hd1_eq
    · exact (continuousOn_shootWDeriv hγ ha₁_le ha₂ k).congr hd2_eq
  · have hi1 : i = 0 ∨ i = 1 := by omega
    rcases hi1 with rfl | rfl
    · intro x hx
      simpa [iteratedDerivWithin_zero] using
        (hasDerivWithinAt_shootY hγ ha₁_le ha₂ hx).differentiableWithinAt
    · intro x hx
      exact ((hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
        hx).differentiableWithinAt).congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun y hy ↦ hd1_eq hy) (hd1_eq hx)

/-- Proposition (`prop: solution profile for Y_k^*`): `Q = Y_{k*}` is `C²([0, 1])`, strictly
increasing on `[0, 1]`, has bounded nonnegative derivative `0 ≤ Q' ≤ M` on `[0, 1]` with
`Q'(0) = C_L` and `Q'(1) = 0`, and satisfies `Q''(1) < 0` when `0 < C_L`. -/
theorem solution_profile_shooting {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
    let Q := shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
    ContDiffOn ℝ 2 Q (Icc 0 1) ∧
      StrictMonoOn Q (Icc 0 1) ∧
      derivWithin Q (Icc 0 1) 0 = C_L ∧
      derivWithin Q (Icc 0 1) 1 = 0 ∧
      derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) 1 < 0 ∧
      ∃ M > 0, ∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ derivWithin Q (Icc 0 1) x ∧ derivWithin Q (Icc 0 1) x ≤ M := by
  intro k_star Q
  let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  have hQ_cd : ContDiffOn ℝ 2 Q (Icc 0 1) :=
    contDiffOn_two_shootY hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα k_star
  have hd_eq : EqOn (derivWithin Q (Icc 0 1)) W (Icc 0 1) := fun x hx ↦
    (hasDerivWithinAt_shootY hγ ha₁_le ha₂ hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have hd2_1 : derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) 1 = W' 1 := by
    have hcon := derivWithin_congr hd_eq (hd_eq ⟨zero_le_one, le_rfl⟩)
    rw [hcon]
    exact (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
      ⟨zero_le_one, le_rfl⟩).derivWithin (uniqueDiffOn_Icc_zero_one 1 ⟨zero_le_one, le_rfl⟩)
  have hQ_mono : StrictMonoOn Q (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_shootY hγ ha₁_le ha₂ k_star)
      fun x hx ↦ ?_
    have hx' := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx
    rw [(hasDerivAt_shootY hγ ha₁_le ha₂ hx').deriv]
    exact shootW_optShootParam_pos hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL x
      ⟨hx'.1.le, hx'.2⟩
  refine ⟨hQ_cd, hQ_mono,
    (hd_eq ⟨le_rfl, zero_le_one⟩).trans (shootW_zero _ _ _ _ _ _ _ _ _ _ k_star),
    (hd_eq ⟨zero_le_one, le_rfl⟩).trans
      (shootW_optShootParam_one_eq_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL.le),
    hd2_1 ▸ shootWDeriv_optShootParam_one_lt_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL,
    shootBound σ γ δ a₀ a₁ p₀ α C_L k_star, shootBound_pos _ _ _ _ _ _ _ _ _, fun x hx ↦ ?_⟩
  rw [hd_eq hx]
  exact ⟨shootW_optShootParam_nonneg hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL x hx,
    (le_abs_self _).trans
      (abs_shootW_lt_shootBound hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx).le⟩

/-- Proposition (`prop: solution to HJB`): existence of a bounded `C²([0, 1])` solution
`Q = Y_{k*}` to `IsHJBSolution` with `0 ≤ Q' ≤ M` on `[0, 1]`. -/
theorem exists_hjb_solution {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    ∃ Q : ℝ → ℝ, ∃ M > 0,
      ContDiffOn ℝ 2 Q (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ derivWithin Q (Icc 0 1) x ∧ derivWithin Q (Icc 0 1) x ≤ M) ∧
      IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q := by
  let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
  let Q := shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  obtain ⟨hQ_cd, _, hQ0, hQ1, _, M, hM_pos, hQ_bd⟩ :=
    solution_profile_shooting hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  have hd_eq : EqOn (derivWithin Q (Icc 0 1)) (shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star)
      (Icc 0 1) := fun x hx ↦
    (hasDerivWithinAt_shootY hγ ha₁_le ha₂ hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have hQ_ode : ∀ r ∈ Icc (0 : ℝ) 1,
      (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r +
        (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ (derivWithin Q (Icc 0 1) r) -
        δ * r * derivWithin Q (Icc 0 1) r + extG a₀ a₁ a₂ cᵥ p₀ r - α * Q r = 0 := by
    intro r hr
    have hcon := derivWithin_congr hd_eq (hd_eq hr)
    have hd2_eq : derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) r =
        shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star r := by
      rw [hcon]
      exact (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hr).derivWithin
        (uniqueDiffOn_Icc_zero_one r hr)
    rw [hd2_eq, hd_eq hr, shootWDeriv_def, shootRHS_def]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2]; ring
  exact ⟨Q, M, hM_pos, hQ_cd, hQ_bd,
    isHJBSolution_of_ode hγ ha₀ ha₁ ha₁_le hcᵥ hp₀ hQ_cd hQ0 hQ1 hQ_ode⟩

/-- Uniqueness of `IsHJBSolution` on `[0, 1]`: every `C²([0, 1])` HJB solution in the bounded-price
regime agrees with `Y_{k*}` and its derivative agrees with `W_{k*}` on `[0, 1]`. -/
theorem isHJBSolution_eq_shootY {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ} {Q : ℝ → ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 ≤ C_L)
    (hQ : IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q) :
    let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
    ∀ x ∈ Icc (0 : ℝ) 1,
      Q x = shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x ∧
        derivWithin Q (Icc 0 1) x = shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x := by
  intro k_star
  obtain ⟨hQ_cd, hQ0, hQ1, hQ_lub⟩ := isHJBSolution_iff.mp hQ
  let W := derivWithin Q (Icc 0 1)
  let W' := derivWithin W (Icc 0 1)
  have hchar := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    uniqueDiffOn_Icc_zero_one).mp hQ_cd
  have hQ_cont : ContinuousOn Q (Icc 0 1) := by
    simpa [iteratedDerivWithin_zero] using hchar.1 0 (by decide)
  have hW_cont : ContinuousOn W (Icc 0 1) := by
    simpa [W, iteratedDerivWithin_one] using hchar.1 1 (by decide)
  have hQ_diff : DifferentiableOn ℝ Q (Icc 0 1) := by
    simpa [iteratedDerivWithin_zero] using hchar.2 0 (by decide)
  have hW_diff : DifferentiableOn ℝ W (Icc 0 1) := by
    simpa [W, iteratedDerivWithin_one] using hchar.2 1 (by decide)
  have hode : ∀ r ∈ Icc (0 : ℝ) 1,
      α * Q r = (1 / 2) * σ ^ 2 * W' r +
        (γ - 1) * (1 - r) ^ (γ / (γ - 1)) * extF γ (W r) -
        δ * r * W r + extG a₀ a₁ a₂ cᵥ p₀ r := fun r hr ↦
    (hQ_lub r hr).unique
      (isLUB_hjb_hamiltonian_general hγ ha₀ ha₁ ha₁_le hcᵥ hp₀ hr).2.2.2
  let k : ℝ := W' 0
  have hQ_init : Q 0 = shootInitY σ γ α C_L k := by
    have h0 := hode 0 ⟨le_rfl, zero_le_one⟩
    dsimp only [W] at h0
    rw [hQ0, extG_of_le_one ha₁_le, Real.zero_rpow ha₂.ne', mul_zero, sub_zero, Real.one_rpow,
      mul_one, mul_zero, zero_mul, sub_zero, add_zero] at h0
    rw [shootInitY_def]
    have h1 : α * Q 0 = (σ ^ 2 / 2) * k + (γ - 1) * extF γ C_L := by
      dsimp only [k]; linarith
    field_simp [hα.ne']; linarith
  have hQ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (W x) x := fun x hx ↦
    (hQ_diff x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hW_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt W (shootRHS σ γ δ a₀ a₁ a₂ cᵥ α p₀ x (Q x) (W x)) x := by
    intro x hx
    have hx_icc := Ioo_subset_Icc_self hx
    have hd := (hW_diff x hx_icc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    refine hd.congr_deriv ?_
    have hx_eq := hode x hx_icc
    rw [shootRHS_def]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2]; linarith
  have hpair_k : ∀ x ∈ Icc (0 : ℝ) 1,
      (Q x, W x) = shootPair σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k x := fun x hx ↦
    shootPair_unique hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hQ_cont hW_cont hQ_init hQ0
      hQ_deriv hW_deriv hx
  have hk_eq : k = k_star := by
    have h1 := congrArg Prod.snd (hpair_k 1 ⟨zero_le_one, le_rfl⟩)
    change W 1 = shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k 1 at h1
    dsimp only [W] at h1
    rw [hQ1] at h1
    exact (shootW_one_eq_zero_iff hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL).mp h1.symm
  intro x hx
  have hp := hpair_k x hx
  rw [hk_eq] at hp
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end ShootingProfile

end Papers.arxiv_2604_01402
