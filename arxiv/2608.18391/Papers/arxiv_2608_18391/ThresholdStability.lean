module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Method

import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadratic KL Stability, Implicit-Function Lipschitzness, and LLR Bounds for AQuTe-CUSUM

This module proves the quadratic stability estimates (`eq:part1` and `eq:part2`), continuity and
local Lipschitzness of the KL-optimal 1-bit quantization threshold `aquteOptThresh`, and uniform
boundedness of the one-step adaptive log-likelihood ratio `aquteLLR` from Step 2 of Theorem
`thm:wadd` (`ITW_Final_Final.tex:663-707`) in Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`).

## Main declarations

- `Papers.arxiv_2608_18391.klDistance_le_const_mul_sq`: quadratic upper bound
  `D(θ₁, θ; τ) ≤ C₁ * (θ - θ₁)^2` uniformly over `θ ∈ Θ₁` and `τ ∈ [τ_min, τ_max]` (`eq:part1`).
- `Papers.arxiv_2608_18391.assumptionA6_tau_min_lt_tau_max`,
  `Papers.arxiv_2608_18391.maxOneBitKL_eq_oneBitKL_aquteOptThresh`, and
  `Papers.arxiv_2608_18391.assumptionA6_maxOneBitKL_pos`: non-degeneracy of `[τ_min, τ_max]` and
  strict positivity of `maxOneBitKL` under `(A6)`.
- `Papers.arxiv_2608_18391.tendsto_aquteOptThresh` and
  `Papers.arxiv_2608_18391.aquteOptThresh_lipschitz_near`: continuity at `θ₁` and local
  Lipschitzness of `aquteOptThresh` via the implicit function theorem.
- `Papers.arxiv_2608_18391.maxOneBitKL_sub_aquteOptThresh_le_const_mul_sq`: quadratic KL regret
  bound `KL_M - KL(θ₁, τ⋆(θ)) ≤ C₄ * (θ - θ₁)^2` (`eq:part2`).
- `Papers.arxiv_2608_18391.abs_aquteLLR_le_of_A1_A3`: uniform bound on `|aquteLLR|`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Proof of Theorem `thm:wadd`, Step 2 (`eq:part1`, `eq:part2`,
  `ITW_Final_Final.tex:663-707`).

## Formalization notes

None in this stability module; all results are proved under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Calculus and Taylor-remainder helpers -/

private lemma isOpen_inter_preimage_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U : Set X} {V : Set Y} {f : X → Y}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContinuousOn f U) :
    IsOpen (U ∩ f ⁻¹' V) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  exact Filter.inter_mem (hU.mem_nhds hx.1)
    ((hf.continuousAt (hU.mem_nhds hx.1)).preimage_mem_nhds (hV.mem_nhds hx.2))

private lemma contDiffOn_binaryKLDiv_comp {n : WithTop ℕ∞} {O : Set (ℝ × ℝ)}
    {f g : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ n f O) (hg : ContDiffOn ℝ n g O)
    (hf01 : ∀ p ∈ O, f p ∈ Set.Ioo 0 1) (hg01 : ∀ p ∈ O, g p ∈ Set.Ioo 0 1) :
    ContDiffOn ℝ n (fun p ↦ binaryKLDiv (f p) (g p)) O := by
  have heq : (fun p ↦ binaryKLDiv (f p) (g p)) =
      fun p ↦ f p * Real.log (f p / g p) +
        (1 - f p) * Real.log ((1 - f p) / (1 - g p)) := by
    ext p; exact binaryKLDiv_def (f p) (g p)
  rw [heq]
  have hq_ne : ∀ p ∈ O, g p ≠ 0 := fun p hp ↦ (hg01 p hp).1.ne'
  have h1q_ne : ∀ p ∈ O, 1 - g p ≠ 0 := fun p hp ↦ (sub_pos.mpr (hg01 p hp).2).ne'
  have hr1_ne : ∀ p ∈ O, f p / g p ≠ 0 :=
    fun p hp ↦ (div_pos (hf01 p hp).1 (hg01 p hp).1).ne'
  have hr2_ne : ∀ p ∈ O, (1 - f p) / (1 - g p) ≠ 0 :=
    fun p hp ↦ (div_pos (sub_pos.mpr (hf01 p hp).2) (sub_pos.mpr (hg01 p hp).2)).ne'
  exact (hf.mul ((hf.div hg hq_ne).log hr1_ne)).add
    ((contDiffOn_const.sub hf).mul
      (((contDiffOn_const.sub hf).div (contDiffOn_const.sub hg) h1q_ne).log hr2_ne))

private lemma contDiffOn_fderiv_apply {m : ℕ} {O : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f O) (v : ℝ × ℝ) :
    ContDiffOn ℝ m (fun p ↦ fderiv ℝ f p v) O := by
  have hdf : ContDiffOn ℝ m (fderiv ℝ f) O := fun p hp ↦
    (((hf p hp).contDiffAt (hO.mem_nhds hp)).fderiv_right_succ).contDiffWithinAt
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffOn.comp hdf (mapsTo_univ _ _)

private lemma contDiffOn_fderiv_apply_real {m : ℕ} {U : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ m (fun x ↦ fderiv ℝ f x 1) U := by
  have hdf : ContDiffOn ℝ m (fderiv ℝ f) U := fun x hx ↦
    (((hf x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right_succ).contDiffWithinAt
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffOn.comp hdf
    (mapsTo_univ _ _)

private lemma hasDerivAt_fst_section {O : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f O) {x y : ℝ} (hxy : (x, y) ∈ O) :
    HasDerivAt (fun t ↦ f (t, y)) (fderiv ℝ f (x, y) (1, 0)) x := by
  have hcd : ContDiffAt ℝ 1 f (x, y) := (hf _ hxy).contDiffAt (hO.mem_nhds hxy)
  have hfd : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    (hcd.differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hfd.comp_hasDerivAt x hline

private lemma hasDerivAt_snd_section {O : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f O) {x y : ℝ} (hxy : (x, y) ∈ O) :
    HasDerivAt (fun t ↦ f (x, t)) (fderiv ℝ f (x, y) (0, 1)) y := by
  have hcd : ContDiffAt ℝ 1 f (x, y) := (hf _ hxy).contDiffAt (hO.mem_nhds hxy)
  have hfd : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    (hcd.differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hfd.comp_hasDerivAt y hline

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma taylor_second_order_bound_of_deriv_zero {a b x₀ M : ℝ} {U : Set ℝ}
    {f : ℝ → ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (hx₀ : x₀ ∈ Set.Icc a b) (hd0 : deriv f x₀ = 0)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv 2 f y| ≤ M) :
    ∀ x ∈ Set.Icc a b, |f x - f x₀| ≤ (M / 2) * (x - x₀) ^ 2 := by
  intro x hx
  rcases eq_or_ne x₀ x with rfl | hne
  · simp
  have huIcc : Set.uIcc x₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ hx
  have hf_on : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) f (Set.uIcc x₀ x) :=
    hf.mono (huIcc.trans hsub)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf_on
  have hξ_mem : ξ ∈ Set.Icc a b := huIcc (Set.Ioo_subset_Icc_self hξ)
  have hdiff₀ : DifferentiableAt ℝ f x₀ :=
    ((hf x₀ (hsub hx₀)).contDiffAt (hU.mem_nhds (hsub hx₀))).differentiableAt (by norm_num)
  have hdw : derivWithin f (Set.uIcc x₀ x) x₀ = deriv f x₀ :=
    hdiff₀.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc hne x₀ Set.left_mem_uIcc)
  have htay : taylorWithinEval f 1 (Set.uIcc x₀ x) x₀ x = f x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDerivWithin_zero, iteratedDerivWithin_one, hdw, hd0]
  rw [htay] at hrem
  have hfact : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hrem, hfact, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hξ_bound := hM ξ hξ_mem
  nlinarith [sq_nonneg (x - x₀)]

/-! ### 2. Quadratic upper bound on `klDistance` (`eq:part1`) -/

private lemma binaryKLDiv_le_neg_log_of_mem_Icc {p q δ : ℝ} (hδ_pos : 0 < δ)
    (hp : p ∈ Set.Icc δ (1 - δ)) (hq : q ∈ Set.Icc δ (1 - δ)) :
    binaryKLDiv p q ≤ -Real.log δ := by
  have hp0 : 0 < p := lt_of_lt_of_le hδ_pos hp.1
  have hq0 : 0 < q := lt_of_lt_of_le hδ_pos hq.1
  have hp1 : p ≤ 1 := le_trans hp.2 (sub_le_self 1 hδ_pos.le)
  have hq1_le : 1 - p ≤ 1 := sub_le_self 1 hp0.le
  have h1q : δ ≤ 1 - q := le_sub_comm.mpr hq.2
  have h1q_pos : 0 < 1 - q := lt_of_lt_of_le hδ_pos h1q
  have h1p_pos : 0 < 1 - p := lt_of_lt_of_le hδ_pos (le_sub_comm.mpr hp.2)
  have hlog1 : Real.log (p / q) ≤ -Real.log δ := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos hp0 hq0) (div_le_div₀ zero_le_one hp1 hδ_pos hq.1)
  have hlog2 : Real.log ((1 - p) / (1 - q)) ≤ -Real.log δ := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos h1p_pos h1q_pos) (div_le_div₀ zero_le_one hq1_le hδ_pos h1q)
  rw [binaryKLDiv_def]
  have h1 := mul_le_mul_of_nonneg_left hlog1 hp0.le
  have h2 := mul_le_mul_of_nonneg_left hlog2 h1p_pos.le
  linarith

/-- Quadratic upper bound on `klDistance` (`eq:part1`, `ITW_Final_Final.tex:671-678`):
under `(A1)`–`(A3)`, there exists `C₁ > 0` such that
`klDistance P_X θ₁ θ τ ≤ C₁ * (θ - θ₁) ^ 2` for all `θ ∈ Θ₁` and `τ ∈ [τ_min, τ_max]`. -/
theorem klDistance_le_const_mul_sq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₁ τ_min τ_max : ℝ)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hle : τ_min ≤ τ_max) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max,
      klDistance P_X θ₁ θ τ ≤ C₁ * (θ - θ₁) ^ 2 := by
  obtain ⟨_, hθ₁_int⟩ := hA1
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int
  obtain ⟨U, hU, hU_sub, hcd⟩ := hA2
  obtain ⟨δ, hδ, hbounds⟩ := hA3
  let q : ℝ × ℝ → ℝ := fun p ↦ cdf (P_X p.1) p.2
  have hU'_open : IsOpen (U ∩ q ⁻¹' Set.Ioo 0 1) :=
    isOpen_inter_preimage_of_continuousOn hU isOpen_Ioo hcd.continuousOn
  have hq01 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, q (θ, τ) ∈ Set.Ioo 0 1 := by
    intro θ hθ τ hτ
    have hb := hbounds θ hθ τ hτ
    exact ⟨lt_of_lt_of_le hδ.1 hb.1, lt_of_le_of_lt hb.2 (by linarith [hδ.1])⟩
  have hsub_prod : ({θ₁} : Set ℝ) ×ˢ Set.Icc τ_min τ_max ⊆ U ∩ q ⁻¹' Set.Ioo 0 1 := by
    rintro ⟨θ, τ⟩ ⟨hθ, hτ⟩
    have hθ_eq : θ = θ₁ := hθ
    rw [hθ_eq]
    exact ⟨hU_sub ⟨hθ₁_mem, hτ⟩, hq01 θ₁ hθ₁_mem τ hτ⟩
  obtain ⟨V, W, hV, hW, hθ₁_V, hIcc_W, hVW_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU'_open hsub_prod
  have hV_mem : θ₁ ∈ V := hθ₁_V (Set.mem_singleton θ₁)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV θ₁ hV_mem
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hr₀_lt : r₀ < r := half_lt_self hr_pos
  have hr₀_sub : Set.Icc (θ₁ - r₀) (θ₁ + r₀) ⊆ V := fun θ hθ ↦ hr_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hθ.1, hθ.2]
  let O : Set (ℝ × ℝ) := V ×ˢ W
  have hO_open : IsOpen O := hV.prod hW
  have hO_sub : O ⊆ U ∩ q ⁻¹' Set.Ioo 0 1 := hVW_sub
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ klDistance P_X θ₁ p.1 p.2
  have hΨ_cd : ContDiffOn ℝ 3 Ψ O := by
    have hq_cd : ContDiffOn ℝ 3 q O := hcd.mono (hO_sub.trans Set.inter_subset_left)
    have hq₁_cd : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ q (θ₁, p.2)) O :=
      hq_cd.comp (contDiffOn_const.prodMk contDiffOn_snd) fun p hp ↦ ⟨hV_mem, hp.2⟩
    have heq : Ψ = fun p ↦ binaryKLDiv (q (θ₁, p.2)) (q p) := by
      ext p; exact klDistance_def P_X θ₁ p.1 p.2
    rw [heq]
    refine contDiffOn_binaryKLDiv_comp hq₁_cd hq_cd (fun p hp ↦ ?_) (fun p hp ↦ (hO_sub hp).2)
    have hmem : (θ₁, p.2) ∈ O := ⟨hV_mem, hp.2⟩
    exact (hO_sub hmem).2
  let D₁Ψ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Ψ p (1, 0)
  have hD₁Ψ_cd : ContDiffOn ℝ 2 D₁Ψ O :=
    contDiffOn_fderiv_apply (m := 2) hO_open hΨ_cd (1, 0)
  let D₁₁Ψ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ D₁Ψ p (1, 0)
  have hD₁₁Ψ_cont : ContinuousOn D₁₁Ψ O :=
    (contDiffOn_fderiv_apply (m := 0) hO_open (hD₁Ψ_cd.of_le (by norm_num)) (1, 0)).continuousOn
  let K : Set (ℝ × ℝ) := Set.Icc (θ₁ - r₀) (θ₁ + r₀) ×ˢ Set.Icc τ_min τ_max
  have hK_ne : K.Nonempty := ⟨(θ₁, τ_min), ⟨by linarith, by linarith⟩, le_rfl, hle⟩
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    (hD₁₁Ψ_cont.abs.mono (Set.prod_mono hr₀_sub hIcc_W))
  let M : ℝ := |D₁₁Ψ p_max|
  have hlogδ_pos : 0 < -Real.log δ :=
    neg_pos.mpr (Real.log_neg hδ.1 (lt_trans hδ.2 (by norm_num)))
  let C₁ : ℝ := max (M / 2) (max (-Real.log δ / r₀ ^ 2) 1)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C₁, hC₁_pos, fun θ hθ τ hτ ↦ ?_⟩
  by_cases hnear : θ ∈ Set.Icc (θ₁ - r₀) (θ₁ + r₀)
  · let g : ℝ → ℝ := fun θ' ↦ Ψ (θ', τ)
    have hV_τ : ∀ θ' ∈ V, (θ', τ) ∈ O := fun θ' hθ' ↦ ⟨hθ', hIcc_W hτ⟩
    have hg_cd : ContDiffOn ℝ 2 g V :=
      (hΨ_cd.of_le (by norm_num)).comp (contDiffOn_id.prodMk contDiffOn_const) hV_τ
    have hg_deriv : ∀ θ' ∈ V, deriv g θ' = D₁Ψ (θ', τ) := fun θ' hθ' ↦
      (hasDerivAt_fst_section hO_open (hΨ_cd.of_le (by norm_num)) (hV_τ θ' hθ')).deriv
    have hg_d1 : deriv g θ₁ = 0 := by
      have hmin : IsLocalMin (fun θ' ↦ Ψ (θ', τ)) θ₁ := by
        refine Filter.Eventually.mono (hV.mem_nhds hV_mem) fun θ' hθ' ↦ ?_
        have hself : Ψ (θ₁, τ) = 0 := klDistance_self P_X θ₁ τ
        have hnn : 0 ≤ Ψ (θ', τ) := klDistance_nonneg (hO_sub (hV_τ θ' hθ')).2
        linarith
      have hd := hasDerivAt_fst_section hO_open (hΨ_cd.of_le (by norm_num)) (hV_τ θ₁ hV_mem)
      exact hd.deriv.trans (hmin.hasDerivAt_eq_zero hd)
    have hg_d2 : ∀ y ∈ Set.Icc (θ₁ - r₀) (θ₁ + r₀), |iteratedDeriv 2 g y| ≤ M := by
      intro y hy
      have hyV : y ∈ V := hr₀_sub hy
      have heq_nhds : deriv g =ᶠ[𝓝 y] fun θ' ↦ D₁Ψ (θ', τ) :=
        Filter.Eventually.mono (hV.mem_nhds hyV) hg_deriv
      have hd_D₁ : HasDerivAt (fun θ' ↦ D₁Ψ (θ', τ)) (D₁₁Ψ (y, τ)) y :=
        hasDerivAt_fst_section hO_open (hD₁Ψ_cd.of_le (by norm_num)) (hV_τ y hyV)
      rw [iteratedDeriv_two_eq_deriv_deriv, heq_nhds.deriv_eq, hd_D₁.deriv]
      exact hp_max ⟨hy, hτ⟩
    have htay := taylor_second_order_bound_of_deriv_zero hV hr₀_sub hg_cd
      ⟨by linarith, by linarith⟩ hg_d1 hg_d2 θ hnear
    have hself : g θ₁ = 0 := klDistance_self P_X θ₁ τ
    have hle_M : g θ ≤ (M / 2) * (θ - θ₁) ^ 2 := by
      have habs := le_trans (le_abs_self _) htay
      simpa [hself] using habs
    exact hle_M.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hdist : r₀ < |θ - θ₁| := by
      by_contra hle_abs
      push Not at hle_abs
      have h12 := abs_sub_le_iff.mp hle_abs
      exact hnear ⟨by linarith [h12.2], by linarith [h12.1]⟩
    have hkl_le : klDistance P_X θ₁ θ τ ≤ -Real.log δ := by
      rw [klDistance_def]
      exact binaryKLDiv_le_neg_log_of_mem_Icc hδ.1 (hbounds θ₁ hθ₁_mem τ hτ)
        (hbounds θ hθ τ hτ)
    have hsq : r₀ ^ 2 ≤ (θ - θ₁) ^ 2 := by
      rw [← sq_abs (θ - θ₁)]
      exact pow_le_pow_left₀ hr₀_pos.le hdist.le 2
    have hbound : -Real.log δ ≤ (-Real.log δ / r₀ ^ 2) * (θ - θ₁) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr₀_pos)]
      exact mul_le_mul_of_nonneg_left hsq hlogδ_pos.le
    have hle_C₁ : -Real.log δ / r₀ ^ 2 ≤ C₁ :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact hkl_le.trans (hbound.trans (mul_le_mul_of_nonneg_right hle_C₁ (sq_nonneg _)))

/-! ### 3. Properties of `(A6)`, continuity, and IFT local Lipschitzness of `aquteOptThresh` -/

/-- Under `(A6)`, `[τ_min, τ_max]` has nonempty interior: `τ_min < τ_max`. -/
theorem assumptionA6_tau_min_lt_tau_max {P_X : ℝ → Measure ℝ}
    {θ₀ θ₁ τ_min τ_max : ℝ} (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    τ_min < τ_max := by
  obtain ⟨r, hr, τ_star, hmax, _⟩ := hA6
  have hIcc_int : interior (Set.Icc τ_min τ_max) = Set.Ioo τ_min τ_max := interior_Icc
  have hmem : τ_star θ₁ ∈ Set.Ioo τ_min τ_max :=
    hIcc_int ▸ (hmax θ₁ (Metric.mem_ball_self hr)).1
  exact hmem.1.trans hmem.2

/-- Under `(A6)`, `maxOneBitKL` equals `oneBitKL` evaluated at `aquteOptThresh ... θ₁`. -/
theorem maxOneBitKL_eq_oneBitKL_aquteOptThresh {P_X : ℝ → Measure ℝ}
    {θ₀ θ₁ τ_min τ_max : ℝ} (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    maxOneBitKL P_X θ₀ θ₁ τ_min τ_max =
      oneBitKL P_X θ₀ θ₁ (aquteOptThresh P_X θ₀ τ_min τ_max θ₁) := by
  obtain ⟨r, hr, τ_star, hmax, _⟩ := hA6
  obtain ⟨hint, hstrict⟩ := hmax θ₁ (Metric.mem_ball_self hr)
  have hmem : τ_star θ₁ ∈ Set.Icc τ_min τ_max := interior_subset hint
  rw [aquteOptThresh_eq_of_strictMax hmem hstrict, maxOneBitKL_def]
  have hle : ∀ y ∈ oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max,
      y ≤ oneBitKL P_X θ₀ θ₁ (τ_star θ₁) := by
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases hne : τ = τ_star θ₁
    · subst hne; exact le_rfl
    · exact (hstrict τ hτ hne).le
  have hne : (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ hmem⟩
  exact le_antisymm (csSup_le hne hle)
    (le_csSup ⟨oneBitKL P_X θ₀ θ₁ (τ_star θ₁), hle⟩ (Set.mem_image_of_mem _ hmem))

/-- Under `(A6)` and strict positivity `h0`, the maximal 1-bit KL information is positive. -/
theorem assumptionA6_maxOneBitKL_pos {P_X : ℝ → Measure ℝ}
    {θ₀ θ₁ τ_min τ_max : ℝ}
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    0 < maxOneBitKL P_X θ₀ θ₁ τ_min τ_max := by
  obtain ⟨r, hr, τ_star, hmax, h2nd⟩ := hA6
  obtain ⟨hint, hstrict⟩ := hmax θ₁ (Metric.mem_ball_self hr)
  have hIcc_int : interior (Set.Icc τ_min τ_max) = Set.Ioo τ_min τ_max := interior_Icc
  have hmem_Ioo : τ_star θ₁ ∈ Set.Ioo τ_min τ_max := hIcc_int ▸ hint
  have hmem : τ_star θ₁ ∈ Set.Icc τ_min τ_max := interior_subset hint
  have hlt_min : τ_min < τ_star θ₁ := hmem_Ioo.1
  have hle_min_max : τ_min ≤ τ_max := (hlt_min.trans hmem_Ioo.2).le
  have hkl_min_nn : 0 ≤ oneBitKL P_X θ₀ θ₁ τ_min :=
    oneBitKL_nonneg (h0 τ_min ⟨le_rfl, hle_min_max⟩)
  have hkl_lt : oneBitKL P_X θ₀ θ₁ τ_min < oneBitKL P_X θ₀ θ₁ (τ_star θ₁) :=
    hstrict τ_min ⟨le_rfl, hle_min_max⟩ hlt_min.ne
  rw [maxOneBitKL_eq_oneBitKL_aquteOptThresh ⟨r, hr, τ_star, hmax, h2nd⟩,
    aquteOptThresh_eq_of_strictMax hmem hstrict]
  exact lt_of_le_of_lt hkl_min_nn hkl_lt

private lemma exists_open_prod_oneBitKL (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ)
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cd : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
      ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) :
    ∃ V W : Set ℝ, IsOpen V ∧ IsOpen W ∧ θ₁ ∈ V ∧ Set.Icc τ_min τ_max ⊆ W ∧
      V ⊆ interior Θ₁ ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ oneBitKL P_X θ₀ p.1 p.2) (V ×ˢ W) := by
  obtain ⟨_, hθ₁_int⟩ := hA1
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int
  obtain ⟨U, hU, hU_sub, hcd⟩ := hA2
  obtain ⟨δ, hδ, hbounds⟩ := hA3
  obtain ⟨U₀, hU₀, hU₀_sub, hcd₀⟩ := h0_cd
  let q : ℝ × ℝ → ℝ := fun p ↦ cdf (P_X p.1) p.2
  let q₀ : ℝ → ℝ := cdf (P_X θ₀)
  have hU_open : IsOpen (U ∩ q ⁻¹' Set.Ioo 0 1) :=
    isOpen_inter_preimage_of_continuousOn hU isOpen_Ioo hcd.continuousOn
  have hU₀_open : IsOpen (U₀ ∩ q₀ ⁻¹' Set.Ioo 0 1) :=
    isOpen_inter_preimage_of_continuousOn hU₀ isOpen_Ioo hcd₀.continuousOn
  let S : Set (ℝ × ℝ) :=
    (U ∩ q ⁻¹' Set.Ioo 0 1) ∩ (interior Θ₁ ×ˢ (U₀ ∩ q₀ ⁻¹' Set.Ioo 0 1))
  have hS_open : IsOpen S := hU_open.inter (isOpen_interior.prod hU₀_open)
  have hS_sub : ({θ₁} : Set ℝ) ×ˢ Set.Icc τ_min τ_max ⊆ S := by
    refine Set.prod_subset_iff.mpr fun θ hθ τ hτ ↦ ?_
    rw [Set.mem_singleton_iff.mp hθ]
    have hb := hbounds θ₁ hθ₁_mem τ hτ
    have hq_01 : q (θ₁, τ) ∈ Set.Ioo 0 1 :=
      ⟨lt_of_lt_of_le hδ.1 hb.1, lt_of_le_of_lt hb.2 (by linarith [hδ.1])⟩
    exact ⟨⟨hU_sub ⟨hθ₁_mem, hτ⟩, hq_01⟩, hθ₁_int, hU₀_sub hτ, h0 τ hτ⟩
  obtain ⟨V₀, W, hV₀, hW, hθ₁_V₀, hIcc_W, hV₀W_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hS_open hS_sub
  let V : Set ℝ := V₀ ∩ interior Θ₁
  have hVW_sub : V ×ˢ W ⊆ S :=
    (Set.prod_mono Set.inter_subset_left Subset.rfl).trans hV₀W_sub
  have hkl_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ oneBitKL P_X θ₀ p.1 p.2) (V ×ˢ W) := by
    have hq_cd : ContDiffOn ℝ 2 q (V ×ˢ W) :=
      (hcd.of_le (by norm_num)).mono
        (hVW_sub.trans (Set.inter_subset_left.trans Set.inter_subset_left))
    have hq₀_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ q₀ p.2) (V ×ˢ W) :=
      hcd₀.comp contDiffOn_snd fun p hp ↦ (hVW_sub hp).2.2.1
    have heq : (fun p : ℝ × ℝ ↦ oneBitKL P_X θ₀ p.1 p.2) =
        fun p : ℝ × ℝ ↦ binaryKLDiv (q p) (q₀ p.2) := by
      ext p; rw [oneBitKL_def, klDistance_def]
    rw [heq]
    exact contDiffOn_binaryKLDiv_comp hq_cd hq₀_cd
      (fun p hp ↦ (hVW_sub hp).1.2) (fun p hp ↦ (hVW_sub hp).2.2.2)
  exact ⟨V, W, hV₀.inter isOpen_interior, hW, ⟨hθ₁_V₀ (Set.mem_singleton θ₁), hθ₁_int⟩,
    hIcc_W, Set.inter_subset_right, hkl_cd⟩

/-- Continuity of the KL-optimal 1-bit quantization threshold `aquteOptThresh` at `θ₁`. -/
theorem tendsto_aquteOptThresh (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ)
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cd : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
      ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    Tendsto (aquteOptThresh P_X θ₀ τ_min τ_max) (𝓝 θ₁)
      (𝓝 (aquteOptThresh P_X θ₀ τ_min τ_max θ₁)) := by
  obtain ⟨r, hr, τ_star, hmax, h2nd⟩ := hA6
  obtain ⟨hint₁, hstrict₁⟩ := hmax θ₁ (Metric.mem_ball_self hr)
  have hmem₁ : τ_star θ₁ ∈ Set.Icc τ_min τ_max := interior_subset hint₁
  let τ_opt : ℝ → ℝ := aquteOptThresh P_X θ₀ τ_min τ_max
  let τ0 : ℝ := τ_star θ₁
  have hopt₁ : τ_opt θ₁ = τ0 := aquteOptThresh_eq_of_strictMax hmem₁ hstrict₁
  change Tendsto τ_opt (𝓝 θ₁) (𝓝 (τ_opt θ₁))
  rw [hopt₁, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, W, hV, hW, hθ₁_V, hIcc_W, _, hφ_cd⟩ :=
    exists_open_prod_oneBitKL P_X Θ₁ θ₀ θ₁ τ_min τ_max h0 h0_cd hA1 hA2 hA3
  have hle_τ : τ_min ≤ τ_max :=
    (assumptionA6_tau_min_lt_tau_max ⟨r, hr, τ_star, hmax, h2nd⟩).le
  let φ : ℝ × ℝ → ℝ := fun p ↦ oneBitKL P_X θ₀ p.1 p.2
  let K : Set ℝ := Set.Icc τ_min τ_max \ Metric.ball τ0 ε
  by_cases hK_empty : K = ∅
  · refine Filter.Eventually.of_forall fun θ ↦ ?_
    have hnot : τ_opt θ ∉ K := by rw [hK_empty]; exact Set.notMem_empty _
    by_contra hnot_ball
    exact hnot ⟨aquteOptThresh_mem hle_τ, fun hmem ↦ hnot_ball (Metric.mem_ball.mp hmem)⟩
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    have hK_comp : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    have hφ_cont_K : ContinuousOn (fun τ ↦ φ (θ₁, τ)) K :=
      hφ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hθ₁_V, hIcc_W hτ.1⟩
    obtain ⟨τ', hτ', hmax_K⟩ := hK_comp.exists_isMaxOn hK_ne hφ_cont_K
    have hne' : τ' ≠ τ0 := fun heq ↦ hτ'.2 (heq ▸ Metric.mem_ball_self hε)
    let m : ℝ := φ (θ₁, τ')
    let M : ℝ := φ (θ₁, τ0)
    have hm_lt : m < M := hstrict₁ τ' hτ'.1 hne'
    let η : ℝ := (M - m) / 2
    have hη_eq : m + η = M - η := by dsimp only [η]; ring
    have hη_pos : 0 < η := half_pos (sub_pos.mpr hm_lt)
    have hS_open : IsOpen ((V ×ˢ W) ∩ φ ⁻¹' Set.Iio (m + η)) :=
      isOpen_inter_preimage_of_continuousOn (hV.prod hW) isOpen_Iio hφ_cd.continuousOn
    have hS_sub : ({θ₁} : Set ℝ) ×ˢ K ⊆ (V ×ˢ W) ∩ φ ⁻¹' Set.Iio (m + η) := by
      refine Set.prod_subset_iff.mpr fun θ hθ τ hτ ↦ ?_
      rw [Set.mem_singleton_iff.mp hθ]
      exact ⟨⟨hθ₁_V, hIcc_W hτ.1⟩, lt_of_le_of_lt (hmax_K hτ) (lt_add_of_pos_right m hη_pos)⟩
    obtain ⟨V_ε, W_ε, hV_ε, _, hθ₁_Vε, hK_Wε, hVεWε_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hK_comp hS_open hS_sub
    have hcont_θ : ContinuousAt (fun θ ↦ φ (θ, τ0)) θ₁ :=
      (hφ_cd.continuousOn.continuousAt ((hV.prod hW).mem_nhds ⟨hθ₁_V, hIcc_W hmem₁⟩)).comp
        (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hcont_θ.eventually (Ioi_mem_nhds (sub_lt_self M hη_pos)),
      hV_ε.mem_nhds (hθ₁_Vε (Set.mem_singleton θ₁)), Metric.ball_mem_nhds θ₁ hr]
      with θ hMθ hVθ hballθ
    have hex : ∃ τ ∈ Set.Icc τ_min τ_max, ∀ τ'' ∈ Set.Icc τ_min τ_max,
        oneBitKL P_X θ₀ θ τ'' ≤ oneBitKL P_X θ₀ θ τ := by
      obtain ⟨hintθ, hstrictθ⟩ := hmax θ hballθ
      refine ⟨τ_star θ, interior_subset hintθ, fun τ'' hτ'' ↦ ?_⟩
      by_cases he : τ'' = τ_star θ
      · subst he; exact le_rfl
      · exact (hstrictθ τ'' hτ'' he).le
    have hge_M : M - η < φ (θ, τ_opt θ) := lt_of_lt_of_le hMθ (aquteOptThresh_max hex hmem₁)
    by_contra hnot_ball
    have hmem_K : τ_opt θ ∈ K :=
      ⟨aquteOptThresh_mem hle_τ, fun hmem ↦ hnot_ball (Metric.mem_ball.mp hmem)⟩
    have hlt_M : φ (θ, τ_opt θ) < m + η := (hVεWε_sub ⟨hVθ, hK_Wε hmem_K⟩).2
    linarith [hη_eq]

/-- Local Lipschitzness of `aquteOptThresh` near `θ₁` via the implicit function theorem. -/
theorem aquteOptThresh_lipschitz_near (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ)
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cd : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
      ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    ∃ r₁ > 0, ∃ C₂ > 0, ∀ θ ∈ Metric.ball θ₁ r₁,
      |aquteOptThresh P_X θ₀ τ_min τ_max θ - aquteOptThresh P_X θ₀ τ_min τ_max θ₁| ≤
        C₂ * |θ - θ₁| := by
  have hA6' : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max := hA6
  obtain ⟨r, hr, τ_star, hmax, h2nd⟩ := hA6
  obtain ⟨hint₁, hstrict₁⟩ := hmax θ₁ (Metric.mem_ball_self hr)
  let τ0 : ℝ := τ_star θ₁
  have hIcc_int : interior (Set.Icc τ_min τ_max) = Set.Ioo τ_min τ_max := interior_Icc
  have hτ0_Ioo : τ0 ∈ Set.Ioo τ_min τ_max := hIcc_int ▸ hint₁
  have hτ0_Icc : τ0 ∈ Set.Icc τ_min τ_max := interior_subset hint₁
  let τ_opt : ℝ → ℝ := aquteOptThresh P_X θ₀ τ_min τ_max
  have hopt₁ : τ_opt θ₁ = τ0 := aquteOptThresh_eq_of_strictMax hτ0_Icc hstrict₁
  obtain ⟨V, W, hV, hW, hθ₁_V, hIcc_W, _, hφ_cd⟩ :=
    exists_open_prod_oneBitKL P_X Θ₁ θ₀ θ₁ τ_min τ_max h0 h0_cd hA1 hA2 hA3
  let O : Set (ℝ × ℝ) := V ×ˢ W
  have hO_open : IsOpen O := hV.prod hW
  let φ : ℝ × ℝ → ℝ := fun p ↦ oneBitKL P_X θ₀ p.1 p.2
  let F : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1)
  have hF_cd : ContDiffOn ℝ 1 F O := contDiffOn_fderiv_apply (m := 1) hO_open hφ_cd (0, 1)
  have hu_mem : (θ₁, τ0) ∈ O := ⟨hθ₁_V, hIcc_W hτ0_Icc⟩
  have hF_at : ContDiffAt ℝ 1 F (θ₁, τ0) := (hF_cd _ hu_mem).contDiffAt (hO_open.mem_nhds hu_mem)
  have hφ_deriv : ∀ θ ∈ V, ∀ τ ∈ W, deriv (fun t ↦ φ (θ, t)) τ = F (θ, τ) := fun θ hθ τ hτ ↦
    (hasDerivAt_snd_section hO_open (hφ_cd.of_le (by norm_num)) ⟨hθ, hτ⟩).deriv
  have hF_d2 : fderiv ℝ F (θ₁, τ0) (0, 1) = iteratedDeriv 2 (oneBitKL P_X θ₀ θ₁) τ0 := by
    have hd_F : HasDerivAt (fun t ↦ F (θ₁, t)) (fderiv ℝ F (θ₁, τ0) (0, 1)) τ0 :=
      hasDerivAt_snd_section hO_open hF_cd hu_mem
    have heq_nhds : deriv (oneBitKL P_X θ₀ θ₁) =ᶠ[𝓝 τ0] fun t ↦ F (θ₁, t) :=
      Filter.Eventually.mono (hW.mem_nhds (hIcc_W hτ0_Icc)) fun t ht ↦ hφ_deriv θ₁ hθ₁_V t ht
    rw [iteratedDeriv_two_eq_deriv_deriv, heq_nhds.deriv_eq, hd_F.deriv]
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ F (θ₁, τ0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL1_ne : L 1 ≠ 0 := by
    change fderiv ℝ F (θ₁, τ0) (0, 1) ≠ 0
    rw [hF_d2]
    exact h2nd.ne
  have hLx : ∀ y : ℝ, L y = y * L 1 := fun y ↦ by
    simpa [smul_eq_mul] using L.map_smul y (1 : ℝ)
  let Linv : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hL_inv : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := Linv)
      (ContinuousLinearMap.ext fun x ↦ ?_) (ContinuousLinearMap.ext fun x ↦ ?_)
    · change L ((L 1)⁻¹ * x) = x; rw [hLx]; field_simp
    · calc (Linv ∘L L) x = (L 1)⁻¹ * L x := rfl
        _ = (L 1)⁻¹ * (x * L 1) := by rw [hLx x]
        _ = x := by field_simp
  have h1_ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let ψ : ℝ → ℝ := hF_at.implicitFunction h1_ne hL_inv
  have hψ_deriv := hF_at.hasStrictFDerivAt_implicitFunction h1_ne hL_inv
  let Lψ : ℝ →L[ℝ] ℝ :=
    -(fderiv ℝ F (θ₁, τ0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
      (fderiv ℝ F (θ₁, τ0) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hψ_lip : ∀ᶠ θ in 𝓝 θ₁, |ψ θ - ψ θ₁| ≤ (‖Lψ‖ + 1) * |θ - θ₁| := by
    filter_upwards [hψ_deriv.hasFDerivAt.isLittleO.bound zero_lt_one] with θ hθ
    have htri : ‖ψ θ - ψ θ₁‖ ≤ ‖ψ θ - ψ θ₁ - Lψ (θ - θ₁)‖ + ‖Lψ (θ - θ₁)‖ := by
      simpa using norm_add_le (ψ θ - ψ θ₁ - Lψ (θ - θ₁)) (Lψ (θ - θ₁))
    have hL_bound : ‖Lψ (θ - θ₁)‖ ≤ ‖Lψ‖ * ‖θ - θ₁‖ := Lψ.le_opNorm _
    simp only [Real.norm_eq_abs, one_mul] at hθ htri hL_bound
    linarith
  have htend := tendsto_aquteOptThresh P_X Θ₁ θ₀ θ₁ τ_min τ_max h0 h0_cd hA1 hA2 hA3 hA6'
  change Tendsto τ_opt (𝓝 θ₁) (𝓝 (τ_opt θ₁)) at htend
  rw [hopt₁] at htend
  have hψ_iff_θ : ∀ᶠ θ in 𝓝 θ₁, F (θ, τ_opt θ) = F (θ₁, τ0) ↔ ψ θ = τ_opt θ :=
    (tendsto_id.prodMk_nhds htend).eventually
      (hF_at.eventually_apply_eq_iff_implicitFunction h1_ne hL_inv)
  have hF_zero₁ : F (θ₁, τ0) = 0 := by
    have hloc : IsLocalMax (fun t ↦ φ (θ₁, t)) τ0 := by
      refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds hτ0_Ioo) fun t ht ↦ ?_
      by_cases he : t = τ0
      · subst he; exact le_rfl
      · exact (hstrict₁ t (Set.Ioo_subset_Icc_self ht) he).le
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_snd_section hO_open (hφ_cd.of_le (by norm_num)) hu_mem)
  have hF_zero_θ : ∀ᶠ θ in 𝓝 θ₁, F (θ, τ_opt θ) = 0 := by
    filter_upwards [hV.mem_nhds hθ₁_V, Metric.ball_mem_nhds θ₁ hr,
      htend.eventually (isOpen_Ioo.mem_nhds hτ0_Ioo)] with θ hθV hballθ hIooθ
    obtain ⟨hintθ, hstrictθ⟩ := hmax θ hballθ
    have hopt_eq : τ_opt θ = τ_star θ :=
      aquteOptThresh_eq_of_strictMax (interior_subset hintθ) hstrictθ
    have hloc : IsLocalMax (fun t ↦ φ (θ, t)) (τ_opt θ) := by
      refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds hIooθ) fun t ht ↦ ?_
      rw [hopt_eq]
      by_cases he : t = τ_star θ
      · subst he; exact le_rfl
      · exact (hstrictθ t (Set.Ioo_subset_Icc_self ht) he).le
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_snd_section hO_open (hφ_cd.of_le (by norm_num))
        ⟨hθV, hIcc_W (Set.Ioo_subset_Icc_self hIooθ)⟩)
  have hψ₁ : ψ θ₁ = τ0 := hF_at.implicitFunction_apply_self h1_ne hL_inv
  have hfinal : ∀ᶠ θ in 𝓝 θ₁, |τ_opt θ - τ_opt θ₁| ≤ (‖Lψ‖ + 1) * |θ - θ₁| := by
    filter_upwards [hψ_iff_θ, hF_zero_θ, hψ_lip] with θ hiff hzero hlip
    have heq : τ_opt θ = ψ θ := (hiff.mp (hzero.trans hF_zero₁.symm)).symm
    rwa [heq, hopt₁, ← hψ₁]
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hfinal
  exact ⟨r₁, hr₁_pos, ‖Lψ‖ + 1, by positivity, fun θ hθ ↦ hr₁_sub θ hθ⟩

/-! ### 4. Quadratic KL regret (`eq:part2`) and uniform `aquteLLR` bound -/

/-- Quadratic regret bound (`eq:part2`, `ITW_Final_Final.tex:680-693`):
under `h0`, `h0_cd`, and `(A1)`–`(A3)`, `(A6)`, there exists `C₄ > 0` such that
`maxOneBitKL P_X θ₀ θ₁ τ_min τ_max - oneBitKL P_X θ₀ θ₁ (aquteOptThresh ... θ) ≤ C₄ * (θ - θ₁)^2`
for all `θ ∈ Θ₁`. -/
theorem maxOneBitKL_sub_aquteOptThresh_le_const_mul_sq (P_X : ℝ → Measure ℝ)
    (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cd : ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
      ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (hA6 : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ θ ∈ Θ₁,
      maxOneBitKL P_X θ₀ θ₁ τ_min τ_max -
        oneBitKL P_X θ₀ θ₁ (aquteOptThresh P_X θ₀ τ_min τ_max θ) ≤ C₄ * (θ - θ₁) ^ 2 := by
  obtain ⟨r, hr, τ_star, hmax, h2nd⟩ := hA6
  have hA6' : AssumptionA6 P_X θ₀ θ₁ τ_min τ_max := ⟨r, hr, τ_star, hmax, h2nd⟩
  obtain ⟨hint₁, hstrict₁⟩ := hmax θ₁ (Metric.mem_ball_self hr)
  let τ_opt : ℝ → ℝ := aquteOptThresh P_X θ₀ τ_min τ_max
  let τ0 : ℝ := τ_star θ₁
  have hIcc_int : interior (Set.Icc τ_min τ_max) = Set.Ioo τ_min τ_max := interior_Icc
  have hτ0_Ioo : τ0 ∈ Set.Ioo τ_min τ_max := hIcc_int ▸ hint₁
  have hτ0_Icc : τ0 ∈ Set.Icc τ_min τ_max := interior_subset hint₁
  have hopt₁ : τ_opt θ₁ = τ0 := aquteOptThresh_eq_of_strictMax hτ0_Icc hstrict₁
  have hmax_eq : maxOneBitKL P_X θ₀ θ₁ τ_min τ_max = oneBitKL P_X θ₀ θ₁ τ0 := by
    rw [maxOneBitKL_eq_oneBitKL_aquteOptThresh hA6']
    change oneBitKL P_X θ₀ θ₁ (τ_opt θ₁) = oneBitKL P_X θ₀ θ₁ τ0
    rw [hopt₁]
  have hmax_pos : 0 < maxOneBitKL P_X θ₀ θ₁ τ_min τ_max :=
    assumptionA6_maxOneBitKL_pos h0 hA6'
  have hle_τ : τ_min ≤ τ_max := (assumptionA6_tau_min_lt_tau_max hA6').le
  obtain ⟨V, W, hV, hW, hθ₁_V, hIcc_W, _, hφ_cd⟩ :=
    exists_open_prod_oneBitKL P_X Θ₁ θ₀ θ₁ τ_min τ_max h0 h0_cd hA1 hA2 hA3
  let h : ℝ → ℝ := oneBitKL P_X θ₀ θ₁
  have hh_cd : ContDiffOn ℝ 2 h W :=
    hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun τ hτ ↦ ⟨hθ₁_V, hτ⟩
  let Dτh : ℝ → ℝ := fun τ ↦ fderiv ℝ h τ 1
  have hDτh_cd : ContDiffOn ℝ 1 Dτh W := contDiffOn_fderiv_apply_real (m := 1) hW hh_cd
  have hDτh_cont : ContinuousOn (fun τ ↦ fderiv ℝ Dτh τ 1) W :=
    (contDiffOn_fderiv_apply_real (m := 0) hW hDτh_cd).continuousOn
  have hd2_cont : ContinuousOn (iteratedDeriv 2 h) W := by
    refine hDτh_cont.congr fun τ hτ ↦ ?_
    have heq_nhds : deriv h =ᶠ[𝓝 τ] Dτh := Filter.Eventually.mono (hW.mem_nhds hτ) fun t ht ↦ by
      have hcd : ContDiffAt ℝ 2 h t := (hh_cd _ ht).contDiffAt (hW.mem_nhds ht)
      exact ((hcd.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt).deriv
    have hd_Dτ : HasDerivAt Dτh (fderiv ℝ Dτh τ 1) τ := by
      have hcd : ContDiffAt ℝ 1 Dτh τ := (hDτh_cd _ hτ).contDiffAt (hW.mem_nhds hτ)
      exact ((hcd.differentiableAt one_ne_zero).hasFDerivAt).hasDerivAt
    rw [iteratedDeriv_two_eq_deriv_deriv, heq_nhds.deriv_eq, hd_Dτ.deriv]
  let ρ : ℝ := min (τ0 - τ_min) (τ_max - τ0) / 2
  have hρ_pos : 0 < ρ := half_pos (lt_min (sub_pos.mpr hτ0_Ioo.1) (sub_pos.mpr hτ0_Ioo.2))
  have hρ_le_lo : ρ ≤ τ0 - τ_min := by
    change min (τ0 - τ_min) (τ_max - τ0) / 2 ≤ τ0 - τ_min
    linarith [min_le_left (τ0 - τ_min) (τ_max - τ0), sub_pos.mpr hτ0_Ioo.1]
  have hρ_le_hi : ρ ≤ τ_max - τ0 := by
    change min (τ0 - τ_min) (τ_max - τ0) / 2 ≤ τ_max - τ0
    linarith [min_le_right (τ0 - τ_min) (τ_max - τ0), sub_pos.mpr hτ0_Ioo.2]
  have hρ_sub : Set.Icc (τ0 - ρ) (τ0 + ρ) ⊆ W := fun τ hτ ↦
    hIcc_W ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨τ_max2, _, hτ_max2⟩ := isCompact_Icc.exists_isMaxOn
    ⟨τ0, by linarith, by linarith⟩ (hd2_cont.abs.mono hρ_sub)
  let M₂ : ℝ := |iteratedDeriv 2 h τ_max2|
  have hd_h0 : deriv h τ0 = 0 := by
    have hloc : IsLocalMax h τ0 := by
      refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds hτ0_Ioo) fun t ht ↦ ?_
      by_cases he : t = τ0
      · subst he; exact le_rfl
      · exact (hstrict₁ t (Set.Ioo_subset_Icc_self ht) he).le
    have hcd : ContDiffAt ℝ 2 h τ0 :=
      (hh_cd _ (hIcc_W hτ0_Icc)).contDiffAt (hW.mem_nhds (hIcc_W hτ0_Icc))
    exact hloc.hasDerivAt_eq_zero (hcd.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨r₁, hr₁_pos, C₂, hC₂_pos, hlip⟩ :=
    aquteOptThresh_lipschitz_near P_X Θ₁ θ₀ θ₁ τ_min τ_max h0 h0_cd hA1 hA2 hA3 hA6'
  let r₂ : ℝ := min r₁ (ρ / C₂)
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos (div_pos hρ_pos hC₂_pos)
  let C₄ : ℝ := max ((M₂ / 2) * C₂ ^ 2) (max (maxOneBitKL P_X θ₀ θ₁ τ_min τ_max / r₂ ^ 2) 1)
  have hC₄_pos : 0 < C₄ := lt_of_lt_of_le zero_lt_one
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C₄, hC₄_pos, fun θ _ ↦ ?_⟩
  rw [hmax_eq]
  by_cases hball : θ ∈ Metric.ball θ₁ r₂
  · have hlipθ : |τ_opt θ - τ0| ≤ C₂ * |θ - θ₁| := by
      simpa [τ_opt, hopt₁] using hlip θ (Metric.ball_subset_ball (min_le_left _ _) hball)
    have hlt_ρ : |τ_opt θ - τ0| ≤ ρ := by
      have hdist : |θ - θ₁| < ρ / C₂ := by
        simpa [Real.dist_eq] using (Metric.mem_ball.mp hball).trans_le (min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_left hdist hC₂_pos
      rw [mul_div_cancel₀ _ hC₂_pos.ne'] at hmul
      exact hlipθ.trans hmul.le
    have hmemρ : τ_opt θ ∈ Set.Icc (τ0 - ρ) (τ0 + ρ) := by
      have := abs_sub_le_iff.mp hlt_ρ
      exact ⟨by linarith, by linarith⟩
    have htay := taylor_second_order_bound_of_deriv_zero hW hρ_sub hh_cd
      ⟨by linarith, by linarith⟩ hd_h0 (fun y hy ↦ hτ_max2 hy) (τ_opt θ) hmemρ
    have hsub_le : h τ0 - h (τ_opt θ) ≤ (M₂ / 2) * (τ_opt θ - τ0) ^ 2 := by
      have habs : h τ0 - h (τ_opt θ) ≤ |h (τ_opt θ) - h τ0| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact habs.trans htay
    have hsq_le : (τ_opt θ - τ0) ^ 2 ≤ C₂ ^ 2 * (θ - θ₁) ^ 2 := by
      rw [← sq_abs (τ_opt θ - τ0), ← sq_abs (θ - θ₁)]
      calc |τ_opt θ - τ0| ^ 2 ≤ (C₂ * |θ - θ₁|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hlipθ 2
        _ = C₂ ^ 2 * |θ - θ₁| ^ 2 := by ring
    have hle_C₂ : (M₂ / 2) * (τ_opt θ - τ0) ^ 2 ≤ ((M₂ / 2) * C₂ ^ 2) * (θ - θ₁) ^ 2 := by
      nlinarith [abs_nonneg (iteratedDeriv 2 h τ_max2)]
    exact hsub_le.trans
      (hle_C₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · have hdist : r₂ ≤ |θ - θ₁| := by
      simpa [Metric.mem_ball, Real.dist_eq] using hball
    have hkl_nn : 0 ≤ oneBitKL P_X θ₀ θ₁ (τ_opt θ) :=
      oneBitKL_nonneg (h0 (τ_opt θ) (aquteOptThresh_mem hle_τ))
    have hdiff_le : h τ0 - h (τ_opt θ) ≤ maxOneBitKL P_X θ₀ θ₁ τ_min τ_max := by
      linarith [hmax_eq]
    have hsq : r₂ ^ 2 ≤ (θ - θ₁) ^ 2 := by
      rw [← sq_abs (θ - θ₁)]
      exact pow_le_pow_left₀ hr₂_pos.le hdist 2
    have hbound : maxOneBitKL P_X θ₀ θ₁ τ_min τ_max ≤
        (maxOneBitKL P_X θ₀ θ₁ τ_min τ_max / r₂ ^ 2) * (θ - θ₁) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr₂_pos)]
      exact mul_le_mul_of_nonneg_left hsq hmax_pos.le
    have hle_C₄ : maxOneBitKL P_X θ₀ θ₁ τ_min τ_max / r₂ ^ 2 ≤ C₄ :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact hdiff_le.trans (hbound.trans (mul_le_mul_of_nonneg_right hle_C₄ (sq_nonneg _)))

private lemma aquteEst_mem_of_A1_A2_A3 (P_X : ℝ → Measure ℝ) {Θ₁ : Set ℝ} (θ₀ θ₁ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) (n : ℕ) (path : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n path ∈ Θ₁ := by
  obtain ⟨hΘ₁, hθ₁_int⟩ := hA1
  have hΘ₁_ne : Θ₁.Nonempty := ⟨θ₁, interior_subset hθ₁_int⟩
  obtain ⟨U, _, hU_sub, hcd⟩ := hA2
  obtain ⟨δ, hδ, hbounds⟩ := hA3
  have hcont : ∀ τ ∈ Set.Icc τ_min τ_max, ContinuousOn (fun θ ↦ cdf (P_X θ) τ) Θ₁ := fun τ hτ ↦
    hcd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun θ hθ ↦ hU_sub ⟨hθ, hτ⟩
  have h1 : ∀ θ ∈ Θ₁, ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ) τ ∈ Set.Ioo 0 1 := by
    intro θ hθ τ hτ
    obtain ⟨hlo, hhi⟩ := hbounds θ hθ τ hτ
    exact ⟨lt_of_lt_of_le hδ.1 hlo, lt_of_le_of_lt hhi (by linarith [hδ.1])⟩
  let π := aqutePolicy P_X Θ₁ θ₀ w hle init
  let τ_win : Fin w → ℝ := fun i ↦ threshSeq π (n - w + i.1) path
  let b_win : Fin w → ℤ := fun i ↦ bitSeq π (n - w + i.1) path
  have hcont_sum : ContinuousOn (windowLogLikSum P_X w τ_win b_win) Θ₁ := by
    have heq : windowLogLikSum P_X w τ_win b_win =
        fun θ ↦ ∑ i : Fin w, Real.log (bitProb P_X (b_win i) θ (τ_win i)) := rfl
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.log ?_ fun θ hθ ↦ ?_
    · have hτ := threshSeq_mem_Icc π (n - w + i.1) path
      rcases bitSeq_eq_one_or_neg_one π (n - w + i.1) path with hb | hb
      · exact (hcont (τ_win i) hτ).congr fun θ _ ↦ by simp [b_win, hb]
      · exact ((continuousOn_const (c := (1 : ℝ))).sub (hcont (τ_win i) hτ)).congr
          fun θ _ ↦ by simp [b_win, hb]
    · have hq := h1 θ hθ (τ_win i) (threshSeq_mem_Icc π (n - w + i.1) path)
      rcases bitSeq_eq_one_or_neg_one π (n - w + i.1) path with hb | hb
      · simp [b_win, hb, hq.1.ne']
      · simp [b_win, hb, (sub_pos.mpr hq.2).ne']
  obtain ⟨θ_max, hθ_mem, hθ_max⟩ := hΘ₁.exists_isMaxOn hΘ₁_ne hcont_sum
  exact aquteMLE_mem ⟨θ_max, hθ_mem, fun θ' hθ' ↦ hθ_max hθ'⟩

/-- Uniform bound on `|aquteLLR|` over all window sizes `w`, initial policies `init`, time steps
`n`, and paths `path` (`ITW_Final_Final.tex:707`). -/
theorem abs_aquteLLR_le_of_A1_A3 (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ)
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (h0_cont : ContinuousOn (cdf (P_X θ₀)) (Set.Icc τ_min τ_max))
    (hA1 : AssumptionA1 Θ₁ θ₁) (hA2 : AssumptionA2 P_X Θ₁ τ_min τ_max)
    (hA3 : AssumptionA3 P_X Θ₁ τ_min τ_max) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ (w : ℕ) (hle : τ_min ≤ τ_max)
      (init : QuantizationPolicy τ_min τ_max) (n : ℕ) (path : ℕ → ℝ),
      |aquteLLR P_X Θ₁ θ₀ w hle init n path| ≤ M₀ := by
  by_cases hle0 : τ_min ≤ τ_max
  · obtain ⟨τ_lo, hτ_lo, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨τ_min, le_rfl, hle0⟩ h0_cont
    obtain ⟨τ_hi, hτ_hi, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨τ_min, le_rfl, hle0⟩ h0_cont
    let δ₀ : ℝ := min (cdf (P_X θ₀) τ_lo) (1 - cdf (P_X θ₀) τ_hi)
    have hδ₀_pos : 0 < δ₀ := lt_min (h0 τ_lo hτ_lo).1 (sub_pos.mpr (h0 τ_hi hτ_hi).2)
    have hA3' : AssumptionA3 P_X Θ₁ τ_min τ_max := hA3
    obtain ⟨δ, hδ, hbounds⟩ := hA3
    let M₀ : ℝ := max |Real.log δ| |Real.log δ₀| + 1
    refine ⟨M₀, by positivity, fun w hle init n path ↦ ?_⟩
    let π := aqutePolicy P_X Θ₁ θ₀ w hle init
    let θ_hat := aquteEst P_X Θ₁ θ₀ w hle init n path
    let τ := threshSeq π n path
    let b := bitSeq π n path
    have hθ_hat := aquteEst_mem_of_A1_A2_A3 P_X θ₀ θ₁ w hle init hA1 hA2 hA3' n path
    have hτ : τ ∈ Set.Icc τ_min τ_max := threshSeq_mem_Icc π n path
    have hb := bitSeq_eq_one_or_neg_one π n path
    have hp_lo : δ ≤ bitProb P_X b θ_hat τ := by
      rcases hbounds θ_hat hθ_hat τ hτ with ⟨h1, h2⟩
      rcases hb with hb1 | hb2
      · simpa [b, hb1] using h1
      · simpa [b, hb2] using le_sub_comm.mpr h2
    have hq_lo : δ₀ ≤ bitProb P_X b θ₀ τ := by
      rcases hb with hb1 | hb2
      · rw [show b = 1 from hb1, bitProb_one]
        exact (min_le_left _ _).trans (hmin hτ)
      · rw [show b = -1 from hb2, bitProb_neg_one]
        exact (min_le_right _ _).trans (sub_le_sub_left (hmax hτ) 1)
    have hq_pos : 0 < bitProb P_X b θ₀ τ := lt_of_lt_of_le hδ₀_pos hq_lo
    have hdiv_lo : δ ≤ bitProb P_X b θ_hat τ / bitProb P_X b θ₀ τ := by
      rw [le_div_iff₀ hq_pos]
      exact (mul_le_mul_of_nonneg_left (bitProb_le_one P_X b θ₀ τ) hδ.1.le).trans
        (by simpa using hp_lo)
    have hdiv_hi : bitProb P_X b θ_hat τ / bitProb P_X b θ₀ τ ≤ 1 / δ₀ :=
      div_le_div₀ zero_le_one (bitProb_le_one P_X b θ_hat τ) hδ₀_pos hq_lo
    have hlog_lo : Real.log δ ≤ aquteLLR P_X Θ₁ θ₀ w hle init n path :=
      Real.log_le_log hδ.1 hdiv_lo
    have hlog_hi : aquteLLR P_X Θ₁ θ₀ w hle init n path ≤ -Real.log δ₀ := by
      rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (div_pos (lt_of_lt_of_le hδ.1 hp_lo) hq_pos) hdiv_hi
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [le_max_left |Real.log δ| |Real.log δ₀|, neg_abs_le (Real.log δ)]
    · linarith [le_max_right |Real.log δ| |Real.log δ₀|, neg_le_abs (Real.log δ₀)]
  · exact ⟨1, zero_lt_one, fun _ hle _ _ _ ↦ absurd hle hle0⟩

end Papers.arxiv_2608_18391
