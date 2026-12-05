module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.Examples
public import Papers.arxiv_2603_16037.LogBounds

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral

/-!
# Verified Secant-Tangent Quadrature Framework

Formalizes a certified, standard-axiom secant-tangent quadrature framework for `crie` built on
`LogBounds.nmlBounds` and right-endpoint tangent bounds (`ConvexOn.slope_le_of_hasDerivWithinAt`).
Distribution-specific `Nat` certifiers appear in `QuadratureLomax`, `QuadratureExp`, and
`QuadratureBeta`.

## Main declarations

- `crie_secant_tangent_quadrature`: partition-based lower and upper bounds for `crie μ τ₁ τ₂`
  when `U(x) = (S_μ(x) - S_μ(τ₂)) / (S_μ(τ₁) - S_μ(τ₂))` is convex on `[τ₁, τ₂]`.
- `quadBinBounds`, `sumPairsAux`, `nat_div_le_div_add_one`: pure-`Nat` bin bounds and summation
  utilities for certified rational quadrature.
- `crie_convex_deriv_nat_quadrature`: certified `Nat` quadrature reduction for convex
  `survivalFun μ` with known right-endpoint derivatives inside `Set.Icc τ₁ τ₂`.

## Source correspondence

- Example 1 and Table 1 (`ArXiv.tex` L456–491) of Chadjiconstantinidis and Bozikas
  (`arXiv:2603.16037`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

section SecantTangentQuadrature

private lemma integral_one_sub_mul_add_mul {A B : ℝ} :
    ∫ t in (0 : ℝ)..1, ((1 - t) * A + t * B) = (A + B) / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s * A - s ^ 2 / 2 * A + s ^ 2 / 2 * B)
        ((1 - t) * A + t * B) t := fun t _ ↦ by
    have h := (((hasDerivAt_id' t).mul_const A).sub
      (((hasDerivAt_pow 2 t).div_const 2).mul_const A)).add
      (((hasDerivAt_pow 2 t).div_const 2).mul_const B)
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * A + t * B).intervalIntegrable 0 1)]
  ring

private lemma conc_negMulLog_avg_le {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ∫ t in (0 : ℝ)..1, Real.negMulLog ((1 - t) * a + t * b) ≤
      Real.negMulLog ((a + b) / 2) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) * a + t * b
  have hj := Real.concaveOn_negMulLog.le_map_set_average Real.continuous_negMulLog.continuousOn
    isClosed_Ici (by rw [Real.volume_Ioc]; positivity) measure_Ioc_lt_top.ne
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      show 0 ≤ f t from add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha0)
        (mul_nonneg ht.1.le hb0))
    ((by fun_prop : Continuous f).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((Real.continuous_negMulLog.comp (by fun_prop : Continuous f)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
  rw [setAverage_eq, setAverage_eq, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, inv_one,
    one_smul, one_smul] at hj
  have havg : ∫ t in (0 : ℝ)..1, f t = (a + b) / 2 := integral_one_sub_mul_add_mul
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one] at hj
  exact hj.trans_eq (congrArg Real.negMulLog havg)

/-- General partition-based secant-tangent quadrature enclosure for `crie μ τ₁ τ₂` when
`U(z) = (survivalFun μ z - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)` is convex
on `[τ₁, τ₂]`, with affine lower tangents `u_tan(t) = (1 - t) * t0 i + t * t1 i` on each bin. -/
theorem crie_secant_tangent_quadrature {μ : Measure ℝ}
    {τ₁ τ₂ : ℝ} (hdom : (τ₁, τ₂) ∈ intervalDomain μ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx0 : x 0 = τ₁) (hxN : x ⟨N, Nat.lt_succ_self N⟩ = τ₂)
    (hx_mono : Monotone x)
    (hU_conv : ConvexOn ℝ (Set.Icc τ₁ τ₂) fun z ↦
      (survivalFun μ z - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂))
    {t0 t1 : Fin N → ℝ} (ht1_nn : ∀ i, 0 ≤ t1 i) (ht1_le : ∀ i, t1 i ≤ t0 i)
    (htan : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * t0 i + t * t1 i ≤
        (survivalFun μ ((1 - t) * x i.castSucc + t * x i.succ) - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂)) :
    let U := fun z ↦
      (survivalFun μ z - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
    (∑ i : Fin N, ((x i.succ - x i.castSucc) / 2) *
      (min (Real.negMulLog (t0 i)) (Real.negMulLog (U (x i.castSucc))) +
        min (Real.negMulLog (t1 i)) (Real.negMulLog (U (x i.succ))))) ≤ crie μ τ₁ τ₂ ∧
      crie μ τ₁ τ₂ ≤ ∑ i : Fin N, (x i.succ - x i.castSucc) *
        (if U (x i.castSucc) ≤ Real.exp (-1) then
          Real.negMulLog ((U (x i.castSucc) + U (x i.succ)) / 2)
        else if Real.exp (-1) ≤ t1 i then
          Real.negMulLog ((t0 i + t1 i) / 2)
        else Real.exp (-1)) := by
  let U : ℝ → ℝ := fun z ↦
    (survivalFun μ z - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
  have hlt := lt_of_mem_intervalDomain hdom
  have hD : 0 < survivalFun μ τ₁ - survivalFun μ τ₂ :=
    survivalFun_sub_pos_of_mem_intervalDomain hdom
  have hx_mem : ∀ j : Fin (N + 1), x j ∈ Set.Icc τ₁ τ₂ := fun j ↦
    ⟨hx0 ▸ hx_mono (Fin.zero_le j), hxN ▸ hx_mono (Fin.le_last j)⟩
  have hU_mem : ∀ {z}, z ∈ Set.Icc τ₁ τ₂ → 0 ≤ U z ∧ U z ≤ 1 := fun hz ↦
    ⟨div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hz.2)) hD.le,
     (div_le_one hD).mpr (sub_le_sub_right (antitone_survivalFun μ hz.1) _)⟩
  have hU_anti : AntitoneOn U (Set.Icc τ₁ τ₂) := fun a _ b _ hab ↦
    div_le_div_of_nonneg_right (sub_le_sub_right (antitone_survivalFun μ hab) _) hD.le
  have hint_all : IntervalIntegrable (fun z ↦ Real.negMulLog (U z)) volume τ₁ τ₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr (integrableOn_crie_integrand hdom)
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ N then x ⟨k, Nat.lt_succ_of_le hk⟩ else τ₂
  have ha0 : a 0 = τ₁ := by simp [a, hx0]
  have haN : a N = τ₂ := by simp [a, hxN]
  have hsplit : ∫ z in a 0..a N, Real.negMulLog (U z) =
      ∑ k ∈ Finset.range N, ∫ z in a k..a (k + 1), Real.negMulLog (U z) := by
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).symm
    have hk1 : k ≤ N := hk.le
    have hk2 : k + 1 ≤ N := hk
    have hs1 : a k ∈ Set.Icc τ₁ τ₂ := by simp [a, hk1, hx_mem]
    have hs2 : a (k + 1) ∈ Set.Icc τ₁ τ₂ := by simp [a, hk2, hx_mem]
    exact hint_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl hs1)) (Set.mem_uIcc.mpr (Or.inl hs2)))
  rw [ha0, haN] at hsplit
  have hsum_int :
      crie μ τ₁ τ₂ = ∑ i : Fin N, ∫ z in x i.castSucc..x i.succ, Real.negMulLog (U z) := by
    rw [crie_def, ← intervalIntegral.integral_of_le hlt.le, hsplit,
      ← Fin.sum_univ_eq_sum_range (f := fun k ↦ ∫ z in a k..a (k + 1), Real.negMulLog (U z))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a, i.2.le, Nat.succ_le_of_lt i.2]
    rfl
  have hbin : ∀ i : Fin N,
      ((x i.succ - x i.castSucc) / 2) *
        (min (Real.negMulLog (t0 i)) (Real.negMulLog (U (x i.castSucc))) +
          min (Real.negMulLog (t1 i)) (Real.negMulLog (U (x i.succ)))) ≤
          ∫ z in x i.castSucc..x i.succ, Real.negMulLog (U z) ∧
      ∫ z in x i.castSucc..x i.succ, Real.negMulLog (U z) ≤ (x i.succ - x i.castSucc) *
        (if U (x i.castSucc) ≤ Real.exp (-1) then
          Real.negMulLog ((U (x i.castSucc) + U (x i.succ)) / 2)
        else if Real.exp (-1) ≤ t1 i then
          Real.negMulLog ((t0 i + t1 i) / 2)
        else Real.exp (-1)) := by
    intro i
    have hxi : x i.castSucc ≤ x i.succ := hx_mono (Fin.castSucc_le_succ i)
    rcases hxi.eq_or_lt with heq | hlt_bin
    · simp [heq]
    · set h := x i.succ - x i.castSucc
      have hh : 0 < h := sub_pos.mpr hlt_bin
      have hchg : ∫ z in x i.castSucc..x i.succ, Real.negMulLog (U z) =
          h * ∫ t in (0 : ℝ)..1, Real.negMulLog (U ((1 - t) * x i.castSucc + t * x i.succ)) := by
        have hcomp := intervalIntegral.integral_comp_mul_add
          (fun z ↦ Real.negMulLog (U z)) hh.ne' (x i.castSucc) (a := (0 : ℝ)) (b := (1 : ℝ))
        simp only [mul_zero, zero_add, mul_one, show h + x i.castSucc = x i.succ by ring,
          smul_eq_mul] at hcomp
        have hmul := congrArg (h * ·) hcomp
        rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul
        rw [← hmul]
        refine congrArg (h * ·) (intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_))
        rw [show h * t + x i.castSucc = (1 - t) * x i.castSucc + t * x i.succ by dsimp [h]; ring]
      have hU_bin_int : IntervalIntegrable
          (fun t ↦ Real.negMulLog (U ((1 - t) * x i.castSucc + t * x i.succ))) volume 0 1 := by
        have hint_z :
            IntervalIntegrable (fun z ↦ Real.negMulLog (U z)) volume (x i.castSucc) (x i.succ) :=
          hint_all.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl (hx_mem i.castSucc)))
            (Set.mem_uIcc.mpr (Or.inl (hx_mem i.succ))))
        have hshift := hint_z.comp_add_right (x i.castSucc)
        rw [sub_self] at hshift
        have hscale := hshift.comp_mul_left (c := h)
        rw [zero_div, show (x i.succ - x i.castSucc) / h = 1 from div_self hh.ne'] at hscale
        exact hscale.congr_ae (ae_of_all _ fun t ↦ by
          dsimp only
          rw [show h * t + x i.castSucc = (1 - t) * x i.castSucc + t * x i.succ from by
            change (x i.succ - x i.castSucc) * t + x i.castSucc = _; ring])
      let u_tan : ℝ → ℝ := fun t ↦ (1 - t) * t0 i + t * t1 i
      let u_sec : ℝ → ℝ := fun t ↦ (1 - t) * U (x i.castSucc) + t * U (x i.succ)
      let A := min (Real.negMulLog (t0 i)) (Real.negMulLog (U (x i.castSucc)))
      let B := min (Real.negMulLog (t1 i)) (Real.negMulLog (U (x i.succ)))
      have hpt_sand : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          0 ≤ u_tan t ∧ u_tan t ≤ U ((1 - t) * x i.castSucc + t * x i.succ) ∧
            U ((1 - t) * x i.castSucc + t * x i.succ) ≤ u_sec t ∧ u_sec t ≤ 1 := by
        intro t ht
        have hu1 := (hU_mem (hx_mem i.castSucc)).2
        have hu2 := (hU_mem (hx_mem i.succ)).2
        have hsec := hU_conv.2 (hx_mem i.castSucc) (hx_mem i.succ) (sub_nonneg.mpr ht.2) ht.1
          (by ring)
        simp only [smul_eq_mul] at hsec
        refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ((ht1_nn i).trans (ht1_le i)))
          (mul_nonneg ht.1 (ht1_nn i)), htan i t ht, hsec, ?_⟩
        nlinarith [ht.1, sub_nonneg.mpr ht.2, hu1, hu2]
      have hlo_bin : h / 2 * (A + B) ≤
          ∫ z in x i.castSucc..x i.succ, Real.negMulLog (U z) := by
        rw [hchg]
        have hpt_lo : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * A + t * B ≤
            Real.negMulLog (U ((1 - t) * x i.castSucc + t * x i.succ)) := by
          intro t ht
          obtain ⟨htan0, htanU, hUsec, _⟩ := hpt_sand t ht
          have hseg : Real.negMulLog (U ((1 - t) * x i.castSucc + t * x i.succ)) ≥
              min (Real.negMulLog (u_tan t)) (Real.negMulLog (u_sec t)) :=
            Real.concaveOn_negMulLog.ge_on_segment htan0 (htan0.trans (htanU.trans hUsec))
              ((segment_eq_Icc (htanU.trans hUsec)).symm.subset ⟨htanU, hUsec⟩)
          have hc1 : (1 - t) * Real.negMulLog (t0 i) + t * Real.negMulLog (t1 i) ≤
              Real.negMulLog (u_tan t) := by
            have hc := Real.concaveOn_negMulLog.2 ((ht1_nn i).trans (ht1_le i)) (ht1_nn i)
              (sub_nonneg.mpr ht.2) ht.1 (by ring)
            simpa only [smul_eq_mul] using hc
          have hc2 : (1 - t) * Real.negMulLog (U (x i.castSucc)) +
              t * Real.negMulLog (U (x i.succ)) ≤ Real.negMulLog (u_sec t) := by
            have hc := Real.concaveOn_negMulLog.2 (hU_mem (hx_mem i.castSucc)).1
              (hU_mem (hx_mem i.succ)).1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
            simpa only [smul_eq_mul] using hc
          have hmin1 : (1 - t) * A + t * B ≤
              (1 - t) * Real.negMulLog (t0 i) + t * Real.negMulLog (t1 i) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.1)
          have hmin2 : (1 - t) * A + t * B ≤
              (1 - t) * Real.negMulLog (U (x i.castSucc)) +
                t * Real.negMulLog (U (x i.succ)) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1)
          exact (le_min (hmin1.trans hc1) (hmin2.trans hc2)).trans hseg
        have hint_lin : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * A + t * B) volume 0 1 :=
          (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * A + t * B).intervalIntegrable 0 1
        have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lin hU_bin_int hpt_lo
        rw [integral_one_sub_mul_add_mul] at hmono
        nlinarith
      have hhi_bin : ∫ z in x i.castSucc..x i.succ, Real.negMulLog (U z) ≤ h *
          (if U (x i.castSucc) ≤ Real.exp (-1) then
            Real.negMulLog ((U (x i.castSucc) + U (x i.succ)) / 2)
          else if Real.exp (-1) ≤ t1 i then
            Real.negMulLog ((t0 i + t1 i) / 2)
          else Real.exp (-1)) := by
        rw [hchg]
        refine mul_le_mul_of_nonneg_left ?_ hh.le
        split_ifs with hcase1 hcase2
        · have hpt_ub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              Real.negMulLog (U ((1 - t) * x i.castSucc + t * x i.succ)) ≤
                Real.negMulLog (u_sec t) := fun t ht ↦ by
            obtain ⟨htan0, htanU, hUsec, _⟩ := hpt_sand t ht
            have hle_sec : u_sec t ≤ U (x i.castSucc) := by
              have hU_dec := hU_anti (hx_mem i.castSucc) (hx_mem i.succ) hxi
              dsimp [u_sec]; nlinarith [ht.1]
            exact monotoneOn_negMulLog_left ⟨(hU_mem (by
              exact (convex_Icc τ₁ τ₂) (hx_mem i.castSucc) (hx_mem i.succ) (sub_nonneg.mpr ht.2)
                ht.1 (by ring))).1, (hUsec.trans hle_sec).trans hcase1⟩
              ⟨htan0.trans (htanU.trans hUsec), hle_sec.trans hcase1⟩ hUsec
          have hint_sec : IntervalIntegrable (fun t ↦ Real.negMulLog (u_sec t)) volume 0 1 :=
            (Real.continuous_negMulLog.comp (by fun_prop)).intervalIntegrable 0 1
          have hmono := intervalIntegral.integral_mono_on zero_le_one hU_bin_int hint_sec hpt_ub
          exact hmono.trans (conc_negMulLog_avg_le (hU_mem (hx_mem i.castSucc)).1
            (hU_mem (hx_mem i.succ)).1)
        · have hpt_ub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              Real.negMulLog (U ((1 - t) * x i.castSucc + t * x i.succ)) ≤
                Real.negMulLog (u_tan t) := fun t ht ↦ by
            obtain ⟨_, htanU, _, _⟩ := hpt_sand t ht
            have hge_tan : Real.exp (-1) ≤ u_tan t := by
              dsimp [u_tan]; nlinarith [ht1_le i, sub_nonneg.mpr ht.2]
            exact antitoneOn_negMulLog_right hge_tan (hge_tan.trans htanU) htanU
          have hint_tan : IntervalIntegrable (fun t ↦ Real.negMulLog (u_tan t)) volume 0 1 :=
            (Real.continuous_negMulLog.comp (by fun_prop)).intervalIntegrable 0 1
          have hmono := intervalIntegral.integral_mono_on zero_le_one hU_bin_int hint_tan hpt_ub
          exact hmono.trans (conc_negMulLog_avg_le ((ht1_nn i).trans (ht1_le i)) (ht1_nn i))
        · have hint_c : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-1)) volume 0 1 :=
            intervalIntegrable_const
          have hmono := intervalIntegral.integral_mono_on zero_le_one hU_bin_int hint_c
            fun t ht ↦ negMulLog_le_exp_neg_one
              ((hpt_sand t ht).1.trans (hpt_sand t ht).2.1)
          simpa using hmono
      exact ⟨hlo_bin, hhi_bin⟩
  rw [hsum_int]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hbin i).1, Finset.sum_le_sum fun i _ ↦ (hbin i).2⟩

/-- Pure-`Nat` single-bin quadrature bounds `(lo, hi)` at scale `2 * hDen * 10^8` from endpoints
`sLo0..sHi1` and lower tangent endpoints `t0Lo..t1Hi` (all scaled by `10^8`). -/
@[expose] def quadBinBounds (hNum sLo0 sHi0 sLo1 sHi1 t0Lo t0Hi t1Lo t1Hi : ℕ) : ℕ × ℕ :=
  let invELo := 36787944
  let invEHi := 36787945
  let lo := hNum *
    (min (min (nmlBounds t0Lo 100000000).1 (nmlBounds t0Hi 100000000).1)
        (min (nmlBounds sLo0 100000000).1 (nmlBounds sHi0 100000000).1) +
      min (min (nmlBounds t1Lo 100000000).1 (nmlBounds t1Hi 100000000).1)
        (min (nmlBounds sLo1 100000000).1 (nmlBounds sHi1 100000000).1))
  let hiTerm :=
    if sHi0 ≤ invELo && sHi1 ≤ invELo then (nmlBounds (sHi0 + sHi1) 200000000).2
    else if invEHi ≤ t1Lo && invEHi ≤ t0Lo then (nmlBounds (t0Lo + t1Lo) 200000000).2
    else invEHi
  (lo, 2 * hNum * hiTerm)

/-- Definitional expansion of `quadBinBounds`. -/
theorem quadBinBounds_def (hNum sLo0 sHi0 sLo1 sHi1 t0Lo t0Hi t1Lo t1Hi : ℕ) :
    quadBinBounds hNum sLo0 sHi0 sLo1 sHi1 t0Lo t0Hi t1Lo t1Hi =
      let invELo := 36787944
      let invEHi := 36787945
      let lo := hNum *
        (min (min (nmlBounds t0Lo 100000000).1 (nmlBounds t0Hi 100000000).1)
            (min (nmlBounds sLo0 100000000).1 (nmlBounds sHi0 100000000).1) +
          min (min (nmlBounds t1Lo 100000000).1 (nmlBounds t1Hi 100000000).1)
            (min (nmlBounds sLo1 100000000).1 (nmlBounds sHi1 100000000).1))
      let hiTerm :=
        if sHi0 ≤ invELo && sHi1 ≤ invELo then (nmlBounds (sHi0 + sHi1) 200000000).2
        else if invEHi ≤ t1Lo && invEHi ≤ t0Lo then (nmlBounds (t0Lo + t1Lo) 200000000).2
        else invEHi
      (lo, 2 * hNum * hiTerm) := by rfl

/-- Tail-recursive `Nat × ℕ` accumulator summing `f 0, ..., f (n - 1)` for kernel `decide`. -/
@[expose] def sumPairsAux (f : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, accLo, accHi => (accLo, accHi)
  | n + 1, accLo, accHi =>
    let p := f n
    sumPairsAux f n (accLo + p.1) (accHi + p.2)

/-- Specification equating `sumPairsAux f n accLo accHi` to `Finset.sum` over `Fin n`. -/
theorem sumPairsAux_eq (f : ℕ → ℕ × ℕ) (n accLo accHi : ℕ) :
    sumPairsAux f n accLo accHi =
      (accLo + ∑ i : Fin n, (f i.1).1, accHi + ∑ i : Fin n, (f i.1).2) := by
  induction n generalizing accLo accHi with
  | zero => simp [sumPairsAux]
  | succ n ih =>
    simp only [sumPairsAux, ih, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    ext <;> dsimp only <;> ring

/-- Rational floor/ceil enclosure `⌊P * D / Q⌋ / D ≤ P / Q ≤ ⌈P * D / Q⌉ / D` for `0 < Q, D`. -/
theorem nat_div_le_div_add_one {P Q D : ℕ} (hQ : 0 < Q) (hD : 0 < D) :
    ((P * D / Q : ℕ) : ℝ) / D ≤ (P : ℝ) / Q ∧
      (P : ℝ) / Q ≤ (((P * D + Q - 1) / Q : ℕ) : ℝ) / D := by
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hDR hQR]
    exact_mod_cast Nat.div_mul_le_self (P * D) Q
  · rw [div_le_div_iff₀ hQR hDR]
    have hlt := Nat.lt_div_mul_add (a := P * D + Q - 1) hQ
    have hle : P * D ≤ ((P * D + Q - 1) / Q) * Q := by omega
    exact_mod_cast hle

private lemma crie_secant_tangent_nat_bounds {μ : Measure ℝ}
    {τ₁ τ₂ : ℝ} (hdom : (τ₁, τ₂) ∈ intervalDomain μ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx0 : x 0 = τ₁) (hxN : x ⟨N, Nat.lt_succ_self N⟩ = τ₂)
    (hx_mono : Monotone x)
    (hU_conv : ConvexOn ℝ (Set.Icc τ₁ τ₂) fun z ↦
      (survivalFun μ z - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂))
    {t0 t1 : Fin N → ℝ} (ht1_nn : ∀ i, 0 ≤ t1 i) (ht1_le : ∀ i, t1 i ≤ t0 i)
    (htan : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * t0 i + t * t1 i ≤
        (survivalFun μ ((1 - t) * x i.castSucc + t * x i.succ) - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂))
    {s_lo s_hi : Fin (N + 1) → ℕ} {t0_lo t0_hi t1_lo t1_hi : Fin N → ℕ}
    {h_num : Fin N → ℕ} {h_den : ℕ}
    (hx_w : ∀ i : Fin N, x i.succ - x i.castSucc = (h_num i : ℝ) / h_den)
    (hs_b : ∀ j : Fin (N + 1), (s_lo j : ℝ) / 100000000 ≤
        (survivalFun μ (x j) - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) ∧
      (survivalFun μ (x j) - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) ≤
        (s_hi j : ℝ) / 100000000 ∧ s_hi j ≤ 100000000)
    (ht0_b : ∀ i : Fin N, (t0_lo i : ℝ) / 100000000 ≤ t0 i ∧ t0 i ≤ (t0_hi i : ℝ) / 100000000 ∧
      t0_hi i ≤ 100000000)
    (ht1_b : ∀ i : Fin N, (t1_lo i : ℝ) / 100000000 ≤ t1 i ∧ t1 i ≤ (t1_hi i : ℝ) / 100000000 ∧
      t1_hi i ≤ 100000000) :
    let bin := fun i : Fin N ↦
      quadBinBounds (h_num i) (s_lo i.castSucc) (s_hi i.castSucc)
        (s_lo i.succ) (s_hi i.succ) (t0_lo i) (t0_hi i) (t1_lo i) (t1_hi i)
    ((∑ i : Fin N, (bin i).1 : ℕ) : ℝ) / (2 * h_den * 100000000) ≤ crie μ τ₁ τ₂ ∧
      crie μ τ₁ τ₂ ≤ ((∑ i : Fin N, (bin i).2 : ℕ) : ℝ) / (2 * h_den * 100000000) := by
  obtain ⟨hquad_lo, hquad_hi⟩ :=
    crie_secant_tangent_quadrature hdom hx0 hxN hx_mono hU_conv ht1_nn ht1_le htan
  have hinvE_lo : (36787944 : ℝ) / 100000000 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hinvE_hi : Real.exp (-1) < (36787945 : ℝ) / 100000000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hnml_seg : ∀ {a b : ℕ} {u : ℝ}, a ≤ b → b ≤ 100000000 →
      (a : ℝ) / 100000000 ≤ u → u ≤ (b : ℝ) / 100000000 →
      ((min (nmlBounds a 100000000).1 (nmlBounds b 100000000).1 : ℕ) : ℝ) / 100000000 ≤
        Real.negMulLog u := by
    intro a b u _ hb hlo hhi
    have ha_b := negMulLog_bounds_of_nat a 100000000 (by decide) (by omega)
    have hb_b := negMulLog_bounds_of_nat b 100000000 (by decide) hb
    have hseg := Real.concaveOn_negMulLog.ge_on_segment
      (by positivity : (0 : ℝ) ≤ (a : ℝ) / 100000000)
      (by positivity : (0 : ℝ) ≤ (b : ℝ) / 100000000)
      ((segment_eq_Icc (hlo.trans hhi)).symm.subset ⟨hlo, hhi⟩)
    rw [Nat.cast_min, ← min_div_div_right (by norm_num)]
    exact (min_le_min ha_b.1 hb_b.1).trans hseg
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hquad_lo
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : s_lo i.castSucc ≤ s_hi i.castSucc := by
      have := (hs_b i.castSucc).1.trans (hs_b i.castSucc).2.1
      rw [div_le_div_iff_of_pos_right (by norm_num)] at this; exact_mod_cast this
    have his_le : s_lo i.succ ≤ s_hi i.succ := by
      have := (hs_b i.succ).1.trans (hs_b i.succ).2.1
      rw [div_le_div_iff_of_pos_right (by norm_num)] at this; exact_mod_cast this
    have ht0_le' : t0_lo i ≤ t0_hi i := by
      have := (ht0_b i).1.trans (ht0_b i).2.1
      rw [div_le_div_iff_of_pos_right (by norm_num)] at this; exact_mod_cast this
    have ht1_le' : t1_lo i ≤ t1_hi i := by
      have := (ht1_b i).1.trans (ht1_b i).2.1
      rw [div_le_div_iff_of_pos_right (by norm_num)] at this; exact_mod_cast this
    have hA1 := hnml_seg ht0_le' (ht0_b i).2.2 (ht0_b i).1 (ht0_b i).2.1
    have hA2 := hnml_seg hi_le (hs_b i.castSucc).2.2 (hs_b i.castSucc).1 (hs_b i.castSucc).2.1
    have hB1 := hnml_seg ht1_le' (ht1_b i).2.2 (ht1_b i).1 (ht1_b i).2.1
    have hB2 := hnml_seg his_le (hs_b i.succ).2.2 (hs_b i.succ).1 (hs_b i.succ).2.1
    rw [hx_w i]
    have hm := add_le_add (min_le_min hA1 hA2) (min_le_min hB1 hB2)
    rw [min_div_div_right (by norm_num), min_div_div_right (by norm_num),
      ← Nat.cast_min, ← Nat.cast_min, ← add_div, ← Nat.cast_add] at hm
    have hw_nn : (0 : ℝ) ≤ (h_num i : ℝ) / h_den := by positivity
    dsimp only [quadBinBounds]
    set m :=
      min (min (nmlBounds (t0_lo i) 100000000).1 (nmlBounds (t0_hi i) 100000000).1)
          (min (nmlBounds (s_lo i.castSucc) 100000000).1
            (nmlBounds (s_hi i.castSucc) 100000000).1) +
        min (min (nmlBounds (t1_lo i) 100000000).1 (nmlBounds (t1_hi i) 100000000).1)
          (min (nmlBounds (s_lo i.succ) 100000000).1 (nmlBounds (s_hi i.succ) 100000000).1)
    have hmul := mul_le_mul_of_nonneg_left hm hw_nn
    have hdiv : ((h_num i : ℝ) * (m : ℝ)) / (2 * (h_den : ℝ) * 100000000) =
        ((h_num i : ℝ) / h_den / 2) * ((m : ℝ) / 100000000) := by ring
    push_cast
    linarith [hmul, hdiv]
  · refine hquad_hi.trans ?_
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hx_w i]
    have hw_nn : (0 : ℝ) ≤ (h_num i : ℝ) / h_den := by positivity
    let U : ℝ → ℝ := fun z ↦
      (survivalFun μ z - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
    have hU0_nn : 0 ≤ U (x i.castSucc) :=
      div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ (hxN ▸ hx_mono (Fin.le_last i.castSucc))))
        (survivalFun_sub_pos_of_mem_intervalDomain hdom).le
    have hU1_nn : 0 ≤ U (x i.succ) :=
      div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ (hxN ▸ hx_mono (Fin.le_last i.succ))))
        (survivalFun_sub_pos_of_mem_intervalDomain hdom).le
    have hterm :
        (if U (x i.castSucc) ≤ Real.exp (-1) then
          Real.negMulLog ((U (x i.castSucc) + U (x i.succ)) / 2)
        else if Real.exp (-1) ≤ t1 i then
          Real.negMulLog ((t0 i + t1 i) / 2)
        else Real.exp (-1)) ≤
        (((if s_hi i.castSucc ≤ 36787944 && s_hi i.succ ≤ 36787944 then
            (nmlBounds (s_hi i.castSucc + s_hi i.succ) 200000000).2
          else if 36787945 ≤ t1_lo i && 36787945 ≤ t0_lo i then
            (nmlBounds (t0_lo i + t1_lo i) 200000000).2
          else 36787945 : ℕ) : ℝ) / 100000000) := by
      have hub_all : ∀ {v : ℝ}, 0 ≤ v → Real.negMulLog v ≤ (36787945 : ℝ) / 100000000 :=
        fun hv ↦ (negMulLog_le_exp_neg_one hv).trans hinvE_hi.le
      by_cases hs1 : (s_hi i.castSucc ≤ 36787944 && s_hi i.succ ≤ 36787944) = true
      · rw [ite_eq_left hs1]
        have hs1' : s_hi i.castSucc ≤ 36787944 ∧ s_hi i.succ ≤ 36787944 := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hs1
        have hU0_le : U (x i.castSucc) ≤ Real.exp (-1) := by
          have h1 := (hs_b i.castSucc).2.1
          have h2 : (s_hi i.castSucc : ℝ) / 100000000 ≤ (36787944 : ℝ) / 100000000 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hs1'.1) (by norm_num)
          exact h1.trans (h2.trans hinvE_lo)
        rw [ite_eq_left hU0_le]
        have havg_le : (U (x i.castSucc) + U (x i.succ)) / 2 ≤
            ((s_hi i.castSucc + s_hi i.succ : ℕ) : ℝ) / 200000000 := by
          have := add_le_add (hs_b i.castSucc).2.1 (hs_b i.succ).2.1
          push_cast; linarith
        have htop_le : ((s_hi i.castSucc + s_hi i.succ : ℕ) : ℝ) / 200000000 ≤
            Real.exp (-1) := by
          have hle : ((s_hi i.castSucc + s_hi i.succ : ℕ) : ℝ) / 200000000 ≤
              (36787944 : ℝ) / 100000000 := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
            exact_mod_cast (by
              omega : (s_hi i.castSucc + s_hi i.succ) * 100000000 ≤ 36787944 * 200000000)
          exact hle.trans hinvE_lo
        have hmono := monotoneOn_negMulLog_left
          ⟨by linarith, havg_le.trans htop_le⟩ ⟨by positivity, htop_le⟩ havg_le
        have hnml := (negMulLog_bounds_of_nat (s_hi i.castSucc + s_hi i.succ) 200000000
          (by decide) (by omega)).2
        exact hmono.trans hnml
      · rw [ite_eq_right hs1]
        by_cases ht1_c : (36787945 ≤ t1_lo i && 36787945 ≤ t0_lo i) = true
        · rw [ite_eq_left ht1_c]
          have ht1_c' : 36787945 ≤ t1_lo i ∧ 36787945 ≤ t0_lo i := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using ht1_c
          have ht1_gt : Real.exp (-1) < t1 i := by
            have h1 : (36787945 : ℝ) / 100000000 ≤ (t1_lo i : ℝ) / 100000000 :=
              div_le_div_of_nonneg_right (by exact_mod_cast ht1_c'.1) (by norm_num)
            exact hinvE_hi.trans_le (h1.trans (ht1_b i).1)
          have hU0_gt : ¬ U (x i.castSucc) ≤ Real.exp (-1) := by
            have htan0 := htan i 0 ⟨le_rfl, zero_le_one⟩
            simp only [sub_zero, one_mul, zero_mul, add_zero] at htan0
            linarith [ht1_le i, ht1_gt]
          rw [ite_eq_right hU0_gt, ite_eq_left ht1_gt.le]
          have hbot_ge : Real.exp (-1) ≤
              ((t0_lo i + t1_lo i : ℕ) : ℝ) / 200000000 := by
            have hge : (36787945 : ℝ) / 100000000 ≤
                ((t0_lo i + t1_lo i : ℕ) : ℝ) / 200000000 := by
              rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
              exact_mod_cast (by
                omega : 36787945 * 200000000 ≤ (t0_lo i + t1_lo i) * 100000000)
            exact hinvE_hi.le.trans hge
          have havg_ge : ((t0_lo i + t1_lo i : ℕ) : ℝ) / 200000000 ≤
              (t0 i + t1 i) / 2 := by
            have := add_le_add (ht0_b i).1 (ht1_b i).1
            push_cast; linarith
          have ht0_le100 : t0_lo i ≤ 100000000 := by
            have h1 := (ht0_b i).1.trans (ht0_b i).2.1
            rw [div_le_div_iff_of_pos_right (by norm_num)] at h1
            have h2 : t0_lo i ≤ t0_hi i := by exact_mod_cast h1
            exact h2.trans (ht0_b i).2.2
          have ht1_le100 : t1_lo i ≤ 100000000 := by
            have h1 := (ht1_b i).1.trans (ht1_b i).2.1
            rw [div_le_div_iff_of_pos_right (by norm_num)] at h1
            have h2 : t1_lo i ≤ t1_hi i := by exact_mod_cast h1
            exact h2.trans (ht1_b i).2.2
          have hanti := antitoneOn_negMulLog_right hbot_ge (hbot_ge.trans havg_ge) havg_ge
          have hnml := (negMulLog_bounds_of_nat (t0_lo i + t1_lo i) 200000000
            (by decide) (by omega)).2
          exact hanti.trans hnml
        · rw [ite_eq_right ht1_c]
          split_ifs
          · exact hub_all (by positivity)
          · exact hub_all (by linarith [ht1_nn i, ht1_le i])
          · exact hinvE_hi.le
    let hiT : ℕ :=
      if s_hi i.castSucc ≤ 36787944 && s_hi i.succ ≤ 36787944 then
        (nmlBounds (s_hi i.castSucc + s_hi i.succ) 200000000).2
      else if 36787945 ≤ t1_lo i && 36787945 ≤ t0_lo i then
        (nmlBounds (t0_lo i + t1_lo i) 200000000).2
      else 36787945
    have hmul := mul_le_mul_of_nonneg_left hterm hw_nn
    dsimp only [quadBinBounds]
    have hdiv : ((2 * h_num i * hiT : ℕ) : ℝ) / (2 * (h_den : ℝ) * 100000000) =
        ((h_num i : ℝ) / h_den) * ((hiT : ℝ) / 100000000) := by push_cast; ring
    exact hmul.trans_eq hdiv.symm

/-- Certified `Nat` quadrature reduction for convex `survivalFun μ` with known right-endpoint
derivatives `-dS i` inside `Set.Icc τ₁ τ₂` (handles endpoint kinks such as `Beta` at `τ₂ = 1`). -/
theorem crie_convex_deriv_nat_quadrature {μ : Measure ℝ}
    {τ₁ τ₂ : ℝ} (hdom : (τ₁, τ₂) ∈ intervalDomain μ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx0 : x 0 = τ₁) (hxN : x ⟨N, Nat.lt_succ_self N⟩ = τ₂)
    (hx_mono : Monotone x)
    (hS_conv : ConvexOn ℝ (Set.Icc τ₁ τ₂) (survivalFun μ))
    {dS : Fin N → ℝ} (hdS_nn : ∀ i : Fin N, 0 ≤ dS i)
    (hx_deriv : ∀ i : Fin N,
      HasDerivWithinAt (survivalFun μ) (-dS i) (Set.Icc τ₁ τ₂) (x i.succ))
    {s_lo s_hi : Fin (N + 1) → ℕ} {du_lo du_hi : Fin N → ℕ}
    {h_num : Fin N → ℕ} {h_den : ℕ}
    (hx_w : ∀ i : Fin N, x i.succ - x i.castSucc = (h_num i : ℝ) / h_den)
    (hs_b : ∀ j : Fin (N + 1), (s_lo j : ℝ) / 100000000 ≤
        (survivalFun μ (x j) - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) ∧
      (survivalFun μ (x j) - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) ≤
        (s_hi j : ℝ) / 100000000 ∧ s_hi j ≤ 100000000)
    (hdu_b : ∀ i : Fin N, (du_lo i : ℝ) / 100000000 ≤
        (x i.succ - x i.castSucc) * dS i / (survivalFun μ τ₁ - survivalFun μ τ₂) ∧
      (x i.succ - x i.castSucc) * dS i / (survivalFun μ τ₁ - survivalFun μ τ₂) ≤
        (du_hi i : ℝ) / 100000000) :
    let bin := fun i : Fin N ↦
      quadBinBounds (h_num i) (s_lo i.castSucc) (s_hi i.castSucc)
        (s_lo i.succ) (s_hi i.succ)
        (min 100000000 (s_lo i.succ + du_lo i)) (min 100000000 (s_hi i.succ + du_hi i))
        (s_lo i.succ) (s_hi i.succ)
    ((∑ i : Fin N, (bin i).1 : ℕ) : ℝ) / (2 * h_den * 100000000) ≤ crie μ τ₁ τ₂ ∧
      crie μ τ₁ τ₂ ≤ ((∑ i : Fin N, (bin i).2 : ℕ) : ℝ) / (2 * h_den * 100000000) := by
  have hD : 0 < survivalFun μ τ₁ - survivalFun μ τ₂ :=
    survivalFun_sub_pos_of_mem_intervalDomain hdom
  let U : ℝ → ℝ := fun z ↦
    (survivalFun μ z - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
  have hU_conv : ConvexOn ℝ (Set.Icc τ₁ τ₂) U := by
    refine ⟨hS_conv.1, fun x' hx' y' hy' a b ha hb hab ↦ ?_⟩
    have hS := hS_conv.2 hx' hy' ha hb hab
    simp only [smul_eq_mul] at hS ⊢
    dsimp only [U]
    have h1 : a * survivalFun μ τ₂ + b * survivalFun μ τ₂ = survivalFun μ τ₂ := by
      rw [← add_mul, hab, one_mul]
    have hsum : a * ((survivalFun μ x' - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂)) +
        b * ((survivalFun μ y' - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂)) =
        (a * (survivalFun μ x' - survivalFun μ τ₂) +
          b * (survivalFun μ y' - survivalFun μ τ₂)) /
          (survivalFun μ τ₁ - survivalFun μ τ₂) := by
      field_simp [hD.ne']
    rw [hsum, div_le_div_iff_of_pos_right hD]
    linarith [hS, h1]
  have hx_mem : ∀ j : Fin (N + 1), x j ∈ Set.Icc τ₁ τ₂ := fun j ↦
    ⟨hx0 ▸ hx_mono (Fin.zero_le j), hxN ▸ hx_mono (Fin.le_last j)⟩
  have hU_mem : ∀ {z}, z ∈ Set.Icc τ₁ τ₂ → 0 ≤ U z ∧ U z ≤ 1 := fun hz ↦
    ⟨div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hz.2)) hD.le,
     (div_le_one hD).mpr (sub_le_sub_right (antitone_survivalFun μ hz.1) _)⟩
  let dU : Fin N → ℝ := fun i ↦
    (x i.succ - x i.castSucc) * dS i / (survivalFun μ τ₁ - survivalFun μ τ₂)
  let t1 : Fin N → ℝ := fun i ↦ U (x i.succ)
  let t0 : Fin N → ℝ := fun i ↦ min 1 (U (x i.succ) + dU i)
  have ht1_nn : ∀ i, 0 ≤ t1 i := fun i ↦ (hU_mem (hx_mem i.succ)).1
  have hdU_nn : ∀ i, 0 ≤ dU i := fun i ↦
    div_nonneg (mul_nonneg (sub_nonneg.mpr (hx_mono (Fin.castSucc_le_succ i))) (hdS_nn i)) hD.le
  have ht1_le : ∀ i, t1 i ≤ t0 i := fun i ↦
    le_min (hU_mem (hx_mem i.succ)).2 (le_add_of_nonneg_right (hdU_nn i))
  have htan : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * t0 i + t * t1 i ≤ U ((1 - t) * x i.castSucc + t * x i.succ) := by
    intro i t ht
    have hxi : x i.castSucc ≤ x i.succ := hx_mono (Fin.castSucc_le_succ i)
    have hle_sum : (1 - t) * t0 i + t * t1 i ≤ U (x i.succ) + (1 - t) * dU i := by
      have h1 : t0 i ≤ U (x i.succ) + dU i := min_le_right _ _
      nlinarith [sub_nonneg.mpr ht.2]
    refine hle_sum.trans ?_
    rcases hxi.eq_or_lt with heq | hlt
    · have : (1 - t) * x i.castSucc + t * x i.succ = x i.succ := by rw [heq]; ring
      rw [this]
      dsimp only [dU]
      rw [heq, sub_self, zero_mul, zero_div, mul_zero, add_zero]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · simp
      · let z := (1 - t) * x i.castSucc + t * x i.succ
        have hz_lt : z < x i.succ := by dsimp only [z]; nlinarith [ht.1]
        have hz_mem : z ∈ Set.Icc τ₁ τ₂ :=
          (convex_Icc τ₁ τ₂) (hx_mem i.castSucc) (hx_mem i.succ) (sub_nonneg.mpr ht.2) ht.1
            (by ring)
        have hslope := hS_conv.slope_le_of_hasDerivWithinAt hz_mem (hx_mem i.succ) hz_lt
          (hx_deriv i)
        rw [slope_def_field] at hslope
        have hxz : 0 < x i.succ - z := sub_pos.mpr hz_lt
        have hxz_eq : x i.succ - z = (1 - t) * (x i.succ - x i.castSucc) := by
          dsimp only [z]; ring
        have hdiff : survivalFun μ (x i.succ) - survivalFun μ z ≤ -dS i * (x i.succ - z) := by
          rwa [div_le_iff₀ hxz] at hslope
        rw [hxz_eq] at hdiff
        dsimp only [U, dU]
        rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hD]
        linarith
  have ht0_b : ∀ i : Fin N, ((min 100000000 (s_lo i.succ + du_lo i) : ℕ) : ℝ) / 100000000 ≤
      t0 i ∧ t0 i ≤ ((min 100000000 (s_hi i.succ + du_hi i) : ℕ) : ℝ) / 100000000 ∧
      min 100000000 (s_hi i.succ + du_hi i) ≤ 100000000 := by
    intro i
    refine ⟨?_, ?_, Nat.min_le_left _ _⟩
    · rw [Nat.cast_min, ← min_div_div_right (by norm_num),
        show ((100000000 : ℕ) : ℝ) / 100000000 = 1 by norm_num]
      apply min_le_min le_rfl
      push_cast
      rw [add_div]
      exact add_le_add (hs_b i.succ).1 (hdu_b i).1
    · rw [Nat.cast_min, ← min_div_div_right (by norm_num),
        show ((100000000 : ℕ) : ℝ) / 100000000 = 1 by norm_num]
      apply min_le_min le_rfl
      push_cast
      rw [add_div]
      exact add_le_add (hs_b i.succ).2.1 (hdu_b i).2
  exact crie_secant_tangent_nat_bounds hdom hx0 hxN hx_mono hU_conv ht1_nn ht1_le htan
    hx_w hs_b ht0_b (fun i ↦ hs_b i.succ)

end SecantTangentQuadrature

end Papers.arxiv_2603_16037
