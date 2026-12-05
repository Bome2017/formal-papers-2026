module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25668.Defs
public import Papers.arxiv_2604_25668.ModelLaw
public import Papers.arxiv_2604_25668.KernelAnalysis
public import Papers.arxiv_2604_25668.HolderBounds

import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lower-Bound Local Alternatives: Hölder Regularity and Implicit Bandwidth

Establishes the localized alternative construction for `0 < β ≤ 1` in the minimax lower bound:
Hölder regularity of the localized normalized squared volatility `lowerHypSigma` (Lemma 3.2),
and existence and asymptotic convergence rate `Real.log n * |b_sol n - 1| → 0` of the implicit
bandwidth parameter `b_n` via the implicit function theorem on a smooth 4-variable map
`lowerIFTMap` (Lemma 3.3).

## Main declarations

* `Papers.«arxiv-2604.25668».lowerIFTMap`, `lowerIFTMap_def`: smooth 4-variable map for Lemma 3.3.
* `Papers.«arxiv-2604.25668».hypotheses_holder`, `hypotheses_holder_on`,
  `hypotheses_holder_center`: Hölder regularity of localized lower-bound alternatives (Lemma 3.2).
* `Papers.«arxiv-2604.25668».hypotheses_solution`: implicit-function existence and quantitative rate
  `Real.log n * |b_sol n - 1| → 0` achieving exact deviation `(1 - ε n) * optConst β L * rateSeq`
  (Lemma 3.3).

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Lemmas 3.2–3.3 (`\label{lemma:hypotheses_Hölder}`,
  `\label{lemma:hypotheses_solution}`, L386–393) and Section 4.2
  (`\label{Subsection:proof_lower_bound}`, L635–673), including the uniform positive lower bound
  `0 < b_min ≤ b n` in Lemma 3.2 and the 4-variable smooth replacement `lowerIFTMap` resolving
  the non-differentiability of `x ↦ x ^ β` at `0` for `β < 1` in Lemma 3.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_25668

/-! ### Asymptotic, integral, and bandwidth helpers -/

private lemma log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

private lemma rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (β : ℝ) : x ^ (2 * β) = (x ^ β) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ β) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm β 2]

private lemma rpow_two_mul_add_one {x : ℝ} (hx : 0 < x) (β : ℝ) :
    x ^ (2 * β + 1) = (x ^ β) ^ 2 * x := by
  rw [Real.rpow_add hx, Real.rpow_one, rpow_two_mul hx.le β]

private lemma tendsto_log_rpow_div_rpow_atTop (p : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ p / (n : ℝ) ^ q) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop p hq).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_log_div_nat {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) ^ q) atTop (𝓝 0) := by
  simpa [Real.zero_rpow hq.ne'] using
    ((tendsto_log_rpow_div_rpow_atTop 1 one_pos).congr fun _ ↦ by simp).rpow_const
      (p := q) (Or.inr hq.le)

private lemma tendsto_log_mul_rpow_log_div_nat {r q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ r * (Real.log (n : ℝ) / (n : ℝ)) ^ q) atTop (𝓝 0) := by
  refine (tendsto_log_rpow_div_rpow_atTop (r + q) hq).congr'
    ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have hl := log_nat_pos hn
  dsimp only; rw [Real.div_rpow hl.le (Nat.cast_nonneg n), Real.rpow_add hl]; ring

/-- Positivity of `lowerBandwidth β L b n` for `β, L, b > 0` and `2 ≤ n`. -/
lemma lowerBandwidth_pos {β L b : ℝ} (hβ : 0 < β) (hL : 0 < L) (hb : 0 < b)
    {n : ℕ} (hn : 2 ≤ n) : 0 < lowerBandwidth β L b n := by
  have := log_nat_pos hn; have := optConst_pos hβ hL; rw [lowerBandwidth_def]; positivity

/-- Convergence `Real.log n * (lowerBandwidth β L b_min n) ^ β → 0` for `β, L, b_min > 0`. -/
lemma tendsto_mul_inv_self_log_mul_rpow {β L b_min : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hb : 0 < b_min) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (lowerBandwidth β L b_min n) ^ β) atTop (𝓝 0) := by
  have hc : 0 < optConst β L / L := div_pos (optConst_pos hβ hL) hL
  have hlim : Tendsto (fun n : ℕ ↦ ((optConst β L / L) * b_min ^ (-(β / (2 * β + 1)))) *
      (Real.log (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ (β / (2 * β + 1)))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_log_mul_rpow_log_div_nat (r := 1)
      (by positivity : 0 < β / (2 * β + 1))).const_mul _
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have := log_nat_pos hn
  dsimp only; rw [lowerBandwidth_def, Real.mul_rpow (Real.rpow_nonneg hc.le _) (by positivity),
    ← Real.rpow_mul hc.le, one_div_mul_cancel hβ.ne', Real.rpow_one,
    ← Real.rpow_mul (by positivity), show (1 / (2 * β + 1)) * β = β / (2 * β + 1) by ring,
    show Real.log (n : ℝ) / (b_min * (n : ℝ)) = (Real.log (n : ℝ) / (n : ℝ)) * b_min⁻¹ by ring,
    Real.mul_rpow (by positivity) (inv_nonneg.mpr hb.le), Real.inv_rpow hb.le,
    ← Real.rpow_neg hb.le]; ring

/-- Convergence `(lowerBandwidth β L b n) ^ β → 0` for `β, L, b > 0`. -/
lemma tendsto_lowerBandwidth_rpow_zero {β L b : ℝ} (hβ : 0 < β) (hL : 0 < L) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (lowerBandwidth β L b n) ^ β) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_inv_self_log_mul_rpow hβ hL hb)
    ((eventually_ge_atTop 2).mono fun _ hn ↦ Real.rpow_nonneg (lowerBandwidth_pos hβ hL hb hn).le _)
    (((eventually_ge_atTop 2).and
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)).mono
      fun _ ⟨hn, h1⟩ ↦
        le_mul_of_one_le_left (Real.rpow_nonneg (lowerBandwidth_pos hβ hL hb hn).le _) h1)

/-- Antitonicity of `lowerBandwidth` in the scaling parameter `b`. -/
lemma lowerBandwidth_anti_b {β L b₁ b₂ : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) {n : ℕ} (hn : 2 ≤ n) :
    lowerBandwidth β L b₂ n ≤ lowerBandwidth β L b₁ n := by
  have := (log_nat_pos hn).le; have := lt_of_lt_of_le hb₁ hb; have := optConst_pos hβ hL
  rw [lowerBandwidth_def, lowerBandwidth_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)) (by positivity))
    (by positivity)

/-- Factorization `lowerBandwidth β L b n = lowerBandwidth β L 1 n * b ^ (-1 / (2 * β + 1))`. -/
lemma lowerBandwidth_mul_rpow {β L b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    lowerBandwidth β L b n = lowerBandwidth β L 1 n * b ^ (-1 / (2 * β + 1)) := by
  have := (log_nat_pos hn).le; rw [lowerBandwidth_def, lowerBandwidth_def, one_mul,
    show Real.log (n : ℝ) / (b * (n : ℝ)) = (Real.log (n : ℝ) / (n : ℝ)) * b⁻¹ by ring,
    Real.mul_rpow (div_nonneg (by positivity) (Nat.cast_nonneg n)) (inv_nonneg.mpr hb.le),
    Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, neg_div]; ring

private lemma lowerBandwidth_one_rpow_beta {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {n : ℕ} (hn : 2 ≤ n) : L * (lowerBandwidth β L 1 n) ^ β = optConst β L * rateSeq β n := by
  have hl := (log_nat_pos hn).le; have hc := (div_pos (optConst_pos hβ hL) hL).le
  rw [lowerBandwidth_def, one_mul, rateSeq_def, Real.mul_rpow (Real.rpow_nonneg hc _)
    (Real.rpow_nonneg (div_nonneg hl (Nat.cast_nonneg n)) _), ← Real.rpow_mul hc,
    one_div_mul_cancel hβ.ne', Real.rpow_one, ← Real.rpow_mul (div_nonneg hl (Nat.cast_nonneg n)),
    show (1 / (2 * β + 1)) * β = β / (2 * β + 1) by ring]; field_simp [hL.ne']

private lemma intervalCenter_bounds {J₁ J₂ W : ℝ} {j : ℕ} (hJ₁₂ : J₁ < J₂)
    (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1) (hW : 0 < W) {step : ℝ} (hstep_pos : 0 < step)
    (hW_le : W < step) (hj : j < Nat.floor ((J₂ - J₁) / (2 * step))) :
    let t := J₁ + (2 * (j : ℝ) + 1) * step
    t ∈ Icc J₁ J₂ ∧ Icc (t - W) (t + W) ⊆ Ioo 0 1 := by
  intro t
  have hj_le : (j : ℝ) + 1 ≤ (J₂ - J₁) / (2 * step) :=
    ((Nat.cast_add_one (R := ℝ) j).symm ▸ (by exact_mod_cast hj :
      ((j + 1 : ℕ) : ℝ) ≤ Nat.floor ((J₂ - J₁) / (2 * step)))).trans
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hJ₁₂.le) (by positivity)))
  have hj_mul : (2 * (j : ℝ) + 2) * step ≤ J₂ - J₁ :=
    ((le_div_iff₀ (by positivity : 0 < 2 * step)).mp hj_le).trans_eq' (by ring)
  have : 0 ≤ 2 * (j : ℝ) * step := by positivity
  exact ⟨⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, fun s hs ↦
    ⟨lt_of_lt_of_le (hJ_sub ⟨le_rfl, hJ₁₂.le⟩).1 (by dsimp [t] at hs; linarith [hs.1]),
     lt_of_le_of_lt (by dsimp [t] at hs; linarith [hs.2]) (hJ_sub ⟨hJ₁₂.le, le_rfl⟩).2⟩⟩

private lemma lowerCenter_mem_bounds {J₁ J₂ h : ℝ} {n j : ℕ} (hJ₁₂ : J₁ < J₂)
    (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1) (hh : 0 < h) (hn : 1 ≤ n)
    (hj : j < lowerCount J₁ J₂ h n) :
    let t := lowerCenter J₁ h n j
    t ∈ Icc J₁ J₂ ∧ t ∈ Icc h (1 - h) := by
  have h1n : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨ht_mem, hsub⟩ := intervalCenter_bounds hJ₁₂ hJ_sub hh (add_pos hh h1n) (by linarith)
    (lowerCount_def J₁ J₂ h n ▸ hj)
  rw [← lowerCenter_def J₁ h n j] at ht_mem hsub
  exact ⟨ht_mem, ⟨by linarith [(hsub ⟨le_rfl, by linarith⟩).1],
    by linarith [(hsub ⟨by linarith, le_rfl⟩).2]⟩⟩

/-- Unit-interval integral of a compactly supported `psiScale ψ t h` equals `h * ∫ ψ`. -/
lemma integral_psiScale_eq {ψ : ℝ → ℝ} {t h : ℝ}
    (hIoc : Function.support (psiScale ψ t h) ⊆ Ioc 0 1) (hh : 0 < h) :
    ∫ s in Ioc (0 : ℝ) 1, psiScale ψ t h s = h * ∫ x : ℝ, ψ x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
    by_contra fun hne ↦ hs (hIoc (Function.mem_support.mpr hne))]
  simp_rw [psiScale_def]; rw [integral_sub_right_eq_self (fun s ↦ ψ (s / h)) t,
    Measure.integral_comp_div ψ h, smul_eq_mul, abs_of_pos hh]

/-- Squared `L²(0, 1)` norm of `psiScale ψ t h` when supported inside `(0, 1]`. -/
lemma unitL2Sq_psiScale_eq {ψ : ℝ → ℝ} {t h : ℝ}
    (hIoc : Function.support (psiScale ψ t h) ⊆ Ioc 0 1) (hh : 0 < h) :
    unitL2Sq (psiScale ψ t h) = h * realL2Sq ψ := by
  rw [unitL2Sq_def, realL2Sq_def]
  have hsupp_sq : Function.support (psiScale (fun x ↦ (ψ x) ^ 2) t h) ⊆ Ioc 0 1 := fun s hs ↦
    hIoc (fun h0 ↦ hs (by rw [psiScale_def] at h0 ⊢; rw [h0, zero_pow two_ne_zero]))
  simpa [psiScale_def] using integral_psiScale_eq hsupp_sq hh

/-- Inclusion `support (psiScale ψ t h) ⊆ Ioc 0 1` from `support ψ ⊆ Icc (-R) R`. -/
lemma support_psiScale_subset {ψ : ℝ → ℝ} {R t h : ℝ}
    (hsupp : Function.support ψ ⊆ Icc (-R) R) (hh : 0 < h)
    (hsub : Icc (t - R * h) (t + R * h) ⊆ Ioo (0 : ℝ) 1) :
    Function.support (psiScale ψ t h) ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ by
  rw [Function.mem_support, psiScale_def] at hs; have hm := hsupp (Function.mem_support.mpr hs)
  rw [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh] at hm
  exact Ioo_subset_Ioc_self (hsub ⟨by linarith, by linarith⟩)

private lemma support_psiScale_optKernel_subset {β t h : ℝ} (hh : 0 < h)
    (ht : t ∈ Icc h (1 - h)) :
    Function.support (psiScale (optKernel β) t h) ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ by
  rw [Function.mem_support, psiScale_def] at hs
  have hm := support_optKernel_subset β (Function.mem_support.mpr hs)
  rw [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh] at hm
  refine ⟨lt_of_le_of_ne (by linarith [ht.1, hm.1]) fun h0 ↦ ?_, by linarith [ht.2, hm.2]⟩
  have hth : t = h := by linarith [ht.1, hm.1]
  rw [← h0, hth, zero_sub, neg_div, div_self hh.ne', optKernel_def] at hs; simp at hs

private lemma unitL2Sq_lowerHypSigma {β L ε h t : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (ht : t ∈ Icc h (1 - h)) :
    unitL2Sq (lowerHypSigma β L ε h t) =
      1 + L * (1 - ε) * h ^ (β + 1) * (∫ x : ℝ, optKernel β x) +
        (L ^ 2 / 4) * (1 - ε) ^ 2 * h ^ (2 * β + 1) * realL2Sq (optKernel β) := by
  let a : ℝ := (L / 2) * (1 - ε) * h ^ β; let φ : ℝ → ℝ := psiScale (optKernel β) t h
  have hcont : Continuous φ := (funext (psiScale_def _ _ _) : φ = _).symm ▸
    (continuous_optKernel hβ).comp ((continuous_id.sub continuous_const).div_const h)
  have hsupp := support_psiScale_optKernel_subset (β := β) hh ht
  have hi2 : IntegrableOn (fun s ↦ 2 * a * φ s) (Ioc 0 1) := hcont.integrableOn_Ioc.const_mul _
  have hi3 : IntegrableOn (fun s ↦ a ^ 2 * (φ s) ^ 2) (Ioc 0 1) :=
    (hcont.pow 2).integrableOn_Ioc.const_mul _
  rw [unitL2Sq_def]; simp_rw [show ∀ s, (lowerHypSigma β L ε h t s) ^ 2 =
    (1 + 2 * a * φ s) + a ^ 2 * (φ s) ^ 2 from fun s ↦ by
      rw [lowerHypSigma_def]; dsimp [a, φ]; rw [psiScale_def]; ring]
  have h12 : IntegrableOn (fun s ↦ 1 + 2 * a * φ s) (Ioc 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).add hi2
  have hi_add1 := integral_add h12 hi3
  have hi_add2 := integral_add (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne) hi2
  rw [hi_add1, hi_add2, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
    integral_const_mul, integral_const_mul, integral_psiScale_eq hsupp hh,
    show ∫ s in Ioc (0 : ℝ) 1, (φ s) ^ 2 = h * realL2Sq (optKernel β) from by
      simpa [unitL2Sq_def] using unitL2Sq_psiScale_eq hsupp hh,
    Real.rpow_add hh, Real.rpow_one, rpow_two_mul_add_one hh β]
  dsimp [a]; ring

private lemma holderWith_of_dist_le {f : ℝ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hf : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ r) :
    HolderWith C.toNNReal r.toNNReal f := fun x y ↦ by
  rw [edist_dist, edist_dist, Real.coe_toNNReal r hr, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr,
    ENNReal.coe_nnreal_eq, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hf x y)

/-- Lower bound `1 ≤ unitL2Sq σ` when `1 ≤ (σ s) ^ 2` on `Ioc 0 1`. -/
lemma one_le_unitL2Sq {σ : ℝ → ℝ} (hσ : IsValidVolatility σ)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ (σ s) ^ 2) : 1 ≤ unitL2Sq σ := by
  rw [unitL2Sq_def]
  simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one] using
    setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
      (isValidVolatility_iff.mp hσ).2.2 measurableSet_Ioc h1

/-- Pointwise lower bound on `devDist (Icc J₁ J₂) σ` given a global upper bound on `σ ^ 2`. -/
lemma le_devDist_of_sq_le {J₁ J₂ M : ℝ} {σ : ℝ → ℝ} (hU : 0 < unitL2Sq σ)
    (hbd : ∀ s, (σ s) ^ 2 ≤ M) {t : ℝ} (ht : t ∈ Icc J₁ J₂) :
    |(σ t) ^ 2 / unitL2Sq σ - 1| ≤ devDist (Icc J₁ J₂) σ := by
  rw [devDist_def]; refine le_csSup ⟨M / unitL2Sq σ + 1, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, _, rfl⟩; refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hU.le), abs_one]; gcongr; exact hbd s

/-! ### Lemma 3.2: Hölder regularity of the localized alternatives -/

private lemma lowerHypSigma_valid_and_unit_ge_one {β L ε h t : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hL_nn : 0 ≤ L) (hε1 : ε ≤ 1) :
    let σ := lowerHypSigma β L ε h t
    IsValidVolatility σ ∧ 1 ≤ unitL2Sq σ ∧
      ∀ s, 1 ≤ σ s ∧ σ s ≤ 1 + (L / 2) * (1 - ε) * h ^ β := by
  intro σ
  have ha_nn : 0 ≤ (L / 2) * (1 - ε) * h ^ β :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hε1)) (Real.rpow_nonneg hh.le β)
  have hbd (s) : 1 ≤ σ s ∧ σ s ≤ 1 + (L / 2) * (1 - ε) * h ^ β := by
    dsimp [σ]; rw [lowerHypSigma_def]
    exact ⟨by linarith [mul_nonneg ha_nn (optKernel_nonneg hβ.le (x := (s - t) / h))],
      add_le_add le_rfl (mul_le_of_le_one_right ha_nn (optKernel_le_one β _))⟩
  have hσ_cont : Continuous σ := (funext (lowerHypSigma_def β L ε h t) : σ = _).symm ▸
    continuous_const.add (continuous_const.mul ((continuous_optKernel hβ).comp
      ((continuous_id.sub continuous_const).div_const h)))
  have hvalid : IsValidVolatility σ := isValidVolatility_iff.mpr ⟨hσ_cont.measurable,
    fun s _ ↦ lt_of_lt_of_le zero_lt_one (hbd s).1,
    (hσ_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩
  exact ⟨hvalid, one_le_unitL2Sq hvalid fun s _ ↦ one_le_pow₀ (hbd s).1, hbd⟩

private lemma lowerHypSigma_valid_and_holder {β L ε h t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 < L) (hε1 : ε ≤ 1) (hh : 0 < h) (hLip : (L / 2) * h ^ β ≤ ε) :
    let σ := lowerHypSigma β L ε h t
    IsValidVolatility σ ∧ (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L := by
  intro σ; let a : ℝ := (L / 2) * (1 - ε) * h ^ β
  let g : ℝ → ℝ := fun s ↦ a * optKernel β ((s - t) / h)
  have ha_nn : 0 ≤ a :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hε1)) (Real.rpow_nonneg hh.le β)
  have hσ_eq (s) : σ s = 1 + g s := lowerHypSigma_def β L ε h t s
  have hg_bd (s) : 0 ≤ g s ∧ g s ≤ a := ⟨mul_nonneg ha_nn (optKernel_nonneg hβ0.le),
    mul_le_of_le_one_right ha_nn (optKernel_le_one β _)⟩
  obtain ⟨hvalid, hL2_ge, _⟩ := lowerHypSigma_valid_and_unit_ge_one hβ0 hh hL.le hε1
  have hσ_cont : Continuous σ := (funext hσ_eq : σ = _).symm ▸ continuous_const.add
    (continuous_const.mul ((continuous_optKernel hβ0).comp
      ((continuous_id.sub continuous_const).div_const h)))
  have hg_hold (x y) : |g x - g y| ≤ (L / 2) * (1 - ε) * |x - y| ^ β := by
    have hk := (holderWith_optKernel hβ0 hβ1).dist_le ((x - t) / h) ((y - t) / h)
    rw [NNReal.coe_one, one_mul, Real.coe_toNNReal β hβ0.le, Real.dist_eq, Real.dist_eq] at hk
    have hdist : |((x - t) / h) - ((y - t) / h)| ^ β = h ^ (-β) * |x - y| ^ β := by
      rw [show ((x - t) / h) - ((y - t) / h) = h⁻¹ * (x - y) by ring, abs_mul,
        abs_of_pos (inv_pos.mpr hh), Real.mul_rpow (inv_pos.mpr hh).le (abs_nonneg _),
        Real.inv_rpow hh.le, Real.rpow_neg hh.le]
    dsimp [g]; rw [← mul_sub, abs_mul, abs_of_nonneg ha_nn]
    refine (mul_le_mul_of_nonneg_left (hk.trans_eq hdist) ha_nn).trans_eq ?_
    rw [show a * (h ^ (-β) * |x - y| ^ β) =
      (L / 2) * (1 - ε) * (h ^ β * h ^ (-β)) * |x - y| ^ β by dsimp [a]; ring,
      ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, mul_one]
  have hσ2_hold (x y) : |(σ x) ^ 2 - (σ y) ^ 2| ≤ L * |x - y| ^ β := by
    have hsum_bd : |2 + g x + g y| ≤ 2 * (1 + a) := by
      rw [abs_of_nonneg (by linarith [(hg_bd x).1, (hg_bd y).1])]
      linarith [(hg_bd x).2, (hg_bd y).2]
    have ha_le : a ≤ (L / 2) * h ^ β := by
      dsimp [a]; nlinarith [mul_nonneg hL.le (Real.rpow_nonneg hh.le β)]
    have hconst : (1 - ε) * (1 + a) ≤ 1 := by
      nlinarith [sub_nonneg.mpr hε1, ha_nn, ha_le.trans hLip]
    rw [show (σ x) ^ 2 - (σ y) ^ 2 = (g x - g y) * (2 + g x + g y) by
      rw [hσ_eq x, hσ_eq y]; ring, abs_mul]
    exact ((mul_le_mul (hg_hold x y) hsum_bd (abs_nonneg _) (by positivity)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL.le hconst)
      (by positivity))
  refine ⟨hvalid, ?_⟩
  rw [mem_holderClass_iff, strictFloor_of_le_one hβ0 hβ1]
  simp only [Nat.cast_zero, sub_zero, iteratedDeriv_zero]
  refine ⟨contDiff_zero.mpr ((hσ_cont.pow 2).div_const _),
    holderWith_of_dist_le hL.le hβ0.le fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < unitL2Sq σ)]
  exact (div_le_self (abs_nonneg _) hL2_ge).trans (hσ2_hold x y)

/-- **Lemma 3.2** (`lemma:hypotheses_Hölder`): for `0 < β ≤ 1`, `b n ≥ b_min > 0`, and `ε n → 0`
with `(ε n)^2 * log n → ∞`, eventually every localized alternative `σ = lowerHypSigma β L (ε n) h t`
with `h = lowerBandwidth β L (b n) n` satisfies `IsValidVolatility σ` and
`(fun s ↦ (σ s)^2 / unitL2Sq σ) ∈ HolderClass β L`. -/
theorem hypotheses_holder {β L b_min : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hb_min : 0 < b_min) {b : ℕ → ℝ} (hb : ∀ n, b_min ≤ b n) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ,
      let h := lowerBandwidth β L (b n) n
      let σ := lowerHypSigma β L (ε n) h t
      IsValidVolatility σ ∧ (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L := by
  have h2 : Tendsto (fun n : ℕ ↦
      ((L / 2) * (lowerBandwidth β L b_min n) ^ β) ^ 2 / (ε n) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (L / 2) ^ 2 * ((Real.log (n : ℝ) *
        (lowerBandwidth β L b_min n) ^ β * (lowerBandwidth β L b_min n) ^ β) /
        ((ε n) ^ 2 * Real.log (n : ℝ)))) atTop (𝓝 0) := by
      simpa [mul_zero] using (((tendsto_mul_inv_self_log_mul_rpow hβ0 hL hb_min).mul
        (tendsto_lowerBandwidth_rpow_zero hβ0 hL hb_min)).div_atTop hε_log).const_mul ((L / 2) ^ 2)
    refine hlim.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hlog := log_nat_pos hn; dsimp only; rw [mul_pow]; field_simp [hlog.ne', (hε_pos n).ne']
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((hε_lim.eventually (Iic_mem_nhds zero_lt_one)).and (h2.eventually (Iio_mem_nhds one_pos))))
  refine ⟨n₀, fun n hn t ↦ ?_⟩; rcases hn₀ n hn with ⟨hn2, hε1, hrat⟩
  have hLip_min : (L / 2) * (lowerBandwidth β L b_min n) ^ β ≤ ε n :=
    le_of_sq_le_sq ((div_lt_one (sq_pos_of_pos (hε_pos n))).mp hrat).le (hε_pos n).le
  have hh := lowerBandwidth_pos hβ0 hL (lt_of_lt_of_le hb_min (hb n)) hn2
  exact lowerHypSigma_valid_and_holder hβ0 hβ1 hL hε1 hh
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le
      (lowerBandwidth_anti_b hβ0 hL hb_min (hb n) hn2) hβ0.le) (by positivity)).trans hLip_min)

/-- `HolderClassOn β L (Icc 0 1)` corollary of Lemma 3.2. -/
theorem hypotheses_holder_on {β L b_min : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hb_min : 0 < b_min) {b : ℕ → ℝ} (hb : ∀ n, b_min ≤ b n) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℝ,
      let h := lowerBandwidth β L (b n) n
      let σ := lowerHypSigma β L (ε n) h t
      IsValidVolatility σ ∧ (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc 0 1) :=
  let ⟨n₀, hn₀⟩ := hypotheses_holder hβ0 hβ1 hL hb_min hb hε_pos hε_lim hε_log
  ⟨n₀, fun n hn t ↦
    let h := hn₀ n hn t; ⟨h.1, holderClass_subset_holderClassOn_Icc zero_lt_one h.2⟩⟩

/-- Center specialization of Lemma 3.2 on `Icc J₁ J₂ ⊆ Ioo 0 1` for `b n ∈ Icc b_min b_max`. -/
theorem hypotheses_holder_center {β L b_min b_max J₁ J₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 < L) (hb_min : 0 < b_min) {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Icc b_min b_max)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop)
    (hJ₁₂ : J₁ < J₂) (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j < lowerCount J₁ J₂ (lowerBandwidth β L (b n) n) n,
      let h := lowerBandwidth β L (b n) n
      let t := lowerCenter J₁ h n j
      let σ := lowerHypSigma β L (ε n) h t
      t ∈ Icc h (1 - h) ∧ IsValidVolatility σ ∧
        (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClass β L ∧
        (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc 0 1) := by
  obtain ⟨n₀, hn₀⟩ :=
    hypotheses_holder hβ0 hβ1 hL hb_min (fun n ↦ (hb n).1) hε_pos hε_lim hε_log
  refine ⟨max n₀ 2, fun n hn j hj ↦ ?_⟩
  have hh := lowerBandwidth_pos hβ0 hL (lt_of_lt_of_le hb_min (hb n).1) (le_of_max_le_right hn)
  have hres := hn₀ n (le_of_max_le_left hn) (lowerCenter J₁ (lowerBandwidth β L (b n) n) n j)
  exact ⟨(lowerCenter_mem_bounds hJ₁₂ hJ_sub hh (by omega) hj).2, hres.1, hres.2,
    holderClass_subset_holderClassOn_Icc zero_lt_one hres.2⟩

/-! ### Lemma 3.3: Implicit-function construction of `b_n` -/

/-- Smooth 4-variable implicit-function map `\tilde{F}((x, u, y), z)` on `(ℝ × ℝ × ℝ) × ℝ`
resolving the non-differentiability of `x ↦ x ^ β` at `0` for `β < 1` in Lemma 3.3. -/
def lowerIFTMap (β L : ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) : ℝ :=
  let x := p.1.1; let u := p.1.2.1; let y := p.1.2.2; let z := p.2
  z ^ (-β / (2 * β + 1)) - 1 + (-x * z ^ (-(β + 1) / (2 * β + 1)) +
    L * z ^ (-(β + 1) / (2 * β + 1)) * (x * y - x * u)) * (∫ s : ℝ, optKernel β s) +
    (L / 4) * (1 - x * z ^ (-1 / (2 * β + 1)) * realL2Sq (optKernel β)) *
      (u * z ^ (-2 * β / (2 * β + 1)) - y * z ^ (-2 * β / (2 * β + 1))) -
    (L ^ 2 / 4) * realL2Sq (optKernel β) *
      (x * u ^ 2 * z⁻¹ - 2 * y * x * u * z⁻¹ + x * y ^ 2 * z⁻¹)

lemma lowerIFTMap_def (β L : ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) :
    lowerIFTMap β L p = p.2 ^ (-β / (2 * β + 1)) - 1 + (-p.1.1 * p.2 ^ (-(β + 1) / (2 * β + 1)) +
      L * p.2 ^ (-(β + 1) / (2 * β + 1)) * (p.1.1 * p.1.2.2 - p.1.1 * p.1.2.1)) *
      (∫ s : ℝ, optKernel β s) + (L / 4) * (1 - p.1.1 * p.2 ^ (-1 / (2 * β + 1)) *
        realL2Sq (optKernel β)) * (p.1.2.1 * p.2 ^ (-2 * β / (2 * β + 1)) -
        p.1.2.2 * p.2 ^ (-2 * β / (2 * β + 1))) - (L ^ 2 / 4) * realL2Sq (optKernel β) *
      (p.1.1 * p.1.2.1 ^ 2 * p.2⁻¹ - 2 * p.1.2.2 * p.1.1 * p.1.2.1 * p.2⁻¹ +
        p.1.1 * p.1.2.2 ^ 2 * p.2⁻¹) := (rfl)

private lemma hasStrictFDerivAt_lowerIFTMap (β L : ℝ) :
    ∃ f' : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (lowerIFTMap β L) f' ((0, 0, 0), 1) := by
  let p₀ : (ℝ × ℝ × ℝ) × ℝ := ((0, 0, 0), 1)
  let p₁ := ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ
  let px := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp p₁
  let p₂₃ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp p₁
  let pu := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p₂₃
  let py := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p₂₃
  let pz := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ
  have hinv_z := (hasStrictDerivAt_inv one_ne_zero).comp_hasStrictFDerivAt p₀ pz.hasStrictFDerivAt
  have hr (q : ℝ) := (Real.hasStrictDerivAt_rpow_const (p := q)
    (Or.inl one_ne_zero)).comp_hasStrictFDerivAt p₀ pz.hasStrictFDerivAt
  have hdx := px.hasStrictFDerivAt (x := p₀); have hdu := pu.hasStrictFDerivAt (x := p₀)
  have hdy := py.hasStrictFDerivAt (x := p₀)
  have hc1 := hasStrictFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p₀
  have hm := ((((hr (-β / (2 * β + 1))).sub hc1).add (((hdx.neg.mul
    (hr (-(β + 1) / (2 * β + 1)))).add (((hr (-(β + 1) / (2 * β + 1))).const_mul L).mul
      ((hdx.mul hdy).sub (hdx.mul hdu)))).mul_const (∫ s : ℝ, optKernel β s))).add
    (((hc1.sub ((hdx.mul (hr (-1 / (2 * β + 1)))).mul_const (realL2Sq (optKernel β)))).const_mul
      (L / 4)).mul ((hdu.mul (hr (-2 * β / (2 * β + 1)))).sub
        (hdy.mul (hr (-2 * β / (2 * β + 1))))))).sub
    (((((hdx.mul (hdu.pow 2)).mul hinv_z).sub
      ((((hdy.const_mul 2).mul hdx).mul hdu).mul hinv_z)).add
      ((hdx.mul (hdy.pow 2)).mul hinv_z)).const_mul ((L ^ 2 / 4) * realL2Sq (optKernel β)))
  exact ⟨_, hm.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
    simp [lowerIFTMap_def, px, pu, py, pz, p₁, p₂₃])⟩

private lemma lowerIFTMap_isInvertible {β : ℝ} (hβ : 0 < β) (L : ℝ) :
    ((hasStrictFDerivAt_lowerIFTMap β L).choose ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ).IsInvertible := by
  have hcomp := (hasStrictFDerivAt_lowerIFTMap β L).choose_spec.comp 1
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ).hasStrictFDerivAt
  have h1 := (Real.hasStrictDerivAt_rpow_const (p := -β / (2 * β + 1))
    (Or.inl one_ne_zero)).sub (hasStrictDerivAt_const (1 : ℝ) 1)
  rw [Real.one_rpow, mul_one, sub_zero] at h1
  have hpow : HasStrictDerivAt (fun z : ℝ ↦ lowerIFTMap β L ((0, 0, 0), z)) (-β / (2 * β + 1)) 1 :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [lowerIFTMap_def])
  have hderiv : (hasStrictFDerivAt_lowerIFTMap β L).choose ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ = (-β / (2 * β + 1)) • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by
      simpa [smul_eq_mul, mul_comm] using congrArg (fun (T : ℝ →L[ℝ] ℝ) ↦ T v)
        (hcomp.hasFDerivAt.unique hpow.hasStrictFDerivAt.hasFDerivAt)
  rw [hderiv]
  have hden : (2 * β + 1 : ℝ) ≠ 0 := by linarith
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (g := (-β / (2 * β + 1))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by ext; simp; field_simp [hβ.ne', hden])
    (by ext; simp; field_simp [hβ.ne', hden])

private lemma lowerHypSigma_dev_eq_of_lowerIFTMap {β L ε b t : ℝ} {n : ℕ}
    (hβ : 0 < β) (hL : 0 < L) (hb : 0 < b) (hε : ε < 1) (hn : 2 ≤ n)
    (ht : t ∈ Icc (lowerBandwidth β L b n) (1 - lowerBandwidth β L b n))
    (hF : lowerIFTMap β L ((lowerBandwidth β L 1 n, (lowerBandwidth β L 1 n) ^ β,
      ε * (lowerBandwidth β L 1 n) ^ β), b) = 0) :
    let h := lowerBandwidth β L b n; let σ := lowerHypSigma β L ε h t
    (σ t) ^ 2 / unitL2Sq σ - 1 = (1 - ε) * optConst β L * rateSeq β n := by
  intro h σ; let x : ℝ := lowerBandwidth β L 1 n; let u : ℝ := x ^ β; let y : ℝ := ε * u
  have hx := lowerBandwidth_pos hβ hL one_pos hn; have hh := lowerBandwidth_pos hβ hL hb hn
  have hunit_pos : 0 < unitL2Sq σ :=
    lt_of_lt_of_le zero_lt_one (lowerHypSigma_valid_and_unit_ge_one hβ hh hL.le hε.le).2.1
  have hσ_t : σ t = 1 + (L / 2) * (1 - ε) * h ^ β := by
    dsimp [σ]; rw [lowerHypSigma_def, sub_self, zero_div, optKernel_zero hβ, mul_one]
  have hh_eq : h = x * b ^ (-1 / (2 * β + 1)) := lowerBandwidth_mul_rpow hb hn
  have hhb_eq : h ^ β = u * b ^ (-β / (2 * β + 1)) := by
    rw [hh_eq, Real.mul_rpow hx.le (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
      show (-1 / (2 * β + 1)) * β = -β / (2 * β + 1) by ring]
  have hh1_eq : h ^ (β + 1) = x * u * b ^ (-(β + 1) / (2 * β + 1)) := by
    rw [Real.rpow_add hh, Real.rpow_one, hhb_eq, show lowerBandwidth β L b n = h from rfl,
      hh_eq, mul_mul_mul_comm, ← Real.rpow_add hb, mul_comm u x,
      show -β / (2 * β + 1) + -1 / (2 * β + 1) = -(β + 1) / (2 * β + 1) by ring]
  have hb2 : (b ^ (-β / (2 * β + 1))) ^ 2 = b ^ (-2 * β / (2 * β + 1)) := by
    rw [sq, ← Real.rpow_add hb]; exact congrArg (b ^ ·) (by ring)
  have hb3 : b ^ (-1 / (2 * β + 1)) * b ^ (-2 * β / (2 * β + 1)) = b⁻¹ := by
    rw [← Real.rpow_add hb, show -1 / (2 * β + 1) + -2 * β / (2 * β + 1) = -1 by
      field_simp [show 2 * β + 1 ≠ 0 by linarith]; ring, Real.rpow_neg_one]
  have hh2_eq : h ^ (2 * β + 1) = x * u ^ 2 * b⁻¹ := by
    rw [rpow_two_mul_add_one hh β, hhb_eq, show lowerBandwidth β L b n = h from rfl,
      hh_eq, mul_pow, hb2]
    calc (u ^ 2 * b ^ (-2 * β / (2 * β + 1))) * (x * b ^ (-1 / (2 * β + 1)))
        = x * u ^ 2 * (b ^ (-1 / (2 * β + 1)) * b ^ (-2 * β / (2 * β + 1))) := by ring
      _ = x * u ^ 2 * b⁻¹ := by rw [hb3]
  have h_alg : ((σ t) ^ 2 - unitL2Sq σ) - (1 - ε) * optConst β L * rateSeq β n * unitL2Sq σ =
      (1 - ε) * L * u * lowerIFTMap β L ((x, u, y), b) := by
    rw [hσ_t, unitL2Sq_lowerHypSigma hβ hh ht, mul_assoc (1 - ε) (optConst β L) (rateSeq β n),
      ← lowerBandwidth_one_rpow_beta hβ hL hn, hhb_eq, hh1_eq, hh2_eq, lowerIFTMap_def]
    have hmul : (1 - x * b ^ (-1 / (2 * β + 1)) * realL2Sq (optKernel β)) *
        (u * b ^ (-2 * β / (2 * β + 1)) - y * b ^ (-2 * β / (2 * β + 1))) =
        (u - y) * b ^ (-2 * β / (2 * β + 1)) - (u - y) * x * realL2Sq (optKernel β) * b⁻¹ := by
      rw [← hb3]; ring
    rw [mul_assoc (L / 4), hmul, show (1 + (L / 2) * (1 - ε) * (u * b ^ (-β / (2 * β + 1)))) ^ 2 =
      1 + L * (1 - ε) * u * b ^ (-β / (2 * β + 1)) +
        (L ^ 2 / 4) * (1 - ε) ^ 2 * ((u * b ^ (-β / (2 * β + 1))) ^ 2) by ring, mul_pow, hb2]
    dsimp [y]; ring
  rw [hF, mul_zero] at h_alg
  rw [sub_eq_iff_eq_add, div_eq_iff hunit_pos.ne']; linarith

/-- **Lemma 3.3** (`lemma:hypotheses_solution`): for `β > 0`, `L > 0`, `Icc J₁ J₂ ⊆ Ioo 0 1`, and
`ε n → 0`, the implicit function theorem on the smooth 4-variable map `lowerIFTMap` yields positive
parameters `b_sol n → 1` with `Real.log n * |b_sol n - 1| → 0` achieving exact deviation
`(1 - ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ`. -/
theorem hypotheses_solution {β L J₁ J₂ : ℝ} (hβ0 : 0 < β) (hL : 0 < L)
    (hJ₁₂ : J₁ < J₂) (hJ_sub : Icc J₁ J₂ ⊆ Ioo (0 : ℝ) 1)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ b_sol : ℕ → ℝ, (∀ n, 0 < b_sol n) ∧ Tendsto b_sol atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * |b_sol n - 1|) atTop (𝓝 0) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j < lowerCount J₁ J₂ (lowerBandwidth β L (b_sol n) n) n,
        let h := lowerBandwidth β L (b_sol n) n
        let t := lowerCenter J₁ h n j
        let σ := lowerHypSigma β L (ε n) h t
        |(σ t) ^ 2 / unitL2Sq σ - 1| = (1 - ε n) * optConst β L * rateSeq β n ∧
          (1 - ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ := by
  have hf' := (hasStrictFDerivAt_lowerIFTMap β L).choose_spec
  have hinv := lowerIFTMap_isInvertible hβ0 L
  let g : (ℝ × ℝ × ℝ) → ℝ := hf'.implicitFunctionOfProdDomain hinv
  have hg_lim := hf'.tendsto_implicitFunctionOfProdDomain hinv
  have hg_eq : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ), lowerIFTMap β L (q, g q) = 0 :=
    (hf'.eventually_apply_implicitFunctionOfProdDomain hinv).mono fun q hq ↦ by
      simpa [show lowerIFTMap β L ((0, 0, 0), 1) = 0 by simp [lowerIFTMap_def]] using hq
  have hg0 : g (0 : ℝ × ℝ × ℝ) = 1 :=
    ((hf'.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds).mp rfl
  have hg_bigO : (fun q ↦ g q - 1) =O[𝓝 (0 : ℝ × ℝ × ℝ)] id := by
    have hsub := (hf'.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.isBigO_sub
    change (fun q ↦ g q - g 0) =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun q ↦ q - 0) at hsub
    simpa [hg0, Function.id_def] using hsub
  obtain ⟨C, hC_ev⟩ := hg_bigO.bound; let C' : ℝ := max C 0
  let p : ℕ → ℝ × ℝ × ℝ := fun n ↦
    (lowerBandwidth β L 1 n, (lowerBandwidth β L 1 n) ^ β, ε n * (lowerBandwidth β L 1 n) ^ β)
  have hh1_lim : Tendsto (lowerBandwidth β L 1) atTop (𝓝 0) :=
    ((by simpa [mul_zero] using (tendsto_rpow_log_div_nat
      (by positivity : 0 < 1 / (2 * β + 1))).const_mul ((optConst β L / L) ^ (1 / β)) :
      Tendsto (fun n : ℕ ↦ (optConst β L / L) ^ (1 / β) *
        (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * β + 1))) atTop (𝓝 0))).congr'
      ((eventually_ge_atTop 2).mono fun n _ ↦ by simp [lowerBandwidth_def])
  have hhb1_lim := tendsto_lowerBandwidth_rpow_zero hβ0 hL one_pos
  have hp_lim : Tendsto p atTop (𝓝 (0 : ℝ × ℝ × ℝ)) := by
    rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, nhds_prod_eq, nhds_prod_eq]
    exact hh1_lim.prodMk (hhb1_lim.prodMk (by simpa [mul_zero] using hε_lim.mul hhb1_lim))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((hε_lim.eventually (Iio_mem_nhds zero_lt_one)).and ((hp_lim.eventually hg_eq).and
      ((hp_lim.eventually (hg_lim.eventually (Ioi_mem_nhds zero_lt_one))).and
        (hp_lim.eventually hC_ev)))))
  let b_sol : ℕ → ℝ := fun n ↦ if n₀ ≤ n then g (p n) else 1
  have hb_pos (n) : 0 < b_sol n := by
    dsimp [b_sol]; split_ifs with hn <;> [exact (hn₀ n hn).2.2.2.1; exact zero_lt_one]
  have hb_lim : Tendsto b_sol atTop (𝓝 1) :=
    (hg_lim.comp hp_lim).congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ by simp [b_sol, g, hn]⟩)
  have hlog_h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * lowerBandwidth β L 1 n) atTop (𝓝 0) :=
    ((by simpa [mul_zero] using (tendsto_log_mul_rpow_log_div_nat (r := 1)
      (by positivity : 0 < 1 / (2 * β + 1))).const_mul ((optConst β L / L) ^ (1 / β)) :
      Tendsto (fun n : ℕ ↦ (optConst β L / L) ^ (1 / β) *
        (Real.log (n : ℝ) ^ (1 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * β + 1))))
        atTop (𝓝 0))).congr' ((eventually_ge_atTop 2).mono fun n _ ↦ by
      dsimp only; rw [Real.rpow_one, lowerBandwidth_def, one_mul]; ring)
  have hlog_hb1 := tendsto_mul_inv_self_log_mul_rpow hβ0 hL one_pos
  have hlog_b_lim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * |b_sol n - 1|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [abs_zero, zero_mul, add_zero, mul_zero] using
        ((hlog_h1.add hlog_hb1).add (hε_lim.abs.mul hlog_hb1)).const_mul C')
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.log_natCast_nonneg n) (abs_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rcases hn₀ n hn with ⟨hn2, _, _, _, hbd⟩
    have h1_nn := (lowerBandwidth_pos hβ0 hL one_pos hn2).le; have h2 := Real.rpow_nonneg h1_nn β
    have hp_norm : ‖p n‖ ≤ lowerBandwidth β L 1 n + (lowerBandwidth β L 1 n) ^ β +
        |ε n| * (lowerBandwidth β L 1 n) ^ β := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h1_nn, abs_of_nonneg h2, abs_mul, abs_of_nonneg h2]
      exact max_le (by linarith [show 0 ≤ |ε n| * (lowerBandwidth β L 1 n) ^ β by positivity])
        (max_le (by linarith [show 0 ≤ |ε n| * (lowerBandwidth β L 1 n) ^ β by positivity])
          (by linarith))
    have hbd1 : |b_sol n - 1| ≤ C * ‖p n‖ := by simpa [b_sol, hn, Real.norm_eq_abs] using hbd
    exact (mul_le_mul_of_nonneg_left (hbd1.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hp_norm (le_max_right C 0))))
      (Real.log_natCast_nonneg n)).trans_eq (by ring)
  refine ⟨b_sol, hb_pos, hb_lim, hlog_b_lim, n₀, fun n hn j hj ↦ ?_⟩
  rcases hn₀ n hn with ⟨hn2, hε1, hFn, _, _⟩
  have hh := lowerBandwidth_pos hβ0 hL (hb_pos n) hn2
  obtain ⟨ht_J, ht_Icc⟩ := lowerCenter_mem_bounds hJ₁₂ hJ_sub hh (by omega) hj
  have hdev := lowerHypSigma_dev_eq_of_lowerIFTMap hβ0 hL (hb_pos n) hε1 hn2 ht_Icc
    (by simpa [b_sol, hn, p] using hFn)
  have hr_nn : 0 ≤ (1 - ε n) * optConst β L * rateSeq β n := mul_nonneg (mul_nonneg (by linarith)
    (optConst_pos hβ0 hL).le) (rateSeq_def β n ▸ Real.rpow_nonneg (div_nonneg
      (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)) _)
  let h := lowerBandwidth β L (b_sol n) n; let t := lowerCenter J₁ h n j
  let σ := lowerHypSigma β L (ε n) h t
  have habs_eq : |(σ t) ^ 2 / unitL2Sq σ - 1| = (1 - ε n) * optConst β L * rateSeq β n := by
    rw [hdev, abs_of_nonneg hr_nn]
  obtain ⟨_, hunit_ge, hbd⟩ := lowerHypSigma_valid_and_unit_ge_one hβ0 hh hL.le hε1.le
  exact ⟨habs_eq, habs_eq ▸ le_devDist_of_sq_le (lt_of_lt_of_le zero_lt_one hunit_ge)
    (fun s ↦ pow_le_pow_left₀ (by linarith [(hbd s).1]) (hbd s).2 2) ht_J⟩

end Papers.arxiv_2604_25668

end
end
