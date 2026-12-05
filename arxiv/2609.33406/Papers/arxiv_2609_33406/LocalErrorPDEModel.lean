module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406 (v1), https://arxiv.org/abs/2609.33406. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.LocalErrorPDE

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2609_33406.SingularQuadrature
import Papers.arxiv_2609_33406.TruncationError

/-!
# Single-Mode 1D PDE Regularity Model and L1 Truncation Error Lower Bounds

Constructs the exact single-mode delayed sub-diffusion PDE model
`u(x, t) = sin(π x / L₁) * (if t ≤ 0 then 0 else t ^ 2)`, verifies all PDE, Dirichlet boundary,
spatial `C^4`, and temporal `BlockReg` hypotheses (`pde_model_satisfies_all`), constructs the exact
discrete SYM L1 eigenmode solution (`isSymL1Scheme1D_of_scalarPair`), and proves positive step-wise
lower bounds on the L1 truncation error of `t^{5/3}` (`l1CaputoError_temporalW_nonneg`,
`l1CaputoError_temporalW_ge_step`) for `LocalErrorPDECounterexample.lean`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Exact Temporal Profiles and Single-Mode 1D PDE Solution -/

section PDEModel

/-- Temporal profile $g(t) = t_+^2$ used in the single-mode PDE counterexample model. -/
noncomputable def temporalG (t : ℝ) : ℝ := if t ≤ 0 then 0 else t ^ 2
/-- Normalization $2 / \Gamma(8 / 3)$ for the $\beta = 1 / 3$ Caputo derivative of $t_+^2$. -/
noncomputable def cW : ℝ := 2 / Real.Gamma (8 / 3)
/-- Caputo half-derivative profile $w(t) = {}^C D_{0^+}^{1/3}(t_+^2)(t) = c_W t_+^{5/3}$. -/
noncomputable def temporalW (t : ℝ) : ℝ := if t ≤ 0 then 0 else cW * t ^ (5 / 3 : ℝ)
/-- Normalization $2 / \Gamma(7 / 3)$ for the $\alpha = 2 / 3$ Caputo derivative of $t_+^2$. -/
noncomputable def cDv : ℝ := 2 / Real.Gamma (7 / 3)
/-- Caputo $\beta = 1/3$ derivative of `temporalW`, equal to $c_{Dv} t_+^{4/3}$. -/
noncomputable def temporalDv (t : ℝ) : ℝ := if t ≤ 0 then 0 else cDv * t ^ (4 / 3 : ℝ)
/-- Constant bounding `(s - a)^(5/3) * |w''(s)|` in the `BlockReg` estimate for `temporalW`. -/
noncomputable def cVConst : ℝ := cW * (5 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)

@[simp] lemma temporalG_apply (t : ℝ) : temporalG t = if t ≤ 0 then 0 else t ^ 2 := by
  rfl

@[simp] lemma temporalW_apply (t : ℝ) :
    temporalW t = if t ≤ 0 then 0 else cW * t ^ (5 / 3 : ℝ) := by
  rfl

@[simp] lemma temporalDv_apply (t : ℝ) :
    temporalDv t = if t ≤ 0 then 0 else cDv * t ^ (4 / 3 : ℝ) := by
  rfl

lemma cVConst_def : cVConst = cW * (5 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) := by
  rfl

lemma cW_pos : 0 < cW := div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num))
lemma cVConst_nonneg : 0 ≤ cVConst := by rw [cVConst_def]; have := cW_pos; positivity

lemma temporalG_nonneg (t : ℝ) : 0 ≤ temporalG t := by
  rw [temporalG_apply]; split_ifs <;> positivity

lemma temporalG_le_four {t : ℝ} (ht : t ≤ 2) : temporalG t ≤ 4 := by
  rw [temporalG_apply]; split_ifs with h
  · norm_num
  · push Not at h; nlinarith

private lemma block_bounds_12 {l : ℕ} (hl : l ∈ Finset.Icc 1 2) :
    0 ≤ ((l : ℝ) - 1) * 1 ∧ (l : ℝ) * 1 ≤ 2 := by
  have hlm := Finset.mem_Icc.mp hl
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hlm.1
  have h2 : (l : ℝ) ≤ 2 := by exact_mod_cast hlm.2
  exact ⟨by linarith, by linarith⟩

private lemma temporalG_eventuallyEq {s : ℝ} (hs : 0 < s) :
    temporalG =ᶠ[𝓝 s] fun r : ℝ ↦ r ^ 2 :=
  Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦ by
    rw [temporalG_apply, ite_eq_right (not_le.mpr hr)]

private lemma hasDerivAt_temporalW (t : ℝ) :
    HasDerivAt temporalW (if t ≤ 0 then 0 else cW * (5 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_left ht.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ by
        rw [temporalW_apply, ite_eq_left hs.le]
  · rw [ite_eq_left le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (temporalW (0 + s) - temporalW 0)‖ ≤
        cW * |s| ^ (2 / 3 : ℝ) := fun s _ ↦ by
      simp only [zero_add, temporalW_apply, le_refl, ite_true, sub_zero, smul_eq_mul,
        Real.norm_eq_abs]
      split_ifs with hs0
      · rw [mul_zero, abs_zero]; exact mul_nonneg cW_pos.le (Real.rpow_nonneg (abs_nonneg s) _)
      · push Not at hs0
        rw [abs_mul, abs_inv, abs_of_pos hs0, abs_mul, abs_of_pos cW_pos,
          abs_of_pos (Real.rpow_pos_of_pos hs0 _), ← mul_assoc, mul_comm s⁻¹ cW, mul_assoc,
          ← Real.rpow_neg_one s, ← Real.rpow_add hs0, show (-1 : ℝ) + 5 / 3 = 2 / 3 by norm_num]
    have htend : Tendsto (fun s : ℝ ↦ cW * |s| ^ (2 / 3 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ cW * |s| ^ (2 / 3 : ℝ)) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
      have h0 : cW * |(0 : ℝ)| ^ (2 / 3 : ℝ) = 0 := by
        simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
      exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [h0])
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbd) htend
  · rw [ite_eq_right (not_le.mpr ht)]
    have hev : temporalW =ᶠ[𝓝 t] fun s ↦ cW * s ^ (5 / 3 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by
        rw [temporalW_apply, ite_eq_right (not_le.mpr hs)]
    have hd := ((hasDerivAt_id' t).rpow_const (p := 5 / 3) (Or.inl ht.ne')).const_mul cW
    have hd' : HasDerivAt (fun s ↦ cW * s ^ (5 / 3 : ℝ))
        (cW * (5 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) t := by
      convert hd using 1
      rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]; ring
    exact hd'.congr_of_eventuallyEq hev

private lemma deriv_temporalW (t : ℝ) :
    deriv temporalW t = if t ≤ 0 then 0 else cW * (5 / 3 : ℝ) * t ^ (2 / 3 : ℝ) :=
  (hasDerivAt_temporalW t).deriv

private lemma continuous_deriv_temporalW : Continuous (deriv temporalW) := by
  have heq : deriv temporalW = fun t ↦ cW * (5 / 3 : ℝ) * (max t 0) ^ (2 / 3 : ℝ) := by
    ext t; rw [deriv_temporalW]; split_ifs with ht
    · rw [max_eq_right ht, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero]
    · push Not at ht; rw [max_eq_left ht.le]
  rw [heq]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))

private lemma hasDerivAt_deriv_temporalW {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv temporalW) (cW * (10 / 9 : ℝ) * t ^ (-1 / 3 : ℝ)) t := by
  have hev : deriv temporalW =ᶠ[𝓝 t] fun s ↦ cW * (5 / 3 : ℝ) * s ^ (2 / 3 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by
      rw [deriv_temporalW, ite_eq_right (not_le.mpr hs)]
  have hd := ((hasDerivAt_id' t).rpow_const (p := 2 / 3) (Or.inl ht.ne')).const_mul
    (cW * (5 / 3 : ℝ))
  have hd' : HasDerivAt (fun s ↦ cW * (5 / 3 : ℝ) * s ^ (2 / 3 : ℝ))
      (cW * (10 / 9 : ℝ) * t ^ (-1 / 3 : ℝ)) t := by
    convert hd using 1
    rw [show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num]; ring
  exact hd'.congr_of_eventuallyEq hev

private lemma iteratedDeriv_two_temporalW {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 temporalW t = cW * (10 / 9 : ℝ) * t ^ (-1 / 3 : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hasDerivAt_deriv_temporalW ht).deriv

private lemma caputoDeriv_temporalG {s : ℝ} (hs : 0 < s) :
    caputoDeriv (1 / 3) 0 temporalG s = temporalW s := by
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hcongr : caputoDeriv (1 / 3) 0 temporalG s =
      caputoDeriv (1 / 3) 0 (fun r : ℝ ↦ (r - 0) ^ (2 : ℝ)) s := by
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ congrArg _ ?_
    exact ((temporalG_eventuallyEq hr.1).trans (Eventually.of_forall fun z ↦ by
      rw [sub_zero, Real.rpow_two])).deriv_eq
  rw [hcongr, caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs, hG3]
  rw [temporalW_apply, ite_eq_right (not_le.mpr hs), sub_zero,
    show (2 : ℝ) + 1 - 1 / 3 = 8 / 3 by norm_num, show (2 : ℝ) - 1 / 3 = 5 / 3 by norm_num]
  simp only [cW]

private lemma caputoDeriv_temporalW {s : ℝ} (hs : 0 < s) :
    caputoDeriv (1 / 3) 0 temporalW s = temporalDv s := by
  have hcongr : caputoDeriv (1 / 3) 0 temporalW s =
      caputoDeriv (1 / 3) 0 (cW • fun r : ℝ ↦ (r - 0) ^ (5 / 3 : ℝ)) s := by
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ congrArg _ ?_
    exact (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr.1) fun z hz ↦ by
      rw [temporalW_apply, ite_eq_right (not_le.mpr hz)]; simp [smul_eq_mul]).deriv_eq
  rw [hcongr, ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
    caputoDeriv_sub_rpow (by norm_num) (by norm_num) hs]
  have hG8 : Real.Gamma (8 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [temporalDv_apply, ite_eq_right (not_le.mpr hs), sub_zero,
    show (5 / 3 : ℝ) + 1 = 8 / 3 by norm_num, show (8 / 3 : ℝ) - 1 / 3 = 7 / 3 by norm_num,
    show (5 / 3 : ℝ) - 1 / 3 = 4 / 3 by norm_num]
  dsimp [cDv, cW]; field_simp [hG8]

private lemma sin_scaled_iteratedDeriv_two (k x : ℝ) :
    iteratedDeriv 2 (fun z ↦ Real.sin (k * z)) x = -(k ^ 2) * Real.sin (k * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun z ↦ Real.sin (k * z)) = fun z ↦ k * Real.cos (k * z) := funext fun z ↦ by
    have hd := (Real.hasDerivAt_sin (k * z)).comp z ((hasDerivAt_id' z).const_mul k)
    exact hd.deriv.trans (by ring)
  rw [h1]
  have hd2 :=
    ((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul k
  exact hd2.deriv.trans (by ring)

private lemma sin_scaled_iteratedDeriv_four (k x : ℝ) :
    iteratedDeriv 4 (fun z ↦ Real.sin (k * z)) x = k ^ 4 * Real.sin (k * x) := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  have hd2 : iteratedDeriv 2 (fun z ↦ Real.sin (k * z)) =
      (-(k ^ 2)) • fun z ↦ Real.sin (k * z) := funext fun z ↦ by
    simpa [smul_eq_mul] using sin_scaled_iteratedDeriv_two k z
  have hcd : ContDiff ℝ 2 (fun z ↦ Real.sin (k * z)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  rw [hd2, iteratedDeriv_const_smul (h := hcd.contDiffAt), sin_scaled_iteratedDeriv_two,
    smul_eq_mul]; ring

lemma blockReg_temporalG {l : ℕ} (hl : l ∈ Finset.Icc 1 2) :
    BlockReg 4 ((l : ℝ) * (2 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1) temporalG := by
  obtain ⟨ha0, hb2⟩ := block_bounds_12 hl
  refine ⟨((continuous_id.pow 2).continuousOn).congr fun s hs ↦ ?_,
    (contDiff_id.pow 2).contDiffOn.congr fun s hs ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [temporalG_apply]; split_ifs with h0
    · simp [le_antisymm h0 (ha0.trans hs.1)]
    · rfl
  · rw [temporalG_apply, ite_eq_right (not_le.mpr (ha0.trans_lt hs.1))]; rfl
  · have hr_pos : 0 < r := ha0.trans_lt hr.1
    have hdr : deriv temporalG r = 2 * r := by
      rw [(temporalG_eventuallyEq hr_pos).deriv_eq]
      have hd := (hasDerivAt_id' r).pow 2
      have hd' : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by convert hd using 1; ring
      exact hd'.deriv
    rw [Real.norm_eq_abs, hdr, abs_of_pos (by linarith)]
    linarith [hr.2.le.trans hb2,
      Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) ((l : ℝ) * (2 / 3) - 1)]
  · have hr_pos : 0 < r := ha0.trans_lt hr.1
    have hd2 : iteratedDeriv 2 temporalG r = 2 := by
      rw [(temporalG_eventuallyEq hr_pos).iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
      have hfn : deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s := funext fun s ↦ by
        have hd := (hasDerivAt_id' s).pow 2
        have hd' : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by convert hd using 1; ring
        exact hd'.deriv
      rw [hfn, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    rw [Real.norm_eq_abs, hd2, abs_of_pos zero_lt_two]
    linarith [Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) ((l : ℝ) * (2 / 3) - 2)]

lemma blockReg_temporalW {l : ℕ} (hl : l ∈ Finset.Icc 1 2) :
    BlockReg cVConst ((l : ℝ) * (1 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1) temporalW := by
  obtain ⟨ha0, hb2⟩ := block_bounds_12 hl
  have hcont_pow : Continuous (fun s : ℝ ↦ cW * s ^ (5 / 3 : ℝ)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
  have hcd : ContDiffOn ℝ 2 (fun s : ℝ ↦ cW * s ^ (5 / 3 : ℝ))
      (Ioo (((l : ℝ) - 1) * 1) ((l : ℝ) * 1)) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun s hs ↦ (ha0.trans_lt hs.1).ne')
  refine ⟨hcont_pow.continuousOn.congr fun s hs ↦ ?_, hcd.congr fun s hs ↦ ?_,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [temporalW_apply]; split_ifs with h0
    · simp [le_antisymm h0 (ha0.trans hs.1), Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
    · rfl
  · rw [temporalW_apply, ite_eq_right (not_le.mpr (ha0.trans_lt hs.1))]
  · have hr_pos : 0 < r := ha0.trans_lt hr.1
    rw [Real.norm_eq_abs, deriv_temporalW,
      ite_eq_right (not_le.mpr hr_pos),
      abs_of_nonneg (by have := cW_pos; positivity)]
    have h1 : cW * (5 / 3 : ℝ) * r ^ (2 / 3 : ℝ) ≤ cVConst :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le (hr.2.le.trans hb2) (by norm_num))
        (by have := cW_pos; positivity)
    nlinarith [cVConst_nonneg, Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) ((l : ℝ) * (1 / 3) - 1)]
  · have hr_pos : 0 < r := ha0.trans_lt hr.1
    rw [Real.norm_eq_abs, iteratedDeriv_two_temporalW hr_pos,
      abs_of_nonneg (by have := cW_pos; positivity)]
    have hpow_bd : r ^ (-1 / 3 : ℝ) ≤ 1 + (r - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (1 / 3) - 2) := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hl).1 with rfl | hgt
      · simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul] at hr ⊢
        linarith [Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith [hr.2] : r ≤ 1)
          (by norm_num : (1 / 3 : ℝ) - 2 ≤ -1 / 3)]
      · have hl2 : l = 2 := by have := (Finset.mem_Icc.mp hl).2; omega
        subst hl2
        norm_num at hr
        linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hr.1] : (1 : ℝ) ≤ r)
            (by norm_num : (-1 / 3 : ℝ) ≤ 0),
          Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) (((2 : ℕ) : ℝ) * (1 / 3) - 2)]
    have hcoeff : cW * (10 / 9 : ℝ) ≤ cVConst := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
      rw [cVConst_def]; nlinarith [cW_pos]
    have hnn : 0 ≤ 1 + (r - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (1 / 3) - 2) :=
      add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _)
    exact (mul_le_mul_of_nonneg_left hpow_bd (by have := cW_pos; positivity)).trans
      (mul_le_mul_of_nonneg_right hcoeff hnn)

private lemma blockReg_const_mul_sin {C σ a b c : ℝ} {f : ℝ → ℝ} (hC : 0 ≤ C)
    (hreg : BlockReg C σ a b f) : BlockReg C σ a b (fun s ↦ Real.sin c * f s) := by
  let L := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.sin c)
  have hnorm : ‖L‖ = |Real.sin c| := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simp [Real.norm_eq_abs]
  have hsm : BlockReg (|Real.sin c| * C) σ a b (fun s ↦ Real.sin c * f s) := by
    simpa [L, hnorm, mul_comm] using hreg.comp_clm L
  exact hsm.mono_const (by linarith [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one c) hC])

lemma pde_model_satisfies_all {L₁ : ℝ} (hL₁ : 0 < L₁) :
    let k : ℝ := Real.pi / L₁
    let C_u : ℝ := 4 * (1 + k)
    let M₄ : ℝ := 4 * k ^ 4
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin (k * x) * temporalG t
    let v : ℝ → ℝ → ℝ := fun x t ↦ Real.sin (k * x) * temporalW t
    let a₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f : ℝ → ℝ → ℝ := fun x t ↦
      Real.sin (k * x) * (temporalDv t + k ^ 2 * temporalG t + temporalG (t - 1))
    0 ≤ C_u ∧ 0 ≤ cVConst ∧ 0 ≤ M₄ ∧
    (∀ x, v x 0 = 0) ∧
    (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Icc (-1 : ℝ) 0, u x s = a₀ x s) ∧
    (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 (2 : ℝ),
      v x s = caputoDeriv (1 / 3) 0 (fun r ↦ u x r) s) ∧
    (∀ x ∈ Ioo 0 L₁, ∀ s ∈ Ioc 0 (2 : ℝ),
      caputoDeriv (1 / 3) 0 (fun r ↦ v x r) s +
        (-iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x) + u x (s - 1) = f x s) ∧
    (∀ s ∈ Icc (0 : ℝ) 2, u 0 s = 0 ∧ u L₁ s = 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 2, ContDiffOn ℝ 4 (fun x ↦ u x s) (Icc 0 L₁) ∧
      ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 4 (fun x ↦ u x s) (Icc 0 L₁) x| ≤ M₄) ∧
    (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 L₁,
      BlockReg cVConst ((l : ℝ) * (1 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1)
        (fun s ↦ v x s)) ∧
    (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ x ∈ Ioo 0 L₁,
      BlockReg C_u ((l : ℝ) * (2 / 3)) (((l : ℝ) - 1) * 1) ((l : ℝ) * 1)
        (fun s ↦ u x s)) ∧
    (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ s ∈ Ioo (((l : ℝ) - 1) * 1) ((l : ℝ) * 1),
      ContinuousOn (fun x ↦ deriv (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ deriv (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ deriv (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (2 / 3) - 1))) ∧
    (∀ l ∈ Finset.Icc (1 : ℕ) 2, ∀ s ∈ Ioo (((l : ℝ) - 1) * 1) ((l : ℝ) * 1),
      ContinuousOn (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Icc 0 L₁) ∧
      DifferentiableOn ℝ (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) (Ioo 0 L₁) ∧
      ∀ x ∈ Ioo 0 L₁, |deriv (fun z ↦ iteratedDeriv 2 (fun r ↦ u z r) s) x| ≤
        C_u * (1 + (s - ((l : ℝ) - 1) * 1) ^ ((l : ℝ) * (2 / 3) - 2))) := by
  intro k C_u M₄ u v a₀ f
  have hk_pos : 0 < k := div_pos Real.pi_pos hL₁
  have hsin_cd : ContDiff ℝ 4 (fun z ↦ Real.sin (k * z)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsin_cont : Continuous (fun z ↦ Real.sin (k * z)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hsin_diff : Differentiable ℝ (fun z ↦ Real.sin (k * z)) :=
    Real.differentiable_sin.comp (differentiable_const k |>.mul differentiable_id)
  refine ⟨by dsimp [C_u]; positivity, cVConst_nonneg, by dsimp [M₄]; positivity, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [v]
  · intro x _ s hs
    dsimp [u, a₀]; rw [temporalG_apply, ite_eq_left hs.2, mul_zero]
  · intro x _ s hs
    change _ = caputoDeriv (1 / 3) 0 (Real.sin (k * x) • temporalG) s
    rw [← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
      caputoDeriv_temporalG hs.1]; rfl
  · intro x hx s hs
    have hcap : caputoDeriv (1 / 3) 0 (fun r ↦ v x r) s = Real.sin (k * x) * temporalDv s := by
      change caputoDeriv (1 / 3) 0 (Real.sin (k * x) • temporalW) s = _
      rw [← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
        caputoDeriv_temporalW hs.1]; rfl
    have hux : iteratedDerivWithin 2 (fun x' ↦ u x' s) (Icc 0 L₁) x =
        -(k ^ 2) * Real.sin (k * x) * temporalG s := by
      have hcd : ContDiff ℝ 2 (fun x' ↦ u x' s) := (hsin_cd.of_le (by norm_num)).mul contDiff_const
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL₁) hcd.contDiffAt
        (Ioo_subset_Icc_self hx),
        show (fun x' ↦ u x' s) = temporalG s • fun x' ↦ Real.sin (k * x') by
          ext x'; dsimp [u]; simp [mul_comm],
        iteratedDeriv_const_smul (h := (hsin_cd.of_le (by norm_num)).contDiffAt),
        sin_scaled_iteratedDeriv_two, smul_eq_mul]; ring
    rw [hcap, hux]; dsimp [u, f]; ring
  · intro s _
    exact ⟨by simp [u], by simp [u, show k * L₁ = Real.pi from div_mul_cancel₀ Real.pi hL₁.ne']⟩
  · intro s hs
    have hcd : ContDiff ℝ 4 (fun x ↦ u x s) := hsin_cd.mul contDiff_const
    refine ⟨hcd.contDiffOn, fun x hx ↦ ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL₁) hcd.contDiffAt hx,
      show (fun x' ↦ u x' s) = temporalG s • fun x' ↦ Real.sin (k * x') by
        ext x'; dsimp [u]; simp [mul_comm],
      iteratedDeriv_const_smul (h := hsin_cd.contDiffAt), sin_scaled_iteratedDeriv_four,
      smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg (temporalG_nonneg s),
      abs_of_nonneg (pow_nonneg hk_pos.le 4)]
    have h1 := mul_le_mul (temporalG_le_four hs.2)
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x)) (pow_nonneg hk_pos.le 4))
      (by positivity) (by norm_num)
    dsimp [M₄]; linarith
  · intro l hl x _; exact blockReg_const_mul_sin cVConst_nonneg (blockReg_temporalW hl)
  · intro l hl x _
    have h4 : (4 : ℝ) ≤ C_u := by dsimp [C_u]; linarith
    exact (blockReg_const_mul_sin (by norm_num) (blockReg_temporalG hl)).mono_const h4
  · intro l hl s hs
    obtain ⟨ha0, hb2⟩ := block_bounds_12 hl
    have hs_pos : 0 < s := ha0.trans_lt hs.1
    have hfn : (fun x ↦ deriv (fun r ↦ u x r) s) = fun x ↦ (2 * s) * Real.sin (k * x) :=
      funext fun x ↦ by
        have hev : (fun r ↦ u x r) =ᶠ[𝓝 s] fun r ↦ Real.sin (k * x) * r ^ 2 :=
          (temporalG_eventuallyEq hs_pos).mono fun r hr ↦ by dsimp [u]; rw [hr]
        rw [hev.deriv_eq]
        have hd := ((hasDerivAt_id' s).pow 2 |>.const_mul (Real.sin (k * x)))
        have hd' : HasDerivAt (fun r : ℝ ↦ Real.sin (k * x) * r ^ 2)
            (2 * s * Real.sin (k * x)) s := by
          convert hd using 1; ring
        exact hd'.deriv
    rw [hfn]
    refine ⟨(continuous_const.mul hsin_cont).continuousOn,
      ((differentiable_const _).mul hsin_diff).differentiableOn, fun x _ ↦ ?_⟩
    have hdr : deriv (fun z ↦ (2 * s) * Real.sin (k * z)) x = (2 * s * k) * Real.cos (k * x) := by
      have hd :=
        (((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul (2 * s))
      exact hd.deriv.trans (by ring)
    rw [hdr, abs_mul, abs_of_pos (by positivity)]
    have h1 : 2 * s * k * |Real.cos (k * x)| ≤ 4 * k := by
      calc 2 * s * k * |Real.cos (k * x)|
          ≤ 2 * 2 * k * 1 := by
            gcongr
            · exact hs.2.le.trans hb2
            · exact Real.abs_cos_le_one (k * x)
        _ = 4 * k := by ring
    dsimp [C_u]; nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) ((l : ℝ) * (2 / 3) - 1)]
  · intro l hl s hs
    have hs_pos : 0 < s := (block_bounds_12 hl).1.trans_lt hs.1
    have hfn : (fun x ↦ iteratedDeriv 2 (fun r ↦ u x r) s) = fun x ↦ 2 * Real.sin (k * x) :=
      funext fun x ↦ by
        have hev : (fun r ↦ u x r) =ᶠ[𝓝 s] fun r ↦ Real.sin (k * x) * r ^ 2 :=
          (temporalG_eventuallyEq hs_pos).mono fun r hr ↦ by dsimp [u]; rw [hr]
        rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun r ↦ Real.sin (k * x) * r ^ 2) = fun r ↦ (2 * Real.sin (k * x)) * r :=
          funext fun r ↦ by
            have hd := ((hasDerivAt_id' r).pow 2 |>.const_mul (Real.sin (k * x)))
            have hd' : HasDerivAt (fun z : ℝ ↦ Real.sin (k * x) * z ^ 2)
                (2 * Real.sin (k * x) * r) r := by
              convert hd using 1; ring
            exact hd'.deriv
        rw [hd1, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    rw [hfn]
    refine ⟨(continuous_const.mul hsin_cont).continuousOn,
      ((differentiable_const _).mul hsin_diff).differentiableOn, fun x _ ↦ ?_⟩
    have hdr : deriv (fun z ↦ 2 * Real.sin (k * z)) x = (2 * k) * Real.cos (k * x) := by
      have hd :=
        (((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul 2)
      exact hd.deriv.trans (by ring)
    rw [hdr, abs_mul, abs_of_pos (by positivity)]
    have h1 : 2 * k * |Real.cos (k * x)| ≤ 2 * k := by nlinarith [Real.abs_cos_le_one (k * x)]
    dsimp [C_u]; nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) ((l : ℝ) * (2 / 3) - 2)]

end PDEModel

/-! ### 2. Exact Discrete Sine Eigenmode and Scalar 1-Mode SYM L1 Scheme -/

section DiscreteSineMode

/-- Fundamental discrete Dirichlet sine eigenmode $\sin(\pi x_i / L_1)$ in `DiscreteL2Space`. -/
noncomputable def sineMode1D (m : ℕ) (hm : 0 < m) (h₁ : ℝ) :
    DiscreteL2Space (Fin m) h₁ := ⟨Matrix.discreteSineMode m ⟨0, hm⟩⟩

/-- Discrete eigenvalue $(4 / h_1^2) \sin^2(\pi / (2(m + 1)))$ of `-dirichletLaplacian1DCLM`
on `sineMode1D`. -/
noncomputable def sineEig1D (m : ℕ) (h₁ : ℝ) : ℝ :=
  (1 / h₁ ^ 2) * (4 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2)

lemma sineMode1D_apply_eq {m : ℕ} (hm : 0 < m) {L₁ h₁ : ℝ} (hL₁ : 0 < L₁)
    (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) (i : Fin m) :
    sineMode1D m hm h₁ i = Real.sin ((Real.pi / L₁) * (((i : ℝ) + 1) * h₁)) := by
  change Matrix.discreteSineMode m ⟨0, hm⟩ i = _
  rw [Matrix.discreteSineMode_apply]; congr 1; rw [hh₁]; push_cast; field_simp [hL₁.ne']

lemma dirichletLaplacian1DCLM_sineMode1D (m : ℕ) (hm : 0 < m) (h₁ : ℝ) [Fact (0 < h₁)] :
    dirichletLaplacian1DCLM m h₁ (sineMode1D m hm h₁) = sineEig1D m h₁ • sineMode1D m hm h₁ := by
  ext i
  rw [dirichletLaplacian1DCLM_apply, Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec]
  change (1 / h₁ ^ 2) * (Matrix.poissonTridiag m *ᵥ Matrix.discreteSineMode m ⟨0, hm⟩) i = _
  rw [Matrix.mulVec_poissonTridiag_discreteSineMode, Pi.smul_apply, smul_eq_mul,
    DiscreteL2Space.smul_apply]
  dsimp [sineEig1D, sineMode1D]; simp only [Nat.cast_zero, zero_add, one_mul]; ring

lemma norm_sineMode1D {m : ℕ} (hm : 0 < m) {L₁ h₁ : ℝ} [Fact (0 < h₁)] (hL₁ : 0 < L₁)
    (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) : ‖sineMode1D m hm h₁‖ = Real.sqrt (L₁ / 2) := by
  have hsq : ‖sineMode1D m hm h₁‖ ^ 2 = L₁ / 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum]
    have hdot : ∑ i : Fin m, (sineMode1D m hm h₁ i) ^ 2 = ((m : ℝ) + 1) / 2 := by
      simpa [dotProduct, sq, sineMode1D] using Matrix.dotProduct_discreteSineMode_self m ⟨0, hm⟩
    rw [hdot, hh₁]; have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_ne]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

lemma sineEig1D_pos {m : ℕ} (hm : 0 < m) {h₁ : ℝ} (hh₁ : 0 < h₁) :
    0 < sineEig1D m h₁ := by
  have hpos := Matrix.poissonTridiagEig_pos m ⟨0, hm⟩
  rw [Matrix.poissonTridiagEig_def] at hpos
  simp only [Nat.cast_zero, zero_add, one_mul] at hpos
  dsimp [sineEig1D]; positivity

lemma sineEig1D_le {m : ℕ} {L₁ h₁ : ℝ} (hL₁ : 0 < L₁) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) :
    sineEig1D m h₁ ≤ (Real.pi / L₁) ^ 2 := by
  have hθ_pos : 0 < Real.pi / (2 * ((m : ℝ) + 1)) := by positivity
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (by
      have h2 : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2).trans
        (by linarith [Real.pi_pos]))
  have hsq := pow_le_pow_left₀ hsin_nn (Real.sin_le hθ_pos.le) 2
  have hh₁_pos : 0 < h₁ := by rw [hh₁]; positivity
  dsimp [sineEig1D]
  calc (1 / h₁ ^ 2) * (4 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2)
      ≤ (1 / h₁ ^ 2) * (4 * (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    _ = (Real.pi / L₁) ^ 2 := by
        rw [hh₁]; have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hL₁.ne', hm_ne]; ring

lemma abs_sineEig1D_sub_le {m : ℕ} (hm : 0 < m) {L₁ h₁ : ℝ} [Fact (0 < h₁)]
    (hL₁ : 0 < L₁) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) :
    |sineEig1D m h₁ - (Real.pi / L₁) ^ 2| ≤ (Real.pi / L₁) ^ 4 * h₁ ^ 2 := by
  let k : ℝ := Real.pi / L₁
  have hk_pos : 0 < k := div_pos Real.pi_pos hL₁
  have hsin_cd : ContDiff ℝ 4 (fun z ↦ Real.sin (k * z)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hcons := dirichletLaplacian1D_consistency_le (m := m) hL₁ hh₁ (pow_nonneg hk_pos.le 4)
    (fun z ↦ Real.sin (k * z)) (by simp)
    (by rw [show k * L₁ = Real.pi from div_mul_cancel₀ Real.pi hL₁.ne']; simp)
    hsin_cd.contDiffOn (fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL₁) hsin_cd.contDiffAt ht,
        sin_scaled_iteratedDeriv_four, abs_mul, abs_of_nonneg (pow_nonneg hk_pos.le 4)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg hk_pos.le 4)).trans_eq
        (mul_one _))
  dsimp only at hcons
  have hu_eq : (⟨fun i ↦ Real.sin (k * (((i : ℝ) + 1) * h₁))⟩ : DiscreteL2Space (Fin m) h₁) =
      sineMode1D m hm h₁ := by ext i; exact (sineMode1D_apply_eq hm hL₁ hh₁ i).symm
  have huxx_eq : (⟨fun i ↦ -iteratedDerivWithin 2 (fun z ↦ Real.sin (k * z)) (Icc 0 L₁)
        (((i : ℝ) + 1) * h₁)⟩ : DiscreteL2Space (Fin m) h₁) = k ^ 2 • sineMode1D m hm h₁ := by
    ext i
    have hh : (0 : ℝ) < h₁ := Fact.out
    have hi_mem : ((i : ℝ) + 1) * h₁ ∈ Icc 0 L₁ :=
      ⟨by positivity, by
        have h1 : (i : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : i.1 + 1 ≤ m + 1)
        exact (mul_le_mul_of_nonneg_right h1 hh.le).trans_eq (by rw [hh₁]; field_simp)⟩
    change -iteratedDerivWithin 2 (fun z ↦ Real.sin (k * z)) (Icc 0 L₁)
        (((i : ℝ) + 1) * h₁) = (k ^ 2 • sineMode1D m hm h₁) i
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL₁)
        (hsin_cd.contDiffAt.of_le (by norm_num)) hi_mem,
      sin_scaled_iteratedDeriv_two, neg_mul, neg_neg, DiscreteL2Space.smul_apply,
      sineMode1D_apply_eq hm hL₁ hh₁ i]
  rw [hu_eq, huxx_eq, dirichletLaplacian1DCLM_sineMode1D, ← sub_smul, norm_smul,
    Real.norm_eq_abs, norm_sineMode1D hm hL₁ hh₁, Real.sqrt_div hL₁.le 2, mul_div_assoc',
    div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)] at hcons
  have hsq2_le : Real.sqrt 2 ≤ 12 := by
    calc Real.sqrt 2 ≤ Real.sqrt (12 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 12 := Real.sqrt_sq (by norm_num)
  have hdiv : |sineEig1D m h₁ - k ^ 2| ≤ (k ^ 4 / 12 * Real.sqrt 2) * h₁ ^ 2 :=
    le_of_mul_le_mul_right (by linarith) (Real.sqrt_pos.mpr hL₁)
  exact hdiv.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg hk_pos.le 4]) (sq_nonneg _))

private lemma l1CaputoDiff_smul_vec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) (n₀ n : ℕ) (c : ℕ → ℝ) (φ : E) :
    l1CaputoDiff t β n₀ (fun k ↦ c k • φ) n = l1CaputoDiff t β n₀ c n • φ := by
  rw [l1CaputoDiff_def, l1CaputoDiff_def, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul, smul_smul, smul_eq_mul]

private lemma l1CaputoDiff_split_last_real (t : ℕ → ℝ) (β : ℝ) {N n : ℕ}
    (hn : 2 * N + 1 ≤ n) (c : ℕ → ℝ) :
    l1CaputoDiff t β (2 * N) c n =
      l1MeshWeight t β n n * (c n - c (n - 1)) +
        ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1), l1MeshWeight t β n k * (c k - c (k - 1)) := by
  have hIcc : Finset.Icc (2 * N + 1) n = insert n (Finset.Icc (2 * N + 1) (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [l1CaputoDiff_def, hIcc,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
  simp only [smul_eq_mul]

/-- Exact scalar single-mode SYM L1 recurrence `(U^n, V^n)` on the $\beta = 1/3, \gamma = 9$
symmetric graded mesh. -/
noncomputable def symL1ScalarPair (N : ℕ) (L₁ lam : ℝ) : ℕ → ℝ × ℝ
  | n => if hn : n ≤ 2 * N ∨ N = 0 then (0, 0) else
      let t := symGradedNode 1 9 N
      let a := l1MeshWeight t (1 / 3) n n
      let prev := symL1ScalarPair N L₁ lam (n - 1)
      let delayU := (symL1ScalarPair N L₁ lam (n - 2 * N)).1
      let tailU := ∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        l1MeshWeight t (1 / 3) n k.1 * ((symL1ScalarPair N L₁ lam k.1).1 -
          (symL1ScalarPair N L₁ lam (k.1 - 1)).1)
      let tailV := ∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        l1MeshWeight t (1 / 3) n k.1 * ((symL1ScalarPair N L₁ lam k.1).2 -
          (symL1ScalarPair N L₁ lam (k.1 - 1)).2)
      let f_sc := temporalDv (t n) + (Real.pi / L₁) ^ 2 * temporalG (t n) +
        temporalG (t n - 1)
      let rhs := f_sc - delayU - tailV + a * prev.2 + a ^ 2 * prev.1 - a * tailU
      let u_n := rhs / (a ^ 2 + lam)
      (u_n, a * (u_n - prev.1) + tailU)
termination_by n => n
decreasing_by all_goals (try have := (Finset.mem_Icc.mp k.2).2); omega

private lemma symL1ScalarPair_eqs {N : ℕ} (hN : 1 ≤ N) {L₁ lam : ℝ} (hlam : 0 < lam) :
    let t := symGradedNode 1 9 N
    let U_sc : ℕ → ℝ := fun n ↦ (symL1ScalarPair N L₁ lam n).1
    let V_sc : ℕ → ℝ := fun n ↦ (symL1ScalarPair N L₁ lam n).2
    (∀ n ≤ 2 * N, U_sc n = 0 ∧ V_sc n = 0) ∧
    (∀ n ∈ Finset.Icc (2 * N + 1) (6 * N),
      V_sc n = l1CaputoDiff t (1 / 3) (2 * N) U_sc n ∧
      l1CaputoDiff t (1 / 3) (2 * N) V_sc n + lam * U_sc n + U_sc (n - 2 * N) =
        temporalDv (t n) + (Real.pi / L₁) ^ 2 * temporalG (t n) + temporalG (t n - 1)) := by
  intro t U_sc V_sc
  refine ⟨fun n hn ↦ by
    dsimp [U_sc, V_sc]; rw [symL1ScalarPair, dite_eq_left (Or.inl hn)]; exact ⟨rfl, rfl⟩,
    fun n hn ↦ ?_⟩
  have hn1 := (Finset.mem_Icc.mp hn).1
  have ht_mono := strictMonoOn_symGradedNode_Ici zero_lt_one (by norm_num : (0 : ℝ) < 9) hN (2 * N)
  have hden_pos : 0 < l1MeshWeight t (1 / 3) n n ^ 2 + lam := by
    have := l1MeshWeight_pos (β := 1 / 3) (by norm_num) ht_mono (by omega : 2 * N < n) le_rfl
    positivity
  have hunf : symL1ScalarPair N L₁ lam n =
      let a := l1MeshWeight t (1 / 3) n n
      let prev := symL1ScalarPair N L₁ lam (n - 1)
      let tailU := ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1),
        l1MeshWeight t (1 / 3) n k * (U_sc k - U_sc (k - 1))
      let tailV := ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1),
        l1MeshWeight t (1 / 3) n k * (V_sc k - V_sc (k - 1))
      let f_sc := temporalDv (t n) + (Real.pi / L₁) ^ 2 * temporalG (t n) + temporalG (t n - 1)
      let u_n := (f_sc - U_sc (n - 2 * N) - tailV + a * prev.2 + a ^ 2 * prev.1 - a * tailU) /
        (a ^ 2 + lam)
      (u_n, a * (u_n - prev.1) + tailU) := by
    rw [symL1ScalarPair, dite_eq_right (by omega : ¬ (n ≤ 2 * N ∨ N = 0))]
    have htU := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
      fun k ↦ l1MeshWeight t (1 / 3) n k * (U_sc k - U_sc (k - 1))
    have htV := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
      fun k ↦ l1MeshWeight t (1 / 3) n k * (V_sc k - V_sc (k - 1))
    dsimp only [U_sc, V_sc] at htU htV ⊢
    rw [htU, htV]
  have hu_step : V_sc n = l1CaputoDiff t (1 / 3) (2 * N) U_sc n := by
    rw [l1CaputoDiff_split_last_real t (1 / 3) hn1]
    dsimp only [V_sc]
    rw [show U_sc n = (symL1ScalarPair N L₁ lam n).1 from rfl, hunf]
  refine ⟨hu_step, ?_⟩
  rw [l1CaputoDiff_split_last_real t (1 / 3) hn1, hu_step,
    l1CaputoDiff_split_last_real t (1 / 3) hn1]
  have hmul : (l1MeshWeight t (1 / 3) n n ^ 2 + lam) * U_sc n =
      temporalDv (t n) + (Real.pi / L₁) ^ 2 * temporalG (t n) + temporalG (t n - 1) -
        U_sc (n - 2 * N) -
        ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1),
          l1MeshWeight t (1 / 3) n k * (V_sc k - V_sc (k - 1)) +
        l1MeshWeight t (1 / 3) n n * V_sc (n - 1) +
        l1MeshWeight t (1 / 3) n n ^ 2 * U_sc (n - 1) -
        l1MeshWeight t (1 / 3) n n *
          ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1),
            l1MeshWeight t (1 / 3) n k * (U_sc k - U_sc (k - 1)) := by
    change (l1MeshWeight t (1 / 3) n n ^ 2 + lam) * (symL1ScalarPair N L₁ lam n).1 = _
    rw [hunf]; exact mul_div_cancel₀ _ hden_pos.ne'
  linarith

lemma isSymL1Scheme1D_of_scalarPair {m N : ℕ} (hm : 0 < m) (hN : 1 ≤ N)
    {L₁ h₁ : ℝ} [Fact (0 < h₁)] (hL₁ : 0 < L₁) (hh₁ : h₁ = L₁ / ((m : ℝ) + 1)) :
    let t := symGradedNode 1 9 N
    let k : ℝ := Real.pi / L₁
    let f : ℝ → ℝ → ℝ := fun x s ↦
      Real.sin (k * x) * (temporalDv s + k ^ 2 * temporalG s + temporalG (s - 1))
    let φ := sineMode1D m hm h₁
    let lam := sineEig1D m h₁
    IsSymL1Scheme1D m h₁ 1 9 (1 / 3) 2 N
      (fun _ ↦ ⟨fun _ ↦ 0⟩) (fun n ↦ ⟨fun i ↦ f (((i : ℝ) + 1) * h₁) (t n)⟩)
      (fun n ↦ (symL1ScalarPair N L₁ lam n).1 • φ)
      (fun n ↦ (symL1ScalarPair N L₁ lam n).2 • φ) := by
  intro t k f φ lam
  have hlam : 0 < lam := sineEig1D_pos hm (Fact.out : 0 < h₁)
  obtain ⟨hbase, heqs⟩ := symL1ScalarPair_eqs hN (L₁ := L₁) hlam
  dsimp only at hbase heqs
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · have hv := (heqs n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by
      have := (Finset.mem_Icc.mp hn).2; omega⟩)).2
    rw [l1CaputoDiff_smul_vec, map_smul, dirichletLaplacian1DCLM_sineMode1D, smul_smul,
      ← add_smul, ← add_smul, mul_comm _ lam, hv]
    ext i; rw [DiscreteL2Space.smul_apply, sineMode1D_apply_eq hm hL₁ hh₁ i]; dsimp [f, k]; ring
  · have hu := (heqs n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by
      have := (Finset.mem_Icc.mp hn).2; omega⟩)).1
    rw [l1CaputoDiff_smul_vec, hu]
  · rw [(hbase n (Finset.mem_Icc.mp hn).2).1, zero_smul]; rfl
  · rw [(hbase (2 * N) le_rfl).2, zero_smul]

lemma scalar_error_kernel_eqs {N : ℕ} (hN : 1 ≤ N) {L₁ lam : ℝ} (hlam : 0 < lam) :
    let t := symGradedNode 1 9 N
    let eU : ℕ → ℝ := fun n ↦ temporalG (t n) - (symL1ScalarPair N L₁ lam n).1
    let eV : ℕ → ℝ := fun n ↦ temporalW (t n) - (symL1ScalarPair N L₁ lam n).2
    let Ru : ℕ → ℝ := fun n ↦ l1CaputoError 1 9 (1 / 3) N n temporalG
    let Rv : ℕ → ℝ := fun n ↦ l1CaputoError 1 9 (1 / 3) N n temporalW
    let Rs : ℕ → ℝ := fun n ↦ (lam - (Real.pi / L₁) ^ 2) * temporalG (t n)
    (∀ n ≤ 2 * N, eU n = 0 ∧ eV n = 0) ∧
    (∀ n ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
      eU n = ∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelP t (1 / 3) (2 * N) n j * (eV j - Ru j) ∧
      eV n = ∑ j ∈ Finset.Icc (2 * N + 1) n,
        l1CompKernelP t (1 / 3) (2 * N) n j *
          (-lam * eU j - eU (j - 2 * N) - Rv j + Rs j)) := by
  intro t eU eV Ru Rv Rs
  have ht_mono := strictMono_symGradedNode zero_lt_one (by norm_num : (0 : ℝ) < 9) hN
  have ht_Ici := strictMonoOn_symGradedNode_Ici zero_lt_one (by norm_num : (0 : ℝ) < 9) hN (2 * N)
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul 1 hN (by norm_num)
  obtain ⟨hbase, heqs⟩ := symL1ScalarPair_eqs hN (L₁ := L₁) hlam
  have hzero : ∀ n ≤ 2 * N, eU n = 0 ∧ eV n = 0 := fun n hn ↦ by
    have htn : t n ≤ 0 := ht0 ▸ ht_mono.monotone hn
    obtain ⟨hu0, hv0⟩ := hbase n hn
    dsimp only at hu0 hv0
    exact ⟨by dsimp [eU]; rw [temporalG_apply, ite_eq_left htn, hu0, sub_zero],
      by dsimp [eV]; rw [temporalW_apply, ite_eq_left htn, hv0, sub_zero]⟩
  have hdiff : ∀ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
      l1CaputoDiff t (1 / 3) (2 * N) eU j = eV j - Ru j ∧
      l1CaputoDiff t (1 / 3) (2 * N) eV j = -lam * eU j - eU (j - 2 * N) - Rv j + Rs j := by
    intro j hj
    have hjm := Finset.mem_Icc.mp hj
    have ht_pos : 0 < t j := ht0 ▸ ht_mono (by omega : 2 * N < j)
    obtain ⟨hschU, hschV⟩ := heqs j (Finset.mem_Icc.mpr ⟨hjm.1, by omega⟩)
    have hdel : t (j - 2 * N) = t j - 1 := symGradedNode_sub_two_mul 1 hN (by norm_num) (by omega)
    have hdU := l1CaputoDiff_sub t (1 / 3) (2 * N) (fun k ↦ temporalG (t k))
      (fun k ↦ (symL1ScalarPair N L₁ lam k).1) j
    have hdV := l1CaputoDiff_sub t (1 / 3) (2 * N) (fun k ↦ temporalW (t k))
      (fun k ↦ (symL1ScalarPair N L₁ lam k).2) j
    have hRu : Ru j =
      temporalW (t j) - l1CaputoDiff t (1 / 3) (2 * N) (fun k ↦ temporalG (t k)) j := by
      dsimp [Ru]; rw [l1CaputoError_def, caputoDeriv_temporalG ht_pos]
    have hRv : Rv j =
      temporalDv (t j) - l1CaputoDiff t (1 / 3) (2 * N) (fun k ↦ temporalW (t k)) j := by
      dsimp [Rv]; rw [l1CaputoError_def, caputoDeriv_temporalW ht_pos]
    have heU_fn : eU = (fun k ↦ temporalG (t k)) - fun k ↦ (symL1ScalarPair N L₁ lam k).1 :=
      funext fun k ↦ by dsimp [eU]
    have heV_fn : eV = (fun k ↦ temporalW (t k)) - fun k ↦ (symL1ScalarPair N L₁ lam k).2 :=
      funext fun k ↦ by dsimp [eV]
    exact ⟨by rw [heU_fn, hdU]; dsimp [eV]; linarith,
      by rw [heV_fn, hdV]; dsimp [eU, Rs]; rw [hdel]; linarith⟩
  refine ⟨hzero, fun n hn ↦ ?_⟩
  have hnm := Finset.mem_Icc.mp hn
  have hsU := sum_l1CompKernelP_mul_l1CaputoDiff (t := t) (β := 1 / 3) (by norm_num) ht_Ici
    (by omega : 2 * N ≤ n) eU
  have hsV := sum_l1CompKernelP_mul_l1CaputoDiff (t := t) (β := 1 / 3) (by norm_num) ht_Ici
    (by omega : 2 * N ≤ n) eV
  rw [(hzero (2 * N) le_rfl).1, sub_zero] at hsU; rw [(hzero (2 * N) le_rfl).2, sub_zero] at hsV
  exact ⟨hsU.symm.trans (Finset.sum_congr rfl fun j hj ↦ by
      rw [(hdiff j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans hnm.2⟩)).1]),
    hsV.symm.trans (Finset.sum_congr rfl fun j hj ↦ by
      rw [(hdiff j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans hnm.2⟩)).2])⟩

end DiscreteSineMode

/-! ### 3. Convexity and Positive Lower Bound on the L1 Truncation Error of `temporalW` -/

section TruncationLowerBound

private lemma convex_secant_sub_ge {a b c₀ : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Icc a b)) (hdiff : DifferentiableOn ℝ φ (Ioo a b))
    (hd1 : DifferentiableOn ℝ (deriv φ) (Ioo a b))
    (hd2 : ∀ s ∈ Ioo a b, c₀ ≤ deriv (deriv φ) s) :
    ∀ s ∈ Icc a b,
      (c₀ / 2) * (s - a) * (b - s) ≤
        φ a + ((φ b - φ a) / (b - a)) * (s - a) - φ s := by
  let m : ℝ := (φ b - φ a) / (b - a)
  let ψ : ℝ → ℝ := fun s ↦ φ s - (φ a + m * (s - a)) + (c₀ / 2) * (s - a) * (b - s)
  have hψa : ψ a = 0 := by dsimp [ψ]; ring
  have hψb : ψ b = 0 := by
    dsimp [ψ, m]; field_simp [sub_ne_zero.mpr hab.ne']; ring
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    (hcont.sub (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).add
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
        (continuousOn_const.sub continuousOn_id))
  have hψ_hd : ∀ s ∈ Ioo a b,
      HasDerivAt ψ (deriv φ s - m + (c₀ / 2) * (a + b - 2 * s)) s := fun s hs ↦ by
    have hφs := (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hlin : HasDerivAt (fun x ↦ φ a + m * (x - a)) m s := by
      convert (hasDerivAt_const s (φ a)).add (((hasDerivAt_id' s).sub_const a).const_mul m) using 1
      ring
    have hq : HasDerivAt (fun x ↦ (c₀ / 2) * (x - a) * (b - x)) ((c₀ / 2) * (a + b - 2 * s)) s := by
      convert (((hasDerivAt_id' s).sub_const a).const_mul (c₀ / 2)).mul
        ((hasDerivAt_const s b).sub (hasDerivAt_id' s)) using 1
      simp only [Pi.sub_apply]; ring
    exact (hφs.sub hlin).add hq
  have hψ_diff : DifferentiableOn ℝ ψ (Ioo a b) :=
    fun s hs ↦ (hψ_hd s hs).differentiableAt.differentiableWithinAt
  have hψ'_mono : MonotoneOn (deriv ψ) (Ioo a b) := by
    have hψ'_diff : DifferentiableOn ℝ (deriv ψ) (Ioo a b) :=
      ((hd1.sub (differentiableOn_const m)).add (differentiableOn_const (c₀ / 2) |>.mul
        (differentiableOn_const (a + b) |>.sub
          (differentiableOn_const 2 |>.mul differentiableOn_id)))).congr
        fun s hs ↦ (hψ_hd s hs).deriv
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) hψ'_diff.continuousOn
      (hψ'_diff.mono interior_subset) fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hev : deriv ψ =ᶠ[𝓝 s] fun x ↦ deriv φ x - m + (c₀ / 2) * (a + b - 2 * x) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx ↦ (hψ_hd x hx).deriv
    have hq2 : HasDerivAt (fun x ↦ (c₀ / 2) * (a + b - 2 * x)) (-c₀) s := by
      convert (((hasDerivAt_const s (a + b)).sub
        ((hasDerivAt_id' s).const_mul 2)).const_mul (c₀ / 2)) using 1; ring
    have hdψ2 :=
      (((hd1.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt.sub_const m).add hq2).deriv
    have hadd_eq : ((fun x ↦ deriv φ x - m) + fun x ↦ (c₀ / 2) * (a + b - 2 * x)) =
        fun x ↦ deriv φ x - m + (c₀ / 2) * (a + b - 2 * x) :=
      funext fun _ ↦ Pi.add_apply _ _ _
    rw [hev.deriv_eq, ← hadd_eq, hdψ2]; linarith [hd2 s hs]
  intro s hs
  suffices ψ s ≤ 0 by dsimp [ψ, m] at this; linarith
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · linarith
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · linarith
  by_contra hpos; push Not at hpos
  obtain ⟨c₁, hc₁, hm₁⟩ := exists_deriv_eq_slope ψ hgt
    (hψ_cont.mono (Icc_subset_Icc_right hs.2)) (hψ_diff.mono (Ioo_subset_Ioo_right hs.2))
  obtain ⟨c₂, hc₂, hm₂⟩ := exists_deriv_eq_slope ψ hlt
    (hψ_cont.mono (Icc_subset_Icc_left hs.1)) (hψ_diff.mono (Ioo_subset_Ioo_left hs.1))
  have hc₁_pos : 0 < deriv ψ c₁ := by
    rw [hm₁, hψa, sub_zero]; exact div_pos hpos (sub_pos.mpr hgt)
  have hc₂_neg : deriv ψ c₂ < 0 := by
    rw [hm₂, hψb, zero_sub]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (sub_pos.mpr hlt)
  linarith [hψ'_mono ⟨hc₁.1, hc₁.2.trans hlt⟩ ⟨hgt.trans hc₂.1, hc₂.2⟩ (hc₁.2.trans hc₂.1).le]

private lemma temporalW_secant_sub_ge {a b c₀ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc0 : ∀ s ∈ Ioo a b, c₀ ≤ cW * (10 / 9 : ℝ) * s ^ (-1 / 3 : ℝ)) :
    ∀ s ∈ Icc a b,
      (c₀ / 2) * (s - a) * (b - s) ≤
        temporalW a + ((temporalW b - temporalW a) / (b - a)) * (s - a) - temporalW s := by
  refine convex_secant_sub_ge hab
    (fun s _ ↦ (hasDerivAt_temporalW s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_temporalW s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦
      (hasDerivAt_deriv_temporalW (ha.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  rw [(hasDerivAt_deriv_temporalW (ha.trans_lt hs.1)).deriv]; exact hc0 s hs

private lemma step_integral_ibp_eq {a b d T : ℝ} (hab : a ≤ d) (hdT : d < T) :
    let m : ℝ := (temporalW b - temporalW a) / (b - a)
    let v : ℝ → ℝ := fun s ↦ temporalW s - (temporalW a + m * (s - a))
    ∫ s in a..d, (T - s) ^ (-1 / 3 : ℝ) * (deriv temporalW s - m) =
      (T - d) ^ (-1 / 3 : ℝ) * v d +
        (1 / 3 : ℝ) * ∫ s in a..d, (T - s) ^ (-4 / 3 : ℝ) * (-v s) := by
  intro m v
  have hu : ∀ s ∈ uIcc a d,
      HasDerivAt (fun x ↦ (T - x) ^ (-1 / 3 : ℝ)) ((1 / 3 : ℝ) * (T - s) ^ (-4 / 3 : ℝ)) s := by
    intro s hs; rw [uIcc_of_le hab] at hs
    convert (((hasDerivAt_const s T).sub (hasDerivAt_id' s)).rpow_const
      (p := -1 / 3) (Or.inl (by linarith [hs.2] : T - s ≠ 0))) using 1
    simp only [Pi.sub_apply, show (-1 / 3 : ℝ) - 1 = -4 / 3 by norm_num]; ring
  have hv : ∀ s ∈ uIcc a d, HasDerivAt v (deriv temporalW s - m) s := fun s _ ↦ by
    have h1 := hasDerivAt_temporalW s
    have h2 : HasDerivAt (fun x ↦ temporalW a + m * (x - a)) m s := by
      convert (hasDerivAt_const s (temporalW a)).add
        (((hasDerivAt_id' s).sub_const a).const_mul m) using 1
      ring
    rw [h1.deriv]; exact h1.sub h2
  have hu'_cont : ContinuousOn (fun s ↦ (1 / 3 : ℝ) * (T - s) ^ (-4 / 3 : ℝ)) (uIcc a d) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by linarith [hs.2] : T - s ≠ 0))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_cont.intervalIntegrable
    (continuous_deriv_temporalW.sub continuous_const).continuousOn.intervalIntegrable
  have hva : v a = 0 := by dsimp [v]; ring
  rw [hva, mul_zero, sub_zero] at hibp
  rw [hibp, sub_eq_add_neg, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by ring)

private lemma step_integral_nonneg_of_lt {a b T : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbT : b < T) :
    0 ≤ ∫ s in a..b, (T - s) ^ (-1 / 3 : ℝ) *
      (deriv temporalW s - (b - a)⁻¹ * (temporalW b - temporalW a)) := by
  have hm_eq : (b - a)⁻¹ * (temporalW b - temporalW a) = (temporalW b - temporalW a) / (b - a) := by
    rw [div_eq_inv_mul]
  rw [hm_eq, step_integral_ibp_eq hab.le hbT]
  have hvb :
      (fun s ↦ temporalW s - (temporalW a + (temporalW b - temporalW a) / (b - a) * (s - a))) b =
        0 := by
    dsimp; field_simp [sub_ne_zero.mpr hab.ne']; ring
  rw [hvb, mul_zero, zero_add]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun s hs ↦ ?_)
  have hconv := temporalW_secant_sub_ge (c₀ := 0) ha hab
    (fun r hr ↦ mul_nonneg (mul_nonneg cW_pos.le (by norm_num))
      (Real.rpow_nonneg (ha.trans_lt hr.1).le _)) s hs
  exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _) (by linarith)

private lemma integral_diag_kernel_mul_linear {a b : ℝ} (hab : a < b) :
    ∫ s in a..b, (b - s) ^ (-1 / 3 : ℝ) * (s - a) = (9 / 10 : ℝ) * (b - a) ^ (5 / 3 : ℝ) := by
  let ρ : ℝ := b - a; have hρ : 0 < ρ := sub_pos.mpr hab
  have hsub : ∫ s in a..b, (b - s) ^ (-1 / 3 : ℝ) * (s - a) =
      ∫ u in (0 : ℝ)..ρ, (ρ * u ^ (-1 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) := by
    have h1 : ∫ x in a..b, (b - x) ^ (-1 / 3 : ℝ) * (ρ - (b - x)) =
        ∫ x in (0 : ℝ)..(b - a), x ^ (-1 / 3 : ℝ) * (ρ - x) := by
      simpa [sub_self] using
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-1 / 3 : ℝ) * (ρ - u)) b
          (a := a) (b := b)
    have h0 : ∫ s in a..b, (b - s) ^ (-1 / 3 : ℝ) * (s - a) =
        ∫ s in a..b, (b - s) ^ (-1 / 3 : ℝ) * (ρ - (b - s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp [ρ]; ring
    rw [h0, h1, show b - a = ρ from rfl]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hρ.le] at hu
    rw [mul_sub, mul_comm (u ^ (-1 / 3 : ℝ)) ρ, ← Real.rpow_add_one hu.1.ne',
      show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
  rw [hsub, intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul ρ)
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num,
    show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num, Real.zero_rpow (by norm_num),
    Real.zero_rpow (by norm_num), sub_zero, sub_zero, mul_div_assoc', mul_comm ρ,
    ← Real.rpow_add_one hρ.ne', show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num]; ring

private lemma step_integral_diag_ge {a b c₀ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc0 : ∀ s ∈ Ioo a b, c₀ ≤ cW * (10 / 9 : ℝ) * s ^ (-1 / 3 : ℝ)) :
    (3 * c₀ / 20) * (b - a) ^ (5 / 3 : ℝ) ≤
      ∫ s in a..b, (b - s) ^ (-1 / 3 : ℝ) *
        (deriv temporalW s - (b - a)⁻¹ * (temporalW b - temporalW a)) := by
  let m : ℝ := (temporalW b - temporalW a) / (b - a)
  let v : ℝ → ℝ := fun s ↦ temporalW s - (temporalW a + m * (s - a))
  rw [show (b - a)⁻¹ * (temporalW b - temporalW a) = m by dsimp [m]; rw [div_eq_inv_mul]]
  have hkern : IntervalIntegrable (fun s ↦ (b - s) ^ (-1 / 3 : ℝ)) volume a b := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (r := -1 / 3) (by norm_num)).comp_sub_left b
    simpa using h1.symm
  have hf_int : IntervalIntegrable
      (fun s ↦ (b - s) ^ (-1 / 3 : ℝ) * (deriv temporalW s - m)) volume a b :=
    hkern.mul_continuousOn (continuous_deriv_temporalW.continuousOn.sub continuousOn_const)
  have hg_int : IntervalIntegrable
      (fun s ↦ (b - s) ^ (-1 / 3 : ℝ) * (s - a)) volume a b :=
    hkern.mul_continuousOn (continuousOn_id.sub continuousOn_const)
  let x : ℕ → ℝ := fun k ↦ b - (b - a) / ((k : ℝ) + 2)
  have hx_mem : ∀ k : ℕ, x k ∈ Icc a b := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by
      dsimp [x]
      linarith [div_le_self (sub_pos.mpr hab).le (by linarith : (1 : ℝ) ≤ k + 2)],
      by dsimp [x]; linarith [div_pos (sub_pos.mpr hab) (by linarith : (0 : ℝ) < k + 2)]⟩
  have hx_lt : ∀ k : ℕ, x k < b := fun k ↦ by
    dsimp [x]; linarith [div_pos (sub_pos.mpr hab) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have h0_seq : Tendsto (fun k : ℕ ↦ (b - a) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx_tend : Tendsto x atTop (𝓝[Icc a b] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [x] using tendsto_const_nhds.sub h0_seq,
      Eventually.of_forall hx_mem⟩
  have hLHS_tend : Tendsto
      (fun k ↦ ∫ s in a..x k, (b - s) ^ (-1 / 3 : ℝ) * (deriv temporalW s - m)) atTop
      (𝓝 (∫ s in a..b, (b - s) ^ (-1 / 3 : ℝ) * (deriv temporalW s - m))) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hf_int
      (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le)
    rw [uIcc_of_le hab.le] at hcont
    exact (hcont b (right_mem_Icc.mpr hab.le)).tendsto.comp hx_tend
  have hRHS_int_tend : Tendsto
      (fun k ↦ (c₀ / 6) * ∫ s in a..x k, (b - s) ^ (-1 / 3 : ℝ) * (s - a)) atTop
      (𝓝 ((c₀ / 6) * ∫ s in a..b, (b - s) ^ (-1 / 3 : ℝ) * (s - a))) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hg_int
      (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le)
    rw [uIcc_of_le hab.le] at hcont
    exact tendsto_const_nhds.mul ((hcont b (right_mem_Icc.mpr hab.le)).tendsto.comp hx_tend)
  have hbd_tend : Tendsto (fun k ↦ (b - x k) ^ (-1 / 3 : ℝ) * v (x k)) atTop (𝓝 0) := by
    let M : ℝ := cW * (5 / 3 : ℝ) * b ^ (2 / 3 : ℝ) + |m|
    have hvb : v b = 0 := by dsimp [v, m]; field_simp [sub_ne_zero.mpr hab.ne']; ring
    have hv_lip : ∀ k : ℕ, |v (x k)| ≤ M * (b - x k) := fun k ↦ by
      have hdiff_v : ∀ s, HasDerivAt v (deriv temporalW s - m) s := fun s ↦ by
        have h1 := hasDerivAt_temporalW s
        have h2 : HasDerivAt (fun z ↦ temporalW a + m * (z - a)) m s := by
          convert (hasDerivAt_const s (temporalW a)).add
            (((hasDerivAt_id' s).sub_const a).const_mul m) using 1
          ring
        rw [h1.deriv]; exact h1.sub h2
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope v (hx_lt k)
        (fun s _ ↦ (hdiff_v s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hdiff_v s).differentiableAt.differentiableWithinAt)
      have hb_pos : 0 < b := ha.trans_lt hab
      have hdw : |deriv temporalW c| ≤ cW * (5 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
        rw [deriv_temporalW]; split_ifs with hc0'
        · rw [abs_zero]; have := cW_pos; positivity
        · push Not at hc0'
          rw [abs_of_nonneg (by have := cW_pos; positivity)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc0'.le hc.2.le (by norm_num))
            (by have := cW_pos; positivity)
      have hdv : |deriv v c| ≤ M := by
        rw [(hdiff_v c).deriv]; exact (abs_sub _ _).trans (add_le_add hdw le_rfl)
      have h1 : v b - v (x k) = deriv v c * (b - x k) := by
        rw [hmv, div_mul_cancel₀ _ (sub_pos.mpr (hx_lt k)).ne']
      rw [hvb, zero_sub] at h1
      rw [← abs_neg (v (x k)), h1, abs_mul, abs_of_pos (sub_pos.mpr (hx_lt k))]
      exact mul_le_mul_of_nonneg_right hdv (sub_pos.mpr (hx_lt k)).le
    have hnorm : ∀ k : ℕ, ‖(b - x k) ^ (-1 / 3 : ℝ) * v (x k)‖ ≤
        M * (b - x k) ^ (2 / 3 : ℝ) := fun k ↦ by
      have hpos : 0 < b - x k := sub_pos.mpr (hx_lt k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      calc (b - x k) ^ (-1 / 3 : ℝ) * |v (x k)|
          ≤ (b - x k) ^ (-1 / 3 : ℝ) * (M * (b - x k)) :=
            mul_le_mul_of_nonneg_left (hv_lip k) (Real.rpow_nonneg hpos.le _)
        _ = M * ((b - x k) ^ (-1 / 3 : ℝ) * (b - x k)) := by ring
        _ = M * (b - x k) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add_one hpos.ne', show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
    have hrp : Tendsto (fun k : ℕ ↦ (b - x k) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      have h := ((continuous_id.rpow_const (p := 2 / 3)
          fun _ ↦ Or.inr (by norm_num)).tendsto 0).comp
        (by simpa [x] using h0_seq : Tendsto (fun k ↦ b - x k) atTop (𝓝 0))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using h
    exact squeeze_zero_norm hnorm (by simpa using tendsto_const_nhds.mul hrp)
  have hpoint : ∀ k : ℕ, (b - x k) ^ (-1 / 3 : ℝ) * v (x k) +
        (c₀ / 6) * ∫ s in a..x k, (b - s) ^ (-1 / 3 : ℝ) * (s - a) ≤
      ∫ s in a..x k, (b - s) ^ (-1 / 3 : ℝ) * (deriv temporalW s - m) := fun k ↦ by
    rw [step_integral_ibp_eq (hx_mem k).1 (hx_lt k)]
    dsimp only [v, m]
    refine add_le_add le_rfl ?_
    have hcont_r : ContinuousOn (fun s ↦ (b - s) ^ (-4 / 3 : ℝ) * (-v s)) (uIcc a (x k)) := by
      rw [uIcc_of_le (hx_mem k).1]
      have hv_cont : Continuous v :=
        (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_temporalW s).continuousAt).sub
          (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      exact ((continuousOn_const.sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by linarith [hs.2, hx_lt k] : b - s ≠ 0)).mul hv_cont.neg.continuousOn
    have hcont_l : ContinuousOn (fun s ↦ (c₀ / 2) * ((b - s) ^ (-1 / 3 : ℝ) * (s - a)))
        (uIcc a (x k)) := by
      rw [uIcc_of_le (hx_mem k).1]
      exact continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by linarith [hs.2, hx_lt k] : b - s ≠ 0)).mul
        (continuousOn_id.sub continuousOn_const))
    have hint_le : ∫ s in a..x k, (c₀ / 2) * ((b - s) ^ (-1 / 3 : ℝ) * (s - a)) ≤
        ∫ s in a..x k, (b - s) ^ (-4 / 3 : ℝ) * (-v s) := by
      refine intervalIntegral.integral_mono_on (hx_mem k).1 hcont_l.intervalIntegrable
        hcont_r.intervalIntegrable fun s hs ↦ ?_
      have hconv := temporalW_secant_sub_ge ha hab hc0 s ⟨hs.1, hs.2.trans (hx_mem k).2⟩
      have hbs : 0 < b - s := by linarith [hs.2, hx_lt k]
      have hpow : (b - s) ^ (-4 / 3 : ℝ) * (b - s) = (b - s) ^ (-1 / 3 : ℝ) := by
        rw [← Real.rpow_add_one hbs.ne', show (-4 / 3 : ℝ) + 1 = -1 / 3 by norm_num]
      calc (c₀ / 2) * ((b - s) ^ (-1 / 3 : ℝ) * (s - a))
          = (b - s) ^ (-4 / 3 : ℝ) * ((c₀ / 2) * (s - a) * (b - s)) := by rw [← hpow]; ring
        _ ≤ (b - s) ^ (-4 / 3 : ℝ) * (-v s) :=
            mul_le_mul_of_nonneg_left (by dsimp [v]; linarith) (Real.rpow_nonneg hbs.le _)
    rw [intervalIntegral.integral_const_mul] at hint_le; nlinarith
  have hlim := le_of_tendsto_of_tendsto (hbd_tend.add hRHS_int_tend) hLHS_tend
    (Eventually.of_forall hpoint)
  rw [zero_add, integral_diag_kernel_mul_linear hab] at hlim; linarith

private lemma l1CaputoError_temporalW_eq_sum {N j : ℕ} (hN : 1 ≤ N)
    (hj1 : 2 * N + 1 ≤ j) (_hj2 : j ≤ 4 * N + 1) :
    let t := symGradedNode 1 9 N
    l1CaputoError 1 9 (1 / 3) N j temporalW =
      (Real.Gamma (2 / 3))⁻¹ * ∑ k ∈ Finset.Icc (2 * N + 1) j,
        ∫ s in t (k - 1)..t k, (t j - s) ^ (-1 / 3 : ℝ) *
          (deriv temporalW s -
            (t k - t (k - 1))⁻¹ * (temporalW (t k) - temporalW (t (k - 1)))) := by
  intro t
  have ht_mono := strictMono_symGradedNode zero_lt_one (by norm_num : (0 : ℝ) < 9) hN
  have ht_Ici := strictMonoOn_symGradedNode_Ici zero_lt_one (by norm_num : (0 : ℝ) < 9) hN (2 * N)
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul 1 hN (by norm_num)
  have htj_pos : 0 < t j := ht0 ▸ ht_mono (by omega : 2 * N < j)
  have hkern_int : ∀ k ∈ Finset.Icc (2 * N + 1) j,
      IntervalIntegrable (fun s : ℝ ↦ (t j - s) ^ (-1 / 3 : ℝ)) volume (t (k - 1)) (t k) := by
    intro k _
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := t j - t k)
      (b := t j - t (k - 1)) (r := -1 / 3) (by norm_num)).comp_sub_left (t j)
    simpa using h1.symm
  have hint_der : ∀ k ∈ Finset.Icc (2 * N + 1) j,
      IntervalIntegrable (fun s : ℝ ↦ (t j - s) ^ (-1 / 3 : ℝ) * deriv temporalW s)
        volume (t (k - 1)) (t k) := fun k hk ↦
    (hkern_int k hk).mul_continuousOn continuous_deriv_temporalW.continuousOn
  have hsum_int : ∀ m : ℕ, 2 * N ≤ m → m ≤ j →
      IntervalIntegrable (fun s : ℝ ↦ (t j - s) ^ (-1 / 3 : ℝ) * deriv temporalW s)
        volume (t (2 * N)) (t m) ∧
      ∑ k ∈ Finset.Icc (2 * N + 1) m,
        ∫ s in t (k - 1)..t k, (t j - s) ^ (-1 / 3 : ℝ) * deriv temporalW s =
      ∫ s in t (2 * N)..t m, (t j - s) ^ (-1 / 3 : ℝ) * deriv temporalW s := by
    intro m hm1 hm2
    induction m, hm1 using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      obtain ⟨hmi, hme⟩ := ih (by omega)
      have hstep := hint_der (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm2⟩)
      simp only [Nat.add_sub_cancel] at hstep
      have hIcc : Finset.Icc (2 * N + 1) (m + 1) = insert (m + 1) (Finset.Icc (2 * N + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      refine ⟨hmi.trans hstep, ?_⟩
      rw [hIcc, Finset.sum_insert (by simp), hme, Nat.add_sub_cancel, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals hmi hstep
  have hsum_der := (hsum_int j (by omega) le_rfl).2; rw [ht0] at hsum_der
  have hG23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hcap : caputoDeriv (1 / 3) 0 temporalW (t j) = (Real.Gamma (2 / 3))⁻¹ *
      ∑ k ∈ Finset.Icc (2 * N + 1) j,
        ∫ s in t (k - 1)..t k, (t j - s) ^ (-1 / 3 : ℝ) * deriv temporalW s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num,
      show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num]
    have hsm : ∫ s in Ioo 0 (t j),
          ((t j - s) ^ (-1 / 3 : ℝ) / Real.Gamma (2 / 3)) • deriv temporalW s =
        (Real.Gamma (2 / 3))⁻¹ *
          ∫ s in Ioo 0 (t j), (t j - s) ^ (-1 / 3 : ℝ) * deriv temporalW s := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp only [smul_eq_mul]; ring
    rw [hsm, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htj_pos.le,
      ← hsum_der]
  have hl1 : l1CaputoDiff t (1 / 3) (2 * N) (fun k ↦ temporalW (t k)) j =
      (Real.Gamma (2 / 3))⁻¹ * ∑ k ∈ Finset.Icc (2 * N + 1) j,
        ∫ s in t (k - 1)..t k, (t j - s) ^ (-1 / 3 : ℝ) *
          ((t k - t (k - 1))⁻¹ * (temporalW (t k) - temporalW (t (k - 1)))) := by
    rw [l1CaputoDiff_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_gt : 2 * N < k := (Finset.mem_Icc.mp hk).1
    have hstep_pos : 0 < t k - t (k - 1) := l1Step_pos ht_Ici hk_gt
    rw [l1MeshWeight_eq_integral (by norm_num) ht_Ici hk_gt j,
      show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num, show -(1 / 3 : ℝ) = -1 / 3 by norm_num,
      intervalIntegral.integral_mul_const]
    simp only [smul_eq_mul]; dsimp [t]; field_simp [hG23.ne', hstep_pos.ne']
  rw [l1CaputoError_def, hcap, hl1, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [← intervalIntegral.integral_sub (hint_der k hk) ((hkern_int k hk).mul_const _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma step_integral_temporalW_nonneg {N j k : ℕ} (hN : 1 ≤ N)
    (hk1 : 2 * N + 1 ≤ k) (hkj : k ≤ j) :
    let t := symGradedNode 1 9 N
    0 ≤ ∫ s in t (k - 1)..t k, (t j - s) ^ (-1 / 3 : ℝ) *
      (deriv temporalW s - (t k - t (k - 1))⁻¹ * (temporalW (t k) - temporalW (t (k - 1)))) := by
  intro t
  have ht_mono := strictMono_symGradedNode zero_lt_one (by norm_num : (0 : ℝ) < 9) hN
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul 1 hN (by norm_num)
  have ha0 : 0 ≤ t (k - 1) := ht0 ▸ ht_mono.monotone (by omega)
  have hab : t (k - 1) < t k := ht_mono (by omega)
  rcases eq_or_lt_of_le hkj with rfl | hlt
  · simpa using step_integral_diag_ge (c₀ := 0) ha0 hab
      (fun s hs ↦ mul_nonneg (mul_nonneg cW_pos.le (by norm_num))
        (Real.rpow_nonneg (ha0.trans_lt hs.1).le _))
  · exact step_integral_nonneg_of_lt ha0 hab (ht_mono hlt)

lemma l1CaputoError_temporalW_nonneg {N j : ℕ} (hN : 1 ≤ N)
    (hj1 : 2 * N + 1 ≤ j) (hj2 : j ≤ 4 * N + 1) :
    0 ≤ l1CaputoError 1 9 (1 / 3) N j temporalW := by
  rw [l1CaputoError_temporalW_eq_sum hN hj1 hj2]
  exact mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le)
    (Finset.sum_nonneg fun k hk ↦
      step_integral_temporalW_nonneg hN (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

lemma l1CaputoError_temporalW_ge_step {N j : ℕ} (hN : 1 ≤ N)
    (hj1 : 2 * N + 1 ≤ j) (hj2 : j ≤ 4 * N) :
    let t := symGradedNode 1 9 N
    (Real.Gamma (2 / 3))⁻¹ * (cW / 6) * (t j - t (j - 1)) ^ (5 / 3 : ℝ) ≤
      l1CaputoError 1 9 (1 / 3) N j temporalW := by
  intro t
  have ht_mono := strictMono_symGradedNode zero_lt_one (by norm_num : (0 : ℝ) < 9) hN
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul 1 hN (by norm_num)
  have ht4 : t (4 * N) = 1 := by
    have h := symGradedNode_two_mul_mul (1 : ℝ) (γ := 9) hN (by norm_num) 2
    dsimp [t]; rw [show 2 * 2 * N = 4 * N by ring] at h; norm_num at h; exact h
  have hG23_inv : 0 ≤ (Real.Gamma (2 / 3))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le
  rw [l1CaputoError_temporalW_eq_sum hN hj1 (by omega)]
  have hdiag_le := Finset.single_le_sum
    (f := fun k ↦ ∫ s in t (k - 1)..t k, (t j - s) ^ (-1 / 3 : ℝ) *
      (deriv temporalW s - (t k - t (k - 1))⁻¹ * (temporalW (t k) - temporalW (t (k - 1)))))
    (fun k hk ↦ step_integral_temporalW_nonneg hN (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hk).2)
    (Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩)
  have ha0 : 0 ≤ t (j - 1) := ht0 ▸ ht_mono.monotone (by omega)
  have hab : t (j - 1) < t j := ht_mono (by omega)
  have htj1 : t j ≤ 1 := ht4 ▸ ht_mono.monotone hj2
  have hdiag := step_integral_diag_ge (c₀ := cW * (10 / 9 : ℝ)) ha0 hab fun s hs ↦ by
    have h1 : (1 : ℝ) ≤ s ^ (-1 / 3 : ℝ) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (-1 / 3 : ℝ) := (Real.one_rpow _).symm
        _ ≤ s ^ (-1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (ha0.trans_lt hs.1) (hs.2.le.trans htj1) (by norm_num)
    have hcW_nn : 0 ≤ cW := cW_pos.le
    calc cW * (10 / 9 : ℝ) = cW * (10 / 9 : ℝ) * 1 := (mul_one _).symm
      _ ≤ cW * (10 / 9 : ℝ) * s ^ (-1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [show 3 * (cW * (10 / 9 : ℝ)) / 20 = cW / 6 by ring] at hdiag
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hdiag.trans hdiag_le) hG23_inv

lemma exists_sum_P_mul_Rv_lower :
    ∃ N₀ : ℕ, ∃ c_low : ℝ, 1 ≤ N₀ ∧ 0 < c_low ∧ ∀ {N : ℕ}, N₀ ≤ N →
      c_low * (N : ℝ) ^ (-5 / 3 : ℝ) ≤ ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
        l1CompKernelP (symGradedNode 1 9 N) (1 / 3) (2 * N) (4 * N + 1) j *
          l1CaputoError 1 9 (1 / 3) N j temporalW := by
  let c_step : ℝ := (cW / 6) * (9 / (2 * (8 : ℝ) ^ 8)) ^ (5 / 3 : ℝ)
  have hcstep_pos : 0 < c_step := by
    have := cW_pos
    dsimp [c_step]; positivity
  refine ⟨8, (61 / 192 : ℝ) * c_step, by omega, by positivity, fun {N} hN8 ↦ ?_⟩
  have hN : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let t := symGradedNode 1 9 N
  let ρ := symGradedRho 1 9 N
  have hρ_pos : 0 < ρ := symGradedRho_pos (τ := 1) (γ := 9) zero_lt_one hN
  have ht_mono := strictMono_symGradedNode zero_lt_one (by norm_num : (0 : ℝ) < 9) hN
  have ht_Ici := strictMonoOn_symGradedNode_Ici zero_lt_one (by norm_num : (0 : ℝ) < 9) hN (2 * N)
  have ht0 : t (2 * N) = 0 := symGradedNode_two_mul 1 hN (by norm_num)
  have ht3 : t (3 * N) = 1 / 2 := by
    have h := symGradedNode_midpoint_eq (τ := 1) (γ := 9) hN (by norm_num) 1
    simpa [t, show 2 * 1 * N + N = 3 * N by ring] using h
  have ht4 : t (4 * N) = 1 := by
    have h := symGradedNode_two_mul_mul (1 : ℝ) (γ := 9) hN (by norm_num) 2
    simpa [t, show 2 * 2 * N = 4 * N by ring] using h.trans (by norm_num)
  have ht41 : t (4 * N + 1) = 1 + ρ := by
    have hs := symGradedNode_sub_block_eq 1 hN (γ := 9) (by norm_num) 2 (j := 1) le_rfl hN
    rw [show 2 * 2 * N + 1 = 4 * N + 1 by ring, show 2 * 2 * N = 4 * N by ring] at hs
    have ht4' : symGradedNode 1 9 N (4 * N) = 1 := ht4
    dsimp [t, ρ] at hs ⊢; rw [ht4', Nat.cast_one, Real.one_rpow, mul_one] at hs; linarith
  have hρ_le_half : ρ ≤ 1 / 2 := by
    rw [show ρ = (1 / 2 : ℝ) * (N : ℝ) ^ (-9 : ℝ) from symGradedRho_def 1 9 N]
    have hp : (N : ℝ) ^ (-9 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
    linarith
  have hG23_pos : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG53_eq : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
    rw [show (5 / 3 : ℝ) = (2 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG53_pos : 0 < Real.Gamma (5 / 3) := by rw [hG53_eq]; positivity
  let k₁ : ℕ := 4 * N - N / 4
  have hk1_lo : 3 * N + 1 ≤ k₁ := by dsimp [k₁]; omega
  have hk1_hi : k₁ + 1 ≤ 4 * N := by dsimp [k₁]; omega
  have htail : ∑ j ∈ Finset.Icc (k₁ + 1) (4 * N + 1),
      l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j ≤ Real.Gamma (2 / 3) / 64 := by
    have hk1_gt : 2 * N < k₁ + 1 := by omega
    have hsum1 := sum_l1CompKernelP_mul_l1MeshWeight (t := t) (β := 1 / 3) (by norm_num) ht_Ici
      hk1_gt (by omega : k₁ + 1 ≤ 4 * N + 1)
    have htk1 : t k₁ = 1 - ρ * ((N / 4 : ℕ) : ℝ) ^ (9 : ℝ) := by
      have h := symGradedNode_eq_right_half 1 9 hN (m := 1) (p := 2) rfl
        (by omega : (2 + 1) * N ≤ k₁) (by omega : k₁ ≤ (2 + 2) * N)
      rw [show (2 + 2) * N - k₁ = N / 4 by dsimp [k₁]; omega,
        Real.div_rpow (Nat.cast_nonneg _) hN_pos.le] at h
      dsimp [t, ρ]; rw [symGradedRho_def, Real.rpow_neg hN_pos.le]
      rw [h]; push_cast; ring
    have hdiff_le : t (4 * N + 1) - t k₁ ≤ (1 / 4 : ℝ) ^ (9 : ℝ) := by
      have hN4_le : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        exact_mod_cast Nat.div_mul_le_self N 4
      have h1 : ρ * ((N / 4 : ℕ) : ℝ) ^ (9 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (9 : ℝ) := by
        calc ρ * ((N / 4 : ℕ) : ℝ) ^ (9 : ℝ)
            ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (-9 : ℝ)) * ((N : ℝ) / 4) ^ (9 : ℝ) := by
              gcongr; exact symGradedRho_def 1 9 N ▸ le_rfl
          _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (-9 : ℝ) * (N : ℝ) ^ (9 : ℝ)) * (1 / 4 : ℝ) ^ (9 : ℝ) := by
              rw [div_eq_mul_inv (N : ℝ) 4, Real.mul_rpow hN_pos.le (by norm_num), one_div]; ring
          _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (9 : ℝ) := by
              rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have h2 : ρ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (9 : ℝ) := by
        rw [show ρ = (1 / 2 : ℝ) * (N : ℝ) ^ (-9 : ℝ) from symGradedRho_def 1 9 N]
        have hNge4 : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
        have hpow := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4) hNge4
          (by norm_num : (-9 : ℝ) ≤ 0)
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), ← one_div] at hpow
        linarith
      linarith
    have hweight_ge : ∀ j ∈ Finset.Icc (k₁ + 1) (4 * N + 1),
        64 / Real.Gamma (2 / 3) ≤ l1MeshWeight t (1 / 3) j (k₁ + 1) := fun j hj ↦ by
      have hjm := Finset.mem_Icc.mp hj
      have hpos : 0 < t j - t k₁ := sub_pos.mpr (ht_mono (by omega : k₁ < j))
      have hj_le : t j - t k₁ ≤ (1 / 4 : ℝ) ^ (9 : ℝ) :=
        (sub_le_sub_right (ht_mono.monotone hjm.2) (t k₁)).trans hdiff_le
      have hrpow_ge : (64 : ℝ) ≤ (t j - t k₁) ^ (-1 / 3 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hpos hj_le (by norm_num : (-1 / 3 : ℝ) ≤ 0)
        have h64 : ((1 / 4 : ℝ) ^ (9 : ℝ)) ^ (-1 / 3 : ℝ) = 64 := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
            show (9 : ℝ) * (-1 / 3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.rpow_natCast]
          norm_num
        linarith
      have hgam := l1MeshWeight_ge_div_gamma (t := t) (β := 1 / 3) (by norm_num) (by norm_num)
        ht_Ici hk1_gt hjm.1
      rw [Nat.add_sub_cancel, show -(1 / 3 : ℝ) = -1 / 3 by norm_num,
        show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num] at hgam
      exact (div_le_div_of_nonneg_right hrpow_ge hG23_pos.le).trans hgam
    have hlow : (64 / Real.Gamma (2 / 3)) * ∑ j ∈ Finset.Icc (k₁ + 1) (4 * N + 1),
          l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j ≤ 1 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq hsum1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hweight_ge j hj)
        (l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num) (by norm_num) ht_Ici
          (n := 4 * N + 1) (j := j))
    have hmul := mul_le_mul_of_nonneg_left hlow
      (div_nonneg hG23_pos.le (by norm_num : (0 : ℝ) ≤ 64))
    have hdiv : Real.Gamma (2 / 3) / 64 * (64 / Real.Gamma (2 / 3) *
        ∑ j ∈ Finset.Icc (k₁ + 1) (4 * N + 1), l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j) =
        ∑ j ∈ Finset.Icc (k₁ + 1) (4 * N + 1), l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j := by
      field_simp [hG23_pos.ne']
    linarith
  have hmid_all : Real.Gamma (2 / 3) / 3 ≤ ∑ j ∈ Finset.Icc (3 * N + 1) (4 * N + 1),
      l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j := by
    let z : ℕ → ℝ := fun k ↦ if k ≤ 3 * N then 0 else t k - 1 / 2
    have hz_diff_zero : ∀ j ∈ Finset.Icc (2 * N + 1) (3 * N),
        l1CaputoDiff t (1 / 3) (2 * N) z j = 0 := fun j hj ↦ by
      rw [l1CaputoDiff_def]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hkm := Finset.mem_Icc.mp hk; have hjm := Finset.mem_Icc.mp hj
        simp [z, show k ≤ 3 * N by omega, show k - 1 ≤ 3 * N by omega]
    have hz_diff_pos : ∀ j ∈ Finset.Icc (3 * N + 1) (4 * N + 1),
        l1CaputoDiff t (1 / 3) (2 * N) z j ≤ (Real.Gamma (5 / 3))⁻¹ := fun j hj ↦ by
      have hjm := Finset.mem_Icc.mp hj
      have hsplit : Finset.Icc (2 * N + 1) j =
          Finset.Icc (2 * N + 1) (3 * N) ∪ Finset.Icc (3 * N + 1) j := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (2 * N + 1) (3 * N)) (Finset.Icc (3 * N + 1) j) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      have heq_aff : l1CaputoDiff t (1 / 3) (2 * N) z j = l1CaputoDiff t (1 / 3) (3 * N) t j := by
        rw [l1CaputoDiff_def, l1CaputoDiff_def, hsplit, Finset.sum_union hdisj]
        have hz0 : ∑ k ∈ Finset.Icc (2 * N + 1) (3 * N),
            l1MeshWeight t (1 / 3) j k • (z k - z (k - 1)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have := Finset.mem_Icc.mp hk
            simp [z, show k ≤ 3 * N by omega, show k - 1 ≤ 3 * N by omega]
        rw [hz0, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm := Finset.mem_Icc.mp hk
        have hzk : z k = t k - 1 / 2 := ite_eq_right (by omega)
        have hzk1 : z (k - 1) = t (k - 1) - 1 / 2 := by
          rcases eq_or_lt_of_le (show 3 * N ≤ k - 1 by omega) with h | h
          · rw [← h]; simp [z, ht3]
          · simp [z, show ¬ k - 1 ≤ 3 * N by omega]
        rw [hzk, hzk1]; simp [sub_sub_sub_cancel_right]
      have haff := l1CaputoDiff_affine (t := t) (β := 1 / 3) (by norm_num) (n₀ := 3 * N) (n := j)
        (by omega) 1 0
      simp only [one_mul, add_zero, ht3] at haff
      rw [heq_aff, haff, show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num,
        show (2 - (1 / 3 : ℝ)) = 5 / 3 by norm_num]
      have htj_ge : 0 ≤ t j - 1 / 2 := by linarith [ht_mono.monotone (by omega : 3 * N ≤ j), ht3]
      have htj_le : t j - 1 / 2 ≤ 1 := by
        have h1 : t j ≤ t (4 * N + 1) := ht_mono.monotone hjm.2
        rw [ht41] at h1; linarith
      have hrp : (t j - 1 / 2) ^ (2 / 3 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow htj_ge htj_le (by norm_num)).trans_eq (Real.one_rpow _)
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hG53_pos.le) hrp
    have hsplit_all : Finset.Icc (2 * N + 1) (4 * N + 1) =
        Finset.Icc (2 * N + 1) (3 * N) ∪ Finset.Icc (3 * N + 1) (4 * N + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_all :
        Disjoint (Finset.Icc (2 * N + 1) (3 * N)) (Finset.Icc (3 * N + 1) (4 * N + 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    have htel := sum_l1CompKernelP_mul_l1CaputoDiff (t := t) (β := 1 / 3) (by norm_num) ht_Ici
      (by omega : 2 * N ≤ 4 * N + 1) z
    have hz_lhs : 1 / 2 ≤ z (4 * N + 1) - z (2 * N) := by
      have hz2N : z (2 * N) = 0 := ite_eq_left (by omega)
      have hz41 : z (4 * N + 1) = t (4 * N + 1) - 1 / 2 := ite_eq_right (by omega)
      rw [hz2N, hz41, ht41]; linarith
    have hsum_le : ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
          l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j * l1CaputoDiff t (1 / 3) (2 * N) z j ≤
        (Real.Gamma (5 / 3))⁻¹ * ∑ j ∈ Finset.Icc (3 * N + 1) (4 * N + 1),
          l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j := by
      rw [hsplit_all, Finset.sum_union hdisj_all, Finset.sum_eq_zero fun j hj ↦ by
        rw [hz_diff_zero j hj, mul_zero], zero_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hz_diff_pos j hj)
        (l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num) (by norm_num) ht_Ici
          (n := 4 * N + 1) (j := j))
    have hmul := mul_le_mul_of_nonneg_left (hz_lhs.trans (htel.symm.trans_le hsum_le))
      hG53_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hG53_pos.ne', one_mul, hG53_eq] at hmul
    linarith
  have hsplit_mid : Finset.Icc (3 * N + 1) (4 * N + 1) =
      Finset.Icc (3 * N + 1) k₁ ∪ Finset.Icc (k₁ + 1) (4 * N + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_mid : Disjoint (Finset.Icc (3 * N + 1) k₁) (Finset.Icc (k₁ + 1) (4 * N + 1)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    rw [Finset.mem_Icc] at h1 h2; omega
  have hP_mid : (61 / 192 : ℝ) * Real.Gamma (2 / 3) ≤
      ∑ j ∈ Finset.Icc (3 * N + 1) k₁, l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j := by
    rw [hsplit_mid, Finset.sum_union hdisj_mid] at hmid_all; linarith
  have hRv_mid : ∀ j ∈ Finset.Icc (3 * N + 1) k₁,
      c_step * (Real.Gamma (2 / 3))⁻¹ * (N : ℝ) ^ (-5 / 3 : ℝ) ≤
        l1CaputoError 1 9 (1 / 3) N j temporalW := fun j hj ↦ by
    have hjm := Finset.mem_Icc.mp hj
    have hge := l1CaputoError_temporalW_ge_step hN (by omega : 2 * N + 1 ≤ j)
      (by omega : j ≤ 4 * N)
    let m : ℕ := 4 * N - j
    have hmj : (2 + 2) * N - j = m := rfl
    have hmj1 : (2 + 2) * N - (j - 1) = m + 1 := by omega
    have htj_eq : t j = 1 - ρ * (m : ℝ) ^ (9 : ℝ) := by
      have h := symGradedNode_eq_right_half 1 9 hN (m := 1) (p := 2) rfl
        (by omega : (2 + 1) * N ≤ j) (by omega : j ≤ (2 + 2) * N)
      rw [hmj, Real.div_rpow (Nat.cast_nonneg _) hN_pos.le] at h
      dsimp [t, ρ]; rw [symGradedRho_def, Real.rpow_neg hN_pos.le]
      rw [h]; push_cast; ring
    have htj1_eq : t (j - 1) = 1 - ρ * ((m + 1 : ℕ) : ℝ) ^ (9 : ℝ) := by
      have h := symGradedNode_eq_right_half 1 9 hN (m := 1) (p := 2) rfl
        (by omega : (2 + 1) * N ≤ j - 1) (by omega : j - 1 ≤ (2 + 2) * N)
      rw [hmj1, Real.div_rpow (Nat.cast_nonneg _) hN_pos.le] at h
      dsimp [t, ρ]; rw [symGradedRho_def, Real.rpow_neg hN_pos.le]
      rw [h]; push_cast; ring
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_ge_N8 : (N : ℝ) / 8 ≤ (m : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8), mul_comm (m : ℝ) 8]
      exact_mod_cast show N ≤ 8 * m by dsimp [m, k₁] at *; omega
    have hstep_ge : (9 / (2 * (8 : ℝ) ^ 8)) * (N : ℝ) ^ (-1 : ℝ) ≤ t j - t (j - 1) := by
      have hdiff_eq : t j - t (j - 1) = ρ * (((m + 1 : ℕ) : ℝ) ^ (9 : ℝ) - (m : ℝ) ^ (9 : ℝ)) := by
        rw [htj_eq, htj1_eq]; ring
      have hpow_ge : 9 * (m : ℝ) ^ (8 : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) ^ (9 : ℝ) - (m : ℝ) ^ (9 : ℝ) := by
        simpa [show (9 : ℝ) - 1 = 8 by norm_num] using
          (rpow_succ_sub_bounds (γ := 9) (by norm_num) m).2 hm1
      have hm8_ge : ((N : ℝ) / 8) ^ (8 : ℝ) ≤ (m : ℝ) ^ (8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hm_ge_N8 (by norm_num)
      have hpow_alg : (9 / (2 * (8 : ℝ) ^ 8)) * (N : ℝ) ^ (-1 : ℝ) =
          ((1 / 2 : ℝ) * (N : ℝ) ^ (-9 : ℝ)) * (9 * ((N : ℝ) / 8) ^ (8 : ℝ)) := by
        rw [Real.div_rpow hN_pos.le (by norm_num : (0 : ℝ) ≤ 8),
          show ((8 : ℝ) ^ (8 : ℝ)) = (8 : ℝ) ^ (8 : ℕ) by norm_num]
        calc (9 / (2 * (8 : ℝ) ^ 8)) * (N : ℝ) ^ (-1 : ℝ)
            = (9 / (2 * (8 : ℝ) ^ 8)) * ((N : ℝ) ^ (-9 : ℝ) * (N : ℝ) ^ (8 : ℝ)) := by
              rw [← Real.rpow_add hN_pos]; norm_num
          _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (-9 : ℝ)) * (9 * ((N : ℝ) ^ (8 : ℝ) / (8 : ℝ) ^ 8)) := by
              ring
      calc (9 / (2 * (8 : ℝ) ^ 8)) * (N : ℝ) ^ (-1 : ℝ)
          = ρ * (9 * ((N : ℝ) / 8) ^ (8 : ℝ)) := hpow_alg.trans (by rw [← symGradedRho_def 1 9 N])
        _ ≤ ρ * (9 * (m : ℝ) ^ (8 : ℝ)) := by gcongr
        _ ≤ ρ * (((m + 1 : ℕ) : ℝ) ^ (9 : ℝ) - (m : ℝ) ^ (9 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_ge hρ_pos.le
        _ = t j - t (j - 1) := hdiff_eq.symm
    have hrpow_step : (9 / (2 * (8 : ℝ) ^ 8)) ^ (5 / 3 : ℝ) * (N : ℝ) ^ (-5 / 3 : ℝ) ≤
        (t j - t (j - 1)) ^ (5 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hstep_ge (by norm_num : (0 : ℝ) ≤ 5 / 3)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
        show (-1 : ℝ) * (5 / 3 : ℝ) = -5 / 3 by norm_num] at h1
      exact h1
    calc c_step * (Real.Gamma (2 / 3))⁻¹ * (N : ℝ) ^ (-5 / 3 : ℝ)
        = (Real.Gamma (2 / 3))⁻¹ * (cW / 6) *
            ((9 / (2 * (8 : ℝ) ^ 8)) ^ (5 / 3 : ℝ) * (N : ℝ) ^ (-5 / 3 : ℝ)) := by
          dsimp [c_step]; ring
      _ ≤ (Real.Gamma (2 / 3))⁻¹ * (cW / 6) * (t j - t (j - 1)) ^ (5 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_step (mul_nonneg (inv_nonneg.mpr hG23_pos.le)
            (div_nonneg cW_pos.le (by norm_num)))
      _ ≤ l1CaputoError 1 9 (1 / 3) N j temporalW := hge
  have hsub_sum : ∑ j ∈ Finset.Icc (3 * N + 1) k₁,
        l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j *
          l1CaputoError 1 9 (1 / 3) N j temporalW ≤
      ∑ j ∈ Finset.Icc (2 * N + 1) (4 * N + 1),
        l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j *
          l1CaputoError 1 9 (1 / 3) N j temporalW := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
      fun j hj _ ↦ mul_nonneg (l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num)
        (by norm_num) ht_Ici) ?_
    have hjm := Finset.mem_Icc.mp hj
    exact l1CaputoError_temporalW_nonneg hN hjm.1 hjm.2
  have hgam_eq : ((61 / 192 : ℝ) * c_step) * (N : ℝ) ^ (-5 / 3 : ℝ) =
      ((61 / 192 : ℝ) * Real.Gamma (2 / 3)) *
        (c_step * (Real.Gamma (2 / 3))⁻¹ * (N : ℝ) ^ (-5 / 3 : ℝ)) := by
    field_simp [hG23_pos.ne']
  calc ((61 / 192 : ℝ) * c_step) * (N : ℝ) ^ (-5 / 3 : ℝ)
      = ((61 / 192 : ℝ) * Real.Gamma (2 / 3)) *
          (c_step * (Real.Gamma (2 / 3))⁻¹ * (N : ℝ) ^ (-5 / 3 : ℝ)) := hgam_eq
    _ ≤ (∑ j ∈ Finset.Icc (3 * N + 1) k₁, l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j) *
          (c_step * (Real.Gamma (2 / 3))⁻¹ * (N : ℝ) ^ (-5 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hP_mid (mul_nonneg (mul_nonneg hcstep_pos.le
          (inv_nonneg.mpr hG23_pos.le)) (Real.rpow_nonneg hN_pos.le _))
    _ = ∑ j ∈ Finset.Icc (3 * N + 1) k₁, l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j *
          (c_step * (Real.Gamma (2 / 3))⁻¹ * (N : ℝ) ^ (-5 / 3 : ℝ)) := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.Icc (3 * N + 1) k₁, l1CompKernelP t (1 / 3) (2 * N) (4 * N + 1) j *
          l1CaputoError 1 9 (1 / 3) N j temporalW :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hRv_mid j hj)
          (l1CompKernelP_nonneg (t := t) (β := 1 / 3) (by norm_num) (by norm_num) ht_Ici)
    _ ≤ _ := hsub_sum

end TruncationLowerBound


end Papers.arxiv_2609_33406
