module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahya Saleh,
"Convergence theory for Hermite approximations under adaptive coordinate transformations",
arXiv:2604.16975 (v1), https://arxiv.org/abs/2604.16975. Original paper copyright (c) 2026
Yahya Saleh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_16975.HermiteLadder

import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
import PaperLib.Analysis.SeipSamplingInterpolation.BargmannTransform
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Exponential Hermite Convergence for Entire Functions on `L²(ℝ)`

Complex-analytic convergence theory for truncated Hermite expansions of entire functions with
off-axis control (`HasEntireHermiteGrowth`), covering `\label{thm:asymptotic_entire_gaussian}` and
`\label{eq:target_function}` from Section 3 of Yahya Saleh, `arXiv:2604.16975v1`. Algebraic ladder
estimates, `hermiteProjCLM`, `hermiteAnnihilationPMap`, `hermiteEntireExponent`, and the
counterexamples (`oscillatoryEntireGaussian`, `h_0`) live in
`Papers.«arxiv-2604.16975».HermiteLadder`.

Main declarations:
- `MeasureTheory.HasEntireHermiteGrowth`, `MeasureTheory.hasEntireHermiteGrowth_def`,
  `MeasureTheory.hasEntireHermiteGrowth_one_iff`,
  `MeasureTheory.hasEntireHermiteGrowth_of_one_lt_of_lt_two_iff`,
  `MeasureTheory.hasEntireHermiteGrowth_two_iff`,
  `MeasureTheory.hasEntireHermiteGrowth_of_two_lt_iff`,
  `MeasureTheory.memLp_of_hasEntireHermiteGrowth`
- `MeasureTheory.exists_hermite_coeff_bound_of_hasEntireHermiteGrowth`,
  `MeasureTheory.exists_hermiteProj_error_bound_of_hasEntireHermiteGrowth`
- `MeasureTheory.hasEntireHermiteGrowth_hermiteFunction_zero`,
  `MeasureTheory.exists_hermite_coeff_bound_hermiteFunction_zero`,
  `MeasureTheory.exists_hermiteProj_error_bound_hermiteFunction_zero`,
  `MeasureTheory.hasEntireHermiteGrowth_quarticTarget`, `MeasureTheory.memLp_quarticTarget`,
  `MeasureTheory.exists_hermite_coeff_bound_quarticTarget`,
  `MeasureTheory.exists_hermiteProj_error_bound_quarticTarget`
-/

public section

noncomputable section

namespace Papers.arxiv_2604_16975

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped Real ENNReal NNReal SchwartzMap ComplexConjugate

/-! ### 1. Off-Axis Complex Growth Condition `HasEntireHermiteGrowth` -/

/-- Off-axis complex growth condition for entire functions: `F : ℂ → ℂ` is entire and satisfies
strip decay `‖F(x + iy)‖ ≤ c exp(-α |x|)` for `|y| ≤ β` when `γ = 1`, or global complex growth
`‖F(x + iy)‖ ≤ c exp(-α |x|^γ + β |y|^{max γ (γ / (γ - 1))})` when `γ ≠ 1`. -/
def HasEntireHermiteGrowth (F : ℂ → ℂ) (c α β γ : ℝ) : Prop :=
  Differentiable ℂ F ∧
    (if γ = 1 then
      ∀ x y : ℝ, |y| ≤ β → ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ c * Real.exp (-α * |x|)
    else
      ∀ x y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        c * Real.exp (-α * |x| ^ γ + β * |y| ^ max γ (γ / (γ - 1))))

/-- Definitional equation for `MeasureTheory.HasEntireHermiteGrowth`. -/
theorem hasEntireHermiteGrowth_def (F : ℂ → ℂ) (c α β γ : ℝ) :
    HasEntireHermiteGrowth F c α β γ = (Differentiable ℂ F ∧
      (if γ = 1 then
        ∀ x y : ℝ, |y| ≤ β → ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ c * Real.exp (-α * |x|)
      else
        ∀ x y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          c * Real.exp (-α * |x| ^ γ + β * |y| ^ max γ (γ / (γ - 1))))) := by rfl

@[simp, grind =] theorem hasEntireHermiteGrowth_one_iff {F : ℂ → ℂ} {c α β : ℝ} :
    HasEntireHermiteGrowth F c α β 1 ↔ Differentiable ℂ F ∧
      ∀ x y : ℝ, |y| ≤ β → ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ c * Real.exp (-α * |x|) := by
  simp [hasEntireHermiteGrowth_def]

theorem hasEntireHermiteGrowth_of_one_lt_of_lt_two_iff {F : ℂ → ℂ} {c α β γ : ℝ}
    (hγ₁ : 1 < γ) (_hγ₂ : γ < 2) :
    HasEntireHermiteGrowth F c α β γ ↔ Differentiable ℂ F ∧
      ∀ x y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        c * Real.exp (-α * |x| ^ γ + β * |y| ^ (γ / (γ - 1))) := by
  rw [hasEntireHermiteGrowth_def, ite_eq_right (ne_of_gt hγ₁),
    max_eq_right ((le_div_iff₀ (by linarith)).mpr (by nlinarith))]

@[simp, grind =] theorem hasEntireHermiteGrowth_two_iff {F : ℂ → ℂ} {c α β : ℝ} :
    HasEntireHermiteGrowth F c α β 2 ↔ Differentiable ℂ F ∧
      ∀ x y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        c * Real.exp (-α * |x| ^ (2 : ℝ) + β * |y| ^ (2 : ℝ)) := by
  rw [hasEntireHermiteGrowth_def]; norm_num

theorem hasEntireHermiteGrowth_of_two_lt_iff {F : ℂ → ℂ} {c α β γ : ℝ} (hγ : 2 < γ) :
    HasEntireHermiteGrowth F c α β γ ↔ Differentiable ℂ F ∧
      ∀ x y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        c * Real.exp (-α * |x| ^ γ + β * |y| ^ γ) := by
  rw [hasEntireHermiteGrowth_def, ite_eq_right (by linarith),
    max_eq_left ((div_le_iff₀ (by linarith)).mpr (by nlinarith))]

/-- Every real restriction `f : ℝ → ℝ` of `F` satisfying `HasEntireHermiteGrowth F c α β γ`
(`c, α, β > 0`, `1 ≤ γ`) belongs to `L²(ℝ)`. -/
theorem memLp_of_hasEntireHermiteGrowth {F : ℂ → ℂ} {f : ℝ → ℝ} {c α β γ : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (hF : HasEntireHermiteGrowth F c α β γ) (hf_real : ∀ x : ℝ, F x = f x) :
    MemLp f 2 (volume : Measure ℝ) := by
  have hf_eq : f = fun x : ℝ ↦ (F x).re := funext fun x ↦ by simp [hf_real]
  have hf_cont : Continuous f :=
    hf_eq ▸ Complex.continuous_re.comp (hF.1.continuous.comp Complex.continuous_ofReal)
  have hbound : ∀ x : ℝ, ‖(f x : ℂ)‖ ≤ (c * Real.exp α) * Real.exp (-α * |x|) := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs,
      show |f x| = ‖F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)‖ by simp [hf_real x]]
    rcases eq_or_lt_of_le hγ with rfl | hγ1
    · refine ((hasEntireHermiteGrowth_one_iff.mp hF).2 x 0 (by simp [hβ.le])).trans ?_
      rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hα.le)
    · have h2 := hF.2; rw [ite_eq_right (ne_of_gt hγ1)] at h2
      have hq : 0 < max γ (γ / (γ - 1)) := lt_of_lt_of_le (zero_lt_one.trans hγ1) (le_max_left _ _)
      have h2x := h2 x 0; rw [abs_zero, Real.zero_rpow hq.ne', mul_zero, add_zero] at h2x
      refine h2x.trans ?_; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
      by_cases hx1 : 1 ≤ |x|
      · have hrp : |x| ≤ |x| ^ γ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hγ
        nlinarith
      · nlinarith [Real.rpow_nonneg (abs_nonneg x) γ]
  have hw := Gabor.memWienerShiftSpace_of_exp_decay
    (Complex.continuous_ofReal.comp hf_cont).aestronglyMeasurable hα (by positivity) hbound
  exact (Complex.reCLM.comp_memLp' hw.memLp_two).ae_eq (.of_forall fun _ ↦ rfl)

/-! ### 2. Contour-Shifted Bargmann Estimates and Cauchy Coefficient Bounds -/

private lemma factorial_mul_exp_le_pow : ∀ n : ℕ, 1 ≤ n →
    (n.factorial : ℝ) * Real.exp (n : ℝ) ≤ Real.exp 1 * (n : ℝ) * (n : ℝ) ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 1 + 1, _ => by
    let m := n + 1; have ih := factorial_mul_exp_le_pow m (Nat.succ_le_succ (Nat.zero_le n))
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : Real.exp 1 * (m : ℝ) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-1 / ((m + 1 : ℕ) : ℝ)) := by
        rw [show (m : ℝ) / ((m + 1 : ℕ) : ℝ) = -1 / ((m + 1 : ℕ) : ℝ) + 1 by
          push_cast; field_simp; ring]; exact Real.add_one_le_exp _
      have h2 := (pow_le_pow_left₀ (by positivity) h1 (m + 1)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; field_simp : (Real.exp _) ^ _ = Real.exp (-1))
      rw [div_pow, div_le_iff₀ (pow_pos hm1 (m + 1))] at h2
      exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le).trans_eq (by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
    change ((m + 1).factorial : ℝ) * Real.exp ((m + 1 : ℕ) : ℝ) ≤
      Real.exp 1 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add m 1, Nat.cast_one, Real.exp_add,
      show ((m : ℝ) + 1) * (m.factorial : ℝ) * (Real.exp m * Real.exp 1) =
        ((m + 1 : ℕ) : ℝ) * (((m.factorial : ℝ) * Real.exp m) * Real.exp 1) by push_cast; ring,
      show Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) by push_cast; ring]
    refine mul_le_mul_of_nonneg_left ?_ hm1.le
    calc ((m.factorial : ℝ) * Real.exp (m : ℝ)) * Real.exp 1
        ≤ (Real.exp 1 * (m : ℝ) * (m : ℝ) ^ m) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos 1).le
      _ = Real.exp 1 * (Real.exp 1 * (m : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
      _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_pos 1).le

private lemma iterDeriv_div_sqrt_factorial_bound {B : ℂ → ℂ} (hB : Differentiable ℂ B)
    {C₁ μ κ : ℝ} (hC₁ : 0 < C₁) (hμ : 0 < μ) (hκ : 0 < κ)
    (hgrowth : ∀ z : ℂ, ‖B z‖ ≤ C₁ * Real.exp (‖z‖ ^ 2 / 2 - μ * ‖z‖ ^ (2 * κ))) :
    ∃ c' > 0, ∀ n : ℕ, ‖iteratedDeriv n B 0‖ / Real.sqrt (n.factorial : ℝ) ≤
      c' * Real.exp (-(μ / 2) * (n : ℝ) ^ κ) := by
  obtain ⟨B₀, _, hB₀⟩ :=
    rpow_mul_exp_neg_le_const (1 / 2) (by positivity) (μ / 2) κ (by positivity) hκ
  let c' := max C₁ (C₁ * Real.sqrt (Real.exp 1) * B₀)
  refine ⟨c', lt_max_of_lt_left hC₁, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one,
      Nat.cast_zero, Real.zero_rpow hκ.ne', mul_zero, Real.exp_zero, mul_one]
    have h0 := hgrowth 0
    rw [norm_zero, zero_pow two_ne_zero, zero_div, Real.zero_rpow (by positivity : 2 * κ ≠ 0),
      mul_zero, sub_zero, Real.exp_zero, mul_one] at h0; exact h0.trans (le_max_left _ _)
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let R := Real.sqrt (n : ℝ)
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖B z‖ ≤ C₁ * Real.exp ((n : ℝ) / 2 - μ * (n : ℝ) ^ κ) := fun z hz ↦ by
      have hnorm : ‖z‖ = R := by simpa using hz
      have hsq : ‖z‖ ^ 2 = (n : ℝ) := hnorm ▸ Real.sq_sqrt hn_pos.le
      have hrp : ‖z‖ ^ (2 * κ) = (n : ℝ) ^ κ := by
        rw [hnorm]; dsimp only [R]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      simpa only [hsq, hrp] using hgrowth z
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (Real.sqrt_pos.mpr hn_pos) hB.diffContOnCl hsphere
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hratio : (n.factorial : ℝ) / (R ^ n * Real.sqrt (n.factorial : ℝ)) =
        Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) := by
      refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, mul_pow, Real.sq_sqrt hfac_pos.le, Real.sq_sqrt (by positivity), ← pow_mul,
        mul_comm n 2, pow_mul, show R ^ 2 = (n : ℝ) from Real.sq_sqrt hn_pos.le]
      field_simp [hfac_pos.ne']
    have hstirling : Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤
        Real.sqrt (Real.exp 1) * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-(n : ℝ) / 2) := by
      have h2 : (n.factorial : ℝ) / (n : ℝ) ^ n ≤ Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ)) := by
        rw [div_le_iff₀ (pow_pos hn_pos n)]
        calc (n.factorial : ℝ) = ((n.factorial : ℝ) * Real.exp (n : ℝ)) * Real.exp (-(n : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ (Real.exp 1 * (n : ℝ) * (n : ℝ) ^ n) * Real.exp (-(n : ℝ)) :=
              mul_le_mul_of_nonneg_right (factorial_mul_exp_le_pow n hn1) (Real.exp_pos _).le
          _ = Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n := by ring
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.exp_pos 1).le, ← Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow (Real.exp (-(n : ℝ))), ← Real.exp_mul]; congr 2; ring
    have hexp_eq : Real.exp ((n : ℝ) / 2 - μ * (n : ℝ) ^ κ) * Real.exp (-(n : ℝ) / 2) =
        Real.exp (-(μ / 2) * (n : ℝ) ^ κ) * Real.exp (-(μ / 2) * (n : ℝ) ^ κ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ‖iteratedDeriv n B 0‖ / Real.sqrt (n.factorial : ℝ)
        ≤ ((n.factorial : ℝ) * (C₁ * Real.exp ((n : ℝ) / 2 - μ * (n : ℝ) ^ κ)) / R ^ n) /
            Real.sqrt (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right hcauchy (Real.sqrt_pos.mpr hfac_pos).le
      _ = C₁ * Real.exp ((n : ℝ) / 2 - μ * (n : ℝ) ^ κ) *
            Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) := by rw [← hratio]; ring
      _ ≤ (C₁ * Real.sqrt (Real.exp 1) *
            ((n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-(μ / 2) * (n : ℝ) ^ κ))) *
            Real.exp (-(μ / 2) * (n : ℝ) ^ κ) :=
          (mul_le_mul_of_nonneg_left hstirling (by positivity)).trans_eq (by
            rw [show C₁ * Real.exp ((n : ℝ) / 2 - μ * (n : ℝ) ^ κ) * (Real.sqrt (Real.exp 1) *
                (n : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) = C₁ * Real.sqrt (Real.exp 1) *
                (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.exp ((n : ℝ) / 2 - μ * (n : ℝ) ^ κ) *
                  Real.exp (-(n : ℝ) / 2)) by ring, hexp_eq]; ring)
      _ ≤ (C₁ * Real.sqrt (Real.exp 1) * B₀) * Real.exp (-(μ / 2) * (n : ℝ) ^ κ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hB₀ (n : ℝ) (by exact_mod_cast hn1)) (by positivity)) (Real.exp_pos _).le
      _ ≤ c' * Real.exp (-(μ / 2) * (n : ℝ) ^ κ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma hermite_coeff_eq_bargmann_iterDeriv {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    let g : ℝ → ℂ := fun x ↦ ((Real.sqrt (Real.sqrt 2) * f (Real.sqrt 2 * x) : ℝ) : ℂ)
    MemLp g 2 (volume : Measure ℝ) ∧ ∀ n : ℕ, |⟪hf.toLp f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| =
      ‖iteratedDeriv n (Complex.bargmannIntegral g) 0‖ / Real.sqrt (n.factorial : ℝ) := by
  intro g
  have hg : MemLp g 2 (volume : Measure ℝ) := by
    refine ((hf.ofReal (K := ℂ)).unitaryDilate (Real.sqrt_pos.mpr zero_lt_two).ne').ae_eq
      (.of_forall fun x ↦ ?_)
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    simp only [g, smul_eq_mul, Complex.real_smul, hfin,
      abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_eq_rpow]; push_cast; rfl
  refine ⟨hg, fun n ↦ ?_⟩
  have hinner_eq : ((⟪hf.toLp f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ : ℝ) : ℂ) =
      ⟪Complex.scaledHermiteHilbertBasis n, hg.toLp g⟫_ℂ := by
    obtain ⟨hint_real, hreal_in⟩ :=
      integrable_and_inner_toLp_eq hf (TauCeti.memLp_two_hermiteFunction n)
    have htoLp_h : (TauCeti.memLp_two_hermiteFunction n).toLp (TauCeti.hermiteFunction n) =
        TauCeti.hermiteFunctionLp ℝ n :=
      Lp.ext ((TauCeti.memLp_two_hermiteFunction n).coeFn_toLp.trans
        (TauCeti.coeFn_hermiteFunctionLp_real n).symm)
    have hlift : ((∫ x : ℝ, f x * TauCeti.hermiteFunction n x : ℝ) : ℂ) =
        ∫ x : ℝ, ((f x * TauCeti.hermiteFunction n x : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hint_real).symm
    rw [← htoLp_h, hreal_in, hlift, L2.inner_def]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hcomp := (Measure.integral_comp_mul_left
      (fun y : ℝ ↦ (((f y * TauCeti.hermiteFunction n y) : ℝ) : ℂ)) (a := Real.sqrt 2)).symm
    rw [abs_inv, abs_of_pos hs2, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr hs2.ne')] at hcomp
    rw [hcomp, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Complex.coeFn_scaledHermiteHilbertBasis n, hg.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, Complex.scaledHermiteFunction_def, RCLike.inner_apply, Complex.conj_ofReal]
    dsimp only [g]
    have hsq := Real.mul_self_sqrt (Real.sqrt_nonneg 2)
    push_cast; linear_combination -((f (Real.sqrt 2 * x) : ℂ) *
      (TauCeti.hermiteFunction n (Real.sqrt 2 * x) : ℂ)) * (by exact_mod_cast hsq :
        ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ) =
          ((Real.sqrt 2 : ℝ) : ℂ))
  have hbarg : ⟪Complex.scaledHermiteHilbertBasis n, hg.toLp g⟫_ℂ =
      iteratedDeriv n (Complex.bargmannIntegral g) 0 / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.bargmannTransform.inner_map_map,
      Complex.bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial,
      Complex.BargmannFockSpace.inner_fockMonomial_left, one_pow, one_mul,
      show (Complex.bargmannTransform (hg.toLp g) : ℂ → ℂ) = Complex.bargmannIntegral g from
        funext (Complex.bargmannTransform_toLp_apply hg)]
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_div,
    abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))] using
    congrArg norm (hinner_eq.trans hbarg)

private lemma integrable_mul_shifted_gaussian {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (u : ℝ) (hφ_le : ∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ M) :
    Integrable (fun t : ℝ ↦ φ t * Real.exp (-(t - u) ^ 2)) volume := by
  refine (((integrable_exp_neg_mul_sq zero_lt_one).comp_sub_right u).const_mul M).mono'
    (hφ_cont.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hφ_le t).1 (Real.exp_pos _).le)]
  simp only [neg_one_mul]; exact mul_le_mul_of_nonneg_right (hφ_le t).2 (Real.exp_pos _).le

private lemma uIcc_abs_le {y s : ℝ} (hy : y ∈ Set.uIcc 0 s) : |y| ≤ |s| := by
  rcases Set.mem_uIcc.mp hy with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
  · rw [abs_of_nonpos h0, abs_of_nonpos (h1.trans h0)]; linarith

private lemma bargmann_contour_gaussian_step {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF_diff : Differentiable ℂ F) (hf_real : ∀ x : ℝ, F x = f x) (z : ℂ) (s : ℝ)
    {M α₁ γ p : ℝ} (hM : 0 ≤ M) (hα₁ : 0 < α₁) (_hγ : 1 ≤ γ) (_hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hpγ : p ≤ γ)
    (hstrip : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 s,
      ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M)
    (hline : ∀ t : ℝ, ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))‖ ≤
      M * Real.exp (-α₁ * |t| ^ γ)) :
    let g : ℝ → ℂ := fun x ↦ ((Real.sqrt (Real.sqrt 2) * f (Real.sqrt 2 * x) : ℝ) : ℂ)
    ‖Complex.bargmannIntegral g z‖ ≤ (Real.sqrt (Real.sqrt 2) * (2 / Real.pi) ^ ((1 : ℝ) / 4) *
        Real.sqrt (2 * Real.pi) * Real.exp (α₁ + 1 / 8)) * M * Real.exp (‖z‖ ^ 2 / 2 -
          2 * s * z.im + s ^ 2 - min (α₁ / (2 : ℝ) ^ p) (1 / 8) * |z.re| ^ p) := by
  intro g
  let c0 : ℝ := Real.sqrt (Real.sqrt 2) * (2 / Real.pi) ^ ((1 : ℝ) / 4)
  let H : ℂ → ℂ := fun w ↦ ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ) *
    F (((Real.sqrt 2 : ℝ) : ℂ) * w) * (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (2 * w * z - w ^ 2 - z ^ 2 / 2)
  have hH_norm : ∀ t y : ℝ, ‖H ((t : ℂ) + (y : ℂ) * Complex.I)‖ =
      c0 * ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ *
        Real.exp (‖z‖ ^ 2 / 2 - 2 * y * z.im + y ^ 2 - (t - z.re) ^ 2) := fun t y ↦ by
    dsimp only [H, c0]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    have hre : (2 * ((t : ℂ) + (y : ℂ) * Complex.I) * z -
        ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 - z ^ 2 / 2).re =
        ‖z‖ ^ 2 / 2 - 2 * y * z.im + y ^ 2 - (t - z.re) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sq, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re]; ring
    rw [hre]; ring
  let Cstrip : ℝ := 2 * c0 * M * Real.exp (‖z‖ ^ 2 / 2 + 2 * |s| * |z.im| + s ^ 2 + z.re ^ 2)
  have hdom : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 s,
      ‖H ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Cstrip / (1 + t ^ 2) := fun t y hy ↦ by
    rw [hH_norm]; have hy_abs := uIcc_abs_le hy
    have hyz : -2 * y * z.im ≤ 2 * |s| * |z.im| :=
      (le_abs_self _).trans (by rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two]; gcongr)
    have hy2 : y ^ 2 ≤ s ^ 2 := sq_le_sq.mpr hy_abs
    have ht_quad : -(t - z.re) ^ 2 ≤ z.re ^ 2 - t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 2 * z.re)]
    have ht_inv : Real.exp (-(t ^ 2 / 2)) ≤ 2 / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : 1 + t ^ 2 ≤ 2 * Real.exp (t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (t ^ 2 / 2)]
      calc Real.exp (-(t ^ 2 / 2)) * (1 + t ^ 2)
          ≤ Real.exp (-(t ^ 2 / 2)) * (2 * Real.exp (t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 2 := by rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, mul_one]
    calc c0 * ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ *
            Real.exp (‖z‖ ^ 2 / 2 - 2 * y * z.im + y ^ 2 - (t - z.re) ^ 2)
        ≤ c0 * M * (Real.exp (‖z‖ ^ 2 / 2 + 2 * |s| * |z.im| + s ^ 2 + z.re ^ 2) *
            Real.exp (-(t ^ 2 / 2))) := by
          rw [← Real.exp_add]; exact mul_le_mul (mul_le_mul_of_nonneg_left (hstrip t y hy)
            (by positivity)) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ c0 * M * (Real.exp (‖z‖ ^ 2 / 2 + 2 * |s| * |z.im| + s ^ 2 + z.re ^ 2) *
            (2 / (1 + t ^ 2))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ht_inv (Real.exp_pos _).le) (by positivity)
      _ = Cstrip / (1 + t ^ 2) := by dsimp only [Cstrip]; ring
  have hreal_eq : Complex.bargmannIntegral g z = ∫ t : ℝ, H (t : ℂ) := by
    rw [Complex.bargmannIntegral_apply]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [g, H]; rw [Complex.bargmannKernel_apply, ← Complex.ofReal_mul,
      hf_real (Real.sqrt 2 * t), Complex.ofReal_mul]; ring
  have hshift : ‖Complex.bargmannIntegral g z‖ ≤
      c0 * Real.exp (‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2) *
        ∫ t : ℝ, ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))‖ *
          Real.exp (-(t - z.re) ^ 2) := by
    rw [hreal_eq, Complex.integral_shift_im_of_differentiableOn
      (by dsimp only [H]; fun_prop : Differentiable ℂ H).differentiableOn hdom]
    calc ‖∫ t : ℝ, H ((t : ℂ) + (s : ℂ) * Complex.I)‖
        ≤ ∫ t : ℝ, ‖H ((t : ℂ) + (s : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, (c0 * Real.exp (‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2)) *
            (‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))‖ *
              Real.exp (-(t - z.re) ^ 2)) := integral_congr_ae (.of_forall fun t ↦ by
            have ht := hH_norm t s; dsimp only at ht ⊢
            rw [ht, sub_eq_add_neg (_ + s ^ 2), Real.exp_add]; ring)
      _ = _ := integral_const_mul _ _
  let μu : ℝ := min (α₁ / (2 : ℝ) ^ p) (1 / 8)
  have hpoint : ∀ t : ℝ, -α₁ * |t| ^ γ - (1 / 2) * (t - z.re) ^ 2 ≤
      (α₁ + 1 / 8) - μu * |z.re| ^ p := fun t ↦ by
    by_cases htu : |z.re| / 2 ≤ |t|
    · have hmu := mul_le_mul_of_nonneg_right (min_le_left (α₁ / (2 : ℝ) ^ p) (1 / 8))
        (Real.rpow_nonneg (abs_nonneg z.re) p)
      rw [show (α₁ / (2 : ℝ) ^ p) * |z.re| ^ p = α₁ * (|z.re| / 2) ^ p by
        rw [Real.div_rpow (abs_nonneg _) zero_le_two]; ring] at hmu
      have htg : 0 ≤ α₁ * |t| ^ γ := mul_nonneg hα₁.le (Real.rpow_nonneg (abs_nonneg t) γ)
      by_cases hu2 : 1 ≤ |z.re| / 2
      · have h1 := (Real.rpow_le_rpow (by positivity) htu (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (hu2.trans htu) hpγ)
        nlinarith [sq_nonneg (t - z.re), hmu.trans (mul_le_mul_of_nonneg_left h1 hα₁.le)]
      · have hup := Real.rpow_le_one (by positivity) (not_le.mp hu2).le (by positivity : 0 ≤ p)
        nlinarith [sq_nonneg (t - z.re),
          hmu.trans ((mul_le_mul_of_nonneg_left hup hα₁.le).trans_eq (mul_one _))]
    · have hmu := mul_le_mul_of_nonneg_right (min_le_right (α₁ / (2 : ℝ) ^ p) (1 / 8))
        (Real.rpow_nonneg (abs_nonneg z.re) p)
      have hdiff : |z.re| / 2 ≤ |t - z.re| := by
        have htri : |z.re| ≤ |z.re - t| + |t| := by simpa using abs_sub_le z.re t 0
        rw [abs_sub_comm] at htri; linarith
      have hsq : z.re ^ 2 / 4 ≤ (t - z.re) ^ 2 := by
        have h := sq_le_sq₀ (by positivity) (abs_nonneg (t - z.re)) |>.mpr hdiff
        rwa [div_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
      have htg : 0 ≤ α₁ * |t| ^ γ := mul_nonneg hα₁.le (Real.rpow_nonneg (abs_nonneg t) γ)
      by_cases hu1 : 1 ≤ |z.re|
      · have hup : |z.re| ^ p ≤ z.re ^ 2 := by
          rw [← sq_abs, ← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hu1 hp₂
        linarith [hmu.trans (mul_le_mul_of_nonneg_left hup (by positivity))]
      · have hup := Real.rpow_le_one (abs_nonneg z.re) (not_le.mp hu1).le (by positivity : 0 ≤ p)
        linarith [sq_nonneg (t - z.re),
          hmu.trans ((mul_le_mul_of_nonneg_left hup (by positivity)).trans_eq (mul_one _))]
  have hint1 := integrable_mul_shifted_gaussian
    (by have hcF := hF_diff.continuous; fun_prop : Continuous fun t : ℝ ↦
      ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))‖)
    z.re fun t ↦ ⟨norm_nonneg _, hstrip t s Set.right_mem_uIcc⟩
  have hint2 : Integrable (fun t : ℝ ↦ M * Real.exp ((α₁ + 1 / 8) - μu * |z.re| ^ p) *
      Real.exp (-(1 / 2) * (t - z.re) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right z.re).const_mul _
  have hint_le : ∫ t : ℝ, ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))‖ *
        Real.exp (-(t - z.re) ^ 2) ≤
      M * Real.exp ((α₁ + 1 / 8) - μu * |z.re| ^ p) * Real.sqrt (2 * Real.pi) :=
    (integral_mono hint1 hint2 fun t ↦ (mul_le_mul_of_nonneg_right (hline t)
      (Real.exp_pos _).le).trans (by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hpoint t])) hM)).trans_eq
      (by rw [integral_const_mul, integral_sub_right_eq_self
        (fun t : ℝ ↦ Real.exp (-(1 / 2) * t ^ 2)) z.re, integral_gaussian]; congr 2; ring)
  refine (hshift.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans_eq ?_
  rw [show c0 * Real.exp (‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2) *
      (M * Real.exp ((α₁ + 1 / 8) - μu * |z.re| ^ p) * Real.sqrt (2 * Real.pi)) =
      c0 * Real.sqrt (2 * Real.pi) * M * (Real.exp (‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2) *
        Real.exp ((α₁ + 1 / 8) - μu * |z.re| ^ p)) by ring, ← Real.exp_add,
    show ‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2 + (α₁ + 1 / 8 - μu * |z.re| ^ p) =
      (α₁ + 1 / 8) + (‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2 - μu * |z.re| ^ p) by ring,
    Real.exp_add]; ring

private lemma exponent_conjugate_of_one_lt {γ : ℝ} (hγ : 1 < γ) :
    let p := 2 * hermiteEntireExponent γ
    1 < p ∧ p ≤ 2 ∧ p ≤ γ ∧ max γ (γ / (γ - 1)) = p / (p - 1) := by
  dsimp only
  rcases lt_trichotomy γ 2 with hlt | rfl | hgt
  · rw [hermiteEntireExponent_of_lt_two hlt, show 2 * (γ / 2) = γ by ring]
    exact ⟨hγ, hlt.le, le_rfl, max_eq_right ((le_div_iff₀ (by linarith)).mpr (by nlinarith))⟩
  · rw [hermiteEntireExponent_two]; norm_num
  · rw [hermiteEntireExponent_of_two_lt hgt]
    have hp : 2 * (γ / (2 * (γ - 1))) = γ / (γ - 1) := by field_simp [show γ - 1 ≠ 0 by linarith]
    rw [hp]
    have hp1 : 1 < γ / (γ - 1) := (one_lt_div (by linarith)).mpr (by linarith)
    have hp2 : γ / (γ - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    refine ⟨hp1, hp2, hp2.trans hgt.le, ?_⟩
    rw [max_eq_left (hp2.trans hgt.le)]
    field_simp [show γ - 1 ≠ 0 by linarith, show γ / (γ - 1) - 1 ≠ 0 by linarith]; ring

private lemma rpow_norm_complex_le {p : ℝ} (hp : 0 < p) (z : ℂ) :
    ‖z‖ ^ p ≤ (2 : ℝ) ^ p * (|z.re| ^ p + |z.im| ^ p) := by
  have h1 : ‖z‖ ≤ 2 * max |z.re| |z.im| := (Complex.norm_le_abs_re_add_abs_im z).trans
    (by linarith [le_max_left |z.re| |z.im|, le_max_right |z.re| |z.im|])
  refine (Real.rpow_le_rpow (norm_nonneg z) h1 hp.le).trans ?_
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_cases |z.re| |z.im| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
  · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  · exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)

private lemma sqrt2_mul_add_I (x y : ℝ) :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sqrt 2 * x : ℝ) : ℂ) + ((Real.sqrt 2 * y : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

private lemma bargmann_growth_gamma_one {F : ℂ → ℂ} {f : ℝ → ℝ} {c α β : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β)
    (hF : HasEntireHermiteGrowth F c α β 1) (hf_real : ∀ x : ℝ, F x = f x) :
    let g : ℝ → ℂ := fun x ↦ ((Real.sqrt (Real.sqrt 2) * f (Real.sqrt 2 * x) : ℝ) : ℂ)
    ∃ C₁ > 0, ∃ μ > 0, ∀ z : ℂ,
      ‖Complex.bargmannIntegral g z‖ ≤ C₁ * Real.exp (‖z‖ ^ 2 / 2 - μ * ‖z‖) := by
  obtain ⟨hF_diff, hF_strip⟩ := hasEntireHermiteGrowth_one_iff.mp hF
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let c0' := Real.sqrt (Real.sqrt 2) * (2 / Real.pi) ^ ((1 : ℝ) / 4) * Real.sqrt (2 * Real.pi)
  let α₁ := α * Real.sqrt 2; let β₁ := β / Real.sqrt 2
  have hα₁ : 0 < α₁ := by positivity
  have hβ₁ : 0 < β₁ := by positivity
  let μu := min (α₁ / (2 : ℝ) ^ (1 : ℝ)) (1 / 8); let μ := min μu (2 * β₁)
  have hμ : 0 < μ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨c0' * Real.exp (α₁ + 1 / 8) * c * Real.exp (β₁ ^ 2), by positivity, μ, hμ, fun z ↦ ?_⟩
  let s := if 0 ≤ z.im then β₁ else -β₁
  have hs_abs : |s| = β₁ := by dsimp only [s]; split_ifs <;> simp [abs_of_pos hβ₁]
  have hsv : s * z.im = β₁ * |z.im| := by
    dsimp only [s]; split_ifs with hv; · rw [abs_of_nonneg hv]
    · push Not at hv; rw [abs_of_neg hv]; ring
  have hstrip : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 s,
      ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤ c := fun t y hy ↦ by
    rw [sqrt2_mul_add_I]
    have hyβ : |Real.sqrt 2 * y| ≤ β := by
      rw [abs_mul, abs_of_pos hs2]
      exact (mul_le_mul_of_nonneg_left ((uIcc_abs_le hy).trans_eq hs_abs) hs2.le).trans_eq
        (mul_div_cancel₀ β hs2.ne')
    exact (hF_strip _ _ hyβ).trans (mul_le_of_le_one_right hc.le
      (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (Real.sqrt 2 * t)])))
  have hline : ∀ t : ℝ, ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))‖ ≤
      c * Real.exp (-α₁ * |t| ^ (1 : ℝ)) := fun t ↦ by
    rw [sqrt2_mul_add_I]
    refine (hF_strip _ _ (by
      rw [abs_mul, abs_of_pos hs2, hs_abs, mul_div_cancel₀ β hs2.ne'])).trans_eq
      (by rw [abs_mul, abs_of_pos hs2, Real.rpow_one]; congr 2; dsimp only [α₁]; ring)
  refine (bargmann_contour_gaussian_step hF_diff hf_real z s hc.le hα₁ le_rfl
    le_rfl one_le_two le_rfl hstrip hline).trans ?_
  rw [mul_assoc (c0' * Real.exp (α₁ + 1 / 8) * c), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have htri := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) hμ.le
  rw [mul_add] at htri
  have h1 := mul_le_mul_of_nonneg_right (min_le_left μu (2 * β₁)) (abs_nonneg z.re)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right μu (2 * β₁)) (abs_nonneg z.im)
  dsimp only [μ, μu] at htri h1 h2 ⊢; simp only [Real.rpow_one] at htri h1 h2 ⊢
  rw [show s ^ 2 = β₁ ^ 2 by rw [← sq_abs, hs_abs],
    show 2 * s * z.im = 2 * (s * z.im) by ring, hsv]; linarith

private lemma bargmann_growth_gamma_gt_one {F : ℂ → ℂ} {f : ℝ → ℝ} {c α β γ : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 < γ)
    (hF : HasEntireHermiteGrowth F c α β γ) (hf_real : ∀ x : ℝ, F x = f x) :
    let g : ℝ → ℂ := fun x ↦ ((Real.sqrt (Real.sqrt 2) * f (Real.sqrt 2 * x) : ℝ) : ℂ)
    ∃ C₁ > 0, ∃ μ > 0, ∀ z : ℂ,
      ‖Complex.bargmannIntegral g z‖ ≤
        C₁ * Real.exp (‖z‖ ^ 2 / 2 - μ * ‖z‖ ^ (2 * hermiteEntireExponent γ)) := by
  have hF_diff := hF.1; have hF_all := hF.2; rw [ite_eq_right (ne_of_gt hγ)] at hF_all
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let c0' := Real.sqrt (Real.sqrt 2) * (2 / Real.pi) ^ ((1 : ℝ) / 4) * Real.sqrt (2 * Real.pi)
  let p := 2 * hermiteEntireExponent γ
  obtain ⟨hp_gt1, hp_le2, hp_leγ, hq_eq⟩ := exponent_conjugate_of_one_lt hγ
  let q := max γ (γ / (γ - 1))
  have hq_pos : 0 < q := (show q = p / (p - 1) from hq_eq) ▸
    div_pos (zero_lt_one.trans hp_gt1) (by linarith)
  let α₁ := α * (Real.sqrt 2) ^ γ; let β₁ := β * (Real.sqrt 2) ^ q
  have hα₁ : 0 < α₁ := by positivity
  have hβ₁ : 0 < β₁ := by positivity
  let ε := min (1 / 2) ((1 / (2 * β₁)) ^ (p - 1))
  have hε : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let μu := min (α₁ / (2 : ℝ) ^ p) (1 / 8); let μ₀ := min μu ε; let μ := μ₀ / (2 : ℝ) ^ p
  have hμ₀ : 0 < μ₀ := lt_min (lt_min (by positivity) (by positivity)) hε
  refine ⟨c0' * Real.exp (α₁ + 1 / 8) * c * Real.exp (ε ^ 2), by positivity, μ, by positivity,
    fun z ↦ ?_⟩
  change ‖Complex.bargmannIntegral _ z‖ ≤ _ * Real.exp (‖z‖ ^ 2 / 2 - μ * ‖z‖ ^ p)
  let s := (if 0 ≤ z.im then 1 else -1) * ε * |z.im| ^ (p - 1)
  have hs_abs : |s| = ε * |z.im| ^ (p - 1) := by
    dsimp only [s]; rw [abs_mul, abs_mul, abs_of_pos hε,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; split_ifs <;> simp
  have hsv : s * z.im = ε * |z.im| ^ p := by
    have hmul : |z.im| ^ (p - 1) * |z.im| = |z.im| ^ p := by
      rcases eq_or_lt_of_le (abs_nonneg z.im) with hv0 | hv_pos
      · rw [← hv0, mul_zero, Real.zero_rpow (by linarith)]
      · calc |z.im| ^ (p - 1) * |z.im| = |z.im| ^ (p - 1) * |z.im| ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = |z.im| ^ p := by rw [← Real.rpow_add hv_pos]; congr 1; ring
    have hsign : (if 0 ≤ z.im then (1 : ℝ) else -1) * z.im = |z.im| := by
      split_ifs with hv; · rw [one_mul, abs_of_nonneg hv]
      · push Not at hv; rw [neg_one_mul, abs_of_neg hv]
    calc s * z.im = ε * (|z.im| ^ (p - 1) * ((if 0 ≤ z.im then 1 else -1) * z.im)) := by
          dsimp only [s]; ring
      _ = ε * |z.im| ^ p := by rw [hsign, hmul]
  let M := c * Real.exp (β₁ * |s| ^ q)
  have hstrip : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 s,
      ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M := fun t y hy ↦ by
    rw [sqrt2_mul_add_I]
    refine (hF_all _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le)
    have h1 : β * |Real.sqrt 2 * y| ^ q ≤ β₁ * |s| ^ q := by
      calc β * |Real.sqrt 2 * y| ^ q = β₁ * |y| ^ q := by
            rw [abs_mul, abs_of_pos hs2, Real.mul_rpow hs2.le (abs_nonneg y)]; dsimp only [β₁]; ring
        _ ≤ β₁ * |s| ^ q := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg y) (uIcc_abs_le hy) hq_pos.le) (by positivity)
    linarith [mul_nonneg hα.le (Real.rpow_nonneg (abs_nonneg (Real.sqrt 2 * t)) γ)]
  have hline : ∀ t : ℝ, ‖F (((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) + (s : ℂ) * Complex.I))‖ ≤
      M * Real.exp (-α₁ * |t| ^ γ) := fun t ↦ by
    rw [sqrt2_mul_add_I]; refine (hF_all _ _).trans_eq ?_
    have ht1 : α * |Real.sqrt 2 * t| ^ γ = α₁ * |t| ^ γ := by
      rw [abs_mul, abs_of_pos hs2, Real.mul_rpow hs2.le (abs_nonneg t)]; dsimp only [α₁]; ring
    have hs1 : β * |Real.sqrt 2 * s| ^ q = β₁ * |s| ^ q := by
      rw [abs_mul, abs_of_pos hs2, Real.mul_rpow hs2.le (abs_nonneg s)]; dsimp only [β₁]; ring
    dsimp only [M, q] at hs1 ⊢; rw [neg_mul α, ht1, hs1, Real.exp_add, neg_mul α₁]; ring
  have hstep := bargmann_contour_gaussian_step hF_diff hf_real z s (by positivity) hα₁ hγ.le
    hp_gt1.le hp_le2 hp_leγ hstrip hline
  have hs_exp : -2 * s * z.im + s ^ 2 + β₁ * |s| ^ q ≤ ε ^ 2 - ε * |z.im| ^ p := by
    have hsq_term : s ^ 2 ≤ ε ^ 2 + (ε / 2) * |z.im| ^ p := by
      rw [← sq_abs, hs_abs, mul_pow, ← Real.rpow_natCast (|z.im| ^ (p - 1)) 2,
        ← Real.rpow_mul (abs_nonneg z.im), Nat.cast_ofNat]
      have hε2 : ε ^ 2 ≤ ε / 2 := by nlinarith [min_le_left (1 / 2) ((1 / (2 * β₁)) ^ (p - 1))]
      by_cases hv1 : 1 ≤ |z.im|
      · exact (mul_le_mul hε2 (Real.rpow_le_rpow_of_exponent_le hv1 (by linarith))
          (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · exact (mul_le_of_le_one_right (sq_nonneg _)
          (Real.rpow_le_one (abs_nonneg _) (not_le.mp hv1).le (by linarith))).trans
          (le_add_of_nonneg_right (by positivity))
    have hβ_term : β₁ * |s| ^ q ≤ (ε / 2) * |z.im| ^ p := by
      rw [hs_abs, show q = p / (p - 1) from hq_eq,
        Real.mul_rpow hε.le (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ p (by linarith)]
      have hε_q : β₁ * ε ^ (p / (p - 1)) ≤ ε / 2 := by
        rw [show p / (p - 1) = 1 + 1 / (p - 1) by field_simp [show p - 1 ≠ 0 by linarith]; ring,
          Real.rpow_add hε, Real.rpow_one]
        have hinv : ε ^ (1 / (p - 1)) ≤ 1 / (2 * β₁) :=
          (Real.rpow_le_rpow hε.le (min_le_right _ _) (by positivity)).trans_eq
            (by rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith),
              Real.rpow_one])
        calc β₁ * (ε * ε ^ (1 / (p - 1))) = ε * (β₁ * ε ^ (1 / (p - 1))) := by ring
          _ ≤ ε * (β₁ * (1 / (2 * β₁))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hβ₁.le) hε.le
          _ = ε / 2 := by field_simp [hβ₁.ne']
      exact mul_assoc β₁ _ _ ▸ mul_le_mul_of_nonneg_right hε_q (Real.rpow_nonneg (abs_nonneg _) _)
    linarith [show 2 * s * z.im = 2 * (s * z.im) by ring, hsv]
  refine hstep.trans ?_
  have hsum_μ : μ * ‖z‖ ^ p ≤ μ₀ * (|z.re| ^ p + |z.im| ^ p) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    dsimp only [μ]
    calc (μ₀ / (2 : ℝ) ^ p) * ‖z‖ ^ p
        ≤ (μ₀ / (2 : ℝ) ^ p) * ((2 : ℝ) ^ p * (|z.re| ^ p + |z.im| ^ p)) :=
          mul_le_mul_of_nonneg_left (rpow_norm_complex_le (by positivity) z) (by positivity)
      _ = μ₀ * (|z.re| ^ p + |z.im| ^ p) := by field_simp [h2pos.ne']
  have hre_le :=
    mul_le_mul_of_nonneg_right (min_le_left μu ε) (Real.rpow_nonneg (abs_nonneg z.re) p)
  have him_le :=
    mul_le_mul_of_nonneg_right (min_le_right μu ε) (Real.rpow_nonneg (abs_nonneg z.im) p)
  calc (c0' * Real.exp (α₁ + 1 / 8)) * M * Real.exp (‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2 -
        μu * |z.re| ^ p)
      = (c0' * Real.exp (α₁ + 1 / 8) * c) * (Real.exp (β₁ * |s| ^ q) *
          Real.exp (‖z‖ ^ 2 / 2 - 2 * s * z.im + s ^ 2 - μu * |z.re| ^ p)) := by
          dsimp only [M]; ring
    _ ≤ (c0' * Real.exp (α₁ + 1 / 8) * c) *
          (Real.exp (ε ^ 2) * Real.exp (‖z‖ ^ 2 / 2 - μ * ‖z‖ ^ p)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by ring

private lemma bargmann_growth_of_hasEntireHermiteGrowth {F : ℂ → ℂ} {f : ℝ → ℝ}
    {c α β γ : ℝ} (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (hF : HasEntireHermiteGrowth F c α β γ) (hf_real : ∀ x : ℝ, F x = f x) :
    let g : ℝ → ℂ := fun x ↦ ((Real.sqrt (Real.sqrt 2) * f (Real.sqrt 2 * x) : ℝ) : ℂ)
    ∃ C₁ > 0, ∃ μ > 0, ∀ z : ℂ,
      ‖Complex.bargmannIntegral g z‖ ≤
        C₁ * Real.exp (‖z‖ ^ 2 / 2 - μ * ‖z‖ ^ (2 * hermiteEntireExponent γ)) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt1
  · simpa only [hermiteEntireExponent_of_lt_two one_lt_two,
      show 2 * ((1 : ℝ) / 2) = 1 by ring, Real.rpow_one] using
      bargmann_growth_gamma_one hc hα hβ hF hf_real
  · exact bargmann_growth_gamma_gt_one hc hα hβ hγ_gt1 hF hf_real

/-- **Repaired exponential Hermite coefficient estimate for entire functions**: if `F : ℂ → ℂ`
satisfies `HasEntireHermiteGrowth F c α β γ` (`c, α, β > 0`, `1 ≤ γ`) and restricts to `f : ℝ → ℝ`
on `ℝ` (`hf : MemLp f 2 volume`), then there exist `c' > 0` and `ν > 0` such that
`|⟪hf.toLp f, h_n⟫_ℝ| ≤ c' * exp(-ν * n ^ hermiteEntireExponent γ)` for all `n : ℕ`. -/
theorem exists_hermite_coeff_bound_of_hasEntireHermiteGrowth {F : ℂ → ℂ} {f : ℝ → ℝ}
    {c α β γ : ℝ} (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (hF : HasEntireHermiteGrowth F c α β γ) (hf_real : ∀ x : ℝ, F x = f x)
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∃ c' > 0, ∃ ν > 0, ∀ n : ℕ,
      |⟪hf.toLp f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| ≤
        c' * Real.exp (-ν * (n : ℝ) ^ hermiteEntireExponent γ) := by
  obtain ⟨hg, hcoeff⟩ := hermite_coeff_eq_bargmann_iterDeriv hf
  obtain ⟨C₁, hC₁, μ, hμ, hgrowth⟩ :=
    bargmann_growth_of_hasEntireHermiteGrowth hc hα hβ hγ hF hf_real
  obtain ⟨c', hc', hbound⟩ := iterDeriv_div_sqrt_factorial_bound
    (Complex.differentiable_bargmannIntegral one_le_two hg) hC₁ hμ
    (hermiteEntireExponent_pos (zero_lt_one.trans_le hγ)) hgrowth
  exact ⟨c', hc', μ / 2, by positivity, fun n ↦ (hcoeff n).trans_le (hbound n)⟩

/-- **Repaired exponential `L²(ℝ)` truncation error bound for entire functions**: if `F : ℂ → ℂ`
satisfies `HasEntireHermiteGrowth F c α β γ` (`c, α, β > 0`, `1 ≤ γ`) and restricts to `f : ℝ → ℝ`
on `ℝ` (`hf : MemLp f 2 volume`), then there exist `c'' > 0` and `ν' > 0` such that
`‖hf.toLp f - hermiteProjCLM N (hf.toLp f)‖ ≤ c'' * exp(-ν' * N ^ hermiteEntireExponent γ)` for
all `N : ℕ`. -/
theorem exists_hermiteProj_error_bound_of_hasEntireHermiteGrowth {F : ℂ → ℂ} {f : ℝ → ℝ}
    {c α β γ : ℝ} (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (hF : HasEntireHermiteGrowth F c α β γ) (hf_real : ∀ x : ℝ, F x = f x)
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∃ c'' > 0, ∃ ν' > 0, ∀ N : ℕ, ‖hf.toLp f - hermiteProjCLM N (hf.toLp f)‖ ≤
      c'' * Real.exp (-ν' * (N : ℝ) ^ hermiteEntireExponent γ) := by
  obtain ⟨c', hc', ν, hν, hcoeff⟩ :=
    exists_hermite_coeff_bound_of_hasEntireHermiteGrowth hc hα hβ hγ hF hf_real hf
  let κ := hermiteEntireExponent γ
  have hκ : 0 < κ := hermiteEntireExponent_pos (zero_lt_one.trans_le hγ)
  have hsum : Summable fun k : ℕ ↦ Real.exp (-ν * (k : ℝ) ^ κ) := by
    simpa only [pow_zero, one_mul] using summable_nat_pow_mul_exp_neg_rpow 0 hν hκ
  let S := ∑' k : ℕ, Real.exp (-ν * (k : ℝ) ^ κ)
  have hS : 0 < S := (Real.exp_pos (-ν * ((0 : ℕ) : ℝ) ^ κ)).trans_le
    (hsum.le_tsum 0 fun k _ ↦ (Real.exp_pos _).le)
  refine ⟨c' * Real.sqrt S, by positivity, ν / 2, by positivity, fun N ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sub_hermiteProjCLM_sq_eq_tsum, mul_pow, mul_pow, Real.sq_sqrt hS.le, ← Real.exp_nat_mul]
  have htail : Summable fun k : ℕ ↦ ‖⟪hf.toLp f, TauCeti.hermiteFunctionLp ℝ (N + k)⟫_ℝ‖ ^ 2 := by
    simpa only [real_inner_comm (hf.toLp f), add_comm N] using
      (summable_nat_add_iff N).mpr (TauCeti.summable_norm_sq_inner_hermiteFunctionLp (hf.toLp f))
  calc ∑' k : ℕ, ‖⟪hf.toLp f, TauCeti.hermiteFunctionLp ℝ (N + k)⟫_ℝ‖ ^ 2
      ≤ ∑' k : ℕ, (c' ^ 2 * Real.exp (-ν * (N : ℝ) ^ κ)) * Real.exp (-ν * (k : ℝ) ^ κ) := by
        refine htail.tsum_le_tsum (fun k ↦ ?_) (hsum.mul_left _)
        rw [Real.norm_eq_abs]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoeff (N + k)) 2
        rw [mul_pow, ← Real.exp_nat_mul] at h1
        refine h1.trans ?_; rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg c')
        have hN_le : (N : ℝ) ^ κ ≤ ((N + k : ℕ) : ℝ) ^ κ :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast Nat.le_add_right N k) hκ.le
        have hk_le : (k : ℝ) ^ κ ≤ ((N + k : ℕ) : ℝ) ^ κ :=
          Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_add_left k N) hκ.le
        dsimp only [κ] at hN_le hk_le ⊢; simp only [Nat.cast_ofNat]; nlinarith
    _ = (c' ^ 2 * Real.exp (-ν * (N : ℝ) ^ κ)) * S := tsum_mul_left
    _ = c' ^ 2 * S * Real.exp ((2 : ℕ) * (-(ν / 2) * (N : ℝ) ^ κ)) := by
        rw [show Real.exp (-ν * (N : ℝ) ^ κ) = Real.exp ((2 : ℕ) * (-(ν / 2) * (N : ℝ) ^ κ)) by
          dsimp only [κ]; congr 1; push_cast; ring]; ring

/-! ### 3. Concrete Instantiations: Gaussian Mode (`γ = 2`) and Quartic Benchmark (`γ = 4`) -/

/-- Off-axis complex growth `HasEntireHermiteGrowth` for `TauCeti.hermiteFunction 0` at `γ = 2`. -/
theorem hasEntireHermiteGrowth_hermiteFunction_zero :
    HasEntireHermiteGrowth
      (fun z : ℂ ↦ Complex.exp (-(z ^ 2 / 2)) / ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ))
      (Real.sqrt (Real.sqrt Real.pi))⁻¹ (1 / 2) (1 / 2) 2 := by
  rw [hasEntireHermiteGrowth_two_iff]; refine ⟨by fun_prop, fun x y ↦ ?_⟩
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]
  simp only [sq, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring_nf; rfl

/-- Geometric (`κ = 1`) Hermite coefficient upper bound for `TauCeti.hermiteFunction 0`. -/
theorem exists_hermite_coeff_bound_hermiteFunction_zero :
    ∃ c' > 0, ∃ ν > 0, ∀ n : ℕ, |⟪(TauCeti.memLp_two_hermiteFunction 0).toLp
        (TauCeti.hermiteFunction 0), TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| ≤
      c' * Real.exp (-ν * (n : ℝ)) := by
  obtain ⟨c', hc', ν, hν, h⟩ := exists_hermite_coeff_bound_of_hasEntireHermiteGrowth
    (by positivity) (by norm_num) (by norm_num) one_le_two
    hasEntireHermiteGrowth_hermiteFunction_zero
    (fun x ↦ by rw [TauCeti.hermiteFunction_zero]; push_cast; rfl)
    (TauCeti.memLp_two_hermiteFunction 0)
  exact ⟨c', hc', ν, hν, fun n ↦ by simpa only [hermiteEntireExponent_two, Real.rpow_one] using h n⟩

/-- Geometric (`κ = 1`) Hermite projection error bound for `TauCeti.hermiteFunction 0`. -/
theorem exists_hermiteProj_error_bound_hermiteFunction_zero :
    ∃ c'' > 0, ∃ ν' > 0, ∀ N : ℕ,
      ‖(TauCeti.memLp_two_hermiteFunction 0).toLp (TauCeti.hermiteFunction 0) -
          hermiteProjCLM N
            ((TauCeti.memLp_two_hermiteFunction 0).toLp (TauCeti.hermiteFunction 0))‖ ≤
        c'' * Real.exp (-ν' * (N : ℝ)) := by
  obtain ⟨c'', hc'', ν', hν', h⟩ := exists_hermiteProj_error_bound_of_hasEntireHermiteGrowth
    (by positivity) (by norm_num) (by norm_num) one_le_two
    hasEntireHermiteGrowth_hermiteFunction_zero
    (fun x ↦ by rw [TauCeti.hermiteFunction_zero]; push_cast; rfl)
    (TauCeti.memLp_two_hermiteFunction 0)
  exact ⟨c'', hc'', ν', hν', fun N ↦ by
    simpa only [hermiteEntireExponent_two, Real.rpow_one] using h N⟩

/-- Off-axis complex growth `HasEntireHermiteGrowth` at `γ = 4` for the quartic benchmark
`z ↦ sin(z + 6 / 5) * exp(-(z ^ 4 / 2) + z ^ 2 / 2)`. -/
theorem hasEntireHermiteGrowth_quarticTarget :
    HasEntireHermiteGrowth
      (fun z : ℂ ↦ Complex.sin (z + 6 / 5) * Complex.exp (-(z ^ 4 / 2) + z ^ 2 / 2))
      (Real.exp 1) (1 / 4) 18 4 := by
  rw [hasEntireHermiteGrowth_of_two_lt_iff (by norm_num : (2 : ℝ) < 4)]
  refine ⟨by fun_prop, fun x y ↦ ?_⟩
  let z := (x : ℂ) + (y : ℂ) * Complex.I
  have hzim : (z + 6 / 5).im = y := by
    dsimp only [z]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.div_ofNat_im, Complex.im_ofNat]; ring
  have hsin : ‖Complex.sin (z + 6 / 5)‖ ≤ Real.exp |y| := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have h1 : ‖Complex.exp (-(z + 6 / 5) * Complex.I)‖ ≤ Real.exp |y| := by
      rw [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, hzim, neg_neg]
      exact Real.exp_le_exp.mpr (le_abs_self y)
    have h2 : ‖Complex.exp ((z + 6 / 5) * Complex.I)‖ ≤ Real.exp |y| := by
      rw [Complex.norm_exp, Complex.mul_I_re, hzim]; exact Real.exp_le_exp.mpr (neg_le_abs y)
    exact (div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add h1 h2)) zero_le_two).trans_eq (by ring)
  have hexp_re : (-(z ^ 4 / 2) + z ^ 2 / 2).re =
      -(x ^ 4 / 2) + 3 * x ^ 2 * y ^ 2 - y ^ 4 / 2 + x ^ 2 / 2 - y ^ 2 / 2 := by
    have hz2 : z ^ 2 = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) + ((2 * x * y : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; linear_combination (y : ℂ) ^ 2 * Complex.I_sq
    have hz4 : z ^ 4 = (((x ^ 2 - y ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2 : ℝ) : ℂ) +
        ((4 * x * y * (x ^ 2 - y ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hz2]
      push_cast; linear_combination (2 * (x : ℂ) * (y : ℂ)) ^ 2 * Complex.I_sq
    rw [hz2, hz4]; simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [norm_mul, Complex.norm_exp, hexp_re]
  have hpow4 (u : ℝ) : |u| ^ (4 : ℝ) = u ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  calc ‖Complex.sin (z + 6 / 5)‖ *
          Real.exp (-(x ^ 4 / 2) + 3 * x ^ 2 * y ^ 2 - y ^ 4 / 2 + x ^ 2 / 2 - y ^ 2 / 2)
      ≤ Real.exp |y| *
          Real.exp (-(x ^ 4 / 2) + 3 * x ^ 2 * y ^ 2 - y ^ 4 / 2 + x ^ 2 / 2 - y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le
    _ = Real.exp (|y| - x ^ 4 / 2 + 3 * x ^ 2 * y ^ 2 - y ^ 4 / 2 + x ^ 2 / 2 - y ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (1 + (-(1 / 4) * x ^ 4 + 18 * y ^ 4)) := Real.exp_le_exp.mpr <| by
        nlinarith [sq_nonneg (|y| - 1), sq_nonneg (x ^ 2 - 12 * y ^ 2), sq_nonneg (x ^ 2 - 2),
          sq_abs y, sq_nonneg (y ^ 2)]
    _ = Real.exp 1 * Real.exp (-(1 / 4) * |x| ^ (4 : ℝ) + 18 * |y| ^ (4 : ℝ)) := by
        rw [Real.exp_add, hpow4 x, hpow4 y]

/-- `L²(ℝ)` membership for the quartic benchmark
`x ↦ Real.sin (x + 6 / 5) * Real.exp (-(x ^ 4 / 2) + x ^ 2 / 2)`. -/
theorem memLp_quarticTarget :
    MemLp (fun x : ℝ ↦ Real.sin (x + 6 / 5) * Real.exp (-(x ^ 4 / 2) + x ^ 2 / 2))
      2 (volume : Measure ℝ) :=
  memLp_of_hasEntireHermiteGrowth (Real.exp_pos 1) (by norm_num) (by norm_num) (by norm_num)
    hasEntireHermiteGrowth_quarticTarget fun x ↦ by push_cast; rfl

/-- Stretched-exponential (`κ = 2 / 3`) Hermite coefficient bound for the quartic benchmark
`x ↦ Real.sin (x + 6 / 5) * Real.exp (-(x ^ 4 / 2) + x ^ 2 / 2)` (`γ = 4`). -/
theorem exists_hermite_coeff_bound_quarticTarget : ∃ c' > 0, ∃ ν > 0, ∀ n : ℕ,
    |⟪memLp_quarticTarget.toLp
          (fun x : ℝ ↦ Real.sin (x + 6 / 5) * Real.exp (-(x ^ 4 / 2) + x ^ 2 / 2)),
        TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| ≤ c' * Real.exp (-ν * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨c', hc', ν, hν, h⟩ := exists_hermite_coeff_bound_of_hasEntireHermiteGrowth
    (Real.exp_pos 1) (by norm_num) (by norm_num) (by norm_num)
    hasEntireHermiteGrowth_quarticTarget (fun x ↦ by push_cast; rfl) memLp_quarticTarget
  exact ⟨c', hc', ν, hν, fun n ↦ by
    simpa only [hermiteEntireExponent_of_two_lt (by norm_num : (2 : ℝ) < 4),
      show (4 : ℝ) / (2 * (4 - 1)) = 2 / 3 by norm_num] using h n⟩

/-- Stretched-exponential (`κ = 2 / 3`) `L²(ℝ)` Hermite truncation error bound for the quartic
benchmark `x ↦ Real.sin (x + 6 / 5) * Real.exp (-(x ^ 4 / 2) + x ^ 2 / 2)` (`γ = 4`). -/
theorem exists_hermiteProj_error_bound_quarticTarget : ∃ c'' > 0, ∃ ν' > 0, ∀ N : ℕ,
    ‖memLp_quarticTarget.toLp
          (fun x : ℝ ↦ Real.sin (x + 6 / 5) * Real.exp (-(x ^ 4 / 2) + x ^ 2 / 2)) -
        hermiteProjCLM N (memLp_quarticTarget.toLp
          (fun x : ℝ ↦ Real.sin (x + 6 / 5) * Real.exp (-(x ^ 4 / 2) + x ^ 2 / 2)))‖ ≤
      c'' * Real.exp (-ν' * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨c'', hc'', ν', hν', h⟩ := exists_hermiteProj_error_bound_of_hasEntireHermiteGrowth
    (Real.exp_pos 1) (by norm_num) (by norm_num) (by norm_num)
    hasEntireHermiteGrowth_quarticTarget (fun x ↦ by push_cast; rfl) memLp_quarticTarget
  exact ⟨c'', hc'', ν', hν', fun N ↦ by
    simpa only [hermiteEntireExponent_of_two_lt (by norm_num : (2 : ℝ) < 4),
      show (4 : ℝ) / (2 * (4 - 1)) = 2 / 3 by norm_num] using h N⟩

end Papers.arxiv_2604_16975
