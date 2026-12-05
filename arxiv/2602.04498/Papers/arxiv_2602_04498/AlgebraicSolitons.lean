module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren
   Wang, S. Y. Lou, "Painleve solitons of AKNS system and irrational algebraic solitons of NLS
   equations", arXiv:2602.04498 (v3), https://arxiv.org/abs/2602.04498. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04498.PainleveIVSolitons
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irrational and Rational Algebraic Solitons of the NLS Equation

This module formalizes the four explicit algebraic soliton families of Section 3.2 of Man Jia,
Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and S. Y. Lou, *Painlevé solitons of AKNS system and
irrational algebraic solitons of NLS equations* (`arXiv:2602.04498v3`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2602.04498».pPIV`, `pPIV_isSignedNLSSolutionAt`, `pPIV_isNLSSolutionAt`,
  `pPIV_isAKNSSolutionAt`, `eq_pPIV_b_neg_one_nls_counterexample`: first irrational algebraic
  soliton (`pPIV`) and verification of its signed NLS (`q = b p^*`) and `b = ±1` AKNS solutions.
- `Papers.«arxiv-2602.04498».p1PIV`, `p1PIV_isSignedNLSSolutionAt`, `p1PIV_isNLSSolutionAt`,
  `p1PIV_isAKNSSolutionAt`, `eq_p1PIV_literal_counterexample`: second irrational algebraic soliton
  (`p1PIV`) with the repaired `1 / 3` denominator factor, `b = ±1` AKNS corollary, and
  counterexample to the literal formula.
- `Papers.«arxiv-2602.04498».p2PIV`, `p2PIV_isSignedNLSSolutionAt`, `p2PIV_isNLSSolutionAt`,
  `p2PIV_isAKNSSolutionAt`, `eq_p2PIV_literal_counterexample`: third irrational algebraic soliton
  (`p2PIV`) with the two repaired typographical factors (`-i` and `x`), `b = ±1` AKNS corollary,
  and counterexample to the literal formula.
- `Papers.«arxiv-2602.04498».ratp`, `ratp_isSignedNLSSolutionAt`, `ratp_isNLSSolutionAt`,
  `ratp_isAKNSSolutionAt`, `ratp_eq_pivP`, `eq_ratp_b_neg_one_nls_counterexample`: rational
  algebraic soliton (`ratp`) verified for all real `(x, t)` off its polar locus, `b = ±1` AKNS
  corollary, bridge to the Case 2 `pivP` ansatz, and `b = -1` signed-NLS counterexample.

## Source correspondence
- `b = ±1` AKNS remark (`NLSE.tex:189`): `pPIV_isAKNSSolutionAt`, `p1PIV_isAKNSSolutionAt`,
  `p2PIV_isAKNSSolutionAt`, `ratp_isAKNSSolutionAt`.
- `pPIV` (`NLSE.tex:236-239`): `pPIV`, `pPIV_isSignedNLSSolutionAt`, `pPIV_isNLSSolutionAt`,
  `pPIV_isAKNSSolutionAt`, `eq_pPIV_b_neg_one_nls_counterexample`.
- `p1PIV` (`NLSE.tex:250-253`): `p1PIV`, `p1PIV_isSignedNLSSolutionAt`, `p1PIV_isNLSSolutionAt`,
  `p1PIV_isAKNSSolutionAt`, `eq_p1PIV_literal_counterexample`.
- `p2PIV` (`NLSE.tex:255-258`): `p2PIV`, `p2PIV_isSignedNLSSolutionAt`, `p2PIV_isNLSSolutionAt`,
  `p2PIV_isAKNSSolutionAt`, `eq_p2PIV_literal_counterexample`.
- `F₂` (`ratF`)–`ratp` (`NLSE.tex:269-275`): `ratp`, `ratp_isSignedNLSSolutionAt`,
  `ratp_isNLSSolutionAt`, `ratp_isAKNSSolutionAt`, `ratp_eq_pivP`,
  `eq_ratp_b_neg_one_nls_counterexample`.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex

/-! ### Common Calculus and Algebraic Helpers -/

private theorem hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt

private theorem hasDerivAt_ofReal_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
  convert (hasDerivAt_ofReal x).pow n using 1; ring

private theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun r ↦ (f r : ℂ)) (f' : ℂ) x := by
  simpa only [Function.comp_def, Complex.real_smul, mul_one] using
    (hasDerivAt_ofReal (f x)).scomp x hf

private theorem hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ (Real.sqrt r : ℂ)⁻¹)
      (((-1 : ℂ) / 2) * (Real.sqrt t : ℂ)⁻¹ / (t : ℂ)) t := by
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hsq : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r : ℂ)) (1 / (2 * (Real.sqrt t : ℂ))) t := by
    convert hasDerivAt_ofReal_comp (Real.hasDerivAt_sqrt ht.ne') using 1; push_cast; rfl
  convert hsq.inv hst using 1; rw [← hst_sq]; field_simp [hst]

private theorem hasDerivAt_ofReal_rpow {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ ((r ^ p : ℝ) : ℂ)) ((p : ℂ) * ((t ^ p : ℝ) : ℂ) / (t : ℂ)) t := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  convert hasDerivAt_ofReal_comp (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')) using 1
  rw [Real.rpow_sub ht, Real.rpow_one]; push_cast; field_simp [ht0]

private theorem rpow_add_one_of_pos {p r : ℝ} (hr : 0 < r) :
    ((r ^ (p + 1) : ℝ) : ℂ) = (r : ℂ) * ((r ^ p : ℝ) : ℂ) := by
  rw [Real.rpow_add hr, Real.rpow_one, mul_comm]; push_cast; rfl

private theorem div_sub_one_div_add_one {u v : ℂ} (hv : v ≠ 0) (huv : u + v ≠ 0) :
    (u / v - 1) / (u / v + 1) = (u - v) / (u + v) := by
  rw [div_sub_one hv, div_add_one hv]; field_simp [hv, huv]

private theorem pivPhase_zero (b y r : ℝ) : pivPhase b 0 y r = 1 := by
  rw [pivPhase_def]; simp

private theorem sb_mul_conj_eq_one {b : ℝ} {sb : ℂ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) :
    sb * starRingEnd ℂ sb = 1 := by
  rcases sq_eq_one_iff.mp hb with rfl | rfl
  · rw [Complex.ofReal_one] at hsb; rcases sq_eq_one_iff.mp hsb with rfl | rfl <;> simp
  · rw [Complex.ofReal_neg, Complex.ofReal_one] at hsb
    rcases mul_eq_zero.mp (by linear_combination hsb - Complex.I_sq : (sb - I) * (sb + I) = 0)
      with h | h
    · rw [sub_eq_zero.mp h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp

private theorem sb_ne_zero {b : ℝ} {sb : ℂ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) : sb ≠ 0 :=
  left_ne_zero_of_mul_eq_one (sb_mul_conj_eq_one hb hsb)

private theorem ofReal_rpow_ne_zero {p r : ℝ} (hr : 0 < r) : ((r ^ p : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.rpow_pos_of_pos hr p).ne'

private theorem exp_I_mul_ofReal_unit (θ : ℝ) :
    Complex.exp (I * (θ : ℂ)) * starRingEnd ℂ (Complex.exp (I * (θ : ℂ))) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
    show I * (θ : ℂ) + -I * (θ : ℂ) = 0 by ring, Complex.exp_zero]

private theorem mul_conj_eq_one_of_mul {z w : ℂ} (hz : z * starRingEnd ℂ z = 1)
    (hw : w * starRingEnd ℂ w = 1) : (z * w) * starRingEnd ℂ (z * w) = 1 := by
  rw [map_mul]; linear_combination (w * starRingEnd ℂ w) * hz + hw

private theorem hm_conj_of_sb {b : ℝ} {sb m : ℂ} {A : ℝ} (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ))
    (hm : m = 2 * (A : ℂ) ^ 2 * sb) : m * starRingEnd ℂ m = 4 * (A : ℂ) ^ 4 := by
  rw [hm]; simp only [map_mul, map_pow, map_ofNat, Complex.conj_ofReal]
  calc 2 * (A : ℂ) ^ 2 * sb * (2 * (A : ℂ) ^ 2 * starRingEnd ℂ sb)
      = 4 * (A : ℂ) ^ 4 * (sb * starRingEnd ℂ sb) := by ring
    _ = 4 * (A : ℂ) ^ 4 := by rw [sb_mul_conj_eq_one hb hsb, mul_one]

private theorem pivEta_zero_parts {b x t : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    pivEta b 0 x t ≠ 0 ∧ (pivEta b 0 x t : ℂ) ≠ 0 ∧ (Real.sqrt t : ℂ) ≠ 0 ∧
      (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) ∧ (x : ℂ) = (pivEta b 0 x t : ℂ) * (Real.sqrt t : ℂ) := by
  have hη_def : pivEta b 0 x t = x / Real.sqrt t := by rw [pivEta_def]; ring
  have hsr : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hηR : pivEta b 0 x t ≠ 0 := by rw [hη_def]; exact div_ne_zero hx (Real.sqrt_pos.mpr ht).ne'
  refine ⟨hηR, by exact_mod_cast hηR, hsr, by exact_mod_cast Real.sq_sqrt ht.le, ?_⟩
  rw [hη_def]; push_cast; field_simp [hsr]

private theorem isSignedNLSSolutionAt_congr {b s : ℝ} {p p' : ℝ → ℝ → ℂ} {x t : ℝ}
    (hp : IsSignedNLSSolutionAt b s p x t)
    (hx : (fun y ↦ p y t) =ᶠ[nhds x] (fun y ↦ p' y t))
    (ht : (fun r ↦ p x r) =ᶠ[nhds t] (fun r ↦ p' x r)) :
    IsSignedNLSSolutionAt b s p' x t :=
  hp.congr_of_eventuallyEq hx ht <| by
    filter_upwards [hx.eventually_nhds] with y hy
    rw [dx_def, dx_def]; exact Filter.EventuallyEq.deriv_eq hy

private theorem not_isNLSSolutionAt_of_isSignedNLSSolutionAt_neg {b x t : ℝ} {p : ℝ → ℝ → ℂ}
    (hneg : IsSignedNLSSolutionAt b (-1) p x t) (hp0 : p x t ≠ 0) :
    ¬ IsNLSSolutionAt b p x t := by
  intro hpos
  rw [isSignedNLSSolutionAt_def] at hneg; rw [isNLSSolutionAt_def,
    isSignedNLSSolutionAt_def] at hpos
  rcases hneg with ⟨pt₁, -, pxx₁, -, hpxx₁, hpt₁, heq₁⟩
  rcases hpos with ⟨pt₂, -, pxx₂, -, hpxx₂, hpt₂, heq₂⟩
  rcases hpt₁.unique hpt₂ with rfl; rcases hpxx₁.unique hpxx₂ with rfl
  have hdiff : 2 * I * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t = 0 := by
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at heq₁ heq₂; linear_combination heq₁ - heq₂
  have hn0 : ((‖p x t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hp0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hn0) hp0 hdiff

private theorem not_isNLSSolutionAt_three_mul {b x t : ℝ} {p : ℝ → ℝ → ℂ}
    (hp : IsNLSSolutionAt b p x t) (hp0 : p x t ≠ 0) :
    ¬ IsNLSSolutionAt b (fun y r ↦ (3 : ℂ) * p y r) x t := by
  intro h3; rw [isNLSSolutionAt_def, isSignedNLSSolutionAt_def] at hp h3
  rcases hp with ⟨pt, -, pxx, -, hpxx, hpt, heq⟩
  rcases h3 with ⟨pt₃, -, pxx₃, -, hpxx₃, hpt₃, heq₃⟩
  have hdx3 : (fun y ↦ dx (fun z r ↦ (3 : ℂ) * p z r) y t) = (fun y ↦ (3 : ℂ) * dx p y t) := by
    funext y; simp only [dx_def, deriv_const_mul_field']
  rw [hpt₃.unique (hpt.const_mul 3), hpxx₃.unique (by rw [hdx3]; exact hpxx.const_mul 3),
    show ((‖(3 : ℂ) * p x t‖ ^ 2 : ℝ) : ℂ) = 9 * ((‖p x t‖ ^ 2 : ℝ) : ℂ) by
      rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]; push_cast; ring] at heq₃
  have hdiff : 24 * I * ((‖p x t‖ ^ 2 : ℝ) : ℂ) * p x t = 0 := by
    simp only [Complex.ofReal_one] at heq heq₃; linear_combination 3 * heq - heq₃
  have hn0 : ((‖p x t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hp0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hn0) hp0 hdiff

private theorem hasDerivAt_ofReal_mul_continuousAt_zero {q : ℝ → ℂ} (hq : ContinuousAt q 0) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) * q y) (q 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heq : (fun t : ℝ ↦ t⁻¹ • (((0 + t : ℝ) : ℂ) * q (0 + t) - ((0 : ℝ) : ℂ) * q 0)) =ᶠ[
      nhdsWithin 0 {0}ᶜ] q := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    simp only [zero_add, Complex.ofReal_zero, zero_mul, sub_zero, Complex.real_smul,
      Complex.ofReal_inv]
    rw [← mul_assoc, inv_mul_cancel₀ hyC, one_mul]
  exact (hq.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

private theorem contDiffAt_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y ↦ (f y : ℂ)) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt (x := f x)).comp x hf

private theorem contDiffAt_fstC (q : ℝ × ℝ) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) q :=
  contDiffAt_ofReal contDiffAt_fst

private theorem contDiffAt_sndC (q : ℝ × ℝ) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) q :=
  contDiffAt_ofReal contDiffAt_snd

private theorem contDiffAt_snd_rpowC {p : ℝ} (x₀ : ℝ) {t₀ : ℝ} (ht : 0 < t₀) :
    ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ ((r.2 ^ p : ℝ) : ℂ)) (x₀, t₀) :=
  contDiffAt_ofReal (contDiffAt_snd.rpow_const_of_ne ht.ne')

private theorem contDiffAt_divC {f g : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f q) (hg : ContDiffAt ℝ 2 g q) (hg0 : g q ≠ 0) :
    ContDiffAt ℝ 2 (fun r ↦ f r / g r) q := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.fun_inv hg0)

private theorem isSignedNLSSolutionAt_of_contDiffAt_punctured
    {b s : ℝ} {p : ℝ → ℝ → ℂ} {x₀ t₀ : ℝ}
    (hc : ContDiffAt ℝ 2 (Function.uncurry p) (x₀, t₀))
    (hp : ∀ᶠ y in nhdsWithin x₀ {x₀}ᶜ, IsSignedNLSSolutionAt b s p y t₀) :
    IsSignedNLSSolutionAt b s p x₀ t₀ := by
  have hx_cd : ContDiffAt ℝ 2 (fun y ↦ p y t₀) x₀ :=
    hc.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hpx₀ : HasDerivAt (fun y ↦ p y t₀) (dx p x₀ t₀) x₀ := by
    rw [dx_def]; exact (hx_cd.differentiableAt (by simp)).hasDerivAt
  have hdx_cd : ContDiffAt ℝ 1 (fun y ↦ dx p y t₀) x₀ := by
    rw [show (fun y ↦ dx p y t₀) = deriv (fun y ↦ p y t₀) from funext fun y ↦ dx_def p y t₀]
    exact hx_cd.derivWithin (by norm_num)
  have hpxx₀ : HasDerivAt (fun y ↦ dx p y t₀) (deriv (fun y ↦ dx p y t₀) x₀) x₀ :=
    (hdx_cd.differentiableAt (by simp)).hasDerivAt
  have hcont_pxx : ContinuousAt (fun y ↦ deriv (fun z ↦ dx p z t₀) y) x₀ :=
    (hdx_cd.derivWithin (m := 0) (by norm_num)).continuousAt
  have hc1 : ContDiffAt ℝ 1 (Function.uncurry p) (x₀, t₀) := hc.of_le (by norm_num)
  have hpt_cont : ContinuousAt (fun y : ℝ ↦ (y, t₀)) x₀ := continuousAt_id.prodMk continuousAt_const
  have hdiff_y : ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (Function.uncurry p) (y, t₀) :=
    hpt_cont.tendsto.eventually
      ((hc1.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp))
  have hpt_y : ∀ y, DifferentiableAt ℝ (Function.uncurry p) (y, t₀) →
      HasDerivAt (fun r ↦ p y r) (fderiv ℝ (Function.uncurry p) (y, t₀) (0, 1)) t₀ := fun y hy ↦
    hy.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ y).prodMk (hasDerivAt_id t₀))
  have hcont_pt : ContinuousAt (fun y ↦ fderiv ℝ (Function.uncurry p) (y, t₀) (0, 1)) x₀ :=
    ((hc1.continuousAt_fderiv (by simp)).comp (f := fun y : ℝ ↦ (y, t₀)) hpt_cont).clm_apply
      continuousAt_const
  let F : ℝ → ℂ := fun y ↦ deriv (fun r ↦ p y r) t₀ +
    (1 / 2 : ℂ) * (b : ℂ) * I * deriv (fun z ↦ dx p z t₀) y -
    I * (s : ℂ) * ((‖p y t₀‖ ^ 2 : ℝ) : ℂ) * p y t₀
  have htend_pt : Filter.Tendsto (fun y ↦ deriv (fun r ↦ p y r) t₀)
      (nhdsWithin x₀ {x₀}ᶜ) (nhds (fderiv ℝ (Function.uncurry p) (x₀, t₀) (0, 1))) := by
    refine (hcont_pt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hdiff_y] with y hy; exact (hpt_y y hy).deriv.symm
  have hcont_nl : ContinuousAt (fun y ↦ I * (s : ℂ) * ((‖p y t₀‖ ^ 2 : ℝ) : ℂ) * p y t₀) x₀ :=
    (continuousAt_const.mul (Complex.ofRealCLM.continuous.continuousAt.comp
      (hx_cd.continuousAt.norm.pow 2))).mul hx_cd.continuousAt
  have htend_lhs : Filter.Tendsto F (nhdsWithin x₀ {x₀}ᶜ)
      (nhds (fderiv ℝ (Function.uncurry p) (x₀, t₀) (0, 1) +
        (1 / 2 : ℂ) * (b : ℂ) * I * deriv (fun z ↦ dx p z t₀) x₀ -
        I * (s : ℂ) * ((‖p x₀ t₀‖ ^ 2 : ℝ) : ℂ) * p x₀ t₀)) :=
    (htend_pt.add (tendsto_const_nhds.mul (hcont_pxx.tendsto.mono_left nhdsWithin_le_nhds))).sub
      (hcont_nl.tendsto.mono_left nhdsWithin_le_nhds)
  have hev_zero : F =ᶠ[nhdsWithin x₀ {x₀}ᶜ] fun _ ↦ 0 := by
    filter_upwards [hp] with y hy; rw [isSignedNLSSolutionAt_def] at hy
    rcases hy with ⟨_, _, _, -, hpxx, hpt, heq⟩; rwa [← hpt.deriv, ← hpxx.deriv] at heq
  have : Filter.NeBot (nhdsWithin x₀ {x₀}ᶜ) := NormedField.nhdsNE_neBot x₀
  rw [isSignedNLSSolutionAt_def]
  exact ⟨_, _, _, hpx₀, hpxx₀, hpt_y x₀ hdiff_y.self_of_nhds,
    tendsto_nhds_unique_of_eventuallyEq htend_lhs tendsto_const_nhds hev_zero⟩

private theorem eventually_ne_zero_nhdsNE (x₀ : ℝ) : ∀ᶠ y in nhdsWithin x₀ {x₀}ᶜ, y ≠ 0 := by
  by_cases h : x₀ = 0
  · subst h; exact self_mem_nhdsWithin
  · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds

private theorem eventually_add_ne_zero_nhdsNE (x₀ c : ℝ) :
    ∀ᶠ y in nhdsWithin x₀ {x₀}ᶜ, y + c ≠ 0 := by
  by_cases h : x₀ + c = 0
  · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x₀) h0; exact hy (by linarith)
  · exact ((continuous_id.add continuous_const).continuousAt.eventually_ne h).filter_mono
      nhdsWithin_le_nhds

private theorem eventually_p2_beta_ne_zero_nhdsNE {x₀ t₀ : ℝ} (ht : 0 < t₀) :
    ∀ᶠ y in nhdsWithin x₀ {x₀}ᶜ, 567 * t₀ ^ 4 - 126 * t₀ ^ 2 * y ^ 4 - y ^ 8 ≠ 0 := by
  by_cases hβ : 567 * t₀ ^ 4 - 126 * t₀ ^ 2 * x₀ ^ 4 - x₀ ^ 8 = 0
  · have hx0 : x₀ ≠ 0 := fun h0 ↦ by subst h0; linarith [pow_pos ht 4]
    have hneg : ∀ᶠ y in nhds x₀, y ≠ -x₀ := eventually_ne_nhds (fun h ↦ hx0 (by linarith))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hneg] with y hy hyn hy0
    have hfac : (y - x₀) * (y + x₀) * (y ^ 2 + x₀ ^ 2) * (126 * t₀ ^ 2 + y ^ 4 + x₀ ^ 4) = 0 := by
      linear_combination hβ - hy0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hy)
      (fun h ↦ hyn (eq_neg_of_add_eq_zero_left h))) (by positivity : (0 : ℝ) < y ^ 2 + x₀ ^ 2).ne')
      (by positivity : (0 : ℝ) < 126 * t₀ ^ 2 + y ^ 4 + x₀ ^ 4).ne' hfac
  · exact ((by fun_prop : Continuous fun y : ℝ ↦
      567 * t₀ ^ 4 - 126 * t₀ ^ 2 * y ^ 4 - y ^ 8).continuousAt.eventually_ne hβ).filter_mono
      nhdsWithin_le_nhds

/-! ### Section 1: First Irrational Algebraic Soliton (`pPIV`) -/

/-- First irrational algebraic soliton `p` arising from the seed `F₁(η) = 6 / η`, `A = 1 / 12`,
`φ₀ = -1`. -/
noncomputable def pPIV (b a lam varphi₀ : ℝ) (m : ℂ) (x t : ℝ) : ℂ :=
  let t13 : ℂ := ((t ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  let t43 : ℂ := ((t ^ (4 / 3 : ℝ) : ℝ) : ℂ)
  let num : ℂ := I * (3 * I * (b : ℂ) * (a : ℂ) * (t : ℂ) - 2 * (b : ℂ) * (lam : ℂ) * t43 -
    4 * (a : ℂ) * (b : ℂ) * (lam : ℂ) * (x : ℂ) * (t : ℂ) -
    4 * (a : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ) ^ 2 - t13 * (x : ℂ) - (a : ℂ) * (x : ℂ) ^ 2)
  let den : ℂ := 216 * m * (t : ℂ) *
    ((a : ℂ) * (x : ℂ) + 2 * (b : ℂ) * (a : ℂ) * (lam : ℂ) * (t : ℂ) + t13)
  let ph : ℂ := Complex.exp (I / (3 * (t : ℂ)) *
    (2 * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ) ^ 2 - (b : ℂ) * (x : ℂ) ^ 2 +
      2 * (lam : ℂ) * (x : ℂ) * (t : ℂ) + 6 * (varphi₀ : ℂ) * (t : ℂ)))
  num / den * ph

theorem pPIV_def (b a lam varphi₀ : ℝ) (m : ℂ) (x t : ℝ) :
    pPIV b a lam varphi₀ m x t =
      (I * (3 * I * (b : ℂ) * (a : ℂ) * (t : ℂ) -
          2 * (b : ℂ) * (lam : ℂ) * ((t ^ (4 / 3 : ℝ) : ℝ) : ℂ) -
          4 * (a : ℂ) * (b : ℂ) * (lam : ℂ) * (x : ℂ) * (t : ℂ) -
          4 * (a : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ) ^ 2 -
          ((t ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (x : ℂ) - (a : ℂ) * (x : ℂ) ^ 2)) /
        (216 * m * (t : ℂ) *
          ((a : ℂ) * (x : ℂ) + 2 * (b : ℂ) * (a : ℂ) * (lam : ℂ) * (t : ℂ) +
            ((t ^ (1 / 3 : ℝ) : ℝ) : ℂ))) *
        Complex.exp (I / (3 * (t : ℂ)) *
          (2 * (b : ℂ) * (lam : ℂ) ^ 2 * (t : ℂ) ^ 2 - (b : ℂ) * (x : ℂ) ^ 2 +
            2 * (lam : ℂ) * (x : ℂ) * (t : ℂ) + 6 * (varphi₀ : ℂ) * (t : ℂ))) := by rfl

private theorem pPIV_eq_pivP {b a lam varphi₀ y r : ℝ} {m : ℂ}
    (hb : b ^ 2 = 1) (hr : 0 < r) (hm0 : m ≠ 0) (hη : y + 2 * b * lam * r ≠ 0)
    (hden : a * y + 2 * b * a * lam * r + r ^ (1 / 3 : ℝ) ≠ 0) :
    pivP b lam ((1 / 12 : ℝ) : ℂ) m (fun η ↦ 6 / (η : ℂ)) (fun η ↦ -6 / (η : ℂ) ^ 2)
      (fun η ↦ Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) ^ 2 + 2 * I * (varphi₀ : ℂ)))
      (fun s ↦ (Real.sqrt s : ℂ)⁻¹)
      (fun z s ↦ (a : ℂ) * ((z : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (s : ℂ)) *
        ((s ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) y r = pPIV b a lam varphi₀ m y r := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hsr : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hsr_sq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  have hηC : (y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ) ≠ 0 := by exact_mod_cast hη
  have hr13 : ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_rpow_ne_zero hr
  have hrm13 : ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [Real.rpow_neg hr.le, Complex.ofReal_inv]
  have hr43 : ((r ^ (4 / 3 : ℝ) : ℝ) : ℂ) = (r : ℂ) * ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    simpa only [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] using rpow_add_one_of_pos (p := 1 / 3) hr
  have hdenC' : (a : ℂ) * ((y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)) +
      ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    convert (by exact_mod_cast hden : (a : ℂ) * (y : ℂ) + 2 * (b : ℂ) * (a : ℂ) * (lam : ℂ) *
      (r : ℂ) + ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0) using 1; ring
  have hratio : ((a : ℂ) * ((y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)) *
        ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) - 1) / ((a : ℂ) * ((y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) *
        (r : ℂ)) * ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) + 1) =
      ((a : ℂ) * ((y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)) - ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)) /
      ((a : ℂ) * ((y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)) +
        ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)) := by
    rw [hrm13, ← div_eq_mul_inv]; exact div_sub_one_div_add_one hr13 hdenC'
  have hexp : pivPhase b lam y r *
      Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (pivEta b lam y r : ℂ) ^ 2 +
        2 * I * (varphi₀ : ℂ)) = Complex.exp (I / (3 * (r : ℂ)) *
        (2 * (b : ℂ) * (lam : ℂ) ^ 2 * (r : ℂ) ^ 2 - (b : ℂ) * (y : ℂ) ^ 2 +
          2 * (lam : ℂ) * (y : ℂ) * (r : ℂ) + 6 * (varphi₀ : ℂ) * (r : ℂ))) := by
    rw [pivPhase_def, pivEta_def, ← Complex.exp_add]; congr 1
    push_cast; field_simp [hsr, hr0]; rw [hsr_sq]
    rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;> (rw [hb1]; ring)
  rw [pivP_def, pPIV_def, hexp, hratio, pivEta_def, hr43]; congr 1; push_cast
  rw [show (a : ℂ) * (y : ℂ) + 2 * (b : ℂ) * (a : ℂ) * (lam : ℂ) * (r : ℂ) +
      ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) = (a : ℂ) * ((y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)) +
        ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) by ring]
  set E := (y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)
  set D := (a : ℂ) * E + ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  field_simp [hm0, hr0, hsr, hηC, hdenC']; dsimp only [D, E]; rw [← hsr_sq]
  rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;> (rw [hb1]; ring_nf; simp only [Complex.I_sq]; ring)

private theorem pPIV_isSignedNLSSolutionAt_aux {b a lam varphi₀ x t : ℝ} {sb m : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (hm : m = sb / 72) (ht : 0 < t)
    (hη : x + 2 * b * lam * t ≠ 0) (hden : a * x + 2 * b * a * lam * t + t ^ (1 / 3 : ℝ) ≠ 0) :
    IsSignedNLSSolutionAt b b (pPIV b a lam varphi₀ m) x t := by
  let F₁ : ℝ → ℂ := fun η ↦ 6 / (η : ℂ); let F₂ : ℝ → ℂ := fun η ↦ -6 / (η : ℂ) ^ 2
  let E : ℝ → ℂ := fun η ↦
    Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) ^ 2 + 2 * I * (varphi₀ : ℂ))
  let U : ℝ → ℝ → ℂ := fun y r ↦
    (a : ℂ) * ((y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)) * ((r ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  have hm0 : m ≠ 0 := by rw [hm]; exact div_ne_zero (sb_ne_zero hb hsb) (by norm_num)
  have hm_conj : m * starRingEnd ℂ m = 4 * ((1 / 12 : ℝ) : ℂ) ^ 4 :=
    hm_conj_of_sb (A := 1 / 12) hb hsb (by rw [hm]; push_cast; ring)
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hstR : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hst : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast hstR
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hη0_real : pivEta b lam x t ≠ 0 := by rw [pivEta_def]; exact div_ne_zero hη hstR
  have hη0 : (pivEta b lam x t : ℂ) ≠ 0 := by exact_mod_cast hη0_real
  have hF₁0 : F₁ (pivEta b lam x t) ≠ 0 := div_ne_zero (by norm_num) hη0
  have ht13 : ((t ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_rpow_ne_zero ht
  have hdenC : (a : ℂ) * (x : ℂ) + 2 * (b : ℂ) * (a : ℂ) * (lam : ℂ) * (t : ℂ) +
      ((t ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden
  have hU0 : U x t + 1 ≠ 0 := by
    dsimp only [U]; rw [Real.rpow_neg ht.le, Complex.ofReal_inv, ← div_eq_mul_inv, div_add_one ht13]
    exact div_ne_zero (by convert hdenC using 1; ring) ht13
  have hE_unit : E (pivEta b lam x t) * starRingEnd ℂ (E (pivEta b lam x t)) = 1 := by
    rw [show E (pivEta b lam x t) = Complex.exp (I *
      ((-(1 / 3 : ℝ) * b * pivEta b lam x t ^ 2 + 2 * varphi₀ : ℝ) : ℂ)) by
      dsimp only [E]; congr 1; push_cast; ring]
    exact exp_I_mul_ofReal_unit _
  have hne_η : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), (η : ℂ) ≠ 0 :=
    (eventually_ne_nhds hη0_real).mono fun _ h ↦ by exact_mod_cast h
  have hF₁ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t), HasDerivAt F₁ (F₂ η) η := by
    filter_upwards [hne_η] with η hη'
    convert ((hasDerivAt_ofReal η).inv hη').const_mul 6 using 1
    · funext s; simp only [F₁, div_eq_mul_inv, Pi.inv_apply]
    · dsimp only [F₂]; field_simp [hη']
  have hF₂ : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt F₂ (pivF3 (b : ℂ) ((1 / 12 : ℝ) : ℂ) (-1) F₁ F₂ η) η := by
    filter_upwards [hne_η] with η hη'
    convert ((hasDerivAt_ofReal_pow 2 η).inv (pow_ne_zero 2 hη')).const_mul (-6) using 1
    · funext s; simp only [F₂, div_eq_mul_inv, Pi.inv_apply]
    · rw [pivF3_def]; dsimp only [F₁, F₂]; push_cast; field_simp [hη']; ring_nf
      rw [Complex.I_sq]; ring
  have hE : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt E (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (F₁ η)⁻¹) * E η) η := by
    filter_upwards [hne_η] with η hη'
    convert (((hasDerivAt_ofReal_pow 2 η).const_mul (-(1 / 3 : ℂ) * I * (b : ℂ))).add_const
      (2 * I * (varphi₀ : ℂ))).cexp using 1; dsimp only [E, F₁]; field_simp [hη']; ring
  have hUx : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ U z t)
      (2 * ((1 / 12 : ℝ) : ℂ) * F₁ (pivEta b lam y t) / (Real.sqrt t : ℂ) * U y t) y := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually_ne hη] with y hy
    have hyC : (y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (t : ℂ) ≠ 0 := by exact_mod_cast hy
    have hd : HasDerivAt (fun z : ℝ ↦ U z t) ((a : ℂ) * ((t ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) y := by
      convert ((((hasDerivAt_ofReal y).add_const (2 * (b : ℂ) * (lam : ℂ) * (t : ℂ))).const_mul
        (a : ℂ)).mul_const ((t ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) using 1; ring
    convert hd using 1; rw [pivEta_def]; dsimp only [F₁, U]; push_cast
    set E := (y : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (t : ℂ); field_simp [hyC, hst]; ring
  have hUt : HasDerivAt (fun r ↦ U x r) (2 * ((1 / 12 : ℝ) : ℂ) * ((t : ℂ)⁻¹ +
      F₁ (pivEta b lam x t) * ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) -
        (pivEta b lam x t : ℂ)) / (2 * (t : ℂ)))) * U x t) t := by
    have hηC : (x : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (t : ℂ) ≠ 0 := by exact_mod_cast hη
    have hlin : HasDerivAt (fun r : ℝ ↦ (a : ℂ) * ((x : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (r : ℂ)))
        (2 * (a : ℂ) * (b : ℂ) * (lam : ℂ)) t := by
      convert ((((hasDerivAt_ofReal t).const_mul (2 * (b : ℂ) * (lam : ℂ))).const_add
        (x : ℂ)).const_mul (a : ℂ)) using 1; ring
    convert hlin.mul (hasDerivAt_ofReal_rpow (p := -(1 / 3 : ℝ)) ht) using 1
    rw [pivEta_def]; dsimp only [F₁, U]; push_cast
    set E := (x : ℂ) + 2 * (b : ℂ) * (lam : ℂ) * (t : ℂ)
    field_simp [ht0, hst, hηC]; dsimp only [E]; rw [hst_sq]; ring
  have hpiv := pivSoliton_isSignedNLSSolutionAt (A := 1 / 12) hb ht (by norm_num) hm_conj
    hF₁0 hU0 (by dsimp only [F₁]; simp [map_ofNat]) (by dsimp only [F₂]; simp [map_ofNat])
    (by dsimp only [U]; simp [map_ofNat]) hE_unit rfl hF₁ hF₂ hE hUx hUt (hasDerivAt_inv_sqrt ht)
  refine isSignedNLSSolutionAt_congr hpiv ?_ ?_
  · filter_upwards [(by fun_prop : Continuous fun y : ℝ ↦ y + 2 * b * lam * t
        ).continuousAt.eventually_ne hη, (by fun_prop : Continuous fun y : ℝ ↦ a * y +
        2 * b * a * lam * t + t ^ (1 / 3 : ℝ)).continuousAt.eventually_ne hden] with y hy1 hy2
    exact pPIV_eq_pivP hb ht hm0 hy1 hy2
  · filter_upwards [eventually_gt_nhds ht,
      (by fun_prop : Continuous fun r : ℝ ↦ x + 2 * b * lam * r).continuousAt.eventually_ne hη,
      ((by fun_prop : Continuous fun r : ℝ ↦ a * x + 2 * b * a * lam * r).add
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num)))).continuousAt.eventually_ne
        hden] with r hr1 hr2 hr3
    exact pPIV_eq_pivP hb hr1 hm0 hr2 hr3

private theorem pPIV_contDiffAt_gen {b a lam varphi₀ : ℝ} {m : ℂ} {q : ℝ × ℝ}
    {x t t13 t43 : ℝ × ℝ → ℂ} (hx : ContDiffAt ℝ 2 x q) (ht : ContDiffAt ℝ 2 t q)
    (ht13 : ContDiffAt ℝ 2 t13 q) (ht43 : ContDiffAt ℝ 2 t43 q) (ht0 : t q ≠ 0)
    (hden0 : 216 * m * t q * ((a : ℂ) * x q + 2 * (b : ℂ) * (a : ℂ) * (lam : ℂ) * t q +
      t13 q) ≠ 0) :
    ContDiffAt ℝ 2 (fun r ↦ (I * (3 * I * (b : ℂ) * (a : ℂ) * t r -
        2 * (b : ℂ) * (lam : ℂ) * t43 r - 4 * (a : ℂ) * (b : ℂ) * (lam : ℂ) * x r * t r -
        4 * (a : ℂ) * (lam : ℂ) ^ 2 * t r ^ 2 - t13 r * x r - (a : ℂ) * x r ^ 2)) /
      (216 * m * t r * ((a : ℂ) * x r + 2 * (b : ℂ) * (a : ℂ) * (lam : ℂ) * t r + t13 r)) *
      Complex.exp (I / (3 * t r) * (2 * (b : ℂ) * (lam : ℂ) ^ 2 * t r ^ 2 - (b : ℂ) * x r ^ 2 +
        2 * (lam : ℂ) * x r * t r + 6 * (varphi₀ : ℂ) * t r))) q :=
  (contDiffAt_divC (by fun_prop) (by fun_prop) hden0).mul
    ((contDiffAt_divC contDiffAt_const (by fun_prop) (mul_ne_zero (by norm_num) ht0)).mul
      (by fun_prop)).cexp

private theorem pPIV_contDiffAt {b a lam varphi₀ x₀ t₀ : ℝ} {m : ℂ}
    (hm0 : m ≠ 0) (ht : 0 < t₀) (hden : a * x₀ + 2 * b * a * lam * t₀ + t₀ ^ (1 / 3 : ℝ) ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (pPIV b a lam varphi₀ m)) (x₀, t₀) :=
  pPIV_contDiffAt_gen (contDiffAt_fstC _) (contDiffAt_sndC _) (contDiffAt_snd_rpowC x₀ ht)
    (contDiffAt_snd_rpowC x₀ ht) (by exact_mod_cast ht.ne') (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hm0) (by exact_mod_cast ht.ne')) (by exact_mod_cast hden))

/-- For `b = ±1`, `sb² = b`, and `m = sb / 72`, `pPIV` solves the signed NLS equation
`p_t + (1/2) b i p_{xx} - i b |p|^2 p = 0` (`q = b p^*`) for `t > 0` away from its denominator
locus. -/
theorem pPIV_isSignedNLSSolutionAt {b a lam varphi₀ x t : ℝ} {sb m : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (hm : m = sb / 72) (ht : 0 < t)
    (hden : a * x + 2 * b * a * lam * t + t ^ (1 / 3 : ℝ) ≠ 0) :
    IsSignedNLSSolutionAt b b (pPIV b a lam varphi₀ m) x t := by
  have hm0 : m ≠ 0 := by rw [hm]; exact div_ne_zero (sb_ne_zero hb hsb) (by norm_num)
  refine isSignedNLSSolutionAt_of_contDiffAt_punctured (pPIV_contDiffAt hm0 ht hden) ?_
  filter_upwards [eventually_add_ne_zero_nhdsNE x (2 * b * lam * t), nhdsWithin_le_nhds
    ((by fun_prop : Continuous fun y : ℝ ↦ a * y + 2 * b * a * lam * t +
      t ^ (1 / 3 : ℝ)).continuousAt.eventually_ne hden)] with y hy1 hy2
  exact pPIV_isSignedNLSSolutionAt_aux hb hsb hm ht hy1 hy2

/-- At `b = 1` and `m = 1 / 72`, `pPIV` solves the focusing NLS equation `IsNLSSolutionAt 1`. -/
theorem pPIV_isNLSSolutionAt {a lam varphi₀ x t : ℝ} (ht : 0 < t)
    (hden : a * x + 2 * a * lam * t + t ^ (1 / 3 : ℝ) ≠ 0) :
    IsNLSSolutionAt 1 (pPIV 1 a lam varphi₀ (1 / 72)) x t := by
  rw [isNLSSolutionAt_def]
  exact pPIV_isSignedNLSSolutionAt (sb := 1) (by norm_num) (by norm_num) (by norm_num) ht
    (by simpa only [mul_one] using hden)

/-- For `b = ±1`, `sb² = b`, and `m = sb / 72`, `(pPIV, b · pPIV^*)` solves the AKNS system
`IsAKNSSolutionAt b` for `t > 0` away from its denominator locus. -/
theorem pPIV_isAKNSSolutionAt {b a lam varphi₀ x t : ℝ} {sb m : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (hm : m = sb / 72) (ht : 0 < t)
    (hden : a * x + 2 * b * a * lam * t + t ^ (1 / 3 : ℝ) ≠ 0) :
    IsAKNSSolutionAt (b : ℂ) (pPIV b a lam varphi₀ m)
      (fun y r ↦ (b : ℂ) * starRingEnd ℂ (pPIV b a lam varphi₀ m y r)) x t :=
  (isAKNSSolutionAt_scale_conj_iff_isSignedNLSSolutionAt b b _ x t).mpr
    (pPIV_isSignedNLSSolutionAt hb hsb hm ht hden)

/-- At `b = -1` and `m = i / 72`, `pPIV` solves the defocusing signed NLS equation (`q = -p^*`)
at `(x, t) = (1, 1)` and does not satisfy the focusing `q = p^*` NLS equation `IsNLSSolutionAt (-1)`
claimed alongside `pPIV`. -/
theorem eq_pPIV_b_neg_one_nls_counterexample :
    IsSignedNLSSolutionAt (-1) (-1) (pPIV (-1) 1 0 0 (I / 72)) 1 1 ∧
    ¬ IsNLSSolutionAt (-1) (pPIV (-1) 1 0 0 (I / 72)) 1 1 := by
  have hsol : IsSignedNLSSolutionAt (-1) (-1) (pPIV (-1) 1 0 0 (I / 72)) 1 1 :=
    pPIV_isSignedNLSSolutionAt (sb := I) (by norm_num) (by simp) rfl (by norm_num) (by norm_num)
  refine ⟨hsol, not_isNLSSolutionAt_of_isSignedNLSSolutionAt_neg hsol ?_⟩
  rw [pPIV_def]; simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
    Real.one_rpow]
  have hnum : I * (3 * I * (-1 : ℂ) * 1 * 1 - 2 * (-1) * 0 * 1 - 4 * 1 * (-1) * 0 * 1 * 1 -
      4 * 1 * 0 ^ 2 * 1 ^ 2 - 1 * 1 - 1 * 1 ^ 2) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hden : 216 * (I / 72) * (1 : ℂ) * (1 * 1 + 2 * (-1) * 1 * 0 * 1 + 1) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him
  exact mul_ne_zero (div_ne_zero hnum hden) (Complex.exp_ne_zero _)

/-! ### Section 2: Second Irrational Algebraic Soliton (`p1PIV`) -/

/-- Second irrational algebraic soliton `p1PIV` with the repaired `1 / 3` denominator factor,
arising from the rational seed `F₁(η) = 6 (η⁴ + 9) / (η (η⁴ + 45))`, `A = 5 / 12`, `φ₀ = -1`. -/
noncomputable def p1PIV (b : ℝ) (sb : ℂ) (a varphi₀ : ℝ) (x t : ℝ) : ℂ :=
  let D : ℂ := (a : ℂ) * (x : ℂ) * ((x : ℂ) ^ 4 + 45 * (t : ℂ) ^ 2) +
    45 * ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ)
  let phaseRat : ℂ := (3 * (t : ℂ) + I * (b : ℂ) * (x : ℂ) ^ 2) /
    (3 * (t : ℂ) - I * (b : ℂ) * (x : ℂ) ^ 2)
  let br : ℂ := I * (x : ℂ) * (9 * (t : ℂ) ^ 2 - (x : ℂ) ^ 4) * D -
    9 * (b : ℂ) * (a : ℂ) * (t : ℂ) * ((x : ℂ) ^ 8 + 135 * (t : ℂ) ^ 4) +
    270 * (b : ℂ) * (x : ℂ) ^ 3 * ((t ^ (8 / 3 : ℝ) : ℝ) : ℂ)
  let ph : ℂ := Complex.exp (-(I / (3 * (t : ℂ))) *
    ((b : ℂ) * (x : ℂ) ^ 2 + 6 * (varphi₀ : ℂ) * (t : ℂ)))
  ((b : ℂ) * sb * phaseRat) / (3 * (t : ℂ) * ((x : ℂ) ^ 4 + 9 * (t : ℂ) ^ 2) * D) * br * ph

theorem p1PIV_def (b : ℝ) (sb : ℂ) (a varphi₀ : ℝ) (x t : ℝ) :
    p1PIV b sb a varphi₀ x t =
      ((b : ℂ) * sb * ((3 * (t : ℂ) + I * (b : ℂ) * (x : ℂ) ^ 2) /
          (3 * (t : ℂ) - I * (b : ℂ) * (x : ℂ) ^ 2))) /
        (3 * (t : ℂ) * ((x : ℂ) ^ 4 + 9 * (t : ℂ) ^ 2) *
          ((a : ℂ) * (x : ℂ) * ((x : ℂ) ^ 4 + 45 * (t : ℂ) ^ 2) +
            45 * ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ))) *
        (I * (x : ℂ) * (9 * (t : ℂ) ^ 2 - (x : ℂ) ^ 4) *
            ((a : ℂ) * (x : ℂ) * ((x : ℂ) ^ 4 + 45 * (t : ℂ) ^ 2) +
              45 * ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ)) -
          9 * (b : ℂ) * (a : ℂ) * (t : ℂ) * ((x : ℂ) ^ 8 + 135 * (t : ℂ) ^ 4) +
          270 * (b : ℂ) * (x : ℂ) ^ 3 * ((t ^ (8 / 3 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-(I / (3 * (t : ℂ))) *
          ((b : ℂ) * (x : ℂ) ^ 2 + 6 * (varphi₀ : ℂ) * (t : ℂ))) := by rfl

private noncomputable def p1F1 (η : ℝ) : ℂ :=
  6 * ((η : ℂ) ^ 4 + 9) / ((η : ℂ) * ((η : ℂ) ^ 4 + 45))

private noncomputable def p1F2 (η : ℝ) : ℂ :=
  6 * (-((η : ℂ) ^ 8) + 90 * (η : ℂ) ^ 4 - 405) / ((η : ℂ) ^ 2 * ((η : ℂ) ^ 4 + 45) ^ 2)

private noncomputable def p1E (b varphi₀ : ℝ) (η : ℝ) : ℂ :=
  ((3 + I * (b : ℂ) * (η : ℂ) ^ 2) / (3 - I * (b : ℂ) * (η : ℂ) ^ 2)) *
    Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) ^ 2 - 2 * I * (varphi₀ : ℂ))

private noncomputable def p1U (a : ℝ) (y r : ℝ) : ℂ :=
  (a : ℂ) * (y : ℂ) * ((y : ℂ) ^ 4 + 45 * (r : ℂ) ^ 2) / (45 * ((r ^ (5 / 3 : ℝ) : ℝ) : ℂ))

private theorem p1_poly_ne_zero (η : ℝ) :
    ((η : ℂ) ^ 4 + 9 ≠ 0) ∧ ((η : ℂ) ^ 4 + 45 ≠ 0) ∧
    (3 + I * (η : ℂ) ^ 2 ≠ 0) ∧ (3 - I * (η : ℂ) ^ 2 ≠ 0) := by
  have h9 : (η : ℂ) ^ 4 + 9 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < η ^ 4 + 9).ne'
  have h45 : (η : ℂ) ^ 4 + 45 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < η ^ 4 + 45).ne'
  have hp : 3 + I * (η : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [← Complex.ofReal_pow] at hre
  have hm : 3 - I * (η : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [← Complex.ofReal_pow] at hre
  exact ⟨h9, h45, hp, hm⟩

private theorem p1_three_pm_ne_zero {b : ℝ} (hb : b ^ 2 = 1) (η : ℝ) :
    3 + I * (b : ℂ) * (η : ℂ) ^ 2 ≠ 0 ∧ 3 - I * (b : ℂ) * (η : ℂ) ^ 2 ≠ 0 := by
  have hpm := p1_poly_ne_zero η
  rcases sq_eq_one_iff.mp hb with rfl | rfl
  · simpa only [Complex.ofReal_one, mul_one] using ⟨hpm.2.2.1, hpm.2.2.2⟩
  · exact ⟨by convert hpm.2.2.2 using 1; push_cast; ring,
      by convert hpm.2.2.1 using 1; push_cast; ring⟩

private theorem p1PIV_eq_pivP {b a varphi₀ y r : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (hr : 0 < r) (hy : y ≠ 0)
    (hD : a * y * (y ^ 4 + 45 * r ^ 2) + 45 * r ^ (5 / 3 : ℝ) ≠ 0) :
    pivP b 0 ((5 / 12 : ℝ) : ℂ) ((25 / 72 : ℂ) * sb) p1F1 p1F2 (p1E b varphi₀)
      (fun s ↦ (Real.sqrt s : ℂ)⁻¹) (p1U a) y r = p1PIV b sb a varphi₀ y r := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hsb0 : sb ≠ 0 := sb_ne_zero hb hsb
  rcases pivEta_zero_parts (b := b) hr hy with ⟨-, hη0, hsr, hsr_sq, hy_eq⟩
  have hr53 : ((r ^ (5 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_rpow_ne_zero hr
  have hr83 : ((r ^ (8 / 3 : ℝ) : ℝ) : ℂ) = (r : ℂ) * ((r ^ (5 / 3 : ℝ) : ℝ) : ℂ) := by
    simpa only [show (5 / 3 : ℝ) + 1 = 8 / 3 by norm_num] using rpow_add_one_of_pos (p := 5 / 3) hr
  have hpoly := p1_poly_ne_zero (pivEta b 0 y r)
  have hDC : (a : ℂ) * (y : ℂ) * ((y : ℂ) ^ 4 + 45 * (r : ℂ) ^ 2) +
      45 * ((r ^ (5 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  have h9r : (y : ℂ) ^ 4 + 9 * (r : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < y ^ 4 + 9 * r ^ 2).ne'
  have hratio : (p1U a y r - 1) / (p1U a y r + 1) =
      ((a : ℂ) * (y : ℂ) * ((y : ℂ) ^ 4 + 45 * (r : ℂ) ^ 2) - 45 * ((r ^ (5 / 3 : ℝ) : ℝ) : ℂ)) /
      ((a : ℂ) * (y : ℂ) * ((y : ℂ) ^ 4 + 45 * (r : ℂ) ^ 2) + 45 * ((r ^ (5 / 3 : ℝ) : ℝ) : ℂ)) :=
    div_sub_one_div_add_one (mul_ne_zero (by norm_num) hr53) hDC
  have hexp : Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (pivEta b 0 y r : ℂ) ^ 2 -
      2 * I * (varphi₀ : ℂ)) = Complex.exp (-(I / (3 * (r : ℂ))) *
        ((b : ℂ) * (y : ℂ) ^ 2 + 6 * (varphi₀ : ℂ) * (r : ℂ))) := by
    congr 1; rw [hy_eq, ← hsr_sq]; field_simp [hsr]; ring
  have hrat : (3 * (r : ℂ) + I * (b : ℂ) * (y : ℂ) ^ 2) /
      (3 * (r : ℂ) - I * (b : ℂ) * (y : ℂ) ^ 2) =
      (3 + I * (b : ℂ) * (pivEta b 0 y r : ℂ) ^ 2) /
        (3 - I * (b : ℂ) * (pivEta b 0 y r : ℂ) ^ 2) := by
    have hpm := p1_three_pm_ne_zero hb (pivEta b 0 y r)
    rw [hy_eq, ← hsr_sq]; field_simp [hsr, hpm.2]
  rw [pivP_def, p1PIV_def, pivPhase_zero, one_mul, p1E, hexp, hrat, hratio, hr83]
  rw [show ∀ c d e r' ph' : ℂ, (c * r') / d * e * ph' = (c / d * e) * (r' * ph') from
    fun _ _ _ _ _ ↦ by ring]
  congr 1; dsimp only [p1F1, p1F2]; rw [hy_eq, ← hsr_sq] at h9r hDC ⊢
  generalize (pivEta b 0 y r : ℂ) = η at hη0 hpoly h9r hDC ⊢
  generalize (Real.sqrt r : ℂ) = s at hsr h9r hDC ⊢
  generalize ((r ^ (5 / 3 : ℝ) : ℝ) : ℂ) = t53 at hDC ⊢
  set p9 := η ^ 4 + 9; set p45 := η ^ 4 + 45; set q9 := (η * s) ^ 4 + 9 * (s ^ 2) ^ 2
  set D := (a : ℂ) * (η * s) * ((η * s) ^ 4 + 45 * (s ^ 2) ^ 2) + 45 * t53
  have hp9 : p9 ≠ 0 := hpoly.1; have hp45 : p45 ≠ 0 := hpoly.2.1
  push_cast; field_simp [hsb0, hsr, hη0, hp9, hp45, h9r, hDC]; dsimp only [p9, p45, q9, D]
  rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;> (rw [hb1] at hsb ⊢; ring_nf; simp only [hsb]; ring)

private theorem p1PIV_isSignedNLSSolutionAt_aux {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t) (hx : x ≠ 0)
    (hD : a * x * (x ^ 4 + 45 * t ^ 2) + 45 * t ^ (5 / 3 : ℝ) ≠ 0) :
    IsSignedNLSSolutionAt b b (p1PIV b sb a varphi₀) x t := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hm_conj : ((25 / 72 : ℂ) * sb) * starRingEnd ℂ ((25 / 72 : ℂ) * sb) =
      4 * ((5 / 12 : ℝ) : ℂ) ^ 4 := hm_conj_of_sb (A := 5 / 12) hb hsb (by push_cast; ring)
  rcases pivEta_zero_parts (b := b) ht hx with ⟨hη0_real, hη0, hst, hst_sq, hx_eq⟩
  have hpoly0 := p1_poly_ne_zero (pivEta b 0 x t); have hpm0 :=
    p1_three_pm_ne_zero hb (pivEta b 0 x t)
  have hF₁0 : p1F1 (pivEta b 0 x t) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hpoly0.1) (mul_ne_zero hη0 hpoly0.2.1)
  have ht53 : ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_rpow_ne_zero ht
  have hU0 : p1U a x t + 1 ≠ 0 := by
    dsimp only [p1U]; rw [div_add_one (mul_ne_zero (by norm_num) ht53)]
    exact div_ne_zero (by exact_mod_cast hD) (mul_ne_zero (by norm_num) ht53)
  have hE_unit : p1E b varphi₀ (pivEta b 0 x t) *
      starRingEnd ℂ (p1E b varphi₀ (pivEta b 0 x t)) = 1 := by
    dsimp only [p1E]
    have hrat_unit : ((3 + I * (b : ℂ) * (pivEta b 0 x t : ℂ) ^ 2) /
        (3 - I * (b : ℂ) * (pivEta b 0 x t : ℂ) ^ 2)) * starRingEnd ℂ
        ((3 + I * (b : ℂ) * (pivEta b 0 x t : ℂ) ^ 2) /
          (3 - I * (b : ℂ) * (pivEta b 0 x t : ℂ) ^ 2)) = 1 := by
      simp only [map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      rw [div_mul_div_comm,
        div_eq_one_iff_eq (mul_ne_zero hpm0.2 (by convert hpm0.1 using 1; ring))]; ring
    rw [show Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (pivEta b 0 x t : ℂ) ^ 2 -
        2 * I * (varphi₀ : ℂ)) = Complex.exp (I *
        ((-(1 / 3 : ℝ) * b * pivEta b 0 x t ^ 2 - 2 * varphi₀ : ℝ) : ℂ)) by
      congr 1; push_cast; ring]
    exact mul_conj_eq_one_of_mul hrat_unit (exp_I_mul_ofReal_unit _)
  have hne_η : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t), (η : ℂ) ≠ 0 :=
    (eventually_ne_nhds hη0_real).mono fun _ h ↦ by exact_mod_cast h
  have hF₁ : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t), HasDerivAt p1F1 (p1F2 η) η := by
    filter_upwards [hne_η] with η hη'; have hp := p1_poly_ne_zero η
    have hn : HasDerivAt (fun s : ℝ ↦ 6 * ((s : ℂ) ^ 4 + 9)) (24 * (η : ℂ) ^ 3) η := by
      convert ((hasDerivAt_ofReal_pow 4 η).add_const 9).const_mul 6 using 1; ring
    have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ((s : ℂ) ^ 4 + 45)) (5 * (η : ℂ) ^ 4 + 45) η := by
      convert (hasDerivAt_ofReal η).mul ((hasDerivAt_ofReal_pow 4 η).add_const 45) using 1; ring
    convert hn.div hd (mul_ne_zero hη' hp.2.1) using 1; · funext s; rfl
    · dsimp only [p1F2]; set p45 := (η : ℂ) ^ 4 + 45; have hp45 : p45 ≠ 0 := hp.2.1
      field_simp [hη', hp45]; dsimp only [p45]; ring
  have hF₂ : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t),
      HasDerivAt p1F2 (pivF3 (b : ℂ) ((5 / 12 : ℝ) : ℂ) (-1) p1F1 p1F2 η) η := by
    filter_upwards [hne_η] with η hη'; have hp := p1_poly_ne_zero η
    have hn : HasDerivAt (fun s : ℝ ↦ 6 * (-((s : ℂ) ^ 8) + 90 * (s : ℂ) ^ 4 - 405))
        (6 * (-8 * (η : ℂ) ^ 7 + 360 * (η : ℂ) ^ 3)) η := by
      convert (((((hasDerivAt_ofReal_pow 8 η).neg).add ((hasDerivAt_ofReal_pow 4 η).const_mul
        90)).sub_const 405).const_mul 6) using 1; ring
    have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 * ((s : ℂ) ^ 4 + 45) ^ 2)
        (2 * (η : ℂ) * ((η : ℂ) ^ 4 + 45) * (5 * (η : ℂ) ^ 4 + 45)) η := by
      convert (hasDerivAt_ofReal_pow 2 η).mul (((hasDerivAt_ofReal_pow 4 η).add_const 45).pow 2)
        using 1; simp only [Pi.pow_apply]; ring
    convert hn.div hd (mul_ne_zero (pow_ne_zero 2 hη') (pow_ne_zero 2 hp.2.1)) using 1
    · funext s; rfl
    · rw [pivF3_def]; dsimp only [p1F1, p1F2]; push_cast
      set p9 := (η : ℂ) ^ 4 + 9; set p45 := (η : ℂ) ^ 4 + 45
      have hp9 : p9 ≠ 0 := hp.1; have hp45 : p45 ≠ 0 := hp.2.1
      field_simp [hη', hp9, hp45]; dsimp only [p9, p45]; ring_nf; rw [Complex.I_sq]; ring
  have hE : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t), HasDerivAt (p1E b varphi₀)
      (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (p1F1 η)⁻¹) * p1E b varphi₀ η) η := by
    filter_upwards [hne_η] with η hη'
    have hp := p1_poly_ne_zero η; have hpm := p1_three_pm_ne_zero hb η
    have hnum : HasDerivAt (fun s : ℝ ↦ 3 + I * (b : ℂ) * (s : ℂ) ^ 2)
        (2 * I * (b : ℂ) * (η : ℂ)) η := by
      convert ((hasDerivAt_ofReal_pow 2 η).const_mul (I * (b : ℂ))).const_add 3 using 1; ring
    have hden : HasDerivAt (fun s : ℝ ↦ 3 - I * (b : ℂ) * (s : ℂ) ^ 2)
        (-2 * I * (b : ℂ) * (η : ℂ)) η := by
      convert ((hasDerivAt_ofReal_pow 2 η).const_mul (I * (b : ℂ))).const_sub 3 using 1; ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (s : ℂ) ^ 2 -
          2 * I * (varphi₀ : ℂ))) (-(2 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) *
          Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) ^ 2 - 2 * I * (varphi₀ : ℂ))) η := by
      convert (((hasDerivAt_ofReal_pow 2 η).const_mul (-(1 / 3 : ℂ) * I * (b : ℂ))).sub_const
        (2 * I * (varphi₀ : ℂ))).cexp using 1; ring
    convert (hnum.div hden hpm.2).mul hexp using 1; · funext s; rfl
    · simp only [Pi.div_apply]; dsimp only [p1E, p1F1]
      set p9 := (η : ℂ) ^ 4 + 9; set p45 := (η : ℂ) ^ 4 + 45
      set qm := 3 - I * (b : ℂ) * (η : ℂ) ^ 2
      have hp9 : p9 ≠ 0 := hp.1; have hp45 : p45 ≠ 0 := hp.2.1; have hqm : qm ≠ 0 := hpm.2
      field_simp [hη', hp9, hp45, hqm]; dsimp only [p9, p45, qm]
      rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;>
        (rw [hb1]; ring_nf; simp only [Complex.I_sq]; ring)
  have hUx : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ p1U a z t)
      (2 * ((5 / 12 : ℝ) : ℂ) * p1F1 (pivEta b 0 y t) / (Real.sqrt t : ℂ) * p1U a y t) y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rcases pivEta_zero_parts (b := b) ht hy with ⟨-, hη_y, -, -, hy_eq⟩
    have hp_y := p1_poly_ne_zero (pivEta b 0 y t)
    have hd : HasDerivAt (fun z : ℝ ↦ p1U a z t) ((a : ℂ) *
        (5 * (y : ℂ) ^ 4 + 45 * (t : ℂ) ^ 2) / (45 * ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ))) y := by
      convert (((hasDerivAt_ofReal y).const_mul (a : ℂ)).mul ((hasDerivAt_ofReal_pow 4 y).add_const
        (45 * (t : ℂ) ^ 2))).div_const (45 * ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ)) using 1
      · funext z; simp only [p1U, Pi.mul_apply]
      · ring
    convert hd using 1; dsimp only [p1F1, p1U]; rw [hy_eq, ← hst_sq]; push_cast
    set p45 := (pivEta b 0 y t : ℂ) ^ 4 + 45; have hp45 : p45 ≠ 0 := hp_y.2.1
    field_simp [hst, hη_y, hp45, ht53]; dsimp only [p45]; ring
  have hUt : HasDerivAt (fun r ↦ p1U a x r) (2 * ((5 / 12 : ℝ) : ℂ) * ((t : ℂ)⁻¹ +
      p1F1 (pivEta b 0 x t) * ((4 * (b : ℂ) * (0 : ℂ) * (Real.sqrt t : ℂ) -
        (pivEta b 0 x t : ℂ)) / (2 * (t : ℂ)))) * p1U a x t) t := by
    have hnum : HasDerivAt (fun r : ℝ ↦ (a : ℂ) * (x : ℂ) * ((x : ℂ) ^ 4 + 45 * (r : ℂ) ^ 2))
        ((a : ℂ) * (x : ℂ) * (90 * (t : ℂ))) t := by
      convert (((hasDerivAt_ofReal_pow 2 t).const_mul 45).const_add ((x : ℂ) ^ 4)).const_mul
        ((a : ℂ) * (x : ℂ)) using 1; ring
    convert hnum.div ((hasDerivAt_ofReal_rpow (p := 5 / 3) ht).const_mul 45)
      (mul_ne_zero (by norm_num) ht53) using 1; · funext r; rfl
    · dsimp only [p1F1, p1U]; rw [hx_eq, ← hst_sq]; push_cast
      set p45 := (pivEta b 0 x t : ℂ) ^ 4 + 45; have hp45 : p45 ≠ 0 := hpoly0.2.1
      field_simp [hst, (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0), hη0, hp45, ht53]
      dsimp only [p45]; ring
  have hpiv := pivSoliton_isSignedNLSSolutionAt (A := 5 / 12) hb ht (by norm_num) hm_conj hF₁0 hU0
    (by dsimp only [p1F1]; simp [map_ofNat]) (by dsimp only [p1F2]; simp [map_ofNat])
    (by dsimp only [p1U]; simp [map_ofNat]) hE_unit rfl hF₁ hF₂ hE hUx hUt (hasDerivAt_inv_sqrt ht)
  refine isSignedNLSSolutionAt_congr hpiv ?_ ?_
  · filter_upwards [eventually_ne_nhds hx, (by fun_prop : Continuous fun y : ℝ ↦
      a * y * (y ^ 4 + 45 * t ^ 2) + 45 * t ^ (5 / 3 : ℝ)).continuousAt.eventually_ne hD] with
        y hy1 hy2
    exact p1PIV_eq_pivP hb hsb ht hy1 hy2
  · filter_upwards [eventually_gt_nhds ht, ((by fun_prop : Continuous fun r : ℝ ↦
      a * x * (x ^ 4 + 45 * r ^ 2)).add (continuous_const.mul (continuous_id.rpow_const
        (fun _ ↦ Or.inr (by norm_num))))).continuousAt.eventually_ne hD] with r hr1 hr2
    exact p1PIV_eq_pivP hb hsb hr1 hx hr2

private theorem p1PIV_contDiffAt_gen {b a varphi₀ : ℝ} {sb : ℂ} {q : ℝ × ℝ}
    {x t t53 t83 : ℝ × ℝ → ℂ} (hx : ContDiffAt ℝ 2 x q) (ht : ContDiffAt ℝ 2 t q)
    (ht53 : ContDiffAt ℝ 2 t53 q) (ht83 : ContDiffAt ℝ 2 t83 q) (ht0 : t q ≠ 0)
    (hpr0 : 3 * t q - I * (b : ℂ) * x q ^ 2 ≠ 0) (hden0 : 3 * t q * (x q ^ 4 + 9 * t q ^ 2) *
      ((a : ℂ) * x q * (x q ^ 4 + 45 * t q ^ 2) + 45 * t53 q) ≠ 0) :
    ContDiffAt ℝ 2 (fun r ↦
      let D : ℂ := (a : ℂ) * x r * (x r ^ 4 + 45 * t r ^ 2) + 45 * t53 r
      let phaseRat : ℂ := (3 * t r + I * (b : ℂ) * x r ^ 2) / (3 * t r - I * (b : ℂ) * x r ^ 2)
      let br : ℂ := I * x r * (9 * t r ^ 2 - x r ^ 4) * D -
        9 * (b : ℂ) * (a : ℂ) * t r * (x r ^ 8 + 135 * t r ^ 4) + 270 * (b : ℂ) * x r ^ 3 * t83 r
      ((b : ℂ) * sb * phaseRat) / (3 * t r * (x r ^ 4 + 9 * t r ^ 2) * D) * br *
        Complex.exp (-(I / (3 * t r)) * ((b : ℂ) * x r ^ 2 + 6 * (varphi₀ : ℂ) * t r))) q :=
  ((contDiffAt_divC (contDiffAt_const.mul (contDiffAt_divC (by fun_prop) (by fun_prop) hpr0))
    (by fun_prop) hden0).mul (by fun_prop)).mul
    ((contDiffAt_divC contDiffAt_const (by fun_prop)
      (mul_ne_zero (by norm_num) ht0)).neg.mul (by fun_prop)).cexp

private theorem p1PIV_contDiffAt {b a varphi₀ x₀ t₀ : ℝ} {sb : ℂ}
    (ht : 0 < t₀) (hD : a * x₀ * (x₀ ^ 4 + 45 * t₀ ^ 2) + 45 * t₀ ^ (5 / 3 : ℝ) ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (p1PIV b sb a varphi₀)) (x₀, t₀) := by
  have hpr0 : 3 * (t₀ : ℂ) - I * (b : ℂ) * (x₀ : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [← Complex.ofReal_pow] at hre; linarith
  exact p1PIV_contDiffAt_gen (contDiffAt_fstC _) (contDiffAt_sndC _) (contDiffAt_snd_rpowC x₀ ht)
    (contDiffAt_snd_rpowC x₀ ht) (by exact_mod_cast ht.ne') hpr0 (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast ht.ne')) (by exact_mod_cast
        (by positivity : (0 : ℝ) < x₀ ^ 4 + 9 * t₀ ^ 2).ne')) (by exact_mod_cast hD))

/-- For `b = ±1` and `sb² = b`, the repaired `p1PIV` solves the signed NLS equation
`p_t + (1/2) b i p_{xx} - i b |p|^2 p = 0` (`q = b p^*`) for `t > 0` and nonzero denominator `D`. -/
theorem p1PIV_isSignedNLSSolutionAt {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t)
    (hD : a * x * (x ^ 4 + 45 * t ^ 2) + 45 * t ^ (5 / 3 : ℝ) ≠ 0) :
    IsSignedNLSSolutionAt b b (p1PIV b sb a varphi₀) x t := by
  refine isSignedNLSSolutionAt_of_contDiffAt_punctured (p1PIV_contDiffAt ht hD) ?_
  filter_upwards [eventually_ne_zero_nhdsNE x, nhdsWithin_le_nhds
    ((by fun_prop : Continuous fun y : ℝ ↦ a * y * (y ^ 4 + 45 * t ^ 2) +
      45 * t ^ (5 / 3 : ℝ)).continuousAt.eventually_ne hD)] with y hy1 hy2
  exact p1PIV_isSignedNLSSolutionAt_aux hb hsb ht hy1 hy2

/-- At `b = 1` and `sb = 1`, the repaired `p1PIV` solves the focusing NLS equation
`IsNLSSolutionAt 1`. -/
theorem p1PIV_isNLSSolutionAt {a varphi₀ x t : ℝ} (ht : 0 < t)
    (hD : a * x * (x ^ 4 + 45 * t ^ 2) + 45 * t ^ (5 / 3 : ℝ) ≠ 0) :
    IsNLSSolutionAt 1 (p1PIV 1 1 a varphi₀) x t := by
  rw [isNLSSolutionAt_def]; exact p1PIV_isSignedNLSSolutionAt (by norm_num) (by norm_num) ht hD

/-- For `b = ±1` and `sb² = b`, `(p1PIV, b · p1PIV^*)` solves the AKNS system
`IsAKNSSolutionAt b` for `t > 0` and nonzero denominator `D`. -/
theorem p1PIV_isAKNSSolutionAt {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t)
    (hD : a * x * (x ^ 4 + 45 * t ^ 2) + 45 * t ^ (5 / 3 : ℝ) ≠ 0) :
    IsAKNSSolutionAt (b : ℂ) (p1PIV b sb a varphi₀)
      (fun y r ↦ (b : ℂ) * starRingEnd ℂ (p1PIV b sb a varphi₀ y r)) x t :=
  (isAKNSSolutionAt_scale_conj_iff_isSignedNLSSolutionAt b b _ x t).mpr
    (p1PIV_isSignedNLSSolutionAt hb hsb ht hD)

/-- Counterexample to the literal `p1PIV` formula (which omits the factor `1 / 3` in the
denominator): at `b = 1`, `a = 0`, `φ₀ = 0`, `(x, t) = (1, 1)`, the repaired `p1PIV` solves
`IsNLSSolutionAt 1`, whereas the literal formula (`3 * p1PIV`) fails it. -/
theorem eq_p1PIV_literal_counterexample :
    let p1Lit : ℝ → ℝ → ℂ := fun x t ↦
      let D : ℂ := 45 * ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ)
      let phaseRat : ℂ := (3 * (t : ℂ) + I * (x : ℂ) ^ 2) / (3 * (t : ℂ) - I * (x : ℂ) ^ 2)
      let br : ℂ := I * (x : ℂ) * (9 * (t : ℂ) ^ 2 - (x : ℂ) ^ 4) * D +
        270 * (x : ℂ) ^ 3 * ((t ^ (8 / 3 : ℝ) : ℝ) : ℂ)
      let ph : ℂ := Complex.exp (-(I / (3 * (t : ℂ))) * (x : ℂ) ^ 2)
      phaseRat / ((t : ℂ) * ((x : ℂ) ^ 4 + 9 * (t : ℂ) ^ 2) * D) * br * ph
    IsNLSSolutionAt 1 (p1PIV 1 1 0 0) 1 1 ∧ ¬ IsNLSSolutionAt 1 p1Lit 1 1 := by
  intro p1Lit
  have hsol : IsNLSSolutionAt 1 (p1PIV 1 1 0 0) 1 1 :=
    p1PIV_isNLSSolutionAt (by norm_num) (by norm_num)
  have heq : p1Lit = fun y r ↦ (3 : ℂ) * p1PIV 1 1 0 0 y r := by
    funext y r; dsimp only [p1Lit]; rw [p1PIV_def]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, mul_zero, zero_mul, zero_add,
      add_zero, sub_zero, div_eq_mul_inv, mul_inv]; ring
  refine ⟨hsol, ?_⟩; rw [heq]; refine not_isNLSSolutionAt_three_mul hsol ?_
  rw [p1PIV_def]; simp only [Complex.ofReal_one, Complex.ofReal_zero, Real.one_rpow, one_mul,
    zero_mul, zero_add, one_pow, mul_one]
  have hpm := p1_poly_ne_zero 1; simp only [Complex.ofReal_one, one_pow, mul_one] at hpm
  have hbr : I * (9 - 1 : ℂ) * 45 - 9 * 0 * (1 + 135) + 270 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (div_ne_zero hpm.2.2.1 hpm.2.2.2) (by norm_num)) hbr)
    (Complex.exp_ne_zero _)

/-! ### Section 3: Third Irrational Algebraic Soliton (`p2PIV`) -/

/-- Third irrational algebraic soliton `p2PIV` with the two repaired typographical factors
(`-i` on `567 x t^{7/3}` and `x` in `a β + 567 x t^{7/3}`), arising from the rational seed
`F₁(η) = 6 (η⁸ + 54 η⁴ + 81) / (η (η⁸ + 126 η⁴ - 567))`, `A = 7 / 12`, `φ₀ = -1`. -/
noncomputable def p2PIV (b : ℝ) (sb : ℂ) (a varphi₀ : ℝ) (x t : ℝ) : ℂ :=
  let α : ℂ := (x : ℂ) ^ 8 + 54 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 + 81 * (t : ℂ) ^ 4
  let β : ℂ := 567 * (t : ℂ) ^ 4 - 126 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 - (x : ℂ) ^ 8
  let γ : ℂ := 27 * (t : ℂ) ^ 4 - 18 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 - (x : ℂ) ^ 8
  let μ : ℂ := (x : ℂ) ^ 8 + 18 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 + 405 * (t : ℂ) ^ 4
  let ν : ℂ := I * β - 12 * (b : ℂ) * (t : ℂ) * (x : ℂ) ^ 2 * ((x : ℂ) ^ 4 + 63 * (t : ℂ) ^ 2)
  let t73 : ℂ := ((t ^ (7 / 3 : ℝ) : ℝ) : ℂ)
  let t103 : ℂ := ((t ^ (10 / 3 : ℝ) : ℝ) : ℂ)
  let num1 : ℂ := μ - 12 * ((b : ℂ) * I * (x : ℂ) ^ 2 + 3 * (t : ℂ)) *
    ((x : ℂ) ^ 4 + 9 * (t : ℂ) ^ 2) * (t : ℂ)
  let num2 : ℂ := (x : ℂ) * μ * (-I * 567 * (x : ℂ) * t73 - (a : ℂ) * ν) +
    243 * (b : ℂ) * (128 * (a : ℂ) * (t : ℂ) ^ 5 * (x : ℂ) ^ 7 - 21 * γ * t103)
  let den : ℂ := 3 * sb * (t : ℂ) * α ^ 2 * ((a : ℂ) * β + 567 * (x : ℂ) * t73)
  let ph : ℂ := Complex.exp (I * (-(b : ℂ) / (3 * (t : ℂ)) *
    ((x : ℂ) ^ 2 + 6 * (varphi₀ : ℂ) * (t : ℂ))))
  (num1 * num2) / den * ph

theorem p2PIV_def (b : ℝ) (sb : ℂ) (a varphi₀ : ℝ) (x t : ℝ) :
    p2PIV b sb a varphi₀ x t =
      ((((x : ℂ) ^ 8 + 18 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 + 405 * (t : ℂ) ^ 4 -
            12 * ((b : ℂ) * I * (x : ℂ) ^ 2 + 3 * (t : ℂ)) *
              ((x : ℂ) ^ 4 + 9 * (t : ℂ) ^ 2) * (t : ℂ)) *
          ((x : ℂ) * ((x : ℂ) ^ 8 + 18 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 + 405 * (t : ℂ) ^ 4) *
              (-I * 567 * (x : ℂ) * ((t ^ (7 / 3 : ℝ) : ℝ) : ℂ) -
                (a : ℂ) * (I * (567 * (t : ℂ) ^ 4 - 126 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 - (x : ℂ) ^ 8) -
                  12 * (b : ℂ) * (t : ℂ) * (x : ℂ) ^ 2 * ((x : ℂ) ^ 4 + 63 * (t : ℂ) ^ 2))) +
            243 * (b : ℂ) * (128 * (a : ℂ) * (t : ℂ) ^ 5 * (x : ℂ) ^ 7 -
              21 * (27 * (t : ℂ) ^ 4 - 18 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 - (x : ℂ) ^ 8) *
                ((t ^ (10 / 3 : ℝ) : ℝ) : ℂ)))) /
        (3 * sb * (t : ℂ) * ((x : ℂ) ^ 8 + 54 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 + 81 * (t : ℂ) ^ 4) ^ 2 *
          ((a : ℂ) * (567 * (t : ℂ) ^ 4 - 126 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 - (x : ℂ) ^ 8) +
            567 * (x : ℂ) * ((t ^ (7 / 3 : ℝ) : ℝ) : ℂ)))) *
        Complex.exp (I * (-(b : ℂ) / (3 * (t : ℂ)) *
          ((x : ℂ) ^ 2 + 6 * (varphi₀ : ℂ) * (t : ℂ)))) := by rfl

private noncomputable def p2F1 (η : ℝ) : ℂ :=
  6 * ((η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81) /
    ((η : ℂ) * ((η : ℂ) ^ 8 + 126 * (η : ℂ) ^ 4 - 567))

private noncomputable def p2F2 (η : ℝ) : ℂ :=
  6 * (-((η : ℂ) ^ 16) + 108 * (η : ℂ) ^ 12 - 11502 * (η : ℂ) ^ 8 - 142884 * (η : ℂ) ^ 4 + 45927) /
    ((η : ℂ) ^ 2 * ((η : ℂ) ^ 8 + 126 * (η : ℂ) ^ 4 - 567) ^ 2)

private noncomputable def p2Num1Eta (b : ℝ) (η : ℝ) : ℂ :=
  ((η : ℂ) ^ 8 + 18 * (η : ℂ) ^ 4 + 405) -
    12 * ((b : ℂ) * I * (η : ℂ) ^ 2 + 3) * ((η : ℂ) ^ 4 + 9)

private noncomputable def p2E (b varphi₀ : ℝ) (η : ℝ) : ℂ :=
  (p2Num1Eta b η / ((η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81)) *
    Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) ^ 2 - 2 * I * (b : ℂ) * (varphi₀ : ℂ))

private noncomputable def p2U (a : ℝ) (y r : ℝ) : ℂ :=
  (a : ℂ) * (567 * (r : ℂ) ^ 4 - 126 * (r : ℂ) ^ 2 * (y : ℂ) ^ 4 - (y : ℂ) ^ 8) /
    (567 * (y : ℂ) * ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ))

private theorem p2_alpha_eta_ne_zero (η : ℝ) : (η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81 ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < η ^ 8 + 54 * η ^ 4 + 81).ne'

private theorem p2_beta_eta_ne_zero {b y r : ℝ} (hr : 0 < r)
    (hβ : 567 * r ^ 4 - 126 * r ^ 2 * y ^ 4 - y ^ 8 ≠ 0) :
    pivEta b 0 y r ^ 8 + 126 * pivEta b 0 y r ^ 4 - 567 ≠ 0 := by
  intro h0; apply hβ
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hy_eq : y = pivEta b 0 y r * Real.sqrt r := by rw [pivEta_def]; field_simp [hsr]; ring
  generalize pivEta b 0 y r = η at hy_eq h0; generalize Real.sqrt r = s at hsq hy_eq
  rw [hy_eq, ← hsq]; linear_combination -(s ^ 8) * h0

private theorem p2_num1_unit {b : ℝ} (hb : b ^ 2 = 1) (η : ℝ) :
    (p2Num1Eta b η / ((η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81)) *
      starRingEnd ℂ (p2Num1Eta b η / ((η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81)) = 1 := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hα : (η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81 ≠ 0 := p2_alpha_eta_ne_zero η
  dsimp only [p2Num1Eta]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal]
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hα hα)]
  rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;> (rw [hb1]; ring_nf; simp only [Complex.I_sq]; ring)

private theorem p2PIV_eq_pivP {b a varphi₀ y r : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (hr : 0 < r) (hy : y ≠ 0)
    (hβ : 567 * r ^ 4 - 126 * r ^ 2 * y ^ 4 - y ^ 8 ≠ 0)
    (hden : a * (567 * r ^ 4 - 126 * r ^ 2 * y ^ 4 - y ^ 8) + 567 * y * r ^ (7 / 3 : ℝ) ≠ 0) :
    pivP b 0 ((7 / 12 : ℝ) : ℂ) ((49 / 72 : ℂ) * sb) p2F1 p2F2 (p2E b varphi₀)
      (fun s ↦ (Real.sqrt s : ℂ)⁻¹) (p2U a) y r = p2PIV b sb a varphi₀ y r := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hsb0 : sb ≠ 0 := sb_ne_zero hb hsb
  rcases pivEta_zero_parts (b := b) hr hy with ⟨-, hη0, hsr, hsr_sq, hy_eq⟩
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hα_η := p2_alpha_eta_ne_zero (pivEta b 0 y r)
  have hβ_η : (pivEta b 0 y r : ℂ) ^ 8 + 126 * (pivEta b 0 y r : ℂ) ^ 4 - 567 ≠ 0 := by
    exact_mod_cast p2_beta_eta_ne_zero (b := b) hr hβ
  have hr73 : ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_rpow_ne_zero hr
  have hr103 : ((r ^ (10 / 3 : ℝ) : ℝ) : ℂ) = (r : ℂ) * ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ) := by
    simpa only [show (7 / 3 : ℝ) + 1 = 10 / 3 by norm_num] using rpow_add_one_of_pos (p := 7 / 3) hr
  have hdenC : (a : ℂ) * (567 * (r : ℂ) ^ 4 - 126 * (r : ℂ) ^ 2 * (y : ℂ) ^ 4 - (y : ℂ) ^ 8) +
      567 * (y : ℂ) * ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden
  have hratio : (p2U a y r - 1) / (p2U a y r + 1) =
      ((a : ℂ) * (567 * (r : ℂ) ^ 4 - 126 * (r : ℂ) ^ 2 * (y : ℂ) ^ 4 - (y : ℂ) ^ 8) -
          567 * (y : ℂ) * ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ)) /
      ((a : ℂ) * (567 * (r : ℂ) ^ 4 - 126 * (r : ℂ) ^ 2 * (y : ℂ) ^ 4 - (y : ℂ) ^ 8) +
          567 * (y : ℂ) * ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ)) :=
    div_sub_one_div_add_one (mul_ne_zero (mul_ne_zero (by norm_num) hyC) hr73) hdenC
  have hexp : Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (pivEta b 0 y r : ℂ) ^ 2 -
      2 * I * (b : ℂ) * (varphi₀ : ℂ)) = Complex.exp (I * (-(b : ℂ) / (3 * (r : ℂ)) *
        ((y : ℂ) ^ 2 + 6 * (varphi₀ : ℂ) * (r : ℂ)))) := by
    congr 1; rw [hy_eq, ← hsr_sq]; field_simp [hsr]; ring
  have hnum1_eq : ((y : ℂ) ^ 8 + 18 * (r : ℂ) ^ 2 * (y : ℂ) ^ 4 + 405 * (r : ℂ) ^ 4 -
      12 * ((b : ℂ) * I * (y : ℂ) ^ 2 + 3 * (r : ℂ)) * ((y : ℂ) ^ 4 + 9 * (r : ℂ) ^ 2) * (r : ℂ)) =
      (Real.sqrt r : ℂ) ^ 8 * p2Num1Eta b (pivEta b 0 y r) := by
    dsimp only [p2Num1Eta]; rw [hy_eq, ← hsr_sq]; ring
  have hα_eq : (y : ℂ) ^ 8 + 54 * (r : ℂ) ^ 2 * (y : ℂ) ^ 4 + 81 * (r : ℂ) ^ 4 =
      (Real.sqrt r : ℂ) ^ 8 * ((pivEta b 0 y r : ℂ) ^ 8 + 54 * (pivEta b 0 y r : ℂ) ^ 4 + 81) := by
    rw [hy_eq, ← hsr_sq]; ring
  rw [pivP_def, p2PIV_def, pivPhase_zero, one_mul, p2E, hexp, hnum1_eq, hratio, hr103]
  have hre : ∀ s a b c d e f : ℂ, s ≠ 0 → (s * a * b) / (c * (s * d) ^ 2 * e) * f =
      (b / (c * s * d * e)) * ((a / d) * f) := fun _ _ _ _ _ _ _ h ↦ by field_simp [h]
  rw [hα_eq, hre _ _ _ _ _ _ _ (pow_ne_zero 8 hsr)]; congr 1
  dsimp only [p2F1, p2F2]; rw [hy_eq, ← hsr_sq] at hdenC ⊢
  generalize (pivEta b 0 y r : ℂ) = η at hη0 hα_η hβ_η hdenC ⊢
  generalize (Real.sqrt r : ℂ) = s at hsr hdenC ⊢
  generalize ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ) = t73 at hdenC ⊢
  set α := η ^ 8 + 54 * η ^ 4 + 81; set β := η ^ 8 + 126 * η ^ 4 - 567
  set D := (a : ℂ) * (567 * (s ^ 2) ^ 4 - 126 * (s ^ 2) ^ 2 * (η * s) ^ 4 - (η * s) ^ 8) +
    567 * (η * s) * t73
  push_cast; field_simp [hsb0, hsr, hη0, hα_η, hβ_η, hdenC]; dsimp only [α, β, D]
  rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;> (rw [hb1]; ring)

private theorem p2PIV_isSignedNLSSolutionAt_aux {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t) (hx : x ≠ 0)
    (hβ : 567 * t ^ 4 - 126 * t ^ 2 * x ^ 4 - x ^ 8 ≠ 0)
    (hden : a * (567 * t ^ 4 - 126 * t ^ 2 * x ^ 4 - x ^ 8) + 567 * x * t ^ (7 / 3 : ℝ) ≠ 0) :
    IsSignedNLSSolutionAt b b (p2PIV b sb a varphi₀) x t := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hm_conj : ((49 / 72 : ℂ) * sb) * starRingEnd ℂ ((49 / 72 : ℂ) * sb) =
      4 * ((7 / 12 : ℝ) : ℂ) ^ 4 := hm_conj_of_sb (A := 7 / 12) hb hsb (by push_cast; ring)
  rcases pivEta_zero_parts (b := b) ht hx with ⟨hη0_real, hη0, hst, hst_sq, hx_eq⟩
  have hβ0_real := p2_beta_eta_ne_zero (b := b) ht hβ
  have hβ0 : (pivEta b 0 x t : ℂ) ^ 8 + 126 * (pivEta b 0 x t : ℂ) ^ 4 - 567 ≠ 0 := by
    exact_mod_cast hβ0_real
  have hF₁0 : p2F1 (pivEta b 0 x t) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (p2_alpha_eta_ne_zero _)) (mul_ne_zero hη0 hβ0)
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have ht73 : ((t ^ (7 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_rpow_ne_zero ht
  have hU0 : p2U a x t + 1 ≠ 0 := by
    dsimp only [p2U]; rw [div_add_one (mul_ne_zero (mul_ne_zero (by norm_num) hxC) ht73)]
    exact div_ne_zero (by exact_mod_cast hden) (mul_ne_zero (mul_ne_zero (by norm_num) hxC) ht73)
  have hE_unit : p2E b varphi₀ (pivEta b 0 x t) *
      starRingEnd ℂ (p2E b varphi₀ (pivEta b 0 x t)) = 1 := by
    dsimp only [p2E]
    rw [show Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (pivEta b 0 x t : ℂ) ^ 2 -
        2 * I * (b : ℂ) * (varphi₀ : ℂ)) = Complex.exp (I *
        ((-(1 / 3 : ℝ) * b * pivEta b 0 x t ^ 2 - 2 * b * varphi₀ : ℝ) : ℂ)) by
      congr 1; push_cast; ring]
    exact mul_conj_eq_one_of_mul (p2_num1_unit hb _) (exp_I_mul_ofReal_unit _)
  have hne_η : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t), (η : ℂ) ≠ 0 :=
    (eventually_ne_nhds hη0_real).mono fun _ h ↦ by exact_mod_cast h
  have hne_β : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t), (η : ℂ) ^ 8 + 126 * (η : ℂ) ^ 4 - 567 ≠ 0 :=
    (((continuous_id.pow 8).add (continuous_const.mul (continuous_id.pow 4))).sub
      continuous_const).continuousAt.eventually_ne hβ0_real |>.mono fun _ h ↦ by exact_mod_cast h
  have hF₁ : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t), HasDerivAt p2F1 (p2F2 η) η := by
    filter_upwards [hne_η, hne_β] with η hη' hβ'
    have hn : HasDerivAt (fun s : ℝ ↦ 6 * ((s : ℂ) ^ 8 + 54 * (s : ℂ) ^ 4 + 81))
        (6 * (8 * (η : ℂ) ^ 7 + 216 * (η : ℂ) ^ 3)) η := by
      convert ((((hasDerivAt_ofReal_pow 8 η).add ((hasDerivAt_ofReal_pow 4 η).const_mul
        54)).add_const 81).const_mul 6) using 1; ring
    have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ((s : ℂ) ^ 8 + 126 * (s : ℂ) ^ 4 - 567))
        (9 * (η : ℂ) ^ 8 + 630 * (η : ℂ) ^ 4 - 567) η := by
      convert (hasDerivAt_ofReal η).mul (((hasDerivAt_ofReal_pow 8 η).add
        ((hasDerivAt_ofReal_pow 4 η).const_mul 126)).sub_const 567) using 1
      simp only [Pi.add_apply]; ring
    convert hn.div hd (mul_ne_zero hη' hβ') using 1; · funext s; rfl
    · dsimp only [p2F2]; set β := (η : ℂ) ^ 8 + 126 * (η : ℂ) ^ 4 - 567
      field_simp [hη', hβ']; dsimp only [β]; ring
  have hF₂ : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t),
      HasDerivAt p2F2 (pivF3 (b : ℂ) ((7 / 12 : ℝ) : ℂ) (-1) p2F1 p2F2 η) η := by
    filter_upwards [hne_η, hne_β] with η hη' hβ'; have hα' := p2_alpha_eta_ne_zero η
    have hn : HasDerivAt (fun s : ℝ ↦ 6 * (-((s : ℂ) ^ 16) + 108 * (s : ℂ) ^ 12 -
          11502 * (s : ℂ) ^ 8 - 142884 * (s : ℂ) ^ 4 + 45927)) (6 * (-16 * (η : ℂ) ^ 15 +
          1296 * (η : ℂ) ^ 11 - 92016 * (η : ℂ) ^ 7 - 571536 * (η : ℂ) ^ 3)) η := by
      convert (((((((hasDerivAt_ofReal_pow 16 η).neg).add ((hasDerivAt_ofReal_pow 12 η).const_mul
        108)).sub ((hasDerivAt_ofReal_pow 8 η).const_mul 11502)).sub
        ((hasDerivAt_ofReal_pow 4 η).const_mul 142884)).add_const 45927).const_mul 6) using 1; ring
    have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 * ((s : ℂ) ^ 8 + 126 * (s : ℂ) ^ 4 - 567) ^ 2)
        (2 * (η : ℂ) * ((η : ℂ) ^ 8 + 126 * (η : ℂ) ^ 4 - 567) *
          (9 * (η : ℂ) ^ 8 + 630 * (η : ℂ) ^ 4 - 567)) η := by
      convert (hasDerivAt_ofReal_pow 2 η).mul ((((hasDerivAt_ofReal_pow 8 η).add
        ((hasDerivAt_ofReal_pow 4 η).const_mul 126)).sub_const 567).pow 2) using 1
      simp only [Pi.pow_apply, Pi.add_apply]; ring
    convert hn.div hd (mul_ne_zero (pow_ne_zero 2 hη') (pow_ne_zero 2 hβ')) using 1
    · funext s; rfl
    · rw [pivF3_def]; dsimp only [p2F1, p2F2]; push_cast
      set α := (η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81; set β := (η : ℂ) ^ 8 + 126 * (η : ℂ) ^ 4 - 567
      field_simp [hη', hα', hβ']; dsimp only [α, β]; ring_nf; rw [Complex.I_sq]; ring
  have hE : ∀ᶠ η : ℝ in nhds (pivEta b 0 x t), HasDerivAt (p2E b varphi₀)
      (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (p2F1 η)⁻¹) * p2E b varphi₀ η) η := by
    filter_upwards [hne_η, hne_β] with η hη' hβ'; have hα' := p2_alpha_eta_ne_zero η
    have hnum1 : HasDerivAt (p2Num1Eta b) ((8 * (η : ℂ) ^ 7 + 72 * (η : ℂ) ^ 3) -
        12 * ((2 * (b : ℂ) * I * (η : ℂ)) * ((η : ℂ) ^ 4 + 9) +
          ((b : ℂ) * I * (η : ℂ) ^ 2 + 3) * (4 * (η : ℂ) ^ 3))) η := by
      convert ((((hasDerivAt_ofReal_pow 8 η).add ((hasDerivAt_ofReal_pow 4 η).const_mul
        18)).add_const 405)).sub (((((hasDerivAt_ofReal_pow 2 η).const_mul
        ((b : ℂ) * I)).add_const 3).mul ((hasDerivAt_ofReal_pow 4 η).add_const 9)).const_mul 12)
        using 1
      · funext s; simp only [p2Num1Eta, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
      · ring
    have hαd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 8 + 54 * (s : ℂ) ^ 4 + 81)
        (8 * (η : ℂ) ^ 7 + 216 * (η : ℂ) ^ 3) η := by
      convert (((hasDerivAt_ofReal_pow 8 η).add ((hasDerivAt_ofReal_pow 4 η).const_mul
        54)).add_const 81) using 1; ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (s : ℂ) ^ 2 -
          2 * I * (b : ℂ) * (varphi₀ : ℂ))) (-(2 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) *
          Complex.exp (-(1 / 3 : ℂ) * I * (b : ℂ) * (η : ℂ) ^ 2 -
            2 * I * (b : ℂ) * (varphi₀ : ℂ))) η := by
      convert (((hasDerivAt_ofReal_pow 2 η).const_mul (-(1 / 3 : ℂ) * I * (b : ℂ))).sub_const
        (2 * I * (b : ℂ) * (varphi₀ : ℂ))).cexp using 1; ring
    convert (hnum1.div hαd hα').mul hexp using 1; · funext s; rfl
    · simp only [Pi.div_apply]; dsimp only [p2E, p2F1, p2Num1Eta]
      set α := (η : ℂ) ^ 8 + 54 * (η : ℂ) ^ 4 + 81; set β := (η : ℂ) ^ 8 + 126 * (η : ℂ) ^ 4 - 567
      field_simp [hη', hα', hβ']; dsimp only [α, β]
      rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;>
        (rw [hb1]; ring_nf; simp only [Complex.I_sq]; ring)
  have hUx : ∀ᶠ y in nhds x, HasDerivAt (fun z ↦ p2U a z t)
      (2 * ((7 / 12 : ℝ) : ℂ) * p2F1 (pivEta b 0 y t) / (Real.sqrt t : ℂ) * p2U a y t) y := by
    filter_upwards [eventually_ne_nhds hx, (by fun_prop : Continuous fun y : ℝ ↦
      567 * t ^ 4 - 126 * t ^ 2 * y ^ 4 - y ^ 8).continuousAt.eventually_ne hβ] with y hy hβy
    rcases pivEta_zero_parts (b := b) ht hy with ⟨-, hη_y, -, -, hy_eq⟩
    have hβ_ηy : (pivEta b 0 y t : ℂ) ^ 8 + 126 * (pivEta b 0 y t : ℂ) ^ 4 - 567 ≠ 0 := by
      exact_mod_cast p2_beta_eta_ne_zero (b := b) ht hβy
    have hnum : HasDerivAt (fun z : ℝ ↦ (a : ℂ) * (567 * (t : ℂ) ^ 4 -
          126 * (t : ℂ) ^ 2 * (z : ℂ) ^ 4 - (z : ℂ) ^ 8))
        ((a : ℂ) * (-504 * (t : ℂ) ^ 2 * (y : ℂ) ^ 3 - 8 * (y : ℂ) ^ 7)) y := by
      convert ((((hasDerivAt_ofReal_pow 4 y).const_mul (126 * (t : ℂ) ^ 2)).const_sub
        (567 * (t : ℂ) ^ 4)).sub (hasDerivAt_ofReal_pow 8 y)).const_mul (a : ℂ) using 1; ring
    have hd567 : HasDerivAt (fun z : ℝ ↦ 567 * (z : ℂ) * ((t ^ (7 / 3 : ℝ) : ℝ) : ℂ))
        (567 * ((t ^ (7 / 3 : ℝ) : ℝ) : ℂ)) y := by
      convert ((hasDerivAt_ofReal y).const_mul 567).mul_const _ using 1; ring
    convert hnum.div hd567
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hy)) ht73) using 1
    · funext z; rfl
    · dsimp only [p2F1, p2U]; rw [hy_eq, ← hst_sq]; push_cast
      set β := (pivEta b 0 y t : ℂ) ^ 8 + 126 * (pivEta b 0 y t : ℂ) ^ 4 - 567
      field_simp [hst, hη_y, hβ_ηy, ht73]; dsimp only [β]; ring
  have hUt : HasDerivAt (fun r ↦ p2U a x r) (2 * ((7 / 12 : ℝ) : ℂ) * ((t : ℂ)⁻¹ +
      p2F1 (pivEta b 0 x t) * ((4 * (b : ℂ) * (0 : ℂ) * (Real.sqrt t : ℂ) -
        (pivEta b 0 x t : ℂ)) / (2 * (t : ℂ)))) * p2U a x t) t := by
    have hnum : HasDerivAt (fun r : ℝ ↦ (a : ℂ) * (567 * (r : ℂ) ^ 4 -
          126 * (r : ℂ) ^ 2 * (x : ℂ) ^ 4 - (x : ℂ) ^ 8))
        ((a : ℂ) * (2268 * (t : ℂ) ^ 3 - 252 * (t : ℂ) * (x : ℂ) ^ 4)) t := by
      convert (((((hasDerivAt_ofReal_pow 4 t).const_mul 567).sub (((hasDerivAt_ofReal_pow 2
        t).const_mul 126).mul_const ((x : ℂ) ^ 4))).sub_const ((x : ℂ) ^ 8)).const_mul
        (a : ℂ)) using 1; ring
    convert hnum.div ((hasDerivAt_ofReal_rpow (p := 7 / 3) ht).const_mul (567 * (x : ℂ)))
      (mul_ne_zero (mul_ne_zero (by norm_num) hxC) ht73) using 1; · funext r; rfl
    · dsimp only [p2F1, p2U]; rw [hx_eq, ← hst_sq]; push_cast
      set β := (pivEta b 0 x t : ℂ) ^ 8 + 126 * (pivEta b 0 x t : ℂ) ^ 4 - 567
      field_simp [hst, (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0), hη0, hβ0, ht73]
      dsimp only [β]; ring
  have hpiv := pivSoliton_isSignedNLSSolutionAt (A := 7 / 12) hb ht (by norm_num) hm_conj hF₁0 hU0
    (by dsimp only [p2F1]; simp [map_ofNat]) (by dsimp only [p2F2]; simp [map_ofNat])
    (by dsimp only [p2U]; simp [map_ofNat]) hE_unit rfl hF₁ hF₂ hE hUx hUt (hasDerivAt_inv_sqrt ht)
  refine isSignedNLSSolutionAt_congr hpiv ?_ ?_
  · filter_upwards [eventually_ne_nhds hx, (by fun_prop : Continuous fun y : ℝ ↦
        567 * t ^ 4 - 126 * t ^ 2 * y ^ 4 - y ^ 8).continuousAt.eventually_ne hβ,
      (by fun_prop : Continuous fun y : ℝ ↦ a * (567 * t ^ 4 - 126 * t ^ 2 * y ^ 4 - y ^ 8) +
        567 * y * t ^ (7 / 3 : ℝ)).continuousAt.eventually_ne hden] with y hy1 hy2 hy3
    exact p2PIV_eq_pivP hb hsb ht hy1 hy2 hy3
  · filter_upwards [eventually_gt_nhds ht, (by fun_prop : Continuous fun r : ℝ ↦
        567 * r ^ 4 - 126 * r ^ 2 * x ^ 4 - x ^ 8).continuousAt.eventually_ne hβ,
      ((by fun_prop : Continuous fun r : ℝ ↦ a * (567 * r ^ 4 - 126 * r ^ 2 * x ^ 4 - x ^ 8)).add
        (continuous_const.mul (continuous_id.rpow_const
          (fun _ ↦ Or.inr (by norm_num))))).continuousAt.eventually_ne hden] with r hr1 hr2 hr3
    exact p2PIV_eq_pivP hb hsb hr1 hx hr2 hr3

private theorem p2PIV_contDiffAt_gen {b a varphi₀ : ℝ} {sb : ℂ} {q : ℝ × ℝ}
    {x t t73 t103 : ℝ × ℝ → ℂ} (hx : ContDiffAt ℝ 2 x q) (ht : ContDiffAt ℝ 2 t q)
    (ht73 : ContDiffAt ℝ 2 t73 q) (ht103 : ContDiffAt ℝ 2 t103 q) (ht0 : t q ≠ 0)
    (hden0 : 3 * sb * t q * (x q ^ 8 + 54 * t q ^ 2 * x q ^ 4 + 81 * t q ^ 4) ^ 2 *
      ((a : ℂ) * (567 * t q ^ 4 - 126 * t q ^ 2 * x q ^ 4 - x q ^ 8) +
        567 * x q * t73 q) ≠ 0) :
    ContDiffAt ℝ 2 (fun r ↦
      let α : ℂ := x r ^ 8 + 54 * t r ^ 2 * x r ^ 4 + 81 * t r ^ 4
      let β : ℂ := 567 * t r ^ 4 - 126 * t r ^ 2 * x r ^ 4 - x r ^ 8
      let γ : ℂ := 27 * t r ^ 4 - 18 * t r ^ 2 * x r ^ 4 - x r ^ 8
      let μ : ℂ := x r ^ 8 + 18 * t r ^ 2 * x r ^ 4 + 405 * t r ^ 4
      let ν : ℂ := I * β - 12 * (b : ℂ) * t r * x r ^ 2 * (x r ^ 4 + 63 * t r ^ 2)
      let num1 : ℂ := μ - 12 * ((b : ℂ) * I * x r ^ 2 + 3 * t r) * (x r ^ 4 + 9 * t r ^ 2) * t r
      let num2 : ℂ := x r * μ * (-I * 567 * x r * t73 r - (a : ℂ) * ν) +
        243 * (b : ℂ) * (128 * (a : ℂ) * t r ^ 5 * x r ^ 7 - 21 * γ * t103 r)
      (num1 * num2) / (3 * sb * t r * α ^ 2 * ((a : ℂ) * β + 567 * x r * t73 r)) *
        Complex.exp (I * (-(b : ℂ) / (3 * t r) * (x r ^ 2 + 6 * (varphi₀ : ℂ) * t r)))) q :=
  (contDiffAt_divC (by fun_prop) (by fun_prop) hden0).mul
    (contDiffAt_const.mul ((contDiffAt_divC contDiffAt_const (by fun_prop)
      (mul_ne_zero (by norm_num) ht0)).mul (by fun_prop))).cexp

private theorem p2PIV_contDiffAt {b a varphi₀ x₀ t₀ : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t₀)
    (hden : a * (567 * t₀ ^ 4 - 126 * t₀ ^ 2 * x₀ ^ 4 - x₀ ^ 8) +
      567 * x₀ * t₀ ^ (7 / 3 : ℝ) ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (p2PIV b sb a varphi₀)) (x₀, t₀) := by
  have hα0 : (x₀ : ℂ) ^ 8 + 54 * (t₀ : ℂ) ^ 2 * (x₀ : ℂ) ^ 4 + 81 * (t₀ : ℂ) ^ 4 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < x₀ ^ 8 + 54 * t₀ ^ 2 * x₀ ^ 4 + 81 * t₀ ^ 4).ne'
  exact p2PIV_contDiffAt_gen (contDiffAt_fstC _) (contDiffAt_sndC _)
    (contDiffAt_snd_rpowC x₀ ht) (contDiffAt_snd_rpowC x₀ ht) (by exact_mod_cast ht.ne')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sb_ne_zero hb hsb))
      (by exact_mod_cast ht.ne')) (pow_ne_zero 2 hα0)) (by exact_mod_cast hden))

/-- For `b = ±1` and `sb² = b`, the repaired `p2PIV` solves the signed NLS equation
`p_t + (1/2) b i p_{xx} - i b |p|^2 p = 0` (`q = b p^*`) for `t > 0` and nonzero denominator
`a β + 567 x t^{7/3}`. -/
theorem p2PIV_isSignedNLSSolutionAt {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t)
    (hden : a * (567 * t ^ 4 - 126 * t ^ 2 * x ^ 4 - x ^ 8) + 567 * x * t ^ (7 / 3 : ℝ) ≠ 0) :
    IsSignedNLSSolutionAt b b (p2PIV b sb a varphi₀) x t := by
  refine isSignedNLSSolutionAt_of_contDiffAt_punctured (p2PIV_contDiffAt hb hsb ht hden) ?_
  filter_upwards [eventually_ne_zero_nhdsNE x, eventually_p2_beta_ne_zero_nhdsNE ht,
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun y : ℝ ↦
      a * (567 * t ^ 4 - 126 * t ^ 2 * y ^ 4 - y ^ 8) +
        567 * y * t ^ (7 / 3 : ℝ)).continuousAt.eventually_ne hden)] with y hy1 hy2 hy3
  exact p2PIV_isSignedNLSSolutionAt_aux hb hsb ht hy1 hy2 hy3

/-- At `b = 1` and `sb = 1`, the repaired `p2PIV` solves the focusing NLS equation
`IsNLSSolutionAt 1`. -/
theorem p2PIV_isNLSSolutionAt {a varphi₀ x t : ℝ} (ht : 0 < t)
    (hden : a * (567 * t ^ 4 - 126 * t ^ 2 * x ^ 4 - x ^ 8) + 567 * x * t ^ (7 / 3 : ℝ) ≠ 0) :
    IsNLSSolutionAt 1 (p2PIV 1 1 a varphi₀) x t := by
  rw [isNLSSolutionAt_def]; exact p2PIV_isSignedNLSSolutionAt (by norm_num) (by norm_num) ht hden

/-- For `b = ±1` and `sb² = b`, `(p2PIV, b · p2PIV^*)` solves the AKNS system
`IsAKNSSolutionAt b` for `t > 0` and nonzero denominator `a β + 567 x t^{7/3}`. -/
theorem p2PIV_isAKNSSolutionAt {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t)
    (hden : a * (567 * t ^ 4 - 126 * t ^ 2 * x ^ 4 - x ^ 8) + 567 * x * t ^ (7 / 3 : ℝ) ≠ 0) :
    IsAKNSSolutionAt (b : ℂ) (p2PIV b sb a varphi₀)
      (fun y r ↦ (b : ℂ) * starRingEnd ℂ (p2PIV b sb a varphi₀ y r)) x t :=
  (isAKNSSolutionAt_scale_conj_iff_isSignedNLSSolutionAt b b _ x t).mpr
    (p2PIV_isSignedNLSSolutionAt hb hsb ht hden)

/-- Counterexample to the literal `p2PIV` formula (which omits `-i` on `567 x t^{7/3}` and `x` in
`a β + 567 t^{7/3}`): at `b = 1`, `a = 0`, `φ₀ = 0`, the repaired `p2PIV` solves `IsNLSSolutionAt 1`
at `(1, 1)`, whereas the literal formula fails `IsNLSSolutionAt 1` at the regular point `(0, 1)`. -/
theorem eq_p2PIV_literal_counterexample :
    let p2Lit : ℝ → ℝ → ℂ := fun x t ↦
      let α : ℂ := (x : ℂ) ^ 8 + 54 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 + 81 * (t : ℂ) ^ 4
      let γ : ℂ := 27 * (t : ℂ) ^ 4 - 18 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 - (x : ℂ) ^ 8
      let μ : ℂ := (x : ℂ) ^ 8 + 18 * (t : ℂ) ^ 2 * (x : ℂ) ^ 4 + 405 * (t : ℂ) ^ 4
      let t73 : ℂ := ((t ^ (7 / 3 : ℝ) : ℝ) : ℂ)
      let t103 : ℂ := ((t ^ (10 / 3 : ℝ) : ℝ) : ℂ)
      let num1 : ℂ := μ - 12 * (I * (x : ℂ) ^ 2 + 3 * (t : ℂ)) *
        ((x : ℂ) ^ 4 + 9 * (t : ℂ) ^ 2) * (t : ℂ)
      let num2 : ℂ := (x : ℂ) * μ * (567 * (x : ℂ) * t73) + 243 * (-21 * γ * t103)
      let den : ℂ := 3 * (t : ℂ) * α ^ 2 * (567 * t73)
      (num1 * num2) / den * Complex.exp (I * (-1 / (3 * (t : ℂ)) * (x : ℂ) ^ 2))
    IsNLSSolutionAt 1 (p2PIV 1 1 0 0) 1 1 ∧ ¬ IsNLSSolutionAt 1 p2Lit 0 1 := by
  intro p2Lit; refine ⟨p2PIV_isNLSSolutionAt (by norm_num) (by norm_num), ?_⟩
  intro hlit; rw [isNLSSolutionAt_def, isSignedNLSSolutionAt_def] at hlit
  rcases hlit with ⟨pt, -, pxx, -, hpxx, hpt, heq⟩
  have ht_const : (fun r : ℝ ↦ p2Lit 0 r) =ᶠ[nhds (1 : ℝ)] (fun _ ↦ (-1 : ℂ)) := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hr103 : ((r ^ (10 / 3 : ℝ) : ℝ) : ℂ) = (r : ℂ) * ((r ^ (7 / 3 : ℝ) : ℝ) : ℂ) := by
      rw [show (10 / 3 : ℝ) = 7 / 3 + 1 by norm_num]; exact rpow_add_one_of_pos hr
    dsimp only [p2Lit]; rw [hr103]
    simp only [Complex.ofReal_zero, zero_pow (by norm_num : 8 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, Complex.exp_zero, mul_one]
    field_simp [(by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0), ofReal_rpow_ne_zero hr]; ring
  have hpt_val : pt = 0 :=
    hpt.unique ((hasDerivAt_const (1 : ℝ) (-1 : ℂ)).congr_of_eventuallyEq ht_const)
  have hp01 : p2Lit 0 1 = -1 := ht_const.self_of_nhds
  let N1 : ℝ → ℂ := fun u ↦ ((u : ℂ) ^ 4 + 18 * (u : ℂ) ^ 2 + 405) -
    12 * (I * (u : ℂ) + 3) * ((u : ℂ) ^ 2 + 9)
  let N2 : ℝ → ℂ := fun u ↦ (u : ℂ) * ((u : ℂ) ^ 4 + 18 * (u : ℂ) ^ 2 + 405) -
    9 * (27 - 18 * (u : ℂ) ^ 2 - (u : ℂ) ^ 4)
  let D : ℝ → ℂ := fun u ↦ 3 * ((u : ℂ) ^ 4 + 54 * (u : ℂ) ^ 2 + 81) ^ 2
  let E : ℝ → ℂ := fun u ↦ Complex.exp (-(1 / 3 : ℂ) * I * (u : ℂ))
  let G : ℝ → ℂ := fun u ↦ (N1 u * N2 u) / D u * E u
  let dN1 : ℝ → ℂ := fun u ↦ (4 * (u : ℂ) ^ 3 + 36 * (u : ℂ)) -
    12 * (I * ((u : ℂ) ^ 2 + 9) + (I * (u : ℂ) + 3) * (2 * (u : ℂ)))
  let dN2 : ℝ → ℂ := fun u ↦ ((u : ℂ) ^ 4 + 18 * (u : ℂ) ^ 2 + 405) +
    (u : ℂ) * (4 * (u : ℂ) ^ 3 + 36 * (u : ℂ)) - 9 * (-36 * (u : ℂ) - 4 * (u : ℂ) ^ 3)
  let dD : ℝ → ℂ := fun u ↦
    6 * ((u : ℂ) ^ 4 + 54 * (u : ℂ) ^ 2 + 81) * (4 * (u : ℂ) ^ 3 + 108 * (u : ℂ))
  let dG : ℝ → ℂ := fun u ↦ (((dN1 u * N2 u + N1 u * dN2 u) * D u - (N1 u * N2 u) * dD u) /
    D u ^ 2 - (1 / 3 : ℂ) * I * ((N1 u * N2 u) / D u)) * E u
  have hG_deriv : ∀ u : ℝ, D u ≠ 0 → HasDerivAt G (dG u) u := fun u hDu ↦ by
    have hN1 : HasDerivAt N1 (dN1 u) u := by
      convert (((hasDerivAt_ofReal_pow 4 u).add ((hasDerivAt_ofReal_pow 2 u).const_mul
        18)).add_const 405).sub (((((hasDerivAt_ofReal u).const_mul I).add_const 3).mul
        ((hasDerivAt_ofReal_pow 2 u).add_const 9)).const_mul 12) using 1
      · funext s; simp only [N1, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
      · dsimp only [dN1]; ring
    have hN2 : HasDerivAt N2 (dN2 u) u := by
      convert ((hasDerivAt_ofReal u).mul (((hasDerivAt_ofReal_pow 4 u).add
        ((hasDerivAt_ofReal_pow 2 u).const_mul 18)).add_const 405)).sub
        (((((hasDerivAt_ofReal_pow 2 u).const_mul 18).const_sub 27).sub
          (hasDerivAt_ofReal_pow 4 u)).const_mul 9) using 1
      dsimp only [dN2]; simp only [Pi.add_apply]; ring
    have hDd : HasDerivAt D (dD u) u := by
      convert (((((hasDerivAt_ofReal_pow 4 u).add ((hasDerivAt_ofReal_pow 2 u).const_mul
        54)).add_const 81).pow 2).const_mul 3) using 1
      dsimp only [dD]; simp only [Pi.add_apply]; ring
    have hEd : HasDerivAt E (-(1 / 3 : ℂ) * I * E u) u := by
      convert ((hasDerivAt_ofReal u).const_mul (-(1 / 3 : ℂ) * I)).cexp using 1
      dsimp only [E]; ring
    convert ((hN1.mul hN2).div hDd hDu).mul hEd using 1
    dsimp only [dG]; simp only [Pi.mul_apply, Pi.div_apply]; ring
  have hD_pos : ∀ y : ℝ, D (y ^ 2) ≠ 0 := fun y ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (by
    exact_mod_cast (by positivity : (0 : ℝ) < (y ^ 2) ^ 4 + 54 * (y ^ 2) ^ 2 + 81).ne'))
  have hp_eq_G : ∀ y : ℝ, p2Lit y 1 = G (y ^ 2) := fun y ↦ by
    dsimp only [p2Lit, G, N1, N2, D, E]
    simp only [Complex.ofReal_one, Real.one_rpow, one_pow, mul_one, Complex.ofReal_pow]; congr 1
    · have hD0 : ((y : ℂ) ^ 8 + 54 * (y : ℂ) ^ 4 + 81) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < y ^ 8 + 54 * y ^ 4 + 81).ne'
      rw [show ((y : ℂ) ^ 2) ^ 4 + 54 * ((y : ℂ) ^ 2) ^ 2 + 81 =
        (y : ℂ) ^ 8 + 54 * (y : ℂ) ^ 4 + 81 by ring]; field_simp [hD0]; ring
    · congr 1; ring
  have hdx_eq : (fun y : ℝ ↦ dx p2Lit y 1) = (fun y : ℝ ↦ (y : ℂ) * (2 * dG (y ^ 2))) := by
    funext y; rw [dx_def]; let sqf : ℝ → ℝ := fun z ↦ z ^ 2
    have hcomp := HasDerivAt.scomp y (hG_deriv (sqf y) (hD_pos y))
      (by simpa [sqf] using hasDerivAt_pow 2 y : HasDerivAt sqf (2 * y) y)
    rw [show (fun z : ℝ ↦ p2Lit z 1) = G ∘ sqf from funext hp_eq_G, hcomp.deriv,
      Complex.real_smul]; push_cast; ring
  have hdG_cont : ContinuousAt (fun y : ℝ ↦ 2 * dG (y ^ 2)) 0 := by
    have hD0 : D (0 ^ 2) ≠ 0 := hD_pos 0; dsimp only [dG, N1, N2, D, E, dN1, dN2, dD] at hD0 ⊢
    fun_prop (disch := first | exact hD0 | exact pow_ne_zero 2 hD0)
  have hpxx_val : pxx = 2 * dG 0 := by
    have hd := hasDerivAt_ofReal_mul_continuousAt_zero hdG_cont
    rw [← hdx_eq] at hd; simpa only [sq, mul_zero] using hpxx.unique hd
  have hdG0 : dG 0 = (5 / 3 : ℂ) + (5 / 3 : ℂ) * I := by
    dsimp only [dG, N1, N2, D, E, dN1, dN2, dD]
    norm_num [Complex.ofReal_zero, Complex.exp_zero]; ring
  rw [hpt_val, hpxx_val, hdG0, hp01] at heq
  simp only [Complex.ofReal_one, norm_neg, norm_one, one_pow, mul_one] at heq
  have hre := congrArg Complex.re heq; simp at hre

/-! ### Section 4: Rational Algebraic Soliton (`ratp`) -/

/-- Rational algebraic soliton `ratp` arising from the seed
`F(η) = (2 / 3) ln(a / η - (a / 3) η³)`, `A = 3 / 4`, `φ₀ = -1`, `m = (9 / 8) √b`. -/
noncomputable def ratp (b : ℝ) (sb : ℂ) (a varphi₀ : ℝ) (x t : ℝ) : ℂ :=
  (6 * I * (a : ℂ) * (x : ℂ) * (t : ℂ) + 2 * (a : ℂ) * (b : ℂ) * (x : ℂ) ^ 3 + 3 * (b : ℂ)) /
    (sb * ((a : ℂ) * (x : ℂ) ^ 4 - 3 * (a : ℂ) * (t : ℂ) ^ 2 - 3 * (x : ℂ))) *
    Complex.exp (2 * I * (varphi₀ : ℂ))

theorem ratp_def (b : ℝ) (sb : ℂ) (a varphi₀ : ℝ) (x t : ℝ) :
    ratp b sb a varphi₀ x t =
      (6 * I * (a : ℂ) * (x : ℂ) * (t : ℂ) + 2 * (a : ℂ) * (b : ℂ) * (x : ℂ) ^ 3 + 3 * (b : ℂ)) /
        (sb * ((a : ℂ) * (x : ℂ) ^ 4 - 3 * (a : ℂ) * (t : ℂ) ^ 2 - 3 * (x : ℂ))) *
        Complex.exp (2 * I * (varphi₀ : ℂ)) := by rfl

/-- For all real `(x, t)` off the polar locus `a x⁴ - 3 a t² - 3 x = 0`, `b = ±1`, and `sb² = b`,
`ratp` solves the signed NLS equation `p_t + (1/2) b i p_{xx} - i b |p|^2 p = 0` (`q = b p^*`). -/
theorem ratp_isSignedNLSSolutionAt {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (hden : a * x ^ 4 - 3 * a * t ^ 2 - 3 * x ≠ 0) :
    IsSignedNLSSolutionAt b b (ratp b sb a varphi₀) x t := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  let C : ℂ := Complex.exp (2 * I * (varphi₀ : ℂ)) / sb
  let N : ℝ → ℝ → ℂ := fun y r ↦
    6 * I * (a : ℂ) * (y : ℂ) * (r : ℂ) + 2 * (a : ℂ) * (b : ℂ) * (y : ℂ) ^ 3 + 3 * (b : ℂ)
  let D : ℝ → ℝ → ℂ := fun y r ↦ (a : ℂ) * (y : ℂ) ^ 4 - 3 * (a : ℂ) * (r : ℂ) ^ 2 - 3 * (y : ℂ)
  let Nx : ℝ → ℂ := fun y ↦ 6 * I * (a : ℂ) * (t : ℂ) + 6 * (a : ℂ) * (b : ℂ) * (y : ℂ) ^ 2
  let Dx : ℝ → ℂ := fun y ↦ 4 * (a : ℂ) * (y : ℂ) ^ 3 - 3
  have hrat_eq : ∀ y r : ℝ, ratp b sb a varphi₀ y r = (N y r / D y r) * C := fun y r ↦ by
    rw [ratp_def]; dsimp only [N, D, C]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hD0 : D x t ≠ 0 := by dsimp only [D]; exact_mod_cast hden
  have hNx_d : ∀ y : ℝ, HasDerivAt (fun z ↦ N z t) (Nx y) y := fun y ↦ by
    convert (((((hasDerivAt_ofReal y).const_mul (6 * I * (a : ℂ))).mul_const (t : ℂ)).add
      ((hasDerivAt_ofReal_pow 3 y).const_mul (2 * (a : ℂ) * (b : ℂ)))).add_const (3 * (b : ℂ)))
      using 1; ring
  have hDx_d : ∀ y : ℝ, HasDerivAt (fun z ↦ D z t) (Dx y) y := fun y ↦ by
    convert ((((hasDerivAt_ofReal_pow 4 y).const_mul (a : ℂ)).sub_const
      (3 * (a : ℂ) * (t : ℂ) ^ 2)).sub ((hasDerivAt_ofReal y).const_mul 3)) using 1; ring
  have hpx_nhds : ∀ᶠ y : ℝ in nhds x, HasDerivAt (fun z ↦ ratp b sb a varphi₀ z t)
      (((Nx y * D y t - N y t * Dx y) / D y t ^ 2) * C) y := by
    have hD_nhds : ∀ᶠ y : ℝ in nhds x, D y t ≠ 0 :=
      ((by fun_prop : Continuous fun y : ℝ ↦
        a * y ^ 4 - 3 * a * t ^ 2 - 3 * y).continuousAt.eventually_ne hden).mono fun _ h ↦ by
        dsimp only [D]; exact_mod_cast h
    filter_upwards [hD_nhds] with y hy
    rw [show (fun z ↦ ratp b sb a varphi₀ z t) = (fun z ↦ (N z t / D z t) * C) from
      funext fun z ↦ hrat_eq z t]
    exact ((hNx_d y).div (hDx_d y) hy).mul_const C
  have hpx := hpx_nhds.self_of_nhds
  have hpxx : HasDerivAt (fun y ↦ dx (ratp b sb a varphi₀) y t)
      ((((12 * (a : ℂ) * (b : ℂ) * (x : ℂ) * D x t - N x t * (12 * (a : ℂ) * (x : ℂ) ^ 2)) *
          D x t ^ 2 - (Nx x * D x t - N x t * Dx x) * (2 * D x t * Dx x)) /
          (D x t ^ 2) ^ 2) * C) x := by
    have hNxx : HasDerivAt Nx (12 * (a : ℂ) * (b : ℂ) * (x : ℂ)) x := by
      convert ((hasDerivAt_ofReal_pow 2 x).const_mul (6 * (a : ℂ) * (b : ℂ))).const_add
        (6 * I * (a : ℂ) * (t : ℂ)) using 1; ring
    have hDxx : HasDerivAt Dx (12 * (a : ℂ) * (x : ℂ) ^ 2) x := by
      convert ((hasDerivAt_ofReal_pow 3 x).const_mul (4 * (a : ℂ))).sub_const 3 using 1; ring
    have hnum_d : HasDerivAt (fun y ↦ Nx y * D y t - N y t * Dx y) (12 * (a : ℂ) * (b : ℂ) *
        (x : ℂ) * D x t - N x t * (12 * (a : ℂ) * (x : ℂ) ^ 2)) x := by
      convert (hNxx.mul (hDx_d x)).sub ((hNx_d x).mul hDxx) using 1; ring
    have hden_d : HasDerivAt (fun y ↦ D y t ^ 2) (2 * D x t * Dx x) x := by
      convert (hDx_d x).pow 2 using 1; ring
    exact ((hnum_d.div hden_d (pow_ne_zero 2 hD0)).mul_const C).congr_of_eventuallyEq
      (hpx_nhds.mono fun y hy ↦ by dsimp only; rw [dx_def]; exact hy.deriv)
  have hpt : HasDerivAt (fun r ↦ ratp b sb a varphi₀ x r) ((((6 * I * (a : ℂ) * (x : ℂ)) *
      D x t - N x t * (-6 * (a : ℂ) * (t : ℂ))) / D x t ^ 2) * C) t := by
    have hNt : HasDerivAt (fun r ↦ N x r) (6 * I * (a : ℂ) * (x : ℂ)) t := by
      convert (((hasDerivAt_ofReal t).const_mul (6 * I * (a : ℂ) * (x : ℂ))).add_const
        (2 * (a : ℂ) * (b : ℂ) * (x : ℂ) ^ 3)).add_const (3 * (b : ℂ)) using 1; ring
    have hDt : HasDerivAt (fun r ↦ D x r) (-6 * (a : ℂ) * (t : ℂ)) t := by
      convert (((hasDerivAt_ofReal_pow 2 t).const_mul (3 * (a : ℂ))).const_sub
        ((a : ℂ) * (x : ℂ) ^ 4)).sub_const (3 * (x : ℂ)) using 1; ring
    rw [show (fun r ↦ ratp b sb a varphi₀ x r) = (fun r ↦ (N x r / D x r) * C) from
      funext fun r ↦ hrat_eq x r]; exact (hNt.div hDt hD0).mul_const C
  rw [isSignedNLSSolutionAt_def]; refine ⟨_, _, _, hpx, hpxx, hpt, ?_⟩
  have hC_unit : C * starRingEnd ℂ C = 1 := by
    dsimp only [C]
    rw [show Complex.exp (2 * I * (varphi₀ : ℂ)) = Complex.exp (I * ((2 * varphi₀ : ℝ) : ℂ)) by
      congr 1; push_cast; ring, map_div₀, div_mul_div_comm, exp_I_mul_ofReal_unit,
      sb_mul_conj_eq_one hb hsb, div_one]
  have hnorm : ((‖ratp b sb a varphi₀ x t‖ ^ 2 : ℝ) : ℂ) =
      (N x t * starRingEnd ℂ (N x t)) / D x t ^ 2 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hrat_eq, map_mul, map_div₀,
      show starRingEnd ℂ (D x t) = D x t by dsimp only [D]; simp [map_ofNat]]
    rw [show (N x t / D x t) * C * (starRingEnd ℂ (N x t) / D x t * starRingEnd ℂ C) =
      (N x t * starRingEnd ℂ (N x t)) / D x t ^ 2 * (C * starRingEnd ℂ C) by field_simp [hD0],
      hC_unit, mul_one]
  have hN_conj : starRingEnd ℂ (N x t) = -6 * I * (a : ℂ) * (x : ℂ) * (t : ℂ) +
      2 * (a : ℂ) * (b : ℂ) * (x : ℂ) ^ 3 + 3 * (b : ℂ) := by dsimp only [N]; simp [map_ofNat]
  rw [hnorm, hrat_eq, hN_conj]; set D0 := D x t; field_simp [hD0]; dsimp only [D0, N, D, Nx, Dx]
  rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;>
    (rw [hb1]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring)

/-- At `b = 1` and `sb = 1`, `ratp` solves the focusing NLS equation `IsNLSSolutionAt 1` for all
real `(x, t)` with `a x⁴ - 3 a t² - 3 x ≠ 0`. -/
theorem ratp_isNLSSolutionAt {a varphi₀ x t : ℝ} (hden : a * x ^ 4 - 3 * a * t ^ 2 - 3 * x ≠ 0) :
    IsNLSSolutionAt 1 (ratp 1 1 a varphi₀) x t := by
  rw [isNLSSolutionAt_def]; exact ratp_isSignedNLSSolutionAt (by norm_num) (by norm_num) hden

/-- For all real `(x, t)` off the polar locus `a x⁴ - 3 a t² - 3 x = 0`, `b = ±1`, and `sb² = b`,
`(ratp, b · ratp^*)` solves the AKNS system `IsAKNSSolutionAt b`. -/
theorem ratp_isAKNSSolutionAt {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (hden : a * x ^ 4 - 3 * a * t ^ 2 - 3 * x ≠ 0) :
    IsAKNSSolutionAt (b : ℂ) (ratp b sb a varphi₀)
      (fun y r ↦ (b : ℂ) * starRingEnd ℂ (ratp b sb a varphi₀ y r)) x t :=
  (isAKNSSolutionAt_scale_conj_iff_isSignedNLSSolutionAt b b _ x t).mpr
    (ratp_isSignedNLSSolutionAt hb hsb hden)

/-- Bridge identity connecting `ratp` to the Case 2 Painlevé IV soliton field `pivP` with seed
`F₁(η) = 2 (η⁴ + 1) / (η (η⁴ - 3))`, `A = 3 / 4`, `m = (9 / 8) sb`, and `φ₀ = -1`. -/
theorem ratp_eq_pivP {b a varphi₀ x t : ℝ} {sb : ℂ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = (b : ℂ)) (ht : 0 < t) (hx : x ≠ 0)
    (h3 : x ^ 4 - 3 * t ^ 2 ≠ 0) (hden : a * x ^ 4 - 3 * a * t ^ 2 - 3 * x ≠ 0) :
    let F₁ : ℝ → ℂ := fun η ↦ 2 * ((η : ℂ) ^ 4 + 1) / ((η : ℂ) * ((η : ℂ) ^ 4 - 3))
    let F₂ : ℝ → ℂ := fun η ↦
      2 * (-((η : ℂ) ^ 8) - 14 * (η : ℂ) ^ 4 + 3) / ((η : ℂ) ^ 2 * ((η : ℂ) ^ 4 - 3) ^ 2)
    let E : ℝ → ℂ := fun η ↦
      ((1 - I * (b : ℂ) * (η : ℂ) ^ 2) / (1 + I * (b : ℂ) * (η : ℂ) ^ 2)) *
        Complex.exp (2 * I * (varphi₀ : ℂ))
    let tPow : ℝ → ℂ := fun r ↦ (Real.sqrt r : ℂ)⁻¹
    let U : ℝ → ℝ → ℂ := fun y r ↦ -((a : ℂ) * ((y : ℂ) ^ 4 - 3 * (r : ℂ) ^ 2) / (3 * (y : ℂ)))
    ratp b sb a varphi₀ x t =
      pivP b 0 ((3 / 4 : ℝ) : ℂ) ((9 / 8 : ℂ) * sb) F₁ F₂ E tPow U x t := by
  intro F₁ F₂ E tPow U
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hsb0 : sb ≠ 0 := sb_ne_zero hb hsb
  rcases pivEta_zero_parts (b := b) ht hx with ⟨-, hη0, hst, hst_sq, hx_eq⟩
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have h1η : (pivEta b 0 x t : ℂ) ^ 4 + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < pivEta b 0 x t ^ 4 + 1).ne'
  have h3η : (pivEta b 0 x t : ℂ) ^ 4 - 3 ≠ 0 := fun h0 ↦
    (by exact_mod_cast h3 : (x : ℂ) ^ 4 - 3 * (t : ℂ) ^ 2 ≠ 0)
      (by rw [hx_eq, ← hst_sq]; linear_combination (Real.sqrt t : ℂ) ^ 4 * h0)
  have h1p : 1 + I * (b : ℂ) * (pivEta b 0 x t : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [← Complex.ofReal_pow] at hre
  have hdenC : (a : ℂ) * (x : ℂ) ^ 4 - 3 * (a : ℂ) * (t : ℂ) ^ 2 - 3 * (x : ℂ) ≠ 0 := by
    exact_mod_cast hden
  have hratio : (U x t - 1) / (U x t + 1) =
      (-((a : ℂ) * ((x : ℂ) ^ 4 - 3 * (t : ℂ) ^ 2)) - 3 * (x : ℂ)) /
      (-((a : ℂ) * ((x : ℂ) ^ 4 - 3 * (t : ℂ) ^ 2)) + 3 * (x : ℂ)) := by
    dsimp only [U]
    rw [show -((a : ℂ) * ((x : ℂ) ^ 4 - 3 * (t : ℂ) ^ 2) / (3 * (x : ℂ))) =
      (-((a : ℂ) * ((x : ℂ) ^ 4 - 3 * (t : ℂ) ^ 2))) / (3 * (x : ℂ)) by ring]
    exact div_sub_one_div_add_one (mul_ne_zero (by norm_num) hxC)
      (by convert neg_ne_zero.mpr hdenC using 1; ring)
  rw [ratp_def, pivP_def, pivPhase_zero, one_mul, hratio]
  dsimp only [F₁, F₂, E, tPow]; rw [← mul_assoc]; congr 1
  rw [show -((a : ℂ) * ((x : ℂ) ^ 4 - 3 * (t : ℂ) ^ 2)) + 3 * (x : ℂ) =
    -((a : ℂ) * (x : ℂ) ^ 4 - 3 * (a : ℂ) * (t : ℂ) ^ 2 - 3 * (x : ℂ)) by ring, hx_eq, ← hst_sq]
  rw [hx_eq, ← hst_sq] at hdenC
  generalize (pivEta b 0 x t : ℂ) = η at hη0 h1η h3η h1p hdenC ⊢
  generalize (Real.sqrt t : ℂ) = s at hst hdenC ⊢
  set p1 := η ^ 4 + 1; set p3 := η ^ 4 - 3; set q1 := 1 + I * (b : ℂ) * η ^ 2
  set D := (a : ℂ) * (η * s) ^ 4 - 3 * (a : ℂ) * (s ^ 2) ^ 2 - 3 * (η * s)
  push_cast; field_simp [hsb0, hst, hη0, h1η, h3η, h1p, hdenC]; dsimp only [p1, p3, q1, D]
  rcases sq_eq_one_iff.mp hbC with hb1 | hb1 <;> (rw [hb1]; ring_nf; simp only [Complex.I_sq]; ring)

/-- At `b = -1` and `sb = I`, `ratp` solves the defocusing signed NLS equation
`IsSignedNLSSolutionAt (-1) (-1)` at `(x, t) = (1, 0)` (with `a = 1`, `φ₀ = 0`), but does not
solve the focusing/literal `eq:nls` (`IsNLSSolutionAt (-1)`), witnessing the `q = b p^*` sign. -/
theorem eq_ratp_b_neg_one_nls_counterexample :
    IsSignedNLSSolutionAt (-1) (-1) (ratp (-1) I 1 0) 1 0 ∧
    ¬ IsNLSSolutionAt (-1) (ratp (-1) I 1 0) 1 0 := by
  have hsol : IsSignedNLSSolutionAt (-1) (-1) (ratp (-1) I 1 0) 1 0 :=
    ratp_isSignedNLSSolutionAt (by norm_num) (by simp) (by norm_num)
  refine ⟨hsol, not_isNLSSolutionAt_of_isSignedNLSSolutionAt_neg hsol ?_⟩
  rw [ratp_def]; simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  have hnum : (6 * I * (1 : ℂ) * 1 * 0 + 2 * 1 * (-1) * 1 ^ 3 + 3 * (-1)) ≠ 0 := by norm_num
  have hden : I * ((1 : ℂ) * 1 ^ 4 - 3 * 1 * 0 ^ 2 - 3 * 1) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; norm_num at him
  exact mul_ne_zero (div_ne_zero hnum hden) (Complex.exp_ne_zero _)

end Papers.arxiv_2602_04498

end
