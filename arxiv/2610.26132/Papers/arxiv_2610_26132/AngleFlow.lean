module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2610_26132.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angle Parametrization and Artificial-Time Flow on Compactified State Space

This module constructs the global `C^∞` trigonometric angle parametrization
`angleParam q : ℝ → ℝ × ℝ` of the compactified curve `z ^ q + w ^ q = 1`, its inverse
`angleOfPoint` on `ℬ_q`, the lifted angular velocity `angularVelocity f q`, and endpoint
nonvanishing for degree `≥ 2`.

## Main declarations

- `Papers.«arxiv-2610.26132».trigNormPow`, `Papers.«arxiv-2610.26132».angleParam`,
  `Papers.«arxiv-2610.26132».angleOfPoint`:
  global smooth parametrization of `z ^ q + w ^ q = 1` and inverse on `ℬ_q`.
- `Papers.«arxiv-2610.26132».deriv_angleParam`, `Papers.«arxiv-2610.26132».angularVelocity`,
  `Papers.«arxiv-2610.26132».angleParam_vectorField_eq`,
  `Papers.«arxiv-2610.26132».angularVelocity_ne_zero_at_endpoints`:
  derivatives of the angle parametrization and lifted angular velocity.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 4,
`\label{eq:compactified_artificial_time_system}`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Smooth Global Angle Parametrization of `z ^ q + w ^ q = 1` -/

/-- Trigonometric `q`-norm `N_q(α) = (sin α) ^ q + (cos α) ^ q`, strictly positive for positive
even `q`. -/
noncomputable def trigNormPow (q : ℕ) (α : ℝ) : ℝ :=
  Real.sin α ^ q + Real.cos α ^ q

/-- Definitional formula for `trigNormPow`. -/
theorem trigNormPow_def (q : ℕ) (α : ℝ) :
    trigNormPow q α = Real.sin α ^ q + Real.cos α ^ q := rfl

/-- Positivity of `trigNormPow` for positive even `q`. -/
theorem trigNormPow_pos {q : ℕ} (hq : Even q) (_hq0 : 0 < q) (α : ℝ) :
    0 < trigNormPow q α := by
  dsimp [trigNormPow]
  have hs : 0 ≤ Real.sin α ^ q := hq.pow_nonneg _
  have hc : 0 ≤ Real.cos α ^ q := hq.pow_nonneg _
  rcases eq_or_ne (Real.sin α) 0 with hsin | hsin
  · have hcos2 : Real.cos α ^ 2 = 1 := by
      have hsc := Real.sin_sq_add_cos_sq α
      rw [hsin, zero_pow two_ne_zero, zero_add] at hsc
      exact hsc
    have hcos_ne : Real.cos α ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hcos2; norm_num at hcos2
    have hcp : 0 < Real.cos α ^ q := lt_of_le_of_ne hc (pow_ne_zero q hcos_ne).symm
    linarith
  · have hsp : 0 < Real.sin α ^ q := lt_of_le_of_ne hs (pow_ne_zero q hsin).symm
    linarith

/-- Smoothness of `trigNormPow`. -/
theorem contDiff_trigNormPow (q : ℕ) : ContDiff ℝ ⊤ (trigNormPow q) := by
  unfold trigNormPow
  fun_prop

/-- Smooth angle parametrization `Ψ(α) = (sin α, cos α) / ((sin α)^q + (cos α)^q)^(1/q)` of
`z ^ q + w ^ q = 1`. -/
noncomputable def angleParam (q : ℕ) (α : ℝ) : ℝ × ℝ :=
  (Real.sin α / trigNormPow q α ^ ((1 : ℝ) / q),
   Real.cos α / trigNormPow q α ^ ((1 : ℝ) / q))

/-- Definitional formula for `angleParam`. -/
theorem angleParam_def (q : ℕ) (α : ℝ) :
    angleParam q α =
      (Real.sin α / trigNormPow q α ^ ((1 : ℝ) / q),
       Real.cos α / trigNormPow q α ^ ((1 : ℝ) / q)) := rfl

/-- Smoothness of `angleParam`. -/
theorem contDiff_angleParam {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    ContDiff ℝ ⊤ (angleParam q) := by
  unfold angleParam
  have hpos : ∀ α : ℝ, trigNormPow q α ≠ 0 := fun α ↦ (trigNormPow_pos hq hq0 α).ne'
  have hpow : ContDiff ℝ ⊤ (fun α ↦ trigNormPow q α ^ ((1 : ℝ) / q)) :=
    (contDiff_trigNormPow q).rpow_const_of_ne hpos
  have hpow_ne : ∀ α : ℝ, trigNormPow q α ^ ((1 : ℝ) / q) ≠ 0 := fun α ↦
    (Real.rpow_pos_of_pos (trigNormPow_pos hq hq0 α) _).ne'
  exact ContDiff.prodMk (Real.contDiff_sin.div hpow hpow_ne) (Real.contDiff_cos.div hpow hpow_ne)

/-- `angleParam q α` lies on the curve `z ^ q + w ^ q = 1` for all `α : ℝ`. -/
theorem angleParam_pow_sum {q : ℕ} (hq : Even q) (hq0 : 0 < q) (α : ℝ) :
    (angleParam q α).1 ^ q + (angleParam q α).2 ^ q = 1 := by
  dsimp [angleParam]
  have hN : 0 < trigNormPow q α := trigNormPow_pos hq hq0 α
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hden : (trigNormPow q α ^ ((1 : ℝ) / q)) ^ q = trigNormPow q α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hq_ne, Real.rpow_one]
  rw [div_pow, div_pow, hden, ← add_div]
  exact div_self hN.ne'

/-- `angleParam q` maps `[-π / 2, π / 2]` into `compactStateSpace q`. -/
theorem angleParam_mem_compactStateSpace {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {α : ℝ} (hα : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    angleParam q α ∈ compactStateSpace q := by
  rw [mem_compactStateSpace_iff]
  refine ⟨angleParam_pow_sum hq hq0 α, ?_⟩
  dsimp [angleParam]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc hα)
    (Real.rpow_nonneg (trigNormPow_pos hq hq0 α).le _)

/-- Strict positivity of `(angleParam q α).2` on `(-π / 2, π / 2)`. -/
theorem angleParam_snd_pos {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {α : ℝ} (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < (angleParam q α).2 := by
  dsimp [angleParam]
  exact div_pos (Real.cos_pos_of_mem_Ioo hα)
    (Real.rpow_pos_of_pos (trigNormPow_pos hq hq0 α) _)

/-- Inverse angle map from `ℬ_q` to `[-π / 2, π / 2]`. -/
noncomputable def angleOfPoint (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then Real.arctan (p.1 / p.2)
  else if 0 ≤ p.1 then Real.pi / 2
  else -(Real.pi / 2)

/-- Definitional formula for `angleOfPoint`. -/
theorem angleOfPoint_def (p : ℝ × ℝ) :
    angleOfPoint p =
      if 0 < p.2 then Real.arctan (p.1 / p.2)
      else if 0 ≤ p.1 then Real.pi / 2
      else -(Real.pi / 2) := rfl

/-- `angleOfPoint` takes values in `[-π / 2, π / 2]`. -/
theorem angleOfPoint_mem_Icc (p : ℝ × ℝ) :
    angleOfPoint p ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  dsimp [angleOfPoint]
  split_ifs
  · exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩

/-- Right inverse property `angleParam q (angleOfPoint p) = p` on `ℬ_q`. -/
theorem angleParam_angleOfPoint {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {p : ℝ × ℝ} (hp : p ∈ compactStateSpace q) :
    angleParam q (angleOfPoint p) = p := by
  rw [mem_compactStateSpace_iff] at hp
  dsimp [angleOfPoint, angleParam]
  split_ifs with hw hz
  · have hcos : 0 < Real.cos (Real.arctan (p.1 / p.2)) :=
      Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have htan : Real.sin (Real.arctan (p.1 / p.2)) =
        (p.1 / p.2) * Real.cos (Real.arctan (p.1 / p.2)) := by
      have h1 : Real.sin (Real.arctan (p.1 / p.2)) / Real.cos (Real.arctan (p.1 / p.2)) =
          p.1 / p.2 := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      exact (div_eq_iff hcos.ne').mp h1
    have hN : trigNormPow q (Real.arctan (p.1 / p.2)) =
        (Real.cos (Real.arctan (p.1 / p.2)) / p.2) ^ q := by
      dsimp [trigNormPow]
      rw [htan, mul_pow, ← add_one_mul]
      have h1 : (p.1 / p.2) ^ q + 1 = (1 / p.2) ^ q := by
        rw [div_pow, one_div_pow]
        field_simp [hw.ne']
        exact hp.1
      rw [h1, ← mul_pow, one_div, mul_comm, ← div_eq_mul_inv]
    have hbase : 0 < Real.cos (Real.arctan (p.1 / p.2)) / p.2 := div_pos hcos hw
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    have hden : trigNormPow q (Real.arctan (p.1 / p.2)) ^ ((1 : ℝ) / q) =
        Real.cos (Real.arctan (p.1 / p.2)) / p.2 := by
      rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le, mul_one_div_cancel hq_ne,
        Real.rpow_one]
    ext
    · rw [htan, hden]; field_simp [hw.ne', hcos.ne']
    · rw [hden]; field_simp [hw.ne', hcos.ne']
  · have hw0 : p.2 = 0 := le_antisymm (not_lt.mp hw) hp.2
    have hp1q : p.1 ^ q = 1 := by simpa [hw0, zero_pow hq0.ne'] using hp.1
    have hp1_abs : |p.1| = 1 := by
      have hpow_abs : |p.1| ^ q = 1 ^ q := by rw [hq.pow_abs p.1, hp1q, one_pow]
      exact (pow_left_inj₀ (abs_nonneg _) zero_le_one hq0.ne').mp hpow_abs
    have hp1 : p.1 = 1 := by rwa [abs_of_nonneg hz] at hp1_abs
    ext <;> simp [trigNormPow, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_pow hq0.ne',
      hp1, hw0]
  · have hw0 : p.2 = 0 := le_antisymm (not_lt.mp hw) hp.2
    have hp1q : p.1 ^ q = 1 := by simpa [hw0, zero_pow hq0.ne'] using hp.1
    have hp1_abs : |p.1| = 1 := by
      have hpow_abs : |p.1| ^ q = 1 ^ q := by rw [hq.pow_abs p.1, hp1q, one_pow]
      exact (pow_left_inj₀ (abs_nonneg _) zero_le_one hq0.ne').mp hpow_abs
    have hp1 : p.1 = -1 := by
      rw [abs_of_neg (not_le.mp hz)] at hp1_abs; linarith
    ext <;> simp [trigNormPow, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
      Real.cos_pi_div_two, zero_pow hq0.ne', hq.neg_one_pow, hp1, hw0]

/-- Left inverse property `angleOfPoint (angleParam q α) = α` on `[-π / 2, π / 2]`. -/
theorem angleOfPoint_angleParam {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {α : ℝ} (hα : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    angleOfPoint (angleParam q α) = α := by
  dsimp [angleOfPoint, angleParam]
  have hN_pos : 0 < trigNormPow q α ^ ((1 : ℝ) / q) :=
    Real.rpow_pos_of_pos (trigNormPow_pos hq hq0 α) _
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · have hcos : Real.cos (-(Real.pi / 2)) / trigNormPow q (-(Real.pi / 2)) ^ ((1 : ℝ) / q) = 0 := by
      simp [Real.cos_neg, Real.cos_pi_div_two]
    have hsin : Real.sin (-(Real.pi / 2)) / trigNormPow q (-(Real.pi / 2)) ^ ((1 : ℝ) / q) < 0 := by
      rw [Real.sin_neg, Real.sin_pi_div_two]
      exact div_neg_of_neg_of_pos (by norm_num) hN_pos
    split_ifs <;> linarith
  · rcases eq_or_lt_of_le hα.2 with rfl | hlt
    · have hcos : Real.cos (Real.pi / 2) / trigNormPow q (Real.pi / 2) ^ ((1 : ℝ) / q) = 0 := by
        simp [Real.cos_pi_div_two]
      have hsin : 0 ≤ Real.sin (Real.pi / 2) / trigNormPow q (Real.pi / 2) ^ ((1 : ℝ) / q) := by
        rw [Real.sin_pi_div_two]
        exact div_nonneg zero_le_one hN_pos.le
      split_ifs <;> linarith
    · have hcos : 0 < Real.cos α / trigNormPow q α ^ ((1 : ℝ) / q) :=
        div_pos (Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩) hN_pos
      split_ifs
      rw [div_div_div_cancel_right₀ hN_pos.ne', ← Real.tan_eq_sin_div_cos, Real.arctan_tan hgt hlt]

/-- Derivative identities for `angleParam q`. -/
theorem deriv_angleParam {q : ℕ} (hq : Even q) (hq0 : 0 < q) (α : ℝ) :
    deriv (fun s ↦ (angleParam q s).1) α =
      (angleParam q α).2 ^ (q - 1) * trigNormPow q α ^ (-(2 : ℝ) / q) ∧
    deriv (fun s ↦ (angleParam q s).2) α =
      -((angleParam q α).1 ^ (q - 1) * trigNormPow q α ^ (-(2 : ℝ) / q)) := by
  let Z := fun s ↦ (angleParam q s).1
  let W := fun s ↦ (angleParam q s).2
  have hZ_cd : ContDiff ℝ ⊤ Z := contDiff_fst.comp (contDiff_angleParam hq hq0)
  have hW_cd : ContDiff ℝ ⊤ W := contDiff_snd.comp (contDiff_angleParam hq hq0)
  have hZW : ∀ s : ℝ, Z s ^ q + W s ^ q = 1 := angleParam_pow_sum hq hq0
  have horth : Z α ^ (q - 1) * deriv Z α + W α ^ (q - 1) * deriv W α = 0 := by
    have hd : HasDerivAt (fun s ↦ Z s ^ q + W s ^ q)
        ((q : ℝ) * Z α ^ (q - 1) * deriv Z α + (q : ℝ) * W α ^ (q - 1) * deriv W α) α := by
      have h1 := ((hZ_cd.differentiable (by decide)).differentiableAt (x := α)).hasDerivAt.pow q
      have h2 := ((hW_cd.differentiable (by decide)).differentiableAt (x := α)).hasDerivAt.pow q
      exact (h1.add h2).congr_deriv (by ring)
    have hconst : deriv (fun s ↦ Z s ^ q + W s ^ q) α = 0 := by simp [funext hZW]
    rw [hd.deriv] at hconst
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    have hdiv := congrArg (· / (q : ℝ)) hconst
    simp only [add_div, zero_div] at hdiv
    have hq1 : ∀ x : ℝ, (q : ℝ) * x / (q : ℝ) = x := fun x ↦ mul_div_cancel_left₀ x hq_ne
    simpa only [mul_assoc, hq1] using hdiv
  have hwronsk : deriv Z α * W α - Z α * deriv W α = trigNormPow q α ^ (-(2 : ℝ) / q) := by
    have hcont_lhs : Continuous (fun s ↦ deriv Z s * W s - Z s * deriv W s) := by
      have hle : (1 + 1 : WithTop ℕ∞) ≤ ⊤ := by decide
      have hdZ : Continuous (deriv Z) :=
        (contDiff_succ_iff_deriv.mp (hZ_cd.of_le hle)).2.2.continuous
      have hdW : Continuous (deriv W) :=
        (contDiff_succ_iff_deriv.mp (hW_cd.of_le hle)).2.2.continuous
      exact (hdZ.mul hW_cd.continuous).sub (hZ_cd.continuous.mul hdW)
    have hcont_rhs : Continuous (fun s ↦ trigNormPow q s ^ (-(2 : ℝ) / q)) :=
      (contDiff_trigNormPow q).continuous.rpow_const fun s ↦
        Or.inl (trigNormPow_pos hq hq0 s).ne'
    have hdense : Dense { s : ℝ | Real.cos s ≠ 0 } := by
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨x₀, hx₀⟩ := hUne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
      by_cases hc0 : Real.cos x₀ = 0
      · let y := x₀ + min (ε / 2) (Real.pi / 4)
        have hyU : y ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          dsimp [y]
          rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hε) (by positivity))]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
        have hyc : Real.cos y ≠ 0 := by
          dsimp [y]
          rw [Real.cos_add, hc0, zero_mul, zero_sub]
          have hsin_ne : Real.sin x₀ ≠ 0 := by
            intro hs0
            have := Real.sin_sq_add_cos_sq x₀
            rw [hs0, hc0] at this; norm_num at this
          have hsin_pos : 0 < Real.sin (min (ε / 2) (Real.pi / 4)) :=
            Real.sin_pos_of_pos_of_lt_pi (lt_min (half_pos hε) (by positivity))
              (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
          exact neg_ne_zero.mpr (mul_ne_zero hsin_ne hsin_pos.ne')
        exact ⟨y, hyU, hyc⟩
      · exact ⟨x₀, hx₀, hc0⟩
    have heq_dense : Set.EqOn (fun s ↦ deriv Z s * W s - Z s * deriv W s)
        (fun s ↦ trigNormPow q s ^ (-(2 : ℝ) / q)) { s : ℝ | Real.cos s ≠ 0 } := by
      intro s hs
      have hN : 0 < trigNormPow q s := trigNormPow_pos hq hq0 s
      have hN_pow : 0 < trigNormPow q s ^ ((1 : ℝ) / q) := Real.rpow_pos_of_pos hN _
      have hWs : W s ≠ 0 := div_ne_zero hs hN_pow.ne'
      have hquot : HasDerivAt (fun r ↦ Z r / W r)
          ((deriv Z s * W s - Z s * deriv W s) / W s ^ 2) s :=
        ((hZ_cd.differentiable (by decide)).differentiableAt (x := s)).hasDerivAt.div
          ((hW_cd.differentiable (by decide)).differentiableAt (x := s)).hasDerivAt hWs
      have htan_eq : (fun r ↦ Z r / W r) = Real.tan := by
        ext r; dsimp [Z, W, angleParam]
        rw [div_div_div_cancel_right₀
          (Real.rpow_pos_of_pos (trigNormPow_pos hq hq0 r) _).ne', Real.tan_eq_sin_div_cos]
      rw [htan_eq] at hquot
      have heq_d := hquot.unique (Real.hasDerivAt_tan hs)
      have hW2 : W s ^ 2 = Real.cos s ^ 2 * trigNormPow q s ^ (-(2 : ℝ) / q) := by
        dsimp [W, angleParam]
        rw [div_pow, ← Real.rpow_natCast (trigNormPow q s ^ _), ← Real.rpow_mul hN.le,
          div_eq_mul_inv, ← Real.rpow_neg hN.le]
        ring_nf
      rw [div_eq_iff (pow_ne_zero 2 hWs)] at heq_d
      dsimp only
      rw [heq_d, hW2, one_div, inv_mul_cancel_left₀ (pow_ne_zero 2 hs)]
    have hcl : IsClosed {s : ℝ | deriv Z s * W s - Z s * deriv W s =
        trigNormPow q s ^ (-(2 : ℝ) / q)} := isClosed_eq hcont_lhs hcont_rhs
    have huniv : α ∈ Set.univ := Set.mem_univ α
    rw [← hdense.closure_eq] at huniv
    exact hcl.closure_subset_iff.mpr heq_dense huniv
  have h1 : Z α ^ q + W α ^ q = 1 := hZW α
  have hZq : Z α ^ q = Z α * Z α ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq0, pow_succ']
  have hWq : W α ^ q = W α * W α ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq0, pow_succ']
  change deriv Z α = _ ∧ deriv W α = _
  refine ⟨?_, ?_⟩
  · linear_combination W α ^ (q - 1) * hwronsk + Z α * horth -
      (h1 - hZq - hWq) * deriv Z α
  · linear_combination -Z α ^ (q - 1) * hwronsk + W α * horth -
      (h1 - hZq - hWq) * deriv W α

/-- Angular velocity `G(α)` lifting the compactified vector field along `angleParam q`. -/
noncomputable def angularVelocity (f : ℝ[X]) (q : ℕ) (α : ℝ) : ℝ :=
  let d := f.natDegree
  let ρ := integrabilityExponent d
  trigNormPow q α ^ ((2 : ℝ) / q) * (angleParam q α).2 ^ (2 + ρ - d) *
    MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (homogenizedPoly f d)

/-- Definitional formula for `angularVelocity`. -/
theorem angularVelocity_def (f : ℝ[X]) (q : ℕ) (α : ℝ) :
    angularVelocity f q α =
      trigNormPow q α ^ ((2 : ℝ) / q) *
        (angleParam q α).2 ^ (2 + integrabilityExponent f.natDegree - f.natDegree) *
        MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2]
          (homogenizedPoly f f.natDegree) := rfl

/-- Smoothness of `angularVelocity`. -/
theorem contDiff_angularVelocity (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    ContDiff ℝ ⊤ (angularVelocity f q) := by
  unfold angularVelocity
  have hpos : ∀ α : ℝ, trigNormPow q α ≠ 0 := fun α ↦ (trigNormPow_pos hq hq0 α).ne'
  have h1 : ContDiff ℝ ⊤ (fun α ↦ trigNormPow q α ^ ((2 : ℝ) / q)) :=
    (contDiff_trigNormPow q).rpow_const_of_ne hpos
  have hZ : ContDiff ℝ ⊤ (fun α ↦ (angleParam q α).1) :=
    contDiff_fst.comp (contDiff_angleParam hq hq0)
  have hW : ContDiff ℝ ⊤ (fun α ↦ (angleParam q α).2) :=
    contDiff_snd.comp (contDiff_angleParam hq hq0)
  have h2 : ContDiff ℝ ⊤ (fun α ↦ (angleParam q α).2 ^
      (2 + integrabilityExponent f.natDegree - f.natDegree)) := hW.pow _
  have h3 : ContDiff ℝ ⊤ (fun α ↦ MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2]
      (homogenizedPoly f f.natDegree)) := by
    simp only [eval_homogenizedPoly, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ContDiff.sum fun i _ ↦ ?_
    exact (contDiff_const.mul (hZ.pow i)).mul (hW.pow (f.natDegree - i))
  exact (h1.mul h2).mul h3

/-- Chain-rule compatibility between `angleParam`, `angularVelocity`, and `(F_z, F_w)`. -/
theorem angleParam_vectorField_eq (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q) (α : ℝ) :
    deriv (fun s ↦ (angleParam q s).1) α * angularVelocity f q α =
      MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (compactVectorFieldZ f q) ∧
    deriv (fun s ↦ (angleParam q s).2) α * angularVelocity f q α =
      MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (compactVectorFieldW f q) := by
  obtain ⟨hdZ, hdW⟩ := deriv_angleParam hq hq0 α
  have hN : 0 < trigNormPow q α := trigNormPow_pos hq hq0 α
  have hN_cancel : trigNormPow q α ^ (-(2 : ℝ) / q) * trigNormPow q α ^ ((2 : ℝ) / q) = 1 := by
    rw [← Real.rpow_add hN, neg_div, neg_add_cancel, Real.rpow_zero]
  let d := f.natDegree
  have hexp : (q - 1) + (2 + integrabilityExponent d - d) =
      q + 1 + integrabilityExponent d - d := by
    rw [integrabilityExponent_def]; omega
  dsimp [angularVelocity]
  rw [show compactVectorFieldZ f q =
        MvPolynomial.X 1 ^ (q + 1 + integrabilityExponent f.natDegree - f.natDegree) *
          homogenizedPoly f f.natDegree from rfl,
      show compactVectorFieldW f q =
        0 - MvPolynomial.X 0 ^ (q - 1) *
          MvPolynomial.X 1 ^ (2 + integrabilityExponent f.natDegree - f.natDegree) *
          homogenizedPoly f f.natDegree from rfl]
  simp only [map_mul, map_pow, map_sub, map_zero, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨?_, ?_⟩
  · rw [hdZ]
    calc (angleParam q α).2 ^ (q - 1) * trigNormPow q α ^ (-(2 : ℝ) / q) *
          (trigNormPow q α ^ ((2 : ℝ) / q) * (angleParam q α).2 ^
            (2 + integrabilityExponent d - d) *
            MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (homogenizedPoly f d))
        = (trigNormPow q α ^ (-(2 : ℝ) / q) * trigNormPow q α ^ ((2 : ℝ) / q)) *
            ((angleParam q α).2 ^ (q - 1) * (angleParam q α).2 ^
              (2 + integrabilityExponent d - d)) *
            MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (homogenizedPoly f d) := by
          ring
      _ = 1 * (angleParam q α).2 ^ ((q - 1) + (2 + integrabilityExponent d - d)) *
            MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (homogenizedPoly f d) := by
          rw [hN_cancel, ← pow_add]
      _ = (angleParam q α).2 ^ (q + 1 + integrabilityExponent d - d) *
            MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (homogenizedPoly f d) := by
          rw [one_mul, hexp]
  · rw [hdW]
    calc -((angleParam q α).1 ^ (q - 1) * trigNormPow q α ^ (-(2 : ℝ) / q)) *
          (trigNormPow q α ^ ((2 : ℝ) / q) * (angleParam q α).2 ^
            (2 + integrabilityExponent d - d) *
            MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (homogenizedPoly f d))
        = -((trigNormPow q α ^ (-(2 : ℝ) / q) * trigNormPow q α ^ ((2 : ℝ) / q)) *
            ((angleParam q α).1 ^ (q - 1) * (angleParam q α).2 ^
              (2 + integrabilityExponent d - d) *
              MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2]
                (homogenizedPoly f d))) := by ring
      _ = 0 - (angleParam q α).1 ^ (q - 1) * (angleParam q α).2 ^
            (2 + integrabilityExponent d - d) *
            MvPolynomial.eval ![(angleParam q α).1, (angleParam q α).2] (homogenizedPoly f d) := by
          rw [hN_cancel]; ring

/-- Nonvanishing of `angularVelocity` at the endpoints `±π / 2` when `2 ≤ f.natDegree`. -/
theorem angularVelocity_ne_zero_at_endpoints {f : ℝ[X]} (hf2 : 2 ≤ f.natDegree)
    {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    angularVelocity f q (Real.pi / 2) ≠ 0 ∧ angularVelocity f q (-(Real.pi / 2)) ≠ 0 := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; simp [h0] at hf2)
  let d := f.natDegree
  have hexp0 : 2 + integrabilityExponent d - d = 0 := by
    rw [integrabilityExponent_def]; omega
  have hN_pos : angularVelocity f q (Real.pi / 2) =
      trigNormPow q (Real.pi / 2) ^ ((2 : ℝ) / q) * f.leadingCoeff := by
    dsimp [angularVelocity]
    rw [hexp0]
    simp only [pow_zero, mul_one, eval_homogenizedPoly, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    have hZ1 : (angleParam q (Real.pi / 2)).1 = 1 := by
      simp [angleParam, trigNormPow, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_pow hq0.ne']
    have hW0 : (angleParam q (Real.pi / 2)).2 = 0 := by
      simp [angleParam, Real.cos_pi_div_two]
    rw [hZ1, hW0, Finset.sum_range_succ]
    have hrest : ∑ x ∈ Finset.range d, f.coeff x * 1 ^ x * 0 ^ (d - x) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : d - i ≠ 0 := by rw [Finset.mem_range] at hi; omega
      simp [zero_pow hne]
    rw [hrest, zero_add, Nat.sub_self, pow_zero, one_pow, mul_one, mul_one]
    rfl
  have hN_neg : angularVelocity f q (-(Real.pi / 2)) =
      trigNormPow q (-(Real.pi / 2)) ^ ((2 : ℝ) / q) * (f.leadingCoeff * (-1 : ℝ) ^ d) := by
    dsimp [angularVelocity]
    rw [hexp0]
    simp only [pow_zero, mul_one, eval_homogenizedPoly, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    have hZ1 : (angleParam q (-(Real.pi / 2))).1 = -1 := by
      simp [angleParam, trigNormPow, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
        Real.cos_pi_div_two, zero_pow hq0.ne', hq.neg_one_pow]
    have hW0 : (angleParam q (-(Real.pi / 2))).2 = 0 := by
      simp [angleParam, Real.cos_neg, Real.cos_pi_div_two]
    rw [hZ1, hW0, Finset.sum_range_succ]
    have hrest : ∑ x ∈ Finset.range d, f.coeff x * (-1 : ℝ) ^ x * 0 ^ (d - x) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : d - i ≠ 0 := by rw [Finset.mem_range] at hi; omega
      simp [zero_pow hne]
    rw [hrest, zero_add, Nat.sub_self, pow_zero, mul_one]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hN_pos]
    exact mul_ne_zero (Real.rpow_pos_of_pos (trigNormPow_pos hq hq0 _) _).ne' hlc
  · rw [hN_neg]
    exact mul_ne_zero (Real.rpow_pos_of_pos (trigNormPow_pos hq hq0 _) _).ne'
      (mul_ne_zero hlc (pow_ne_zero d (by norm_num)))

/-- When `f.natDegree ≤ 1`, `angularVelocity` vanishes at the endpoints `±π / 2`. -/
theorem angularVelocity_eq_zero_at_endpoints_of_deg_le_one {f : ℝ[X]}
    (hf1 : f.natDegree ≤ 1) (q : ℕ) :
    angularVelocity f q (Real.pi / 2) = 0 ∧ angularVelocity f q (-(Real.pi / 2)) = 0 := by
  have hρ : integrabilityExponent f.natDegree = 0 := by
    rw [integrabilityExponent_def]; omega
  have hexp : 2 + integrabilityExponent f.natDegree - f.natDegree ≠ 0 := by omega
  have hW_pos : (angleParam q (Real.pi / 2)).2 = 0 := by
    rw [angleParam_def]; simp [Real.cos_pi_div_two]
  have hW_neg : (angleParam q (-(Real.pi / 2))).2 = 0 := by
    rw [angleParam_def]; simp [Real.cos_neg, Real.cos_pi_div_two]
  refine ⟨?_, ?_⟩
  · rw [angularVelocity_def, hW_pos, zero_pow hexp]
    ring
  · rw [angularVelocity_def, hW_neg, zero_pow hexp]
    ring

end Papers.arxiv_2610_26132
