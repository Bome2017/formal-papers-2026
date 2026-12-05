module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez, "Commutative
   Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications",
   arXiv:2609.06932 (v1), https://arxiv.org/abs/2609.06932. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06932.Defs
public import Papers.arxiv_2609_06932.KunduEckhausEquation

import Papers.arxiv_2609_06932.RiccatiBernoulliBacklund
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Kundu–Eckhaus Equation: Exact Solutions and Bäcklund Step (`arXiv:2609.06932v1`, Sec. 4.2)

Formalizes the exact traveling-wave solution families and Bäcklund step in Section 4.2
(`Example 2. Kundu-Eckhaus Equation`, equations `eq34`–`39`, lines 351–378 of
`CommutativeFactorizationTheory1.tex`) of Gabriel Gonzalez, *"Commutative Factorization of
Nonlinear Second-Order Differential Equations: Theory and Applications"* (`arXiv:2609.06932v1`,
2026), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact traveling-wave solutions** (`eq34`–`eq37`): Cases 1 (`C₀ < 0`), 2 (`C₀ > 0`), and
   3 (`C₀ = 0`) solved through `eq33`, `eq32`, `eq31`, and `IsKunduEckhausSolOn`, with
   nonempty open domains `S.Nonempty`.
2. **Bäcklund step** (`eq38`, `39`): `keeBacklundWeight` via `isRiccatiSolOn_backlundTransform`,
   validity of literal `keeBacklundSolLiteral` for `k < 0`, collapse of literal `39` for
   `k ≥ 0`, and the repaired positive-radicand form `keeBacklundSolPosK` for `k > 0`.

## Main declarations

* `Papers.arxiv_2609_06932.keeCase1Cos`, `Papers.arxiv_2609_06932.keeCase1Cos_sol`,
  `Papers.arxiv_2609_06932.keeCase1Sin`, `Papers.arxiv_2609_06932.keeCase1Sin_sol`,
  `Papers.arxiv_2609_06932.keeCase2ParticularPlus`,
  `Papers.arxiv_2609_06932.keeCase2ParticularPlus_sol`,
  `Papers.arxiv_2609_06932.keeCase2ParticularMinus`,
  `Papers.arxiv_2609_06932.keeCase2ParticularMinus_sol`,
  `Papers.arxiv_2609_06932.keeCase2Cosh`, `Papers.arxiv_2609_06932.keeCase2Cosh_sol`,
  `Papers.arxiv_2609_06932.keeCase2Sinh`, `Papers.arxiv_2609_06932.keeCase2Sinh_sol`,
  `Papers.arxiv_2609_06932.keeCase3Particular`,
  `Papers.arxiv_2609_06932.keeCase3Particular_sol`
* `Papers.arxiv_2609_06932.keeBacklundFactor`,
  `Papers.arxiv_2609_06932.keeBacklundWeight`,
  `Papers.arxiv_2609_06932.keeBacklundWeight_eq_backlundTransform`,
  `Papers.arxiv_2609_06932.isRiccatiSolOn_keeBacklundWeight`
* `Papers.arxiv_2609_06932.keeBacklundDenLiteral`,
  `Papers.arxiv_2609_06932.keeBacklundSolLiteral`,
  `Papers.arxiv_2609_06932.keeBacklundSolLiteral_sol`,
  `Papers.arxiv_2609_06932.keeBacklundSolLiteral_witness`
* `Papers.arxiv_2609_06932.kee_eq39_radicand_neg_of_pos_k`,
  `Papers.arxiv_2609_06932.kee_eq39_literal_pos_k_degenerate`,
  `Papers.arxiv_2609_06932.keeBacklundDenPosK`,
  `Papers.arxiv_2609_06932.keeBacklundSolPosK`,
  `Papers.arxiv_2609_06932.keeBacklundSolPosK_sol`,
  `Papers.arxiv_2609_06932.keeBacklundSolPosK_witness`

## Formalization Notes

1. Equation `39` (`CommutativeFactorizationTheory1.tex`, lines 374–377) places an extra `-1`
   factor inside both the numerator and denominator square roots: for `k < 0`, `C₀ > 0` it is a
   valid real solution (`keeBacklundSolLiteral`), whereas for `k ≥ 0`, `C₀ > 0` the literal
   numerator radicand `-√C₀ * k * (...)^2` is `≤ 0` (strictly `< 0` when the hyperbolic factor is
   nonzero and `k > 0`), collapsing real `Real.sqrt` to `0`; removing `-1` from both radicands
   gives the repaired solution `keeBacklundSolPosK` valid for all `k > 0`, `C₀ > 0`.
-/

public section

namespace Papers.arxiv_2609_06932

/-! ### 1. Exact Solutions (`eq34`–`eq37`) -/

section ExactSolutions

private lemma continuous_aff (a b : ℝ) : Continuous (fun ξ : ℝ ↦ a * (ξ + b)) :=
  continuous_const.mul (continuous_id.add continuous_const)

private lemma continuous_aff_shift (a b c : ℝ) : Continuous (fun ξ : ℝ ↦ a * (ξ + b + c)) :=
  continuous_const.mul ((continuous_id.add continuous_const).add continuous_const)

private lemma continuous_aff_sub (a b c : ℝ) : Continuous (fun ξ : ℝ ↦ a * (ξ + b - c)) :=
  continuous_const.mul ((continuous_id.add continuous_const).sub continuous_const)

private lemma hasDerivAt_aff (a b ξ : ℝ) : HasDerivAt (fun s : ℝ ↦ a * (s + b)) a ξ :=
  (((hasDerivAt_id ξ).add_const b).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_aff_shift (a b c ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * (s + b + c)) a ξ :=
  (hasDerivAt_aff a (b + c) ξ).congr_of_eventuallyEq (.of_forall fun s ↦ by ring)

private lemma hasDerivAt_aff_sub (a b c ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * (s + b - c)) a ξ :=
  (hasDerivAt_aff a (b - c) ξ).congr_of_eventuallyEq (.of_forall fun s ↦ by ring)

private lemma hasDerivAt_inv_sq {f : ℝ → ℝ} {f' ξ : ℝ}
    (hf : HasDerivAt f f' ξ) (hne : f ξ ≠ 0) :
    HasDerivAt (fun s ↦ (f s)⁻¹ ^ 2) (-2 * f' / f ξ ^ 3) ξ := by
  have h1 := (hf.fun_inv hne).fun_mul (hf.fun_inv hne)
  refine (h1.congr_of_eventuallyEq (.of_forall fun s ↦ sq (f s)⁻¹)).congr_deriv ?_
  field_simp [hne]; ring

private lemma sqrt_riccati_disc_neg (C₀ : ℝ) :
    Real.sqrt (4 * (0 - 1 : ℝ) * C₀ - (0 - 2 * 0) ^ 2) = 2 * Real.sqrt (-C₀) := by
  rw [show (4 * (0 - 1 : ℝ) * C₀ - (0 - 2 * 0) ^ 2) = 2 ^ 2 * (-C₀) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma sqrt_riccati_disc_pos (C₀ : ℝ) :
    Real.sqrt ((0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * C₀) = 2 * Real.sqrt C₀ := by
  rw [show (0 - 2 * (0 : ℝ)) ^ 2 - 4 * (0 - 1) * C₀ = 2 ^ 2 * C₀ by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma set_ne_inv_sq_mul_pos {f g : ℝ → ℝ} :
    {ξ : ℝ | f ξ ≠ 0 ∧ 0 < (f ξ)⁻¹ ^ 2 * g ξ} = {ξ : ℝ | f ξ ≠ 0 ∧ 0 < g ξ} := by
  ext ξ; simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hf ↦ mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (inv_ne_zero hf))

private lemma cos_nat_mul_two_pi (n : ℕ) : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add_two_pi, ih]

private lemma sin_nat_mul_two_pi (n : ℕ) : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add_two_pi, ih]

private lemma rpow_one_fourth_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]; norm_num

private lemma kee_amp_sq_two {ε x k : ℝ} (hε : ε ^ 2 = 1) (hx : 0 ≤ x) (hk : 0 ≤ k) :
    (ε * Real.sqrt 2 * x ^ ((1 : ℝ) / 4) * Real.sqrt k) ^ 2 = k * (2 * Real.sqrt x) := by
  rw [mul_pow, mul_pow, mul_pow, hε, Real.sq_sqrt (by norm_num),
    rpow_one_fourth_sq hx, Real.sq_sqrt hk]; ring

private lemma kee_amp_sq_one {ε x k : ℝ} (hε : ε ^ 2 = 1) (hx : 0 ≤ x) (hk : 0 ≤ k) :
    (ε * Real.sqrt k * x ^ ((1 : ℝ) / 4)) ^ 2 = k * Real.sqrt x := by
  rw [mul_pow, mul_pow, hε, Real.sq_sqrt hk, rpow_one_fourth_sq hx]; ring

/-- **Case 1 (`eq34`)** cosine/secant family (`C₀ < 0`, `k > 0`, sign `ε` with `ε ^ 2 = 1`). -/
noncomputable def keeCase1Cos (ε C₀ k δ lam ξ : ℝ) : ℝ :=
  ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k /
    Real.sqrt ((Real.cos (Real.sqrt (-C₀) * (ξ + δ)))⁻¹ ^ 2 *
      (Real.sin (2 * Real.sqrt (-C₀) * (ξ + δ)) + 2 * Real.sqrt (-C₀) * (ξ + δ + lam * k)))

/-- Defining equality for `keeCase1Cos`. -/
theorem keeCase1Cos_def (ε C₀ k δ lam : ℝ) :
    keeCase1Cos ε C₀ k δ lam = fun ξ ↦ ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.cos (Real.sqrt (-C₀) * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sin (2 * Real.sqrt (-C₀) * (ξ + δ)) + 2 * Real.sqrt (-C₀) * (ξ + δ + lam * k))) :=
  by rfl

/-- Pointwise evaluation formula for `keeCase1Cos`. -/
@[simp, grind =]
theorem keeCase1Cos_apply (ε C₀ k δ lam ξ : ℝ) :
    keeCase1Cos ε C₀ k δ lam ξ = ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.cos (Real.sqrt (-C₀) * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sin (2 * Real.sqrt (-C₀) * (ξ + δ)) + 2 * Real.sqrt (-C₀) * (ξ + δ + lam * k))) :=
  by rfl

/-- Full solution verification for **Case 1 (`eq34`)** (`keeCase1Cos`): solves `eq33`, `eq32`,
`eq31`, and `IsKunduEckhausSolOn` on its nonempty maximal open domain where `cos ≠ 0` and the
denominator radicand is strictly positive. -/
theorem keeCase1Cos_sol {ε C₀ k α β δ lam : ℝ}
    (hε : ε ^ 2 = 1) (hC₀ : C₀ < 0) (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) :
    let r := Real.sqrt (-C₀)
    let S : Set ℝ := {ξ : ℝ | Real.cos (r * (ξ + δ)) ≠ 0 ∧
      0 < (Real.cos (r * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sin (2 * r * (ξ + δ)) + 2 * r * (ξ + δ + lam * k))}
    let w : ℝ → ℝ := fun ξ ↦ -r * Real.tan (r * (ξ + δ))
    let u := keeCase1Cos ε C₀ k δ lam
    S.Nonempty ∧ IsKeeSolutionChainOn C₀ k α β S w u := by
  intro r S w u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hC₀)
  have hS_eq : S = {ξ : ℝ | Real.cos (r * (ξ + δ)) ≠ 0 ∧
      0 < Real.sin (2 * r * (ξ + δ)) + 2 * r * (ξ + δ + lam * k)} := set_ne_inv_sq_mul_pos
  have hS_ne : S.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-(r * lam * k) / (2 * Real.pi))
    have hn' : -(r * lam * k) < (n : ℝ) * (2 * Real.pi) :=
      (div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp hn
    refine ⟨((n : ℝ) * (2 * Real.pi)) / r - δ, ?_⟩
    rw [hS_eq, Set.mem_ofPred_eq]
    have h1 : r * (((n : ℝ) * (2 * Real.pi)) / r - δ + δ) = (n : ℝ) * (2 * Real.pi) := by
      field_simp [hr_pos.ne']; ring
    have h2 : 2 * r * (((n : ℝ) * (2 * Real.pi)) / r - δ + δ) =
        ((2 * n : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; field_simp [hr_pos.ne']; ring
    have h3 : 2 * r * (((n : ℝ) * (2 * Real.pi)) / r - δ + δ + lam * k) =
        2 * ((n : ℝ) * (2 * Real.pi) + r * lam * k) := by field_simp [hr_pos.ne']; ring
    refine ⟨by rw [h1, cos_nat_mul_two_pi]; norm_num, ?_⟩
    rw [h2, h3, sin_nat_mul_two_pi, zero_add]; linarith
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact (isOpen_ne.preimage (Real.continuous_cos.comp (continuous_aff r δ))).inter
      (isOpen_lt continuous_const ((Real.continuous_sin.comp (continuous_aff (2 * r) δ)).add
        (continuous_aff_shift (2 * r) δ (lam * k))))
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S := by
    have hΔ := sqrt_riccati_disc_neg C₀
    have hsub : S ⊆ {t : ℝ | Real.cos (Real.sqrt (4 * (0 - 1 : ℝ) * C₀ -
        (0 - 2 * 0) ^ 2) / 2 * (t + δ)) ≠ 0} := fun ξ hξ ↦ by
      rw [hΔ, mul_div_cancel_left₀ _ two_ne_zero]; exact hξ.1
    refine (((isRiccatiSolOn_case1_tan C₀ 0 0 0 δ (by norm_num) (by linarith)).mono hsub).congr
      (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) fun ξ _ ↦ ?_)
    dsimp only [w]; rw [hΔ, mul_div_cancel_left₀ _ two_ne_zero]; ring
  have hA : (ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k) ^ 2 = k * (2 * r) :=
    kee_amp_sq_two hε (neg_pos.mpr hC₀).le hk.le
  have hu_der : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ := by
    refine hasDerivWithinAt_kee_bernoulli_of_denom hk.ne' hA (fun ξ hξ ↦ hξ.2) (fun ξ hξ ↦ ?_)
      (fun ξ _ ↦ keeCase1Cos_apply ε C₀ k δ lam ξ)
    have hc : Real.cos (r * (ξ + δ)) ≠ 0 := hξ.1
    have hcos_inv := hasDerivAt_inv_sq ((Real.hasDerivAt_cos _).comp ξ (hasDerivAt_aff r δ ξ)) hc
    have hF := ((Real.hasDerivAt_sin _).comp ξ (hasDerivAt_aff (2 * r) δ ξ)).fun_add
      (hasDerivAt_aff_shift (2 * r) δ (lam * k) ξ)
    refine ⟨_, (hcos_inv.fun_mul hF).hasDerivWithinAt, ?_⟩
    simp only [Function.comp_apply]
    set θ := r * (ξ + δ)
    have h2 : 2 * r * (ξ + δ) = 2 * θ := by ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    dsimp only [w]; rw [show r * (ξ + δ) = θ by rfl, Real.tan_eq_sin_div_cos]
    field_simp [hc]; ring
  exact ⟨hS_ne, kee_package_of_bernoulli hk.ne' hαβ hS_open hw hu_der⟩

/-- **Case 1 (`eq35`)** sine/cosecant family (`C₀ < 0`, `k > 0`, sign `ε` with `ε ^ 2 = 1`). -/
noncomputable def keeCase1Sin (ε C₀ k δ lam ξ : ℝ) : ℝ :=
  ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k /
    Real.sqrt ((Real.sin (Real.sqrt (-C₀) * (ξ + δ)))⁻¹ ^ 2 *
      (-Real.sin (2 * Real.sqrt (-C₀) * (ξ + δ)) + 2 * Real.sqrt (-C₀) * (ξ + δ + lam * k)))

/-- Defining equality for `keeCase1Sin`. -/
theorem keeCase1Sin_def (ε C₀ k δ lam : ℝ) :
    keeCase1Sin ε C₀ k δ lam = fun ξ ↦ ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.sin (Real.sqrt (-C₀) * (ξ + δ)))⁻¹ ^ 2 *
        (-Real.sin (2 * Real.sqrt (-C₀) * (ξ + δ)) + 2 * Real.sqrt (-C₀) * (ξ + δ + lam * k))) :=
  by rfl

/-- Pointwise evaluation formula for `keeCase1Sin`. -/
@[simp, grind =]
theorem keeCase1Sin_apply (ε C₀ k δ lam ξ : ℝ) :
    keeCase1Sin ε C₀ k δ lam ξ = ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.sin (Real.sqrt (-C₀) * (ξ + δ)))⁻¹ ^ 2 *
        (-Real.sin (2 * Real.sqrt (-C₀) * (ξ + δ)) + 2 * Real.sqrt (-C₀) * (ξ + δ + lam * k))) :=
  by rfl

/-- Full solution verification for **Case 1 (`eq35`)** (`keeCase1Sin`): solves `eq33`, `eq32`,
`eq31`, and `IsKunduEckhausSolOn` on its nonempty maximal open domain where `sin ≠ 0` and the
denominator radicand is strictly positive. -/
theorem keeCase1Sin_sol {ε C₀ k α β δ lam : ℝ}
    (hε : ε ^ 2 = 1) (hC₀ : C₀ < 0) (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) :
    let r := Real.sqrt (-C₀)
    let S : Set ℝ := {ξ : ℝ | Real.sin (r * (ξ + δ)) ≠ 0 ∧
      0 < (Real.sin (r * (ξ + δ)))⁻¹ ^ 2 *
        (-Real.sin (2 * r * (ξ + δ)) + 2 * r * (ξ + δ + lam * k))}
    let w : ℝ → ℝ := fun ξ ↦ r * (Real.cos (r * (ξ + δ)) / Real.sin (r * (ξ + δ)))
    let u := keeCase1Sin ε C₀ k δ lam
    S.Nonempty ∧ IsKeeSolutionChainOn C₀ k α β S w u := by
  intro r S w u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hC₀)
  have hS_eq : S = {ξ : ℝ | Real.sin (r * (ξ + δ)) ≠ 0 ∧
      0 < -Real.sin (2 * r * (ξ + δ)) + 2 * r * (ξ + δ + lam * k)} := set_ne_inv_sq_mul_pos
  have hS_ne : S.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-(r * lam * k) / (2 * Real.pi))
    have hn' : -(r * lam * k) < (n : ℝ) * (2 * Real.pi) :=
      (div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp hn
    refine ⟨(Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / r - δ, ?_⟩
    rw [hS_eq, Set.mem_ofPred_eq]
    have h1 : r * ((Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / r - δ + δ) =
        Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by field_simp [hr_pos.ne']; ring
    have h2 : 2 * r * ((Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / r - δ + δ) =
        Real.pi + ((2 * n : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; field_simp [hr_pos.ne']; ring
    have h3 : 2 * r * ((Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) / r - δ + δ + lam * k) =
        2 * (Real.pi / 2 + (n : ℝ) * (2 * Real.pi) + r * lam * k) := by
      field_simp [hr_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [h1, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, cos_nat_mul_two_pi]
      norm_num
    · rw [h2, h3, Real.sin_add, Real.sin_pi, Real.cos_pi, sin_nat_mul_two_pi]
      norm_num; linarith [Real.pi_pos]
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_aff r δ))).inter
      (isOpen_lt continuous_const (((Real.continuous_sin.comp
        (continuous_aff (2 * r) δ)).neg).add (continuous_aff_shift (2 * r) δ (lam * k))))
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S := by
    have hΔ := sqrt_riccati_disc_neg C₀
    have hsub : S ⊆ {t : ℝ | Real.sin (Real.sqrt (4 * (0 - 1 : ℝ) * C₀ -
        (0 - 2 * 0) ^ 2) / 2 * (t + δ)) ≠ 0} := fun ξ hξ ↦ by
      rw [hΔ, mul_div_cancel_left₀ _ two_ne_zero]; exact hξ.1
    refine (((isRiccatiSolOn_case1_cot C₀ 0 0 0 δ (by norm_num) (by linarith)).mono hsub).congr
      (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) fun ξ _ ↦ ?_)
    dsimp only [w]; rw [hΔ, mul_div_cancel_left₀ _ two_ne_zero]; ring
  have hA : (ε * Real.sqrt 2 * (-C₀) ^ ((1 : ℝ) / 4) * Real.sqrt k) ^ 2 = k * (2 * r) :=
    kee_amp_sq_two hε (neg_pos.mpr hC₀).le hk.le
  have hu_der : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ := by
    refine hasDerivWithinAt_kee_bernoulli_of_denom hk.ne' hA (fun ξ hξ ↦ hξ.2) (fun ξ hξ ↦ ?_)
      (fun ξ _ ↦ keeCase1Sin_apply ε C₀ k δ lam ξ)
    have hs : Real.sin (r * (ξ + δ)) ≠ 0 := hξ.1
    have hsin_inv := hasDerivAt_inv_sq ((Real.hasDerivAt_sin _).comp ξ (hasDerivAt_aff r δ ξ)) hs
    have hF := (((Real.hasDerivAt_sin _).comp ξ (hasDerivAt_aff (2 * r) δ ξ)).fun_neg).fun_add
      (hasDerivAt_aff_shift (2 * r) δ (lam * k) ξ)
    refine ⟨_, (hsin_inv.fun_mul hF).hasDerivWithinAt, ?_⟩
    simp only [Function.comp_apply]
    set θ := r * (ξ + δ)
    have h2 : 2 * r * (ξ + δ) = 2 * θ := by ring
    have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
      eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
    rw [h2, Real.cos_two_mul', Real.sin_two_mul]
    dsimp only [w]; rw [show r * (ξ + δ) = θ by rfl]; field_simp [hs]
    ring_nf; rw [hcos_sq]; ring
  exact ⟨hS_ne, kee_package_of_bernoulli hk.ne' hαβ hS_open hw hu_der⟩

private lemma keeCase2Particular_aux {ε σ C₀ k α β lam : ℝ}
    (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1) (hC₀ : 0 < C₀) (hk : 0 < k)
    (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) :
    let r := Real.sqrt C₀
    let D : ℝ → ℝ := fun ξ ↦ σ - σ * Real.exp (-2 * σ * r * (ξ + σ * lam * k))
    let S : Set ℝ := {ξ : ℝ | 0 < D ξ}
    let w : ℝ → ℝ := fun _ ↦ σ * r
    let u : ℝ → ℝ := fun ξ ↦ ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4) / Real.sqrt (D ξ)
    S.Nonempty ∧ IsKeeSolutionChainOn C₀ k α β S w u := by
  intro r D S w u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hC₀
  have hr_sq : r ^ 2 = C₀ := Real.sq_sqrt hC₀.le
  have hS_ne : S.Nonempty := by
    refine ⟨1 - σ * lam * k, ?_⟩
    rw [Set.mem_ofPred_eq]; dsimp only [D]
    rw [show -2 * σ * r * (1 - σ * lam * k + σ * lam * k) = -2 * σ * r by ring]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · linarith [Real.exp_lt_one_iff.mpr (show -2 * 1 * r < 0 by linarith)]
    · linarith [Real.one_lt_exp_iff.mpr (show 0 < -2 * (-1) * r by linarith)]
  have hS_open : IsOpen S := isOpen_lt continuous_const (continuous_const.sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_aff (-2 * σ * r) (σ * lam * k)))))
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S := by
    rw [ODE.isRiccatiSolOn_iff]; intro ξ _
    refine (hasDerivWithinAt_const ξ S (σ * r)).congr_deriv ?_
    simp only [Pi.zero_apply, zero_mul, add_zero]
    rw [mul_pow, hσ, one_mul, hr_sq]; ring
  have hA : (ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4)) ^ 2 = k * r :=
    kee_amp_sq_one hε hC₀.le hk.le
  have hu_der : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ := by
    refine hasDerivWithinAt_kee_bernoulli_of_denom hk.ne' hA (fun ξ hξ ↦ hξ) (fun ξ _ ↦ ?_)
      (fun ξ _ ↦ rfl)
    have hD := ((Real.hasDerivAt_exp _).comp ξ
      (hasDerivAt_aff (-2 * σ * r) (σ * lam * k) ξ)).const_mul σ |>.const_sub σ
    refine ⟨_, hD.hasDerivWithinAt, ?_⟩
    dsimp only [D, w]; rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  exact ⟨hS_ne, kee_package_of_bernoulli hk.ne' hαβ hS_open hw hu_der⟩

/-- **Case 2 particular (`eq36a`, `+` branch)** (`C₀ > 0`, `k > 0`, sign `ε` with `ε ^ 2 = 1`). -/
noncomputable def keeCase2ParticularPlus (ε C₀ k lam ξ : ℝ) : ℝ :=
  ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4) /
    Real.sqrt (1 - Real.exp (-2 * Real.sqrt C₀ * (ξ + lam * k)))

/-- Defining equality for `keeCase2ParticularPlus`. -/
theorem keeCase2ParticularPlus_def (ε C₀ k lam : ℝ) :
    keeCase2ParticularPlus ε C₀ k lam = fun ξ ↦ ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4) /
      Real.sqrt (1 - Real.exp (-2 * Real.sqrt C₀ * (ξ + lam * k))) := by rfl

/-- Pointwise evaluation formula for `keeCase2ParticularPlus`. -/
@[simp, grind =]
theorem keeCase2ParticularPlus_apply (ε C₀ k lam ξ : ℝ) :
    keeCase2ParticularPlus ε C₀ k lam ξ = ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4) /
      Real.sqrt (1 - Real.exp (-2 * Real.sqrt C₀ * (ξ + lam * k))) := by rfl

/-- Full solution verification for **Case 2 (`eq36a`, `+` branch)**: solves `eq33` with
`w ≡ √C₀`, `eq32`, `eq31`, and `IsKunduEckhausSolOn` on its nonempty open domain
`{ξ | 0 < 1 - exp(-2 √C₀ (ξ + λ k))}`. -/
theorem keeCase2ParticularPlus_sol {ε C₀ k α β lam : ℝ}
    (hε : ε ^ 2 = 1) (hC₀ : 0 < C₀) (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) :
    let r := Real.sqrt C₀
    let S : Set ℝ := {ξ : ℝ | 0 < 1 - Real.exp (-2 * r * (ξ + lam * k))}
    let w : ℝ → ℝ := fun _ ↦ r
    let u := keeCase2ParticularPlus ε C₀ k lam
    S.Nonempty ∧ IsKeeSolutionChainOn C₀ k α β S w u := by
  simpa [keeCase2ParticularPlus_def] using
    keeCase2Particular_aux (σ := 1) hε (by norm_num) hC₀ hk hαβ

/-- **Case 2 particular (`eq36a`, `-` branch)** (`C₀ > 0`, `k > 0`, sign `ε` with `ε ^ 2 = 1`). -/
noncomputable def keeCase2ParticularMinus (ε C₀ k lam ξ : ℝ) : ℝ :=
  ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4) /
    Real.sqrt (-1 + Real.exp (2 * Real.sqrt C₀ * (ξ - lam * k)))

/-- Defining equality for `keeCase2ParticularMinus`. -/
theorem keeCase2ParticularMinus_def (ε C₀ k lam : ℝ) :
    keeCase2ParticularMinus ε C₀ k lam = fun ξ ↦ ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4) /
      Real.sqrt (-1 + Real.exp (2 * Real.sqrt C₀ * (ξ - lam * k))) := by rfl

/-- Pointwise evaluation formula for `keeCase2ParticularMinus`. -/
@[simp, grind =]
theorem keeCase2ParticularMinus_apply (ε C₀ k lam ξ : ℝ) :
    keeCase2ParticularMinus ε C₀ k lam ξ = ε * Real.sqrt k * C₀ ^ ((1 : ℝ) / 4) /
      Real.sqrt (-1 + Real.exp (2 * Real.sqrt C₀ * (ξ - lam * k))) := by rfl

/-- Full solution verification for **Case 2 (`eq36a`, `-` branch)**: solves `eq33` with
`w ≡ -√C₀`, `eq32`, `eq31`, and `IsKunduEckhausSolOn` on its nonempty open domain
`{ξ | 0 < -1 + exp(2 √C₀ (ξ - λ k))}`. -/
theorem keeCase2ParticularMinus_sol {ε C₀ k α β lam : ℝ}
    (hε : ε ^ 2 = 1) (hC₀ : 0 < C₀) (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) :
    let r := Real.sqrt C₀
    let S : Set ℝ := {ξ : ℝ | 0 < -1 + Real.exp (2 * r * (ξ - lam * k))}
    let w : ℝ → ℝ := fun _ ↦ -r
    let u := keeCase2ParticularMinus ε C₀ k lam
    S.Nonempty ∧ IsKeeSolutionChainOn C₀ k α β S w u := by
  simpa [keeCase2ParticularMinus_def, sub_eq_add_neg, neg_add_eq_sub, mul_neg, neg_mul] using
    keeCase2Particular_aux (σ := -1) hε (by norm_num) hC₀ hk hαβ

/-- **Case 2 (`eq36`)** hyperbolic secant/tanh family (`C₀ > 0`, `k > 0`, sign `ε` with
`ε ^ 2 = 1`). -/
noncomputable def keeCase2Cosh (ε C₀ k δ lam ξ : ℝ) : ℝ :=
  ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k /
    Real.sqrt ((Real.cosh (Real.sqrt C₀ * (ξ + δ)))⁻¹ ^ 2 *
      (Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) + 2 * Real.sqrt C₀ * (ξ + δ + lam * k)))

/-- Defining equality for `keeCase2Cosh`. -/
theorem keeCase2Cosh_def (ε C₀ k δ lam : ℝ) :
    keeCase2Cosh ε C₀ k δ lam = fun ξ ↦ ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.cosh (Real.sqrt C₀ * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) + 2 * Real.sqrt C₀ * (ξ + δ + lam * k))) :=
  by rfl

/-- Pointwise evaluation formula for `keeCase2Cosh`. -/
@[simp, grind =]
theorem keeCase2Cosh_apply (ε C₀ k δ lam ξ : ℝ) :
    keeCase2Cosh ε C₀ k δ lam ξ = ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.cosh (Real.sqrt C₀ * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) + 2 * Real.sqrt C₀ * (ξ + δ + lam * k))) :=
  by rfl

/-- Full solution verification for **Case 2 (`eq36`)** (`keeCase2Cosh`): solves `eq33`, `eq32`,
`eq31`, and `IsKunduEckhausSolOn` on its nonempty maximal open domain where the denominator
radicand is strictly positive. -/
theorem keeCase2Cosh_sol {ε C₀ k α β δ lam : ℝ}
    (hε : ε ^ 2 = 1) (hC₀ : 0 < C₀) (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) :
    let r := Real.sqrt C₀
    let S : Set ℝ := {ξ : ℝ | 0 < (Real.cosh (r * (ξ + δ)))⁻¹ ^ 2 *
      (Real.sinh (2 * r * (ξ + δ)) + 2 * r * (ξ + δ + lam * k))}
    let w : ℝ → ℝ := fun ξ ↦ r * Real.tanh (r * (ξ + δ))
    let u := keeCase2Cosh ε C₀ k δ lam
    S.Nonempty ∧ IsKeeSolutionChainOn C₀ k α β S w u := by
  intro r S w u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hC₀
  have hS_ne : S.Nonempty := by
    refine ⟨max 0 (-lam * k) + 1 - δ, ?_⟩; rw [Set.mem_ofPred_eq]
    have h1 : 0 < max 0 (-lam * k) + 1 - δ + δ := by linarith [le_max_left (0 : ℝ) (-lam * k)]
    have h2 : 0 < max 0 (-lam * k) + 1 - δ + δ + lam * k := by
      linarith [le_max_right (0 : ℝ) (-lam * k)]
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero (Real.cosh_pos _).ne'))
      (add_pos (Real.sinh_pos_iff.mpr (mul_pos (mul_pos two_pos hr_pos) h1))
        (mul_pos (mul_pos two_pos hr_pos) h2))
  have hS_open : IsOpen S :=
    isOpen_lt continuous_const ((((Real.continuous_cosh.comp (continuous_aff r δ)).inv₀
      fun ξ ↦ (Real.cosh_pos _).ne').pow 2).mul
      ((Real.continuous_sinh.comp (continuous_aff (2 * r) δ)).add
        (continuous_aff_shift (2 * r) δ (lam * k))))
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S := by
    have hD := sqrt_riccati_disc_pos C₀
    refine (((isRiccatiSol_case2_tanh C₀ 0 0 0 δ (by norm_num) (by linarith)).isRiccatiSolOn
      S).congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) fun ξ _ ↦ ?_)
    dsimp only [w]; rw [hD, mul_div_cancel_left₀ _ two_ne_zero]; ring
  have hA : (ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k) ^ 2 = k * (2 * r) :=
    kee_amp_sq_two hε hC₀.le hk.le
  have hu_der : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ := by
    refine hasDerivWithinAt_kee_bernoulli_of_denom hk.ne' hA (fun ξ hξ ↦ hξ) (fun ξ _ ↦ ?_)
      (fun ξ _ ↦ keeCase2Cosh_apply ε C₀ k δ lam ξ)
    have hcosh : Real.cosh (r * (ξ + δ)) ≠ 0 := (Real.cosh_pos _).ne'
    have hcosh_inv :=
      hasDerivAt_inv_sq ((Real.hasDerivAt_cosh _).comp ξ (hasDerivAt_aff r δ ξ)) hcosh
    have hF := ((Real.hasDerivAt_sinh _).comp ξ (hasDerivAt_aff (2 * r) δ ξ)).fun_add
      (hasDerivAt_aff_shift (2 * r) δ (lam * k) ξ)
    refine ⟨_, (hcosh_inv.fun_mul hF).hasDerivWithinAt, ?_⟩
    simp only [Function.comp_apply]
    set θ := r * (ξ + δ)
    have h2 : 2 * r * (ξ + δ) = 2 * θ := by ring
    have hch : Real.cosh (2 * θ) = 2 * Real.cosh θ ^ 2 - 1 := by
      rw [Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq θ
    rw [h2, hch, Real.sinh_two_mul]
    dsimp only [w]; rw [Real.tanh_eq_sinh_div_cosh, show r * (ξ + δ) = θ by rfl]
    field_simp [hcosh]; ring
  exact ⟨hS_ne, kee_package_of_bernoulli hk.ne' hαβ hS_open hw hu_der⟩

/-- **Case 2 (`eq36b`)** hyperbolic cosecant/coth family (`C₀ > 0`, `k > 0`, sign `ε` with
`ε ^ 2 = 1`). -/
noncomputable def keeCase2Sinh (ε C₀ k δ lam ξ : ℝ) : ℝ :=
  ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k /
    Real.sqrt ((Real.sinh (Real.sqrt C₀ * (ξ + δ)))⁻¹ ^ 2 *
      (Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) - 2 * Real.sqrt C₀ * (ξ + δ - lam * k)))

/-- Defining equality for `keeCase2Sinh`. -/
theorem keeCase2Sinh_def (ε C₀ k δ lam : ℝ) :
    keeCase2Sinh ε C₀ k δ lam = fun ξ ↦ ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.sinh (Real.sqrt C₀ * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) - 2 * Real.sqrt C₀ * (ξ + δ - lam * k))) :=
  by rfl

/-- Pointwise evaluation formula for `keeCase2Sinh`. -/
@[simp, grind =]
theorem keeCase2Sinh_apply (ε C₀ k δ lam ξ : ℝ) :
    keeCase2Sinh ε C₀ k δ lam ξ = ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k /
      Real.sqrt ((Real.sinh (Real.sqrt C₀ * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) - 2 * Real.sqrt C₀ * (ξ + δ - lam * k))) :=
  by rfl

/-- Full solution verification for **Case 2 (`eq36b`)** (`keeCase2Sinh`): solves `eq33`, `eq32`,
`eq31`, and `IsKunduEckhausSolOn` on its nonempty maximal open domain where `sinh ≠ 0` and the
denominator radicand is strictly positive. -/
theorem keeCase2Sinh_sol {ε C₀ k α β δ lam : ℝ}
    (hε : ε ^ 2 = 1) (hC₀ : 0 < C₀) (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) :
    let r := Real.sqrt C₀
    let S : Set ℝ := {ξ : ℝ | Real.sinh (r * (ξ + δ)) ≠ 0 ∧
      0 < (Real.sinh (r * (ξ + δ)))⁻¹ ^ 2 *
        (Real.sinh (2 * r * (ξ + δ)) - 2 * r * (ξ + δ - lam * k))}
    let w : ℝ → ℝ := fun ξ ↦ r * (Real.cosh (r * (ξ + δ)) / Real.sinh (r * (ξ + δ)))
    let u := keeCase2Sinh ε C₀ k δ lam
    S.Nonempty ∧ IsKeeSolutionChainOn C₀ k α β S w u := by
  intro r S w u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hC₀
  have hS_eq : S = {ξ : ℝ | Real.sinh (r * (ξ + δ)) ≠ 0 ∧
      0 < Real.sinh (2 * r * (ξ + δ)) - 2 * r * (ξ + δ - lam * k)} := set_ne_inv_sq_mul_pos
  have hS_ne : S.Nonempty := by
    set z : ℝ := max 8 (2 - 4 * r * lam * k)
    have hz8 : 8 ≤ z := le_max_left _ _
    have hz_bnd : 2 - 4 * r * lam * k ≤ z := le_max_right _ _
    refine ⟨z / (2 * r) - δ, ?_⟩; rw [hS_eq, Set.mem_ofPred_eq]
    have h1 : r * (z / (2 * r) - δ + δ) = z / 2 := by field_simp [hr_pos.ne']; ring
    have h2 : 2 * r * (z / (2 * r) - δ + δ) = z := by field_simp [hr_pos.ne']; ring
    have h3 : 2 * r * (z / (2 * r) - δ + δ - lam * k) = z - 2 * r * lam * k := by
      field_simp [hr_pos.ne']; ring
    have hexp_half : 1 + z / 2 < Real.exp (z / 2) := by
      linarith [Real.add_one_lt_exp (show z / 2 ≠ 0 by linarith)]
    have hexp_z : (1 + z / 2) ^ 2 < Real.exp z := by
      rw [show Real.exp z = Real.exp (z / 2) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]; nlinarith
    have hexp_neg : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpoly : 3 * z + 1 ≤ (1 + z / 2) ^ 2 := by nlinarith
    have hsinh_gt : 3 * z / 2 < Real.sinh z := by rw [Real.sinh_eq]; linarith
    refine ⟨by rw [h1]; exact (Real.sinh_pos_iff.mpr (by linarith)).ne', ?_⟩
    rw [h2, h3]; linarith
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact (isOpen_ne.preimage (Real.continuous_sinh.comp (continuous_aff r δ))).inter
      (isOpen_lt continuous_const ((Real.continuous_sinh.comp (continuous_aff (2 * r) δ)).sub
        (continuous_aff_sub (2 * r) δ (lam * k))))
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S := by
    have hD := sqrt_riccati_disc_pos C₀
    have hsub : S ⊆ {t : ℝ | t + δ ≠ 0} := fun ξ hξ hzero ↦
      hξ.1 (by rw [hzero, mul_zero, Real.sinh_zero])
    refine (((isRiccatiSolOn_case2_coth C₀ 0 0 0 δ (by norm_num) (by linarith)).mono hsub).congr
      (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) fun ξ _ ↦ ?_)
    dsimp only [w]; rw [hD, mul_div_cancel_left₀ _ two_ne_zero]; ring
  have hA : (ε * Real.sqrt 2 * C₀ ^ ((1 : ℝ) / 4) * Real.sqrt k) ^ 2 = k * (2 * r) :=
    kee_amp_sq_two hε hC₀.le hk.le
  have hu_der : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ := by
    refine hasDerivWithinAt_kee_bernoulli_of_denom hk.ne' hA (fun ξ hξ ↦ hξ.2) (fun ξ hξ ↦ ?_)
      (fun ξ _ ↦ keeCase2Sinh_apply ε C₀ k δ lam ξ)
    have hs : Real.sinh (r * (ξ + δ)) ≠ 0 := hξ.1
    have hsinh_inv :=
      hasDerivAt_inv_sq ((Real.hasDerivAt_sinh _).comp ξ (hasDerivAt_aff r δ ξ)) hs
    have hF := ((Real.hasDerivAt_sinh _).comp ξ (hasDerivAt_aff (2 * r) δ ξ)).fun_sub
      (hasDerivAt_aff_sub (2 * r) δ (lam * k) ξ)
    refine ⟨_, (hsinh_inv.fun_mul hF).hasDerivWithinAt, ?_⟩
    simp only [Function.comp_apply]
    set θ := r * (ξ + δ)
    have h2 : 2 * r * (ξ + δ) = 2 * θ := by ring
    have hch : Real.cosh (2 * θ) = 1 + 2 * Real.sinh θ ^ 2 := by
      rw [Real.cosh_two_mul]; linear_combination Real.cosh_sq_sub_sinh_sq θ
    rw [h2, hch, Real.sinh_two_mul]
    dsimp only [w]; rw [show r * (ξ + δ) = θ by rfl]; field_simp [hs]; ring
  exact ⟨hS_ne, kee_package_of_bernoulli hk.ne' hαβ hS_open hw hu_der⟩

/-- **Case 3 particular (`eq37`)** (`C₀ = 0`, `k > 0`): `u_p(ξ) = √(k / (2 * (ξ + λ)))`. -/
noncomputable def keeCase3Particular (k lam ξ : ℝ) : ℝ :=
  Real.sqrt (k / (2 * (ξ + lam)))

/-- Defining equality for `keeCase3Particular`. -/
theorem keeCase3Particular_def (k lam : ℝ) :
    keeCase3Particular k lam = fun ξ ↦ Real.sqrt (k / (2 * (ξ + lam))) := by rfl

/-- Pointwise evaluation formula for `keeCase3Particular`. -/
@[simp, grind =]
theorem keeCase3Particular_apply (k lam ξ : ℝ) :
    keeCase3Particular k lam ξ = Real.sqrt (k / (2 * (ξ + lam))) := by rfl

/-- Full solution verification for **Case 3 (`eq37`)** (`keeCase3Particular`): solves `eq33` with
`w ≡ 0`, `eq32`, `eq31`, and `IsKunduEckhausSolOn` on its nonempty open domain
`{ξ | 0 < ξ + λ}`. -/
theorem keeCase3Particular_sol {k α β lam : ℝ}
    (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = 0) :
    let S : Set ℝ := {ξ : ℝ | 0 < ξ + lam}
    let w : ℝ → ℝ := fun _ ↦ 0
    let u := keeCase3Particular k lam
    S.Nonempty ∧ IsOpen S ∧ ODE.IsRiccatiSolOn (fun _ ↦ 0) 0 (fun _ ↦ -1) w S ∧
      (∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / k) 0 0 0 0 0 S u ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k) (fun u₀ ↦ 0 * u₀ + u₀ ^ 5 / k ^ 2) S u ∧
      IsKunduEckhausSolOn {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S}
        (keeTravelingWave k α β u) := by
  intro S w u
  have hS_ne : S.Nonempty := ⟨1 - lam, by rw [Set.mem_ofPred_eq]; linarith⟩
  have hS_open : IsOpen S := isOpen_lt continuous_const (continuous_id.add continuous_const)
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ (0 : ℝ)) 0 (fun _ ↦ -1) w S := by
    rw [ODE.isRiccatiSolOn_iff]; intro ξ _
    exact (hasDerivWithinAt_const ξ S (0 : ℝ)).congr_deriv (by norm_num)
  have hu_der : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ := by
    refine hasDerivWithinAt_kee_bernoulli_of_denom (D := fun ξ ↦ 2 * (ξ + lam)) hk.ne'
      (by rw [mul_one, Real.sq_sqrt hk.le])
      (fun ξ (hξ : 0 < ξ + lam) ↦ by linarith) (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)
    · exact ⟨2, (hasDerivAt_aff 2 lam ξ).hasDerivWithinAt, by dsimp only [w]; ring⟩
    · dsimp only [u]; rw [keeCase3Particular_apply, Real.sqrt_div hk.le]
  have hpkg := kee_package_of_bernoulli hk.ne' hαβ hS_open hw hu_der
  refine ⟨hS_ne, hpkg.1, hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2.1, ?_, hpkg.2.2.2.2.2⟩
  simpa only [neg_zero] using hpkg.2.2.2.2.1

end ExactSolutions

/-! ### 2. Bäcklund Step (`eq38`, `39`) and `k > 0` Radicand Erratum/Repair -/

section BacklundStep

/-- Hyperbolic linear combination factor
$g(\xi) = A_1 \sqrt{C_0} \cosh(\sqrt{C_0}(\xi+\delta)) + A_2 \sinh(\sqrt{C_0}(\xi+\delta))$
governing the Bäcklund weight (`eq38`) and solutions (`39`). -/
noncomputable def keeBacklundFactor (C₀ A₁ A₂ δ ξ : ℝ) : ℝ :=
  A₁ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (ξ + δ)) +
    A₂ * Real.sinh (Real.sqrt C₀ * (ξ + δ))

/-- Defining equality for `keeBacklundFactor`. -/
theorem keeBacklundFactor_def (C₀ A₁ A₂ δ : ℝ) :
    keeBacklundFactor C₀ A₁ A₂ δ = fun ξ ↦
      A₁ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (ξ + δ)) +
        A₂ * Real.sinh (Real.sqrt C₀ * (ξ + δ)) := by rfl

/-- Pointwise evaluation formula for `keeBacklundFactor`. -/
@[simp, grind =]
theorem keeBacklundFactor_apply (C₀ A₁ A₂ δ ξ : ℝ) :
    keeBacklundFactor C₀ A₁ A₂ δ ξ =
      A₁ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (ξ + δ)) +
        A₂ * Real.sinh (Real.sqrt C₀ * (ξ + δ)) := by rfl

/-- Literal Bäcklund weight `ζ₁(ξ)^{1-m}` (`eq38`):
`(-A₁ * C₀ - A₂ * √C₀ * coth(√C₀*(ξ+δ))) / (-A₁ * √C₀ * coth(√C₀*(ξ+δ)) - A₂)`. -/
noncomputable def keeBacklundWeight (C₀ A₁ A₂ δ ξ : ℝ) : ℝ :=
  (-A₁ * C₀ - A₂ * (Real.sqrt C₀ *
      (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ))))) /
    (-A₁ * (Real.sqrt C₀ *
      (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ)))) - A₂)

/-- Defining equality for `keeBacklundWeight`. -/
theorem keeBacklundWeight_def (C₀ A₁ A₂ δ : ℝ) :
    keeBacklundWeight C₀ A₁ A₂ δ = fun ξ ↦
      (-A₁ * C₀ - A₂ * (Real.sqrt C₀ *
          (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ))))) /
        (-A₁ * (Real.sqrt C₀ *
          (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ)))) - A₂) :=
  by rfl

/-- Pointwise evaluation formula for `keeBacklundWeight`. -/
@[simp, grind =]
theorem keeBacklundWeight_apply (C₀ A₁ A₂ δ ξ : ℝ) :
    keeBacklundWeight C₀ A₁ A₂ δ ξ =
      (-A₁ * C₀ - A₂ * (Real.sqrt C₀ *
          (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ))))) /
        (-A₁ * (Real.sqrt C₀ *
          (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ)))) - A₂) :=
  by rfl

/-- `keeBacklundWeight` (`eq38`) equals `backlundTransform (-1) 0 C₀ A₁ A₂` applied to the Case-2
seed `w₀(ξ) = √C₀ * coth(√C₀ * (ξ + δ))`. -/
theorem keeBacklundWeight_eq_backlundTransform (C₀ A₁ A₂ δ ξ : ℝ) :
    keeBacklundWeight C₀ A₁ A₂ δ ξ = backlundTransform (-1) 0 C₀ A₁ A₂
      (Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (ξ + δ)) /
        Real.sinh (Real.sqrt C₀ * (ξ + δ)))) := by
  rw [keeBacklundWeight_apply, backlundTransform_apply]; ring

private noncomputable def keeBacklundWeightSmooth (C₀ A₁ A₂ δ ξ : ℝ) : ℝ :=
  (A₁ * C₀ * Real.sinh (Real.sqrt C₀ * (ξ + δ)) +
      A₂ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (ξ + δ))) /
    keeBacklundFactor C₀ A₁ A₂ δ ξ

private lemma keeBacklundWeight_eq_smooth {C₀ A₁ A₂ δ ξ : ℝ}
    (hC₀ : 0 < C₀) (hδ : ξ + δ ≠ 0) :
    keeBacklundWeight C₀ A₁ A₂ δ ξ = keeBacklundWeightSmooth C₀ A₁ A₂ δ ξ := by
  have hsinh : Real.sinh (Real.sqrt C₀ * (ξ + δ)) ≠ 0 :=
    mt Real.sinh_eq_zero.mp (mul_ne_zero (Real.sqrt_pos.mpr hC₀).ne' hδ)
  rw [keeBacklundWeight_apply, keeBacklundWeightSmooth]
  have hnum : (-A₁ * C₀ - A₂ * (Real.sqrt C₀ *
      (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ))))) =
      -(A₁ * C₀ * Real.sinh (Real.sqrt C₀ * (ξ + δ)) +
        A₂ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (ξ + δ))) /
      Real.sinh (Real.sqrt C₀ * (ξ + δ)) := by field_simp [hsinh]; ring
  have hden : (-A₁ * (Real.sqrt C₀ *
      (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ)))) - A₂) =
      -(keeBacklundFactor C₀ A₁ A₂ δ ξ) / Real.sinh (Real.sqrt C₀ * (ξ + δ)) := by
    rw [keeBacklundFactor_apply]; field_simp [hsinh]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hsinh, neg_div_neg_eq]

private lemma hasDerivAt_keeBacklundFactor (C₀ A₁ A₂ δ ξ : ℝ) (hC₀ : 0 < C₀) :
    HasDerivAt (keeBacklundFactor C₀ A₁ A₂ δ)
      (A₁ * C₀ * Real.sinh (Real.sqrt C₀ * (ξ + δ)) +
        A₂ * Real.sqrt C₀ * Real.cosh (Real.sqrt C₀ * (ξ + δ))) ξ := by
  set r := Real.sqrt C₀
  have hr_sq : r ^ 2 = C₀ := Real.sq_sqrt hC₀.le
  have h1 := (((Real.hasDerivAt_cosh _).comp ξ (hasDerivAt_aff r δ ξ)).const_mul
    (A₁ * r)).fun_add (((Real.hasDerivAt_sinh _).comp ξ (hasDerivAt_aff r δ ξ)).const_mul A₂)
  refine (h1.congr_of_eventuallyEq
    (.of_forall fun s ↦ (keeBacklundFactor_apply C₀ A₁ A₂ δ s).symm)).congr_deriv ?_
  ring_nf; rw [hr_sq]; ring

private lemma isRiccatiSolOn_keeBacklundWeightSmooth {C₀ A₁ A₂ δ : ℝ} {S : Set ℝ}
    (hC₀ : 0 < C₀) (hg : ∀ ξ ∈ S, keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0) :
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) (keeBacklundWeightSmooth C₀ A₁ A₂ δ) S := by
  rw [ODE.isRiccatiSolOn_iff]; intro ξ hξ
  set r := Real.sqrt C₀
  have hr_sq : r ^ 2 = C₀ := Real.sq_sqrt hC₀.le
  have hg_der := hasDerivAt_keeBacklundFactor C₀ A₁ A₂ δ ξ hC₀
  have hnum_der : HasDerivAt
      (fun s ↦ A₁ * C₀ * Real.sinh (r * (s + δ)) + A₂ * r * Real.cosh (r * (s + δ)))
      (C₀ * keeBacklundFactor C₀ A₁ A₂ δ ξ) ξ := by
    have h1 := (((Real.hasDerivAt_sinh _).comp ξ (hasDerivAt_aff r δ ξ)).const_mul
      (A₁ * C₀)).fun_add (((Real.hasDerivAt_cosh _).comp ξ (hasDerivAt_aff r δ ξ)).const_mul
        (A₂ * r))
    refine h1.congr_deriv ?_; rw [keeBacklundFactor_apply]
    linear_combination A₂ * Real.sinh (r * (ξ + δ)) * hr_sq
  have hq : HasDerivAt (keeBacklundWeightSmooth C₀ A₁ A₂ δ) _ ξ :=
    (hnum_der.fun_div hg_der (hg ξ hξ)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by rw [keeBacklundWeightSmooth])
  refine hq.hasDerivWithinAt.congr_deriv ?_
  have hne : keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0 := hg ξ hξ
  simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [keeBacklundWeightSmooth]; dsimp only [r]; field_simp [hne]; ring

/-- `keeBacklundWeight` (`eq38`) solves the Riccati equation `w' = C₀ - w^2` via
`isRiccatiSolOn_backlundTransform` on `{ξ | ξ + δ ≠ 0 ∧ keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0}`. -/
theorem isRiccatiSolOn_keeBacklundWeight (C₀ A₁ A₂ δ : ℝ) (hC₀ : 0 < C₀) :
    let S : Set ℝ := {ξ : ℝ | ξ + δ ≠ 0 ∧ keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0}
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) (keeBacklundWeight C₀ A₁ A₂ δ) S := by
  intro S
  have hr_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀
  let w₀ : ℝ → ℝ := fun ξ ↦
    Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (ξ + δ)) / Real.sinh (Real.sqrt C₀ * (ξ + δ)))
  have hw₀ : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ 0 - 2 * 0) (fun _ ↦ 0 - 1) w₀ S := by
    have hD := sqrt_riccati_disc_pos C₀
    refine ((isRiccatiSolOn_case2_coth C₀ 0 0 0 δ (by norm_num) (by linarith)).mono
      (S := S) fun ξ hξ ↦ hξ.1).congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun ξ _ ↦ ?_
    dsimp only [w₀]; rw [hD, mul_div_cancel_left₀ _ two_ne_zero]; ring
  have hden : ∀ ξ ∈ S, (0 : ℝ) * A₁ + (-1) * A₂ + (-1) * A₁ * w₀ ξ ≠ 0 := by
    intro ξ hξ hzero
    have hsinh : Real.sinh (Real.sqrt C₀ * (ξ + δ)) ≠ 0 :=
      mt Real.sinh_eq_zero.mp (mul_ne_zero hr_pos.ne' hξ.1)
    apply hξ.2; rw [keeBacklundFactor_apply]; dsimp only [w₀] at hzero
    have hmul : Real.sinh (Real.sqrt C₀ * (ξ + δ)) * ((0 : ℝ) * A₁ + (-1) * A₂ + (-1) * A₁ *
        (Real.sqrt C₀ * (Real.cosh (Real.sqrt C₀ * (ξ + δ)) /
          Real.sinh (Real.sqrt C₀ * (ξ + δ))))) = 0 := by rw [hzero, mul_zero]
    field_simp [hsinh] at hmul; linarith
  have hbt := isRiccatiSolOn_backlundTransform (a := -1) (b := 0) (c := C₀) (C₀ := C₀)
    (C₁ := 0) (C₂ := 0) (c₁ := 0) (m := 0) (A₁ := A₁) (A₂ := A₂)
    zero_ne_one (by norm_num) (by norm_num) (by norm_num) hw₀ hden
  exact hbt.congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    fun ξ _ ↦ (keeBacklundWeight_eq_backlundTransform C₀ A₁ A₂ δ ξ).symm

/-- Denominator radicand of literal equation `39`. -/
noncomputable def keeBacklundDenLiteral (C₀ k A₁ A₂ δ lam ξ : ℝ) : ℝ :=
  -2 * Real.sqrt C₀ * (A₁ ^ 2 * C₀ * (ξ + δ) - A₂ ^ 2 * (ξ + δ) + lam * k) -
    (A₁ ^ 2 * C₀ + A₂ ^ 2) * Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) -
    2 * A₁ * A₂ * Real.sqrt C₀ * Real.cosh (2 * Real.sqrt C₀ * (ξ + δ))

/-- Defining equality for `keeBacklundDenLiteral`. -/
theorem keeBacklundDenLiteral_def (C₀ k A₁ A₂ δ lam : ℝ) :
    keeBacklundDenLiteral C₀ k A₁ A₂ δ lam = fun ξ ↦
      -2 * Real.sqrt C₀ * (A₁ ^ 2 * C₀ * (ξ + δ) - A₂ ^ 2 * (ξ + δ) + lam * k) -
        (A₁ ^ 2 * C₀ + A₂ ^ 2) * Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) -
        2 * A₁ * A₂ * Real.sqrt C₀ * Real.cosh (2 * Real.sqrt C₀ * (ξ + δ)) := by rfl

/-- Pointwise evaluation formula for `keeBacklundDenLiteral`. -/
@[simp, grind =]
theorem keeBacklundDenLiteral_apply (C₀ k A₁ A₂ δ lam ξ : ℝ) :
    keeBacklundDenLiteral C₀ k A₁ A₂ δ lam ξ =
      -2 * Real.sqrt C₀ * (A₁ ^ 2 * C₀ * (ξ + δ) - A₂ ^ 2 * (ξ + δ) + lam * k) -
        (A₁ ^ 2 * C₀ + A₂ ^ 2) * Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) -
        2 * A₁ * A₂ * Real.sqrt C₀ * Real.cosh (2 * Real.sqrt C₀ * (ξ + δ)) := by rfl

/-- Literal equation `39` (`CommutativeFactorizationTheory1.tex:374–377`). Valid real solution
when `k < 0` and `C₀ > 0`, while collapsing to `0` when `k ≥ 0`. -/
noncomputable def keeBacklundSolLiteral (C₀ k A₁ A₂ δ lam ξ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (-Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
    Real.sqrt (keeBacklundDenLiteral C₀ k A₁ A₂ δ lam ξ)

/-- Defining equality for `keeBacklundSolLiteral`. -/
theorem keeBacklundSolLiteral_def (C₀ k A₁ A₂ δ lam : ℝ) :
    keeBacklundSolLiteral C₀ k A₁ A₂ δ lam = fun ξ ↦
      Real.sqrt 2 * Real.sqrt (-Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
        Real.sqrt (keeBacklundDenLiteral C₀ k A₁ A₂ δ lam ξ) := by rfl

/-- Pointwise evaluation formula for `keeBacklundSolLiteral`. -/
@[simp, grind =]
theorem keeBacklundSolLiteral_apply (C₀ k A₁ A₂ δ lam ξ : ℝ) :
    keeBacklundSolLiteral C₀ k A₁ A₂ δ lam ξ =
      Real.sqrt 2 * Real.sqrt (-Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
        Real.sqrt (keeBacklundDenLiteral C₀ k A₁ A₂ δ lam ξ) := by rfl

/-- Repaired denominator radicand for `k > 0` (removing the extra `-1` factor inside `39`). -/
noncomputable def keeBacklundDenPosK (C₀ k A₁ A₂ δ lam ξ : ℝ) : ℝ :=
  2 * Real.sqrt C₀ * (A₁ ^ 2 * C₀ * (ξ + δ) - A₂ ^ 2 * (ξ + δ) + lam * k) +
    (A₁ ^ 2 * C₀ + A₂ ^ 2) * Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) +
    2 * A₁ * A₂ * Real.sqrt C₀ * Real.cosh (2 * Real.sqrt C₀ * (ξ + δ))

/-- Defining equality for `keeBacklundDenPosK`. -/
theorem keeBacklundDenPosK_def (C₀ k A₁ A₂ δ lam : ℝ) :
    keeBacklundDenPosK C₀ k A₁ A₂ δ lam = fun ξ ↦
      2 * Real.sqrt C₀ * (A₁ ^ 2 * C₀ * (ξ + δ) - A₂ ^ 2 * (ξ + δ) + lam * k) +
        (A₁ ^ 2 * C₀ + A₂ ^ 2) * Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) +
        2 * A₁ * A₂ * Real.sqrt C₀ * Real.cosh (2 * Real.sqrt C₀ * (ξ + δ)) := by rfl

/-- Pointwise evaluation formula for `keeBacklundDenPosK`. -/
@[simp, grind =]
theorem keeBacklundDenPosK_apply (C₀ k A₁ A₂ δ lam ξ : ℝ) :
    keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ =
      2 * Real.sqrt C₀ * (A₁ ^ 2 * C₀ * (ξ + δ) - A₂ ^ 2 * (ξ + δ) + lam * k) +
        (A₁ ^ 2 * C₀ + A₂ ^ 2) * Real.sinh (2 * Real.sqrt C₀ * (ξ + δ)) +
        2 * A₁ * A₂ * Real.sqrt C₀ * Real.cosh (2 * Real.sqrt C₀ * (ξ + δ)) := by rfl

/-- Repaired positive-radicand form of equation `39` for `k > 0`, `C₀ > 0`, obtained by canceling
the common `-1` factor inside both square roots. -/
noncomputable def keeBacklundSolPosK (C₀ k A₁ A₂ δ lam ξ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
    Real.sqrt (keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ)

/-- Defining equality for `keeBacklundSolPosK`. -/
theorem keeBacklundSolPosK_def (C₀ k A₁ A₂ δ lam : ℝ) :
    keeBacklundSolPosK C₀ k A₁ A₂ δ lam = fun ξ ↦
      Real.sqrt 2 * Real.sqrt (Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
        Real.sqrt (keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ) := by rfl

/-- Pointwise evaluation formula for `keeBacklundSolPosK`. -/
@[simp, grind =]
theorem keeBacklundSolPosK_apply (C₀ k A₁ A₂ δ lam ξ : ℝ) :
    keeBacklundSolPosK C₀ k A₁ A₂ δ lam ξ =
      Real.sqrt 2 * Real.sqrt (Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
        Real.sqrt (keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ) := by rfl

private lemma hasDerivAt_keeBacklundDenPosK (C₀ k A₁ A₂ δ lam ξ : ℝ) (hC₀ : 0 < C₀) :
    HasDerivAt (keeBacklundDenPosK C₀ k A₁ A₂ δ lam)
      (4 * Real.sqrt C₀ * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) ξ := by
  set r := Real.sqrt C₀
  have hr_sq : r ^ 2 = C₀ := Real.sq_sqrt hC₀.le
  have h2θ := hasDerivAt_aff (2 * r) δ ξ
  have hlin := (((hasDerivAt_aff (A₁ ^ 2 * C₀) δ ξ).fun_sub
    (hasDerivAt_aff (A₂ ^ 2) δ ξ)).add_const (lam * k)).const_mul (2 * r)
  have hsinh := ((Real.hasDerivAt_sinh _).comp ξ h2θ).const_mul (A₁ ^ 2 * C₀ + A₂ ^ 2)
  have hcosh := ((Real.hasDerivAt_cosh _).comp ξ h2θ).const_mul (2 * A₁ * A₂ * r)
  have hsum := ((hlin.fun_add hsinh).fun_add hcosh).congr_of_eventuallyEq
    (.of_forall fun s ↦ (keeBacklundDenPosK_apply C₀ k A₁ A₂ δ lam s).symm)
  refine hsum.congr_deriv ?_
  set θ := r * (ξ + δ)
  have h2 : 2 * r * (ξ + δ) = 2 * θ := by ring
  have hθ' : r * (ξ + δ) = θ := rfl
  have hcosh_sq : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hC₁ : A₁ ^ 2 * C₀ = A₁ ^ 2 * r ^ 2 := by rw [hr_sq]
  have hr : Real.sqrt C₀ = r := rfl
  rw [h2, Real.cosh_two_mul, Real.sinh_two_mul, keeBacklundFactor_apply, hθ', hr, hC₁]
  linear_combination 2 * r * (A₂ ^ 2 - A₁ ^ 2 * r ^ 2) * hcosh_sq

private lemma keeBacklundDenLiteral_eq_neg (C₀ k A₁ A₂ δ lam ξ : ℝ) :
    keeBacklundDenLiteral C₀ k A₁ A₂ δ lam ξ = -keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ := by
  rw [keeBacklundDenLiteral_apply, keeBacklundDenPosK_apply]; ring

private lemma hasDerivWithinAt_keeBacklund_quot {C₀ A₁ A₂ δ c : ℝ} {num : ℝ → ℝ}
    {S : Set ℝ} (hC₀ : 0 < C₀) (hg : ∀ ξ ∈ S, keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0)
    (hnum : ∀ ξ ∈ S, HasDerivAt num (2 * c * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) ξ) :
    ∀ ξ ∈ S, ∃ D' : ℝ,
      HasDerivWithinAt (fun s ↦ num s / keeBacklundFactor C₀ A₁ A₂ δ s ^ 2) D' S ξ ∧
      D' + 2 * keeBacklundWeightSmooth C₀ A₁ A₂ δ ξ *
        (num ξ / keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) = 2 * c := by
  intro ξ hξ
  have hg_ne : keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0 := hg ξ hξ
  have hq_der := (hnum ξ hξ).fun_div
    ((hasDerivAt_keeBacklundFactor C₀ A₁ A₂ δ ξ hC₀).fun_pow 2) (pow_ne_zero 2 hg_ne)
  refine ⟨_, hq_der.hasDerivWithinAt, ?_⟩
  rw [keeBacklundWeightSmooth]; simp only [Nat.reduceSub, pow_one]; push_cast
  field_simp [hg_ne]; ring

private lemma keeBacklundSol_aux {σ C₀ k α β A₁ A₂ δ lam : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hC₀ : 0 < C₀) (hσk : 0 < σ * k)
    (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) (hS : IsOpen S)
    (hg : ∀ ξ ∈ S, keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0)
    (hden : ∀ ξ ∈ S, 0 < σ * keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ)
    (hu_def : ∀ ξ, u ξ =
      Real.sqrt 2 * Real.sqrt (σ * Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
        Real.sqrt (σ * keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ)) :
    (∀ ξ ∈ S, 0 < u ξ) ∧
      IsKeeSolutionChainOn C₀ k α β S (keeBacklundWeightSmooth C₀ A₁ A₂ δ) u ∧
      ((∀ ξ ∈ S, ξ + δ ≠ 0) →
        ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) (keeBacklundWeight C₀ A₁ A₂ δ) S ∧
        ∀ ξ ∈ S, HasDerivWithinAt u
          (u ξ * keeBacklundWeight C₀ A₁ A₂ δ ξ - u ξ ^ 3 / k) S ξ) := by
  have hk : k ≠ 0 := right_ne_zero_of_mul hσk.ne'
  have hr_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀
  have hu_pos : ∀ ξ ∈ S, 0 < u ξ := fun ξ hξ ↦ by
    rw [hu_def]
    have hnum_pos : 0 < σ * Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2 := by
      have h1 : 0 < Real.sqrt C₀ * (σ * k) * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2 :=
        mul_pos (mul_pos hr_pos hσk) (sq_pos_of_ne_zero (hg ξ hξ))
      linarith
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hnum_pos))
      (Real.sqrt_pos.mpr (hden ξ hξ))
  let D : ℝ → ℝ := fun ξ ↦
    σ * keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ / keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2
  let A : ℝ := Real.sqrt (2 * Real.sqrt C₀ * (σ * k))
  have hA : A ^ 2 = k * (σ * (2 * Real.sqrt C₀)) := by rw [Real.sq_sqrt (by positivity)]; ring
  have hu_eq : ∀ ξ ∈ S, u ξ = A / Real.sqrt (D ξ) := by
    intro ξ hξ
    have hsqrt_g : Real.sqrt (keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (sq_pos_of_ne_zero (hg ξ hξ))).ne'
    have hnum : Real.sqrt 2 * Real.sqrt (σ * Real.sqrt C₀ * k *
        keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) =
        A * Real.sqrt (keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) := by
      dsimp only [A]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.sqrt C₀ * (σ * k))]
      congr 1; ring
    dsimp only [D]; rw [hu_def, hnum, Real.sqrt_div (hden ξ hξ).le]; field_simp [hsqrt_g]
  have hw_sm := isRiccatiSolOn_keeBacklundWeightSmooth hC₀ hg
  have hD_der := hasDerivWithinAt_keeBacklund_quot (c := σ * (2 * Real.sqrt C₀)) hC₀ hg fun ξ _ ↦
    ((hasDerivAt_keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ hC₀).const_mul σ).congr_deriv (by ring)
  have hu_sm : ∀ ξ ∈ S, HasDerivWithinAt u
      (u ξ * keeBacklundWeightSmooth C₀ A₁ A₂ δ ξ - u ξ ^ 3 / k) S ξ :=
    hasDerivWithinAt_kee_bernoulli_of_denom hk hA
      (fun ξ hξ ↦ div_pos (hden ξ hξ) (sq_pos_of_ne_zero (hg ξ hξ))) hD_der hu_eq
  refine ⟨hu_pos, kee_package_of_bernoulli hk hαβ hS hw_sm hu_sm, fun hδ ↦ ?_⟩
  have heq_w : Set.EqOn (keeBacklundWeightSmooth C₀ A₁ A₂ δ) (keeBacklundWeight C₀ A₁ A₂ δ) S :=
    fun ξ hξ ↦ (keeBacklundWeight_eq_smooth hC₀ (hδ ξ hξ)).symm
  exact ⟨hw_sm.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) heq_w,
    fun ξ hξ ↦ (hu_sm ξ hξ).congr_deriv (by rw [heq_w hξ])⟩

/-- **Validity of literal `eq39` for `k < 0`, `C₀ > 0`**: on any open set `S` where the
denominator radicand `keeBacklundDenLiteral` is strictly positive and `keeBacklundFactor ≠ 0`,
`keeBacklundSolLiteral` is strictly positive and solves `eq32`, `eq31`, `IsKunduEckhausSolOn`, and
`eq33` (both with the smooth Riccati weight and, wherever `ξ + δ ≠ 0`, with literal
`keeBacklundWeight` `eq38`). -/
theorem keeBacklundSolLiteral_sol {C₀ k α β A₁ A₂ δ lam : ℝ} {S : Set ℝ}
    (hC₀ : 0 < C₀) (hk : k < 0) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) (hS : IsOpen S)
    (hg : ∀ ξ ∈ S, keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0)
    (hden : ∀ ξ ∈ S, 0 < keeBacklundDenLiteral C₀ k A₁ A₂ δ lam ξ) :
    let u := keeBacklundSolLiteral C₀ k A₁ A₂ δ lam
    (∀ ξ ∈ S, 0 < u ξ) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / k) 0 0 C₀ 0 0 S u ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k) (fun u₀ ↦ -C₀ * u₀ + u₀ ^ 5 / k ^ 2) S u ∧
      IsKunduEckhausSolOn {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S} (keeTravelingWave k α β u) ∧
      ((∀ ξ ∈ S, ξ + δ ≠ 0) →
        ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) (keeBacklundWeight C₀ A₁ A₂ δ) S ∧
        ∀ ξ ∈ S, HasDerivWithinAt u
          (u ξ * keeBacklundWeight C₀ A₁ A₂ δ ξ - u ξ ^ 3 / k) S ξ) := by
  have hden' : ∀ ξ ∈ S, 0 < (-1 : ℝ) * keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ := fun ξ hξ ↦ by
    rw [neg_one_mul, ← keeBacklundDenLiteral_eq_neg]; exact hden ξ hξ
  have hu_def : ∀ ξ, keeBacklundSolLiteral C₀ k A₁ A₂ δ lam ξ =
      Real.sqrt 2 *
        Real.sqrt ((-1 : ℝ) * Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
        Real.sqrt ((-1 : ℝ) * keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ) := fun ξ ↦ by
    rw [keeBacklundSolLiteral_apply, keeBacklundDenLiteral_eq_neg, neg_one_mul, neg_one_mul]
  have h := keeBacklundSol_aux (σ := -1) hC₀ (by linarith) hαβ hS hg hden' hu_def
  exact ⟨h.1, h.2.1.2.2.2.1, h.2.1.2.2.2.2.1, h.2.1.2.2.2.2.2, h.2.2⟩

private lemma keeBacklundFactor_unit_ne (ξ : ℝ) : keeBacklundFactor 1 1 0 0 ξ ≠ 0 := by
  rw [keeBacklundFactor_apply]
  simp only [Real.sqrt_one, mul_one, one_mul, add_zero, zero_mul]
  exact (Real.cosh_pos ξ).ne'

/-- **Concrete non-vacuity witness for literal `eq39` (`k < 0`, `C₀ > 0`)**: with
`C₀ = 1, k = -1, α = 0, β = 1, A₁ = 1, A₂ = 0, δ = 0, lam = 0` on `S = Set.Iio (0 : ℝ)`,
`u(ξ) = keeBacklundSolLiteral 1 (-1) 1 0 0 0 ξ = √2 * cosh ξ / √(-2 * ξ - sinh (2 * ξ))` is
strictly positive and solves `eq33`, `eq32`, `eq31`, and `IsKunduEckhausSolOn`. -/
theorem keeBacklundSolLiteral_witness :
    let S : Set ℝ := Set.Iio (0 : ℝ)
    let u := keeBacklundSolLiteral 1 (-1) 1 0 0 0
    (∀ ξ ∈ S, 0 < u ξ) ∧
      ODE.IsRiccatiSolOn (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ -1) (keeBacklundWeight 1 1 0 0) S ∧
      (∀ ξ ∈ S, HasDerivWithinAt u (u ξ * keeBacklundWeight 1 1 0 0 ξ - u ξ ^ 3 / (-1)) S ξ) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / (-1)) 0 0 1 0 0 S u ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / (-1))
        (fun u₀ ↦ -1 * u₀ + u₀ ^ 5 / (-1) ^ 2) S u ∧
      IsKunduEckhausSolOn {p : ℝ × ℝ | (-1 : ℝ) * (p.1 - 2 * 0 * p.2) ∈ S}
        (keeTravelingWave (-1) 0 1 u) := by
  intro S u
  have hden : ∀ ξ ∈ S, 0 < keeBacklundDenLiteral 1 (-1) 1 0 0 0 ξ := fun ξ (hξ : ξ < 0) ↦ by
    rw [keeBacklundDenLiteral_apply]
    simp only [Real.sqrt_one, one_pow, mul_one, one_mul, add_zero, zero_pow two_ne_zero,
      sub_zero, zero_mul]
    have hsinh_pos : 0 < Real.sinh (-2 * ξ) := Real.sinh_pos_iff.mpr (by linarith)
    rw [show 2 * ξ = -(-2 * ξ) by ring, Real.sinh_neg] at *; linarith
  have hsol := keeBacklundSolLiteral_sol (C₀ := 1) (k := -1) (α := 0) (β := 1)
    (A₁ := 1) (A₂ := 0) (δ := 0) (lam := 0) (S := S) zero_lt_one (by norm_num) (by norm_num)
    isOpen_Iio (fun ξ _ ↦ keeBacklundFactor_unit_ne ξ) hden
  obtain ⟨hw_ric, hu_der⟩ := hsol.2.2.2.2 (fun ξ (hξ : ξ < 0) ↦ by linarith)
  exact ⟨hsol.1, hw_ric, hu_der, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1⟩

/-- **Erratum (`eq39` numerator radicand sign for `k > 0`, `C₀ > 0`)**: whenever `k > 0` and
`C₀ > 0`, the literal numerator radicand in `39` is `≤ 0` everywhere, and strictly `< 0` whenever
`keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0`. -/
theorem kee_eq39_radicand_neg_of_pos_k {C₀ k A₁ A₂ δ ξ : ℝ} (hC₀ : 0 < C₀) (hk : 0 < k) :
    -Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2 ≤ 0 ∧
      (keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0 →
        -Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2 < 0) := by
  have hrk : 0 < Real.sqrt C₀ * k := mul_pos (Real.sqrt_pos.mpr hC₀) hk
  exact ⟨by nlinarith [mul_nonneg hrk.le (sq_nonneg (keeBacklundFactor C₀ A₁ A₂ δ ξ))],
    fun hg ↦ by nlinarith [mul_pos hrk (sq_pos_of_ne_zero hg)]⟩

/-- **Erratum (`eq39` collapse for `k ≥ 0`)**: because the literal numerator radicand is `≤ 0`
whenever `k ≥ 0` (since `0 ≤ Real.sqrt C₀` unconditionally), real `Real.sqrt` returns `0` so
`keeBacklundSolLiteral` collapses identically to `0` across all `ξ : ℝ` (whereas the
positive-radicand repair `keeBacklundSolPosK` is strictly positive and solves `eq33`–`eq30`). -/
theorem kee_eq39_literal_pos_k_degenerate {C₀ k : ℝ} (hk : 0 ≤ k) (A₁ A₂ δ lam ξ : ℝ) :
    keeBacklundSolLiteral C₀ k A₁ A₂ δ lam ξ = 0 := by
  rw [keeBacklundSolLiteral_apply]
  have hle : -Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2 ≤ 0 := by
    have hnn := mul_nonneg (mul_nonneg (Real.sqrt_nonneg C₀) hk)
      (sq_nonneg (keeBacklundFactor C₀ A₁ A₂ δ ξ))
    linarith
  rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero, zero_div]

/-- **Repaired equation `39` validity for all `k > 0`, `C₀ > 0`**: on any open set `S` where
`keeBacklundDenPosK` is strictly positive and `keeBacklundFactor ≠ 0`, `keeBacklundSolPosK` is
strictly positive and solves `eq32`, `eq31`, `IsKunduEckhausSolOn`, and `eq33` (with literal
`keeBacklundWeight` `eq38` wherever `ξ + δ ≠ 0`). -/
theorem keeBacklundSolPosK_sol {C₀ k α β A₁ A₂ δ lam : ℝ} {S : Set ℝ}
    (hC₀ : 0 < C₀) (hk : 0 < k) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) (hS : IsOpen S)
    (hg : ∀ ξ ∈ S, keeBacklundFactor C₀ A₁ A₂ δ ξ ≠ 0)
    (hden : ∀ ξ ∈ S, 0 < keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ) :
    let u := keeBacklundSolPosK C₀ k A₁ A₂ δ lam
    (∀ ξ ∈ S, 0 < u ξ) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / k) 0 0 C₀ 0 0 S u ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k) (fun u₀ ↦ -C₀ * u₀ + u₀ ^ 5 / k ^ 2) S u ∧
      IsKunduEckhausSolOn {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S} (keeTravelingWave k α β u) ∧
      ((∀ ξ ∈ S, ξ + δ ≠ 0) →
        ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) (keeBacklundWeight C₀ A₁ A₂ δ) S ∧
        ∀ ξ ∈ S, HasDerivWithinAt u
          (u ξ * keeBacklundWeight C₀ A₁ A₂ δ ξ - u ξ ^ 3 / k) S ξ) := by
  have hu_def : ∀ ξ, keeBacklundSolPosK C₀ k A₁ A₂ δ lam ξ =
      Real.sqrt 2 * Real.sqrt ((1 : ℝ) * Real.sqrt C₀ * k * keeBacklundFactor C₀ A₁ A₂ δ ξ ^ 2) /
        Real.sqrt ((1 : ℝ) * keeBacklundDenPosK C₀ k A₁ A₂ δ lam ξ) := fun ξ ↦ by
    rw [keeBacklundSolPosK_apply]; simp only [one_mul]
  have h := keeBacklundSol_aux (σ := 1) hC₀ (by linarith) hαβ hS hg
    (fun ξ hξ ↦ by rw [one_mul]; exact hden ξ hξ) hu_def
  exact ⟨h.1, h.2.1.2.2.2.1, h.2.1.2.2.2.2.1, h.2.1.2.2.2.2.2, h.2.2⟩

/-- **Concrete non-vacuity witness for repaired `eq39` (`k > 0`, `C₀ > 0`)**: with
`C₀ = 1, k = 1, α = 0, β = 1, A₁ = 1, A₂ = 0, δ = 0, lam = 0` on `S = Set.Ioi (0 : ℝ)`,
`u(ξ) = keeBacklundSolPosK 1 1 1 0 0 0 ξ = √2 * cosh ξ / √(2 * ξ + sinh (2 * ξ))` is strictly
positive (unlike the collapsed literal formula `keeBacklundSolLiteral 1 1 1 0 0 0 ξ = 0`) and
solves `eq33`, `eq32`, `eq31`, and `IsKunduEckhausSolOn`. -/
theorem keeBacklundSolPosK_witness :
    let S : Set ℝ := Set.Ioi (0 : ℝ)
    let u := keeBacklundSolPosK 1 1 1 0 0 0
    (∀ ξ ∈ S, 0 < u ξ ∧ keeBacklundSolLiteral 1 1 1 0 0 0 ξ = 0) ∧
      ODE.IsRiccatiSolOn (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ -1) (keeBacklundWeight 1 1 0 0) S ∧
      (∀ ξ ∈ S, HasDerivWithinAt u (u ξ * keeBacklundWeight 1 1 0 0 ξ - u ξ ^ 3 / 1) S ξ) ∧
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / 1) 0 0 1 0 0 S u ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / 1)
        (fun u₀ ↦ -1 * u₀ + u₀ ^ 5 / 1 ^ 2) S u ∧
      IsKunduEckhausSolOn {p : ℝ × ℝ | (1 : ℝ) * (p.1 - 2 * 0 * p.2) ∈ S}
        (keeTravelingWave 1 0 1 u) := by
  intro S u
  have hden : ∀ ξ ∈ S, 0 < keeBacklundDenPosK 1 1 1 0 0 0 ξ := fun ξ (hξ : 0 < ξ) ↦ by
    rw [keeBacklundDenPosK_apply]
    simp only [Real.sqrt_one, one_pow, mul_one, one_mul, add_zero, zero_pow two_ne_zero, zero_mul]
    have hsinh_pos : 0 < Real.sinh (2 * ξ) := Real.sinh_pos_iff.mpr (by linarith)
    linarith
  have hsol := keeBacklundSolPosK_sol (C₀ := 1) (k := 1) (α := 0) (β := 1)
    (A₁ := 1) (A₂ := 0) (δ := 0) (lam := 0) (S := S) zero_lt_one zero_lt_one (by norm_num)
    isOpen_Ioi (fun ξ _ ↦ keeBacklundFactor_unit_ne ξ) hden
  obtain ⟨hw_ric, hu_der⟩ := hsol.2.2.2.2 (fun ξ (hξ : 0 < ξ) ↦ by linarith)
  exact ⟨fun ξ hξ ↦ ⟨hsol.1 ξ hξ, kee_eq39_literal_pos_k_degenerate zero_le_one 1 0 0 0 ξ⟩,
    hw_ric, hu_der, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1⟩

end BacklundStep

end Papers.arxiv_2609_06932
