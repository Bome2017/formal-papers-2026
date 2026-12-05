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
public import Papers.arxiv_2609_06932.CommutativeFactorization
public import Papers.arxiv_2609_06932.RiccatiBernoulliBacklund
public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Generalized Emden Oscillator (`arXiv:2609.06932v1`, Section 4.3)

Formalizes Section 4.3 (`\label{sec4}`, lines 380–400 and Figure 2 `\label{emfig}`) of Gabriel
Gonzalez, *"Commutative Factorization of Nonlinear Second-Order Differential Equations: Theory and
Applications"* (`arXiv:2609.06932v1`, 2026), under standard Lean axioms:

1. Commutative factorization `emdenPhi1`, `emdenPhi2` (`eq14`), equivalence
   `isExtendedFactoredODEOn_emden_iff` with `IsGeneralizedEmdenSolOn` (`eq15`), and the
   `Gonzalez2025parametric` specialization (`isGeneralizedEmdenSolOn_gonzalez2025_iff`).
2. Bernoulli first-order reduction (`eq16`, `isGeneralizedEmdenSolOn_of_bernoulli_eq16`).
3. Integral solution formula `emdenIntegralSol` (`eq17`) and odd signed reduction.
4. Global smooth `2π / ω`-periodic solution `emdenGlobalSol`, `C^1` and global `m = 0` ODE
   verification, and Figure 2 (`emfig`) witness `emdenFig2_sol`.

## Formalization Notes

* Line 387 prints `(C_1 - 2c)^2` with `c` in place of `c_1` (already `c₁` in
  `Defs.lean`). See `EmdenHypergeometric.lean` and `README.md#formalization-notes` for the two
  errata in `eq18`.
-/

public section

namespace Papers.arxiv_2609_06932

open Filter MeasureTheory Topology

/-! ### 1. Commutative Factorization `eq14`, Emden ODE `eq15`, and Special Case -/

section FactorizationAndODE

/-- First factorization function (`eq14`): $\phi_1(x) = \frac{C_1 - 2c_1}{2(C_2 - 1)} - k x^q$. -/
noncomputable def emdenPhi1 (C₁ C₂ c₁ k : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  (C₁ - 2 * c₁) / (2 * (C₂ - 1)) - k * x ^ q

/-- Defining equality for `emdenPhi1`. -/
theorem emdenPhi1_def (C₁ C₂ c₁ k : ℝ) (q : ℕ) :
    emdenPhi1 C₁ C₂ c₁ k q = fun x ↦ (C₁ - 2 * c₁) / (2 * (C₂ - 1)) - k * x ^ q := by rfl

/-- Pointwise evaluation formula for `emdenPhi1`. -/
@[simp, grind =]
theorem emdenPhi1_apply (C₁ C₂ c₁ k : ℝ) (q : ℕ) (x : ℝ) :
    emdenPhi1 C₁ C₂ c₁ k q x = (C₁ - 2 * c₁) / (2 * (C₂ - 1)) - k * x ^ q := by rfl

/-- Second factorization function (`eq14`): $\phi_2(x) = \phi_1(x) - 2c_1$. -/
noncomputable def emdenPhi2 (C₁ C₂ c₁ k : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  emdenPhi1 C₁ C₂ c₁ k q x - 2 * c₁

/-- Defining equality for `emdenPhi2`. -/
theorem emdenPhi2_def (C₁ C₂ c₁ k : ℝ) (q : ℕ) :
    emdenPhi2 C₁ C₂ c₁ k q = fun x ↦ emdenPhi1 C₁ C₂ c₁ k q x - 2 * c₁ := by rfl

/-- Pointwise evaluation formula for `emdenPhi2`. -/
@[simp, grind =]
theorem emdenPhi2_apply (C₁ C₂ c₁ k : ℝ) (q : ℕ) (x : ℝ) :
    emdenPhi2 C₁ C₂ c₁ k q x = emdenPhi1 C₁ C₂ c₁ k q x - 2 * c₁ := by rfl

/-- Commutativity relation for `eq14`: $\phi_2(x) - \phi_1(x) = -2c_1$. -/
theorem emdenPhi2_sub_emdenPhi1 (C₁ C₂ c₁ k : ℝ) (q : ℕ) (x : ℝ) :
    emdenPhi2 C₁ C₂ c₁ k q x - emdenPhi1 C₁ C₂ c₁ k q x = -2 * c₁ := by
  simp only [emdenPhi2_apply]; ring

private lemma hasDerivWithinAt_emdenPhi1_mul {C₁ C₂ c₁ k : ℝ} {q : ℕ} {S : Set ℝ}
    {x x' : ℝ → ℝ} {t : ℝ} (hx : HasDerivWithinAt x (x' t) S t) :
    HasDerivWithinAt (fun s ↦ (emdenPhi1 C₁ C₂ c₁ k q (x s) - c₁ + c₁) * x s)
      (((C₁ - 2 * c₁) / (2 * (C₂ - 1)) - k * ((q : ℝ) + 1) * x t ^ q) * x' t) S t := by
  let A : ℝ := (C₁ - 2 * c₁) / (2 * (C₂ - 1))
  have hPhi : ∀ s : ℝ, (emdenPhi1 C₁ C₂ c₁ k q (x s) - c₁ + c₁) * x s =
      A * x s - k * x s ^ (q + 1) := fun s ↦ by
    simp only [emdenPhi1_apply, sub_add_cancel]; rw [pow_succ]; dsimp only [A]; ring
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (q + 1)) (((q + 1 : ℕ) : ℝ) * x t ^ q) (x t) := by
    simpa using hasDerivAt_pow (q + 1) (x t)
  refine (((hx.const_mul A).fun_sub ((hpow.comp_hasDerivWithinAt t hx).const_mul k)).congr
    (fun s _ ↦ hPhi s) (hPhi t)).congr_deriv ?_
  push_cast; dsimp only [A]; ring

private lemma emden_ode_algebra {C₀ C₁ C₂ c₁ k y y' : ℝ} {q : ℕ}
    (hC₂ : C₂ ≠ 1) (hguard : C₂ = 0 ∨ y ≠ 0) :
    (emdenPhi1 C₁ C₂ c₁ k q y - c₁ - c₁) * (y' - (emdenPhi1 C₁ C₂ c₁ k q y - c₁ + c₁) * y) +
        C₀ * y + C₁ * (y' - (emdenPhi1 C₁ C₂ c₁ k q y - c₁ + c₁) * y) +
        C₂ / y * (y' - (emdenPhi1 C₁ C₂ c₁ k q y - c₁ + c₁) * y) ^ 2 +
        ((C₁ - 2 * c₁) / (2 * (C₂ - 1)) - k * ((q : ℝ) + 1) * y ^ q) * y' =
      k * (2 * (C₂ - 1) - (q : ℝ)) * y ^ q * y' +
        (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (4 * (C₂ - 1)) * y -
        k ^ 2 * (1 - C₂) * y ^ (2 * q + 1) + C₂ / y * y' ^ 2 := by
  have hC₂' : C₂ - 1 ≠ 0 := sub_ne_zero.mpr hC₂
  simp only [emdenPhi1_apply, sub_add_cancel]
  rw [show (2 * q + 1 : ℕ) = q + q + 1 by ring, pow_add, pow_add, pow_one]
  set yq : ℝ := y ^ q
  rcases hguard with h0 | hy
  · subst h0; simp only [zero_div, zero_mul, add_zero]; field_simp; ring
  · field_simp [hC₂', hy]; ring

/-- **Generalized Emden equivalence (`eq14` → `eq15`)**: for `C₂ ≠ 1`, `IsExtendedFactoredODEOn`
with `φ₁ y = emdenPhi1 C₁ C₂ c₁ k q y - c₁`, `a₁ = b₁ = c₁` equals `IsGeneralizedEmdenSolOn`. -/
theorem isExtendedFactoredODEOn_emden_iff {C₀ C₁ C₂ c₁ k : ℝ} {q : ℕ} {S : Set ℝ}
    {x : ℝ → ℝ} (hC₂ : C₂ ≠ 1) :
    IsExtendedFactoredODEOn (fun y ↦ emdenPhi1 C₁ C₂ c₁ k q y - c₁) c₁ c₁ C₀ C₁ C₂ S x ↔
      IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S x := by
  rw [isExtendedFactoredODEOn_iff, isGeneralizedEmdenSolOn_iff]
  constructor <;> rintro ⟨x', hx, hx'⟩ <;> refine ⟨x', hx, fun t ht ↦ ?_⟩ <;>
    obtain ⟨hguard, hder⟩ := hx' t ht <;>
    have halg := emden_ode_algebra (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) (c₁ := c₁) (k := k)
      (y := x t) (y' := x' t) (q := q) hC₂ hguard
  · exact ⟨hguard, ((hder.fun_add (hasDerivWithinAt_emdenPhi1_mul (hx t ht))).congr
      (fun _ _ ↦ by ring) (by ring)).congr_deriv halg⟩
  · exact ⟨hguard, (hder.fun_sub (hasDerivWithinAt_emdenPhi1_mul (hx t ht))).congr_deriv
      (by linarith [halg])⟩

/-- Global version of `isExtendedFactoredODEOn_emden_iff` on `Set.univ`. -/
theorem isExtendedFactoredODE_emden_iff {C₀ C₁ C₂ c₁ k : ℝ} {q : ℕ} {x : ℝ → ℝ}
    (hC₂ : C₂ ≠ 1) :
    IsExtendedFactoredODE (fun y ↦ emdenPhi1 C₁ C₂ c₁ k q y - c₁) c₁ c₁ C₀ C₁ C₂ x ↔
      IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q Set.univ x := by
  rw [← isExtendedFactoredODEOn_univ_iff]; exact isExtendedFactoredODEOn_emden_iff hC₂

/-- Discriminant computation for the line 392 special case (`Gonzalez2025parametric`): `Δ = 4`. -/
theorem gonzalez2025_discriminant (c₁ : ℝ) (m : ℕ) :
    riccatiDiscriminant (-(2 * (m : ℝ) + 1)) (2 * c₁) ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) c₁ =
      4 := by
  rw [riccatiDiscriminant_eq]; field_simp [(by positivity : (2 * (m : ℝ) + 1) ≠ 0)]; ring

/-- Frequency computation for the line 392 special case: `ω = √Δ / 2 = 1`. -/
theorem gonzalez2025_omega (c₁ : ℝ) (m : ℕ) :
    Real.sqrt (riccatiDiscriminant (-(2 * (m : ℝ) + 1)) (2 * c₁)
      ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) c₁) / 2 = 1 := by
  rw [gonzalez2025_discriminant, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exponent identity `1 / (1 - C₂) = 2m + 1` for `C₂ = 2m / (2m + 1)`. -/
theorem gonzalez2025_one_div_one_sub (m : ℕ) :
    1 / (1 - (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) = 2 * (m : ℝ) + 1 := by
  field_simp [(by positivity : (2 * (m : ℝ) + 1) ≠ 0)]; ring

/-- Equivalence `1 / (1 - C₂) = 2m + 1 ↔ C₂ = 2m / (2m + 1)` for `m : ℕ`. -/
theorem one_div_one_sub_eq_iff (C₂ : ℝ) (m : ℕ) :
    1 / (1 - C₂) = 2 * (m : ℝ) + 1 ↔ C₂ = (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) := by
  have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gonzalez2025_one_div_one_sub m⟩
  have h1C₂ : 1 - C₂ ≠ 0 := fun h0 ↦ hm (by rw [h0, div_zero] at h; exact h.symm)
  have h' := (div_eq_iff h1C₂).mp h; field_simp [hm]; linarith

/-- Specialization of `eq15` at line 392 (`Gonzalez2025parametric`):
$x'' + (2m + 3) x x' + (2m + 1) x + (2m + 1) x^3 = \frac{2m}{2m + 1} \frac{(x')^2}{x}$. -/
theorem isGeneralizedEmdenSolOn_gonzalez2025_iff (c₁ : ℝ) (m : ℕ) (S : Set ℝ) (x : ℝ → ℝ) :
    IsGeneralizedEmdenSolOn (2 * (m : ℝ) + 1) (-(2 * (m : ℝ) + 1)) (2 * c₁)
        ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) c₁ 1 S x ↔
      ∃ x' : ℝ → ℝ, (∀ t ∈ S, HasDerivWithinAt x (x' t) S t) ∧
        (∀ t ∈ S, (m = 0 ∨ x t ≠ 0) ∧
          HasDerivWithinAt x'
            (-((2 * (m : ℝ) + 3) * x t * x' t + (2 * (m : ℝ) + 1) * x t +
              (2 * (m : ℝ) + 1) * x t ^ 3) +
              (2 * (m : ℝ) / (2 * (m : ℝ) + 1)) * x' t ^ 2 / x t) S t) := by
  have hm_pos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hguard : (2 * (m : ℝ) / (2 * (m : ℝ) + 1) = 0) ↔ m = 0 := by
    simp [div_eq_zero_iff, hm_pos]
  rw [isGeneralizedEmdenSolOn_iff]
  refine exists_congr fun x' ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦
    and_congr (or_congr_left hguard) (iff_of_eq (congrArg (fun d ↦ HasDerivWithinAt x' d S t) ?_))
  congr 1
  · field_simp [hm_pos]; ring
  · ring

end FactorizationAndODE

/-! ### 2. Bernoulli First-Order Reduction `eq16` -/

section BernoulliReduction

/-- **Bernoulli reduction (`eq16` → `eq15`)**: if `C₂ ≠ 1`, `Δ = 4(C₂ - 1)C₀ - (C₁ - 2c₁)² > 0`,
`cos(√Δ / 2 * (t + δ)) ≠ 0` on `S`, and `x` solves the Bernoulli first-order ODE (`eq16`), then
`x` solves `IsGeneralizedEmdenSolOn` (`eq15`) on `S`. -/
theorem isGeneralizedEmdenSolOn_of_bernoulli_eq16
    {k C₀ C₁ C₂ c₁ δ : ℝ} {q : ℕ} {S : Set ℝ} {x : ℝ → ℝ}
    (hC₂ : C₂ ≠ 1) (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2)
    (hcos : ∀ t ∈ S,
      Real.cos (Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / 2 * (t + δ)) ≠ 0)
    (hx : ∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivWithinAt x
        (Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (2 * (C₂ - 1)) *
          Real.tan (Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / 2 * (t + δ)) * x t -
          k * x t ^ (q + 1)) S t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S x := by
  let Δ := 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2
  let w : ℝ → ℝ := fun t ↦ -(C₁ - 2 * c₁) / (2 * (C₂ - 1)) +
    Real.sqrt Δ / (2 * (C₂ - 1)) * Real.tan (Real.sqrt Δ / 2 * (t + δ))
  have hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) (fun _ ↦ C₁ - 2 * c₁) (fun _ ↦ C₂ - 1) w S :=
    (isRiccatiSolOn_case1_tan C₀ C₁ C₂ c₁ δ hC₂ hΔ).mono fun t ht ↦ hcos t ht
  have hx' : ∀ t ∈ S, (C₂ = 0 ∨ x t ≠ 0) ∧
      HasDerivWithinAt x (((emdenPhi1 C₁ C₂ c₁ k q (x t) - c₁) + c₁ + w t) * x t) S t :=
    fun t ht ↦ ⟨(hx t ht).1, (hx t ht).2.congr_deriv (by
      simp only [emdenPhi1_apply, w, Δ, sub_add_cancel]; rw [pow_succ]; ring)⟩
  exact (isExtendedFactoredODEOn_emden_iff hC₂).mp
    (isExtendedFactoredODEOn_of_isRiccatiSolOn (by ring) hw hx')

end BernoulliReduction

/-! ### 3. Integral Solution Formula `eq17` -/

section IntegralSolution

/-- Frequency parameter $\omega = \frac{1}{2}\sqrt{4(C_2 - 1)C_0 - (C_1 - 2c_1)^2}$. -/
noncomputable def emdenOmega (C₀ C₁ C₂ c₁ : ℝ) : ℝ :=
  Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / 2

/-- Defining equality for `emdenOmega`. -/
theorem emdenOmega_def (C₀ C₁ C₂ c₁ : ℝ) :
    emdenOmega C₀ C₁ C₂ c₁ = Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / 2 := by rfl

/-- Pointwise evaluation formula for `emdenOmega`. -/
@[simp, grind =]
theorem emdenOmega_apply (C₀ C₁ C₂ c₁ : ℝ) :
    emdenOmega C₀ C₁ C₂ c₁ =
      Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / 2 := by rfl

/-- Integral bracket appearing in `eq17`:
$\lambda + k q \int_{t_0}^{t} \cos^{q/(1-C_2)}[\omega(s + \delta)]\,ds$. -/
noncomputable def emdenIntegralBracket (k C₀ C₁ C₂ c₁ δ lam : ℝ) (q : ℕ) (t₀ t : ℝ) : ℝ :=
  lam + k * (q : ℝ) *
    ∫ s in t₀..t, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (s + δ)) ^ ((q : ℝ) / (1 - C₂))

/-- Defining equality for `emdenIntegralBracket`. -/
theorem emdenIntegralBracket_def (k C₀ C₁ C₂ c₁ δ lam : ℝ) (q : ℕ) (t₀ : ℝ) :
    emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ = fun t ↦ lam + k * (q : ℝ) *
      ∫ s in t₀..t, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (s + δ)) ^ ((q : ℝ) / (1 - C₂)) := by
  rfl

/-- Pointwise evaluation formula for `emdenIntegralBracket`. -/
@[simp, grind =]
theorem emdenIntegralBracket_apply (k C₀ C₁ C₂ c₁ δ lam : ℝ) (q : ℕ) (t₀ t : ℝ) :
    emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t = lam + k * (q : ℝ) *
      ∫ s in t₀..t, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (s + δ)) ^ ((q : ℝ) / (1 - C₂)) := by
  rfl

/-- General integral solution (`eq17`) of the generalized Emden oscillator. -/
noncomputable def emdenIntegralSol (k C₀ C₁ C₂ c₁ δ lam : ℝ) (q : ℕ) (t₀ t : ℝ) : ℝ :=
  Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ^ (1 / (1 - C₂)) /
    (emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t) ^ (1 / (q : ℝ))

/-- Defining equality for `emdenIntegralSol`. -/
theorem emdenIntegralSol_def (k C₀ C₁ C₂ c₁ δ lam : ℝ) (q : ℕ) (t₀ : ℝ) :
    emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀ = fun t ↦
      Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ^ (1 / (1 - C₂)) /
        (emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t) ^ (1 / (q : ℝ)) := by rfl

/-- Pointwise evaluation formula for `emdenIntegralSol`. -/
@[simp, grind =]
theorem emdenIntegralSol_apply (k C₀ C₁ C₂ c₁ δ lam : ℝ) (q : ℕ) (t₀ t : ℝ) :
    emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀ t =
      Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ^ (1 / (1 - C₂)) /
        (emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t) ^ (1 / (q : ℝ)) := by rfl

private lemma hasDerivAt_cos_affine (ω δ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * (s + δ))) (-ω * Real.sin (ω * (t + δ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s + δ)) ω t := by
    simpa using (((hasDerivAt_id t).add_const δ).const_mul ω)
  refine ((Real.hasDerivAt_cos (ω * (t + δ))).comp t hlin).congr_deriv ?_; ring

private lemma rpow_inv_natCast_pow_succ {x : ℝ} {q : ℕ} (hx : 0 < x) (hq : (q : ℝ) ≠ 0) :
    (x ^ (1 / (q : ℝ))) ^ (q + 1) = x * x ^ (1 / (q : ℝ)) := by
  rw [pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, one_div_mul_cancel hq, Real.rpow_one]

private lemma hasDerivAt_div_rpow_inv {f D : ℝ → ℝ} {f' D' t p : ℝ}
    (hf : HasDerivAt f f' t) (hD : HasDerivAt D D' t) (hDpos : 0 < D t) (hp : p ≠ 0) :
    HasDerivAt (fun s ↦ f s / D s ^ (1 / p))
      ((f' * D t - f t * D' / p) / (D t * D t ^ (1 / p))) t := by
  let A : ℝ := D t ^ (1 / p)
  have hApos : 0 < A := Real.rpow_pos_of_pos hDpos _
  have hD_pow1 : D t ^ (1 / p - 1) = A / D t := eq_div_of_mul_eq hDpos.ne' (by
    dsimp only [A]; conv_rhs => rw [show (1 / p : ℝ) = (1 / p - 1) + 1 by ring]
    rw [Real.rpow_add hDpos, Real.rpow_one])
  refine (hf.div (hD.rpow_const (Or.inl hDpos.ne')) hApos.ne').congr_deriv ?_
  change (f' * A - f t * (D' * (1 / p) * D t ^ (1 / p - 1))) / A ^ 2 =
    (f' * D t - f t * D' / p) / (D t * A)
  rw [hD_pow1]; have hAne : A ≠ 0 := hApos.ne'; have hDne : D t ≠ 0 := hDpos.ne'
  field_simp [hp, hAne, hDne]

/-- Pointwise Bernoulli (`eq16`) derivative identity for `emdenIntegralSol` when
`0 < cos(ω(t + δ))`, `0 < emdenIntegralBracket`, and the integrand is interval-integrable on
`t₀..t`. -/
theorem hasDerivAt_emdenIntegralSol_of_pos
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {q : ℕ} {t₀ t : ℝ} (hC₂ : C₂ ≠ 1) (hq : 0 < q)
    (hcos : 0 < Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)))
    (hden : 0 < emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t)
    (hint : IntervalIntegrable
      (fun s ↦ Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (s + δ)) ^ ((q : ℝ) / (1 - C₂)))
      volume t₀ t) :
    HasDerivAt (emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀)
      (Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (2 * (C₂ - 1)) *
        Real.tan (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) *
        emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀ t -
        k * emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀ t ^ (q + 1)) t := by
  let ω := emdenOmega C₀ C₁ C₂ c₁
  let c : ℝ → ℝ := fun s ↦ Real.cos (ω * (s + δ))
  let D : ℝ → ℝ := emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀
  have hC₂' : 1 - C₂ ≠ 0 := sub_ne_zero.mpr hC₂.symm
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hlin_c : Continuous (fun s : ℝ ↦ ω * (s + δ)) := by fun_prop
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (Real.continuous_cos.comp hlin_c) : IsOpen {s | 0 < c s}) t hcos
  have hcont_ball : ContinuousOn (fun s ↦ c s ^ ((q : ℝ) / (1 - C₂))) (Metric.ball t r) :=
    fun s hs ↦ ((Real.continuous_cos.comp hlin_c).continuousAt.rpow continuousAt_const
      (Or.inl (hr_ball hs).ne')).continuousWithinAt
  have hD_ftc : HasDerivAt D (k * (q : ℝ) * c t ^ ((q : ℝ) / (1 - C₂))) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (hcont_ball.stronglyMeasurableAtFilter Metric.isOpen_ball t (Metric.mem_ball_self hr))
      ((Real.continuous_cos.comp hlin_c).continuousAt.rpow continuousAt_const (Or.inl hcos.ne'))
    exact ((hftc.const_mul (k * (q : ℝ))).const_add lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ emdenIntegralBracket_apply k C₀ C₁ C₂ c₁ δ lam q t₀ u)
  have hnum : HasDerivAt (fun s ↦ c s ^ (1 / (1 - C₂)))
      ((-ω * Real.sin (ω * (t + δ))) * (1 / (1 - C₂)) * c t ^ (1 / (1 - C₂) - 1)) t :=
    (hasDerivAt_cos_affine ω δ t).rpow_const (Or.inl hcos.ne')
  refine ((hasDerivAt_div_rpow_inv hnum hD_ftc hden hq').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦
      emdenIntegralSol_apply k C₀ C₁ C₂ c₁ δ lam q t₀ s)).congr_deriv ?_
  set C : ℝ := c t ^ (1 / (1 - C₂)); set A : ℝ := D t ^ (1 / (q : ℝ))
  set cq : ℝ := c t ^ ((q : ℝ) / (1 - C₂)); set ct : ℝ := c t; set Dt : ℝ := D t
  have hc_pow1 : c t ^ (1 / (1 - C₂) - 1) = C / ct := eq_div_of_mul_eq hcos.ne' (by
    rw [show C = c t ^ (1 / (1 - C₂)) from rfl]
    conv_rhs => rw [show (1 / (1 - C₂) : ℝ) = (1 / (1 - C₂) - 1) + 1 by ring]
    rw [Real.rpow_add hcos, Real.rpow_one])
  have hc_powq : C ^ (q + 1) = C * cq := by
    rw [show C = c t ^ (1 / (1 - C₂)) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hcos.le,
      ← Real.rpow_add hcos]; congr 1; push_cast; ring
  have hD_powq : A ^ (q + 1) = Dt * A := rpow_inv_natCast_pow_succ hden hq'
  have hω_eq : Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (2 * (C₂ - 1)) =
      -(ω / (1 - C₂)) := by dsimp only [ω]; rw [emdenOmega_apply]; field_simp [hC₂']; ring
  rw [emdenIntegralSol_apply, show emdenOmega C₀ C₁ C₂ c₁ * (t + δ) = ω * (t + δ) from rfl,
    show c t ^ (1 / (1 - C₂)) = C from rfl,
    show emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t = Dt from rfl,
    show Dt ^ (1 / (q : ℝ)) = A from rfl, hω_eq, Real.tan_eq_sin_div_cos, div_pow, hc_pow1,
    hc_powq, hD_powq, show Real.cos (ω * (t + δ)) = ct from rfl]
  have hAne : A ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
  have hDne : Dt ≠ 0 := hden.ne'; have hctne : ct ≠ 0 := hcos.ne'
  field_simp [hC₂', hq', hAne, hDne, hctne]

/-- **Integral solution `eq17` solves `eq16`** where `0 < cos(ω(t + δ))` and `0 < bracket`. -/
theorem emdenIntegralSol_sol_eq16
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {q : ℕ} {t₀ : ℝ} {S : Set ℝ}
    (hC₂ : C₂ ≠ 1) (hq : 0 < q)
    (hcos : ∀ t ∈ S, 0 < Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)))
    (hden : ∀ t ∈ S, 0 < emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t)
    (hint : ∀ t ∈ S, IntervalIntegrable
      (fun s ↦ Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (s + δ)) ^ ((q : ℝ) / (1 - C₂)))
      volume t₀ t) :
    ∀ t ∈ S,
      (C₂ = 0 ∨ emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀ t ≠ 0) ∧
      HasDerivWithinAt (emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀)
        (Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (2 * (C₂ - 1)) *
          Real.tan (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) *
          emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀ t -
          k * emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀ t ^ (q + 1)) S t := by
  intro t ht; refine ⟨Or.inr ?_, (hasDerivAt_emdenIntegralSol_of_pos hC₂ hq (hcos t ht)
    (hden t ht) (hint t ht)).hasDerivWithinAt⟩
  rw [emdenIntegralSol_apply]
  exact div_ne_zero (Real.rpow_pos_of_pos (hcos t ht) _).ne'
    (Real.rpow_pos_of_pos (hden t ht) _).ne'

/-- **Integral solution `eq17` solves `eq15` (`IsGeneralizedEmdenSolOn`)**. -/
theorem isGeneralizedEmdenSolOn_emdenIntegralSol
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {q : ℕ} {t₀ : ℝ} {S : Set ℝ}
    (hC₂ : C₂ ≠ 1) (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) (hq : 0 < q)
    (hcos : ∀ t ∈ S, 0 < Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)))
    (hden : ∀ t ∈ S, 0 < emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t)
    (hint : ∀ t ∈ S, IntervalIntegrable
      (fun s ↦ Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (s + δ)) ^ ((q : ℝ) / (1 - C₂)))
      volume t₀ t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S (emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀) :=
  isGeneralizedEmdenSolOn_of_bernoulli_eq16 hC₂ hΔ (fun t ht ↦ (hcos t ht).ne')
    (emdenIntegralSol_sol_eq16 hC₂ hq hcos hden hint)

/-- Convex-domain corollary of `isGeneralizedEmdenSolOn_emdenIntegralSol` when `t₀ ∈ S`. -/
theorem isGeneralizedEmdenSolOn_emdenIntegralSol_of_convex
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {q : ℕ} {t₀ : ℝ} {S : Set ℝ}
    (hC₂ : C₂ ≠ 1) (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) (hq : 0 < q)
    (hSconv : Convex ℝ S) (ht₀ : t₀ ∈ S)
    (hcos : ∀ t ∈ S, 0 < Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)))
    (hden : ∀ t ∈ S, 0 < emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S (emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀) :=
  isGeneralizedEmdenSolOn_emdenIntegralSol hC₂ hΔ hq hcos hden fun _ ht ↦
    ContinuousOn.intervalIntegrable fun s hs ↦ ((Real.continuous_cos.continuousAt.comp
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const))).rpow continuousAt_const
      (Or.inl (hcos s (hSconv.ordConnected.uIcc_subset ht₀ ht hs)).ne')).continuousWithinAt

/-- When `C₂ < 1`, the exponent `q / (1 - C₂)` is positive so integrability holds globally. -/
theorem isGeneralizedEmdenSolOn_emdenIntegralSol_of_lt
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {q : ℕ} {t₀ : ℝ} {S : Set ℝ}
    (hC₂ : C₂ < 1) (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) (hq : 0 < q)
    (hcos : ∀ t ∈ S, 0 < Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)))
    (hden : ∀ t ∈ S, 0 < emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam q t₀ t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ q S (emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam q t₀) :=
  isGeneralizedEmdenSolOn_emdenIntegralSol hC₂.ne hΔ hq hcos hden fun t _ ↦
    ((Real.continuous_cos.comp (by fun_prop)).rpow_const fun _ ↦
      Or.inr (div_pos (Nat.cast_pos.mpr hq) (sub_pos.mpr hC₂)).le).intervalIntegrable t₀ t

end IntegralSolution

/-! ### 4. Global Smooth Periodic Solution, Odd Signed `eq17`, and Figure 2 Witness -/

section GlobalPeriodicSolution

/-- Hypergeometric index `N = 2ml + m + l + 1` associated with `(l, m)`. -/
def emdenN (l m : ℕ) : ℕ := 2 * m * l + m + l + 1

/-- Defining equality for `emdenN`. -/
theorem emdenN_def (l m : ℕ) : emdenN l m = 2 * m * l + m + l + 1 := by rfl

/-- Equational lemma for `emdenN`. -/
@[simp, grind =]
theorem emdenN_apply (l m : ℕ) : emdenN l m = 2 * m * l + m + l + 1 := by rfl

/-- Positivity of `emdenN l m`. -/
theorem emdenN_pos (l m : ℕ) : 1 ≤ emdenN l m := by rw [emdenN_apply]; omega

/-- Exponent identity `2 * emdenN l m - 1 = (2 * l + 1) * (2 * m + 1)`. -/
theorem two_mul_emdenN_sub_one (l m : ℕ) :
    2 * emdenN l m - 1 = (2 * l + 1) * (2 * m + 1) := by
  rw [emdenN_apply]
  have hmul : 2 * (2 * m * l + m + l + 1) = (2 * l + 1) * (2 * m + 1) + 1 := by ring
  omega

/-- Odd-power cosine primitive $I_N(\theta) = \int_0^\theta \cos^{2N-1}(s)\,ds$. -/
noncomputable def emdenGlobalIntegral (N : ℕ) (θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, Real.cos s ^ (2 * N - 1)

/-- Defining equality for `emdenGlobalIntegral`. -/
theorem emdenGlobalIntegral_def (N : ℕ) :
    emdenGlobalIntegral N = fun θ ↦ ∫ s in (0 : ℝ)..θ, Real.cos s ^ (2 * N - 1) := by rfl

/-- Pointwise evaluation formula for `emdenGlobalIntegral`. -/
@[simp, grind =]
theorem emdenGlobalIntegral_apply (N : ℕ) (θ : ℝ) :
    emdenGlobalIntegral N θ = ∫ s in (0 : ℝ)..θ, Real.cos s ^ (2 * N - 1) := by rfl

/-- Value of `emdenGlobalIntegral N` at `0`. -/
theorem emdenGlobalIntegral_zero (N : ℕ) : emdenGlobalIntegral N 0 = 0 := by
  simp [emdenGlobalIntegral_apply]

/-- Derivative of `emdenGlobalIntegral N` everywhere on `ℝ`. -/
theorem hasDerivAt_emdenGlobalIntegral (N : ℕ) (θ : ℝ) :
    HasDerivAt (emdenGlobalIntegral N) (Real.cos θ ^ (2 * N - 1)) θ := by
  have hcont : Continuous (fun s : ℝ ↦ Real.cos s ^ (2 * N - 1)) := Real.continuous_cos.pow _
  rw [emdenGlobalIntegral_def]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt

/-- Full-period integral vanishes for odd powers of cosine (`1 ≤ N`). -/
theorem integral_cos_odd_two_pi {N : ℕ} (hN : 1 ≤ N) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ (2 * N - 1) = 0 := by
  have hcont : Continuous (fun s : ℝ ↦ Real.cos s ^ (2 * N - 1)) := Real.continuous_cos.pow _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  rcases (⟨N - 1, by omega⟩ : ∃ k : ℕ, 2 * N - 1 = 2 * k + 1) with ⟨k, hk⟩
  have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
    (fun s : ℝ ↦ Real.cos s ^ (2 * N - 1)) Real.pi
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
  have hneg : (fun s : ℝ ↦ Real.cos (s + Real.pi) ^ (2 * N - 1)) =
      fun s ↦ -(Real.cos s ^ (2 * N - 1)) := by
    ext s; rw [Real.cos_add_pi, hk, neg_pow, pow_add, pow_one,
      show (-1 : ℝ) ^ (2 * k) = 1 by simp [pow_mul]]; ring
  rw [← hcomp, hneg, intervalIntegral.integral_neg] at hsplit; linarith

/-- Global `2π`-periodicity of `emdenGlobalIntegral N` (`1 ≤ N`). -/
theorem periodic_emdenGlobalIntegral {N : ℕ} (hN : 1 ≤ N) :
    Function.Periodic (emdenGlobalIntegral N) (2 * Real.pi) := fun θ ↦ by
  have hcont : Continuous (fun s : ℝ ↦ Real.cos s ^ (2 * N - 1)) := Real.continuous_cos.pow _
  have hper : Function.Periodic (fun s : ℝ ↦ Real.cos s ^ (2 * N - 1)) (2 * Real.pi) :=
    fun s ↦ by simp [Real.cos_add_two_pi]
  rw [emdenGlobalIntegral_apply, emdenGlobalIntegral_apply,
    hper.intervalIntegral_add_eq_add 0 θ (fun t₁ t₂ ↦ hcont.intervalIntegrable t₁ t₂),
    zero_add, integral_cos_odd_two_pi hN, add_zero]

/-- Uniform global bound `|emdenGlobalIntegral N θ| ≤ 2 * π` for `1 ≤ N` and all `θ : ℝ`. -/
theorem abs_emdenGlobalIntegral_le {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    |emdenGlobalIntegral N θ| ≤ 2 * Real.pi := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋; let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hper : emdenGlobalIntegral N θ = emdenGlobalIntegral N θ₀ := by
    rw [show θ = θ₀ + (k : ℤ) • (2 * Real.pi) by dsimp only [θ₀]; rw [zsmul_eq_mul]; ring]
    exact (periodic_emdenGlobalIntegral hN).zsmul k θ₀
  have h0_le : 0 ≤ θ₀ := by
    dsimp only [θ₀, k]; nlinarith [(le_div_iff₀ hpi).mp (Int.floor_le (θ / (2 * Real.pi)))]
  have h_lt : θ₀ < 2 * Real.pi := by
    dsimp only [θ₀, k]
    nlinarith [(div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
  rw [hper, emdenGlobalIntegral_apply]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ₀)
    (f := fun s ↦ Real.cos s ^ (2 * N - 1)) (C := 1) fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one s)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0_le, one_mul] at hle; exact hle.trans h_lt.le

/-- Smooth periodic denominator $\lambda + \frac{k(2l+1)}{\omega} I_N(\omega(t+\delta))$. -/
noncomputable def emdenGlobalBracket (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) : ℝ :=
  lam + k * (2 * (l : ℝ) + 1) / ω * emdenGlobalIntegral (emdenN l m) (ω * (t + δ))

/-- Defining equality for `emdenGlobalBracket`. -/
theorem emdenGlobalBracket_def (k ω δ lam : ℝ) (l m : ℕ) :
    emdenGlobalBracket k ω δ lam l m = fun t ↦
      lam + k * (2 * (l : ℝ) + 1) / ω * emdenGlobalIntegral (emdenN l m) (ω * (t + δ)) := by rfl

/-- Pointwise evaluation formula for `emdenGlobalBracket`. -/
@[simp, grind =]
theorem emdenGlobalBracket_apply (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) :
    emdenGlobalBracket k ω δ lam l m t =
      lam + k * (2 * (l : ℝ) + 1) / ω * emdenGlobalIntegral (emdenN l m) (ω * (t + δ)) := by rfl

/-- Global `2π / ω`-periodic solution of the generalized Emden oscillator. -/
noncomputable def emdenGlobalSol (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) : ℝ :=
  Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
    (emdenGlobalBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1))

/-- Defining equality for `emdenGlobalSol`. -/
theorem emdenGlobalSol_def (k ω δ lam : ℝ) (l m : ℕ) :
    emdenGlobalSol k ω δ lam l m = fun t ↦
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenGlobalBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1)) := by rfl

/-- Pointwise evaluation formula for `emdenGlobalSol`. -/
@[simp, grind =]
theorem emdenGlobalSol_apply (k ω δ lam : ℝ) (l m : ℕ) (t : ℝ) :
    emdenGlobalSol k ω δ lam l m t =
      Real.cos (ω * (t + δ)) ^ (2 * m + 1) /
        (emdenGlobalBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1)) := by rfl

/-- `2π / ω`-periodicity of `emdenGlobalBracket` when `ω ≠ 0`. -/
theorem periodic_emdenGlobalBracket (k ω δ lam : ℝ) (l m : ℕ) (hω : ω ≠ 0) :
    Function.Periodic (emdenGlobalBracket k ω δ lam l m) (2 * Real.pi / ω) := fun t ↦ by
  rw [emdenGlobalBracket_apply, emdenGlobalBracket_apply,
    show ω * ((t + 2 * Real.pi / ω) + δ) = ω * (t + δ) + 2 * Real.pi by field_simp [hω]; ring,
    periodic_emdenGlobalIntegral (emdenN_pos l m)]

/-- Global `2π / ω`-periodicity (`isochronicity`) of `emdenGlobalSol` when `ω ≠ 0`. -/
theorem periodic_emdenGlobalSol (k ω δ lam : ℝ) (l m : ℕ) (hω : ω ≠ 0) :
    Function.Periodic (emdenGlobalSol k ω δ lam l m) (2 * Real.pi / ω) := fun t ↦ by
  rw [emdenGlobalSol_apply, emdenGlobalSol_apply,
    periodic_emdenGlobalBracket k ω δ lam l m hω t,
    show ω * ((t + 2 * Real.pi / ω) + δ) = ω * (t + δ) + 2 * Real.pi by field_simp [hω]; ring,
    Real.cos_add_two_pi]

/-- Derivative of `emdenGlobalBracket` everywhere on `ℝ` when `ω ≠ 0`. -/
theorem hasDerivAt_emdenGlobalBracket (k ω δ lam : ℝ) (l m : ℕ) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (emdenGlobalBracket k ω δ lam l m)
      (k * (2 * (l : ℝ) + 1) * Real.cos (ω * (t + δ)) ^ (2 * emdenN l m - 1)) t := by
  have hcomp := (hasDerivAt_emdenGlobalIntegral (emdenN l m) (ω * (t + δ))).comp t
    (by simpa using (((hasDerivAt_id t).add_const δ).const_mul ω) :
      HasDerivAt (fun s : ℝ ↦ ω * (s + δ)) ω t)
  rw [emdenGlobalBracket_def]
  refine ((hcomp.const_mul (k * (2 * (l : ℝ) + 1) / ω)).const_add lam).congr_deriv ?_
  field_simp [hω]

/-- Global derivative formula for `emdenGlobalSol` wherever `0 < emdenGlobalBracket`. -/
theorem hasDerivAt_emdenGlobalSol {k ω δ lam : ℝ} {l m : ℕ} {t : ℝ}
    (hω : ω ≠ 0) (hden : 0 < emdenGlobalBracket k ω δ lam l m t) :
    HasDerivAt (emdenGlobalSol k ω δ lam l m)
      (-(2 * (m : ℝ) + 1) * ω * Real.sin (ω * (t + δ)) * Real.cos (ω * (t + δ)) ^ (2 * m) /
        (emdenGlobalBracket k ω δ lam l m t) ^ (1 / (2 * (l : ℝ) + 1)) -
        k * emdenGlobalSol k ω δ lam l m t ^ (2 * l + 2)) t := by
  let D : ℝ → ℝ := emdenGlobalBracket k ω δ lam l m
  have hnum : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * (s + δ)) ^ (2 * m + 1))
      ((2 * (m : ℝ) + 1) * Real.cos (ω * (t + δ)) ^ (2 * m) * (-ω * Real.sin (ω * (t + δ))))
      t := by
    refine ((hasDerivAt_pow (2 * m + 1) (Real.cos (ω * (t + δ)))).comp t
      (hasDerivAt_cos_affine ω δ t)).congr_deriv ?_; push_cast; ring
  have hl_ne : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
  have hdiv := hasDerivAt_div_rpow_inv hnum (hasDerivAt_emdenGlobalBracket k ω δ lam l m hω t)
    hden hl_ne
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    emdenGlobalSol_apply k ω δ lam l m s)).congr_deriv ?_
  set C : ℝ := Real.cos (ω * (t + δ)); set A : ℝ := D t ^ (1 / (2 * (l : ℝ) + 1))
  have hD_powq : A ^ (2 * l + 2) = D t * A := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      rpow_inv_natCast_pow_succ hden (by positivity : ((2 * l + 1 : ℕ) : ℝ) ≠ 0)
  have hc_pow : C ^ (2 * m + 1) * C ^ (2 * emdenN l m - 1) = (C ^ (2 * m + 1)) ^ (2 * l + 2) := by
    rw [← pow_add, ← pow_mul, two_mul_emdenN_sub_one]; congr 1; ring
  rw [emdenGlobalSol_apply, show emdenGlobalBracket k ω δ lam l m t = D t from rfl, div_pow]
  have hAne : A ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'; have hDne : D t ≠ 0 := hden.ne'
  change ((2 * (m : ℝ) + 1) * C ^ (2 * m) * (-ω * Real.sin (ω * (t + δ))) * D t -
      C ^ (2 * m + 1) * (k * (2 * (l : ℝ) + 1) * C ^ (2 * emdenN l m - 1)) /
        (2 * (l : ℝ) + 1)) / (D t * A) = _
  rw [hD_powq, ← hc_pow]; field_simp [hl_ne, hAne, hDne]

/-- Global differentiability of `emdenGlobalSol` when `emdenGlobalBracket` is positive. -/
theorem differentiable_emdenGlobalSol {k ω δ lam : ℝ} {l m : ℕ}
    (hω : ω ≠ 0) (hden : ∀ t : ℝ, 0 < emdenGlobalBracket k ω δ lam l m t) :
    Differentiable ℝ (emdenGlobalSol k ω δ lam l m) := fun t ↦
  (hasDerivAt_emdenGlobalSol hω (hden t)).differentiableAt

/-- Exact equality between odd-exponent `emdenIntegralBracket` and `emdenGlobalBracket`. -/
theorem emdenIntegralBracket_odd_eq_emdenGlobalBracket
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ} {t₀ : ℝ}
    (hω_ne : emdenOmega C₀ C₁ C₂ c₁ ≠ 0) (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1) (t : ℝ) :
    emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ t =
      emdenGlobalBracket k (emdenOmega C₀ C₁ C₂ c₁) δ
        (lam - k * (2 * (l : ℝ) + 1) / (emdenOmega C₀ C₁ C₂ c₁) *
          emdenGlobalIntegral (emdenN l m) (emdenOmega C₀ C₁ C₂ c₁ * (t₀ + δ))) l m t := by
  let ω := emdenOmega C₀ C₁ C₂ c₁
  have hcont : Continuous (fun s : ℝ ↦ Real.cos s ^ (2 * emdenN l m - 1)) :=
    Real.continuous_cos.pow _
  have hN_eq : ((2 * l + 1 : ℕ) : ℝ) / (1 - C₂) = ((2 * emdenN l m - 1 : ℕ) : ℝ) := by
    rw [two_mul_emdenN_sub_one, Nat.cast_mul]; push_cast; rw [← hmC₂]; ring
  have hfn : (fun s : ℝ ↦ Real.cos (ω * (s + δ)) ^ (((2 * l + 1 : ℕ) : ℝ) / (1 - C₂))) =
      fun s ↦ Real.cos (ω * (s + δ)) ^ (2 * emdenN l m - 1) := by
    ext s; rw [hN_eq, Real.rpow_natCast]
  have hsub : ω * ∫ s in t₀..t, Real.cos (ω * (s + δ)) ^ (2 * emdenN l m - 1) =
      emdenGlobalIntegral (emdenN l m) (ω * (t + δ)) -
        emdenGlobalIntegral (emdenN l m) (ω * (t₀ + δ)) := by
    have h1 := intervalIntegral.integral_comp_add_right (a := t₀) (b := t)
      (fun s : ℝ ↦ Real.cos (ω * s) ^ (2 * emdenN l m - 1)) δ
    have h2 := intervalIntegral.mul_integral_comp_mul_left (a := t₀ + δ) (b := t + δ)
      (f := fun s : ℝ ↦ Real.cos s ^ (2 * emdenN l m - 1)) (c := ω)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (ω * (t₀ + δ)))
      (hcont.intervalIntegrable (μ := volume) (ω * (t₀ + δ)) (ω * (t + δ)))
    rw [h1, h2, emdenGlobalIntegral_apply, emdenGlobalIntegral_apply]; linarith [h3]
  rw [emdenIntegralBracket_apply, emdenGlobalBracket_apply,
    show emdenOmega C₀ C₁ C₂ c₁ = ω from rfl,
    show ∫ s in t₀..t, Real.cos (ω * (s + δ)) ^ (((2 * l + 1 : ℕ) : ℝ) / (1 - C₂)) =
      (emdenGlobalIntegral (emdenN l m) (ω * (t + δ)) -
        emdenGlobalIntegral (emdenN l m) (ω * (t₀ + δ))) / ω from by
      rw [hfn, eq_div_iff hω_ne, mul_comm, hsub]]
  push_cast; ring

/-- Exact equality between odd-exponent `emdenIntegralSol` (`eq17`) and `emdenGlobalSol`. -/
theorem emdenIntegralSol_odd_eq_emdenGlobalSol
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ} {t₀ : ℝ}
    (hω_ne : emdenOmega C₀ C₁ C₂ c₁ ≠ 0) (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1) (t : ℝ) :
    emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ t =
      emdenGlobalSol k (emdenOmega C₀ C₁ C₂ c₁) δ
        (lam - k * (2 * (l : ℝ) + 1) / (emdenOmega C₀ C₁ C₂ c₁) *
          emdenGlobalIntegral (emdenN l m) (emdenOmega C₀ C₁ C₂ c₁ * (t₀ + δ))) l m t := by
  rw [emdenIntegralSol_apply, emdenGlobalSol_apply,
    emdenIntegralBracket_odd_eq_emdenGlobalBracket hω_ne hmC₂ t, hmC₂,
    show (2 * (m : ℝ) + 1 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  push_cast; rfl

/-- Exact equality between `emdenGlobalSol` and `emdenIntegralSol` initialized at `t₀ = -δ`. -/
theorem emdenGlobalSol_eq_emdenIntegralSol
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ}
    (hω_ne : emdenOmega C₀ C₁ C₂ c₁ ≠ 0)
    (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1) (t : ℝ) :
    emdenGlobalSol k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m t =
      emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) (-δ) t := by
  rw [emdenIntegralSol_odd_eq_emdenGlobalSol hω_ne hmC₂ t, neg_add_cancel, mul_zero,
    emdenGlobalIntegral_zero, mul_zero, sub_zero]

/-- `emdenGlobalSol` solves `eq16` wherever `cos(ω(t + δ)) ≠ 0` and `0 < emdenGlobalBracket`. -/
theorem emdenGlobalSol_sol_eq16
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ} {S : Set ℝ}
    (hω : emdenOmega C₀ C₁ C₂ c₁ ≠ 0) (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1)
    (hcos : ∀ t ∈ S, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ≠ 0)
    (hden : ∀ t ∈ S, 0 < emdenGlobalBracket k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m t) :
    ∀ t ∈ S,
      (C₂ = 0 ∨ emdenGlobalSol k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m t ≠ 0) ∧
      HasDerivWithinAt (emdenGlobalSol k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m)
        (Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (2 * (C₂ - 1)) *
          Real.tan (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) *
          emdenGlobalSol k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m t -
          k * emdenGlobalSol k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m t ^ (2 * l + 2)) S t := by
  let ω := emdenOmega C₀ C₁ C₂ c₁
  have hm_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hsqrt_eq : Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (2 * (C₂ - 1)) =
      -(2 * (m : ℝ) + 1) * ω := by
    have h1C₂ : 1 - C₂ = 1 / (2 * (m : ℝ) + 1) := by simpa [one_div] using congrArg Inv.inv hmC₂
    dsimp only [ω]; rw [emdenOmega_apply, show C₂ - 1 = -(1 / (2 * (m : ℝ) + 1)) by linarith]
    field_simp [hm_ne]
  intro t ht
  have hcos_t := hcos t ht; have hden_t := hden t ht
  have hne : emdenGlobalSol k ω δ lam l m t ≠ 0 := by
    rw [emdenGlobalSol_apply]
    exact div_ne_zero (pow_ne_zero _ hcos_t) (Real.rpow_pos_of_pos hden_t _).ne'
  refine ⟨Or.inr hne, (hasDerivAt_emdenGlobalSol hω hden_t).hasDerivWithinAt.congr_deriv ?_⟩
  rw [hsqrt_eq, emdenGlobalSol_apply, Real.tan_eq_sin_div_cos, pow_succ]
  field_simp [hcos_t]; ring

private lemma c2_ne_one_of_odd_inv {C₂ : ℝ} {m : ℕ}
    (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1) : C₂ ≠ 1 := fun h ↦ by
  linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) = 2 * (m : ℝ) + 1 by simpa [h] using hmC₂]

private lemma emdenOmega_ne_zero_of_pos {C₀ C₁ C₂ c₁ : ℝ}
    (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) : emdenOmega C₀ C₁ C₂ c₁ ≠ 0 :=
  emdenOmega_apply C₀ C₁ C₂ c₁ ▸ div_ne_zero (Real.sqrt_pos.mpr hΔ).ne' two_ne_zero

/-- `emdenGlobalSol` solves `IsGeneralizedEmdenSolOn` (`eq15`) on `{t | cos(ω(t + δ)) ≠ 0}`. -/
theorem isGeneralizedEmdenSolOn_emdenGlobalSol
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ} {S : Set ℝ}
    (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1)
    (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2)
    (hcos : ∀ t ∈ S, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ≠ 0)
    (hden : ∀ t ∈ S, 0 < emdenGlobalBracket k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ (2 * l + 1) S
      (emdenGlobalSol k (emdenOmega C₀ C₁ C₂ c₁) δ lam l m) :=
  isGeneralizedEmdenSolOn_of_bernoulli_eq16 (c2_ne_one_of_odd_inv hmC₂) hΔ hcos
    (emdenGlobalSol_sol_eq16 (emdenOmega_ne_zero_of_pos hΔ) hmC₂ hcos hden)

/-- **Generalized signed integral solution (`eq17` → `eq16`)** for `1 / (1 - C₂) = 2m + 1` and
odd `q = 2l + 1`: `cos(ω(t + δ))` only needs to be nonzero. -/
theorem emdenIntegralSol_sol_eq16_odd
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ} {t₀ : ℝ} {S : Set ℝ}
    (hω : emdenOmega C₀ C₁ C₂ c₁ ≠ 0) (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1)
    (hcos : ∀ t ∈ S, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ≠ 0)
    (hden : ∀ t ∈ S, 0 < emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ t) :
    ∀ t ∈ S,
      (C₂ = 0 ∨ emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ t ≠ 0) ∧
      HasDerivWithinAt (emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀)
        (Real.sqrt (4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (2 * (C₂ - 1)) *
          Real.tan (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) *
          emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ t -
          k * emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ t ^ (2 * l + 2)) S t := by
  let ω := emdenOmega C₀ C₁ C₂ c₁
  let lam' := lam - k * (2 * (l : ℝ) + 1) / ω * emdenGlobalIntegral (emdenN l m) (ω * (t₀ + δ))
  have heq : ∀ s, emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ s =
      emdenGlobalSol k ω δ lam' l m s := fun s ↦ emdenIntegralSol_odd_eq_emdenGlobalSol hω hmC₂ s
  have hden' : ∀ t ∈ S, 0 < emdenGlobalBracket k ω δ lam' l m t := fun t ht ↦ by
    dsimp only [ω, lam']; rw [← emdenIntegralBracket_odd_eq_emdenGlobalBracket hω hmC₂ t]
    exact hden t ht
  have hsol := emdenGlobalSol_sol_eq16 hω hmC₂ hcos hden'
  exact fun t ht ↦ ⟨by rw [heq t]; exact (hsol t ht).1,
    ((hsol t ht).2.congr (fun s _ ↦ heq s) (heq t)).congr_deriv (by rw [heq t])⟩

/-- **Generalized signed integral solution (`eq17` → `eq15`)** for `1 / (1 - C₂) = 2m + 1` and
odd `q = 2l + 1`: `emdenIntegralSol` solves `IsGeneralizedEmdenSolOn` on any `S` with `cos ≠ 0`
and `0 < emdenIntegralBracket`. -/
theorem isGeneralizedEmdenSolOn_emdenIntegralSol_odd
    {k C₀ C₁ C₂ c₁ δ lam : ℝ} {l m : ℕ} {t₀ : ℝ} {S : Set ℝ}
    (hmC₂ : 1 / (1 - C₂) = 2 * (m : ℝ) + 1)
    (hΔ : 0 < 4 * (C₂ - 1) * C₀ - (C₁ - 2 * c₁) ^ 2)
    (hcos : ∀ t ∈ S, Real.cos (emdenOmega C₀ C₁ C₂ c₁ * (t + δ)) ≠ 0)
    (hden : ∀ t ∈ S, 0 < emdenIntegralBracket k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀ t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ C₂ c₁ (2 * l + 1) S
      (emdenIntegralSol k C₀ C₁ C₂ c₁ δ lam (2 * l + 1) t₀) :=
  isGeneralizedEmdenSolOn_of_bernoulli_eq16 (c2_ne_one_of_odd_inv hmC₂) hΔ hcos
    (emdenIntegralSol_sol_eq16_odd (emdenOmega_ne_zero_of_pos hΔ) hmC₂ hcos hden)

/-- When `m = 0` (`C₂ = 0`) and `0 < emdenGlobalBracket` everywhere on `ℝ`, `emdenGlobalSol`
solves `IsGeneralizedEmdenSolOn` globally on `Set.univ` (including across zeros of `cos`). -/
theorem isGeneralizedEmdenSol_emdenGlobalSol_zero
    {k C₀ C₁ c₁ δ lam : ℝ} {l : ℕ}
    (hΔ : 0 < 4 * ((0 : ℝ) - 1) * C₀ - (C₁ - 2 * c₁) ^ 2)
    (hden : ∀ t : ℝ, 0 < emdenGlobalBracket k (emdenOmega C₀ C₁ 0 c₁) δ lam l 0 t) :
    IsGeneralizedEmdenSolOn k C₀ C₁ 0 c₁ (2 * l + 1) Set.univ
      (emdenGlobalSol k (emdenOmega C₀ C₁ 0 c₁) δ lam l 0) := by
  let ω := emdenOmega C₀ C₁ 0 c₁
  have hω : ω ≠ 0 := emdenOmega_ne_zero_of_pos hΔ
  let x : ℝ → ℝ := emdenGlobalSol k ω δ lam l 0
  let B : ℝ → ℝ := emdenGlobalBracket k ω δ lam l 0
  let x' : ℝ → ℝ := fun t ↦
    -(ω * Real.sin (ω * (t + δ))) / B t ^ (1 / (2 * (l : ℝ) + 1)) - k * x t ^ (2 * l + 2)
  have hx : ∀ t : ℝ, HasDerivAt x (x' t) t := fun t ↦ by
    refine (hasDerivAt_emdenGlobalSol hω (hden t)).congr_deriv ?_
    dsimp only [x, x', B]; simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one]; ring
  have hB_der := hasDerivAt_emdenGlobalBracket k ω δ lam l 0 hω
  let x'' : ℝ → ℝ := fun t ↦
    (-(ω ^ 2 * Real.cos (ω * (t + δ))) * B t ^ (1 / (2 * (l : ℝ) + 1)) -
      -(ω * Real.sin (ω * (t + δ))) * (1 / (2 * (l : ℝ) + 1) *
        B t ^ (1 / (2 * (l : ℝ) + 1) - 1) *
        (k * (2 * (l : ℝ) + 1) * Real.cos (ω * (t + δ)) ^ (2 * emdenN l 0 - 1)))) /
      (B t ^ (1 / (2 * (l : ℝ) + 1))) ^ 2 -
    k * (((2 * l + 2 : ℕ) : ℝ) * x t ^ (2 * l + 1) * x' t)
  have hx'' : ∀ t : ℝ, HasDerivAt x' (x'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(ω * Real.sin (ω * (s + δ))))
        (-(ω ^ 2 * Real.cos (ω * (t + δ)))) t := by
      have hs := ((Real.hasDerivAt_sin (ω * (t + δ))).comp t
        (by simpa using (((hasDerivAt_id t).add_const δ).const_mul ω) :
          HasDerivAt (fun s : ℝ ↦ ω * (s + δ)) ω t)).const_mul ω
      refine hs.neg.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s ↦ B s ^ (1 / (2 * (l : ℝ) + 1)))
        (1 / (2 * (l : ℝ) + 1) * B t ^ (1 / (2 * (l : ℝ) + 1) - 1) *
          (k * (2 * (l : ℝ) + 1) * Real.cos (ω * (t + δ)) ^ (2 * emdenN l 0 - 1))) t :=
      ((hB_der t).rpow_const (Or.inl (hden t).ne')).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ k * x s ^ (2 * l + 2))
        (k * (((2 * l + 2 : ℕ) : ℝ) * x t ^ (2 * l + 1) * x' t)) t :=
      (((hasDerivAt_pow (2 * l + 2) (x t)).comp t (hx t)).const_mul k).congr_deriv
        (by push_cast; ring)
    exact (h1.div h2 (Real.rpow_pos_of_pos (hden t) _).ne').sub h3
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hx'_cont : Continuous x' := continuous_iff_continuousAt.mpr fun t ↦ (hx'' t).continuousAt
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun t ↦ (hB_der t).continuousAt
  have hlin_c : Continuous (fun s : ℝ ↦ ω * (s + δ)) := by fun_prop
  have hx''_cont : Continuous x'' := by
    have hBp : Continuous (fun s ↦ B s ^ (1 / (2 * (l : ℝ) + 1))) :=
      hB_cont.rpow_const fun s ↦ Or.inl (hden s).ne'
    have hBp1 : Continuous (fun s ↦ B s ^ (1 / (2 * (l : ℝ) + 1) - 1)) :=
      hB_cont.rpow_const fun s ↦ Or.inl (hden s).ne'
    exact ((((continuous_const.mul (Real.continuous_cos.comp hlin_c)).neg.mul hBp).sub
      ((continuous_const.mul (Real.continuous_sin.comp hlin_c)).neg.mul
        ((continuous_const.mul hBp1).mul
          (continuous_const.mul ((Real.continuous_cos.comp hlin_c).pow _))))).div
      (hBp.pow 2) fun s ↦ pow_ne_zero 2 (Real.rpow_pos_of_pos (hden s) _).ne').sub
      (continuous_const.mul ((continuous_const.mul (hx_cont.pow _)).mul hx'_cont))
  let rhs : ℝ → ℝ := fun t ↦
    k * (2 * ((0 : ℝ) - 1) - ((2 * l + 1 : ℕ) : ℝ)) * x t ^ (2 * l + 1) * x' t +
      (4 * ((0 : ℝ) - 1) * C₀ - (C₁ - 2 * c₁) ^ 2) / (4 * ((0 : ℝ) - 1)) * x t -
      k ^ 2 * (1 - (0 : ℝ)) * x t ^ (2 * (2 * l + 1) + 1) + 0 / x t * x' t ^ 2
  have hrhs_cont : Continuous rhs := by
    dsimp only [rhs]; simp only [zero_div, zero_mul, add_zero]; fun_prop
  have hsol_nz := isGeneralizedEmdenSolOn_emdenGlobalSol (k := k) (C₀ := C₀) (C₁ := C₁)
    (C₂ := 0) (c₁ := c₁) (δ := δ) (lam := lam) (l := l) (m := 0)
    (S := {t : ℝ | Real.cos (ω * (t + δ)) ≠ 0}) (by norm_num) hΔ (fun _ ht ↦ ht) fun t _ ↦ hden t
  have heq_nz : ∀ t : ℝ, Real.cos (ω * (t + δ)) ≠ 0 → x'' t = rhs t := fun t ht ↦ by
    rcases (isGeneralizedEmdenSolOn_iff.mp hsol_nz) with ⟨y', hy, hy'⟩
    have hopen : IsOpen {s : ℝ | Real.cos (ω * (s + δ)) ≠ 0} := isOpen_ne.preimage
      (Real.continuous_cos.comp hlin_c)
    have hy_eq : y' =ᶠ[𝓝 t] x' := Filter.Eventually.mono (hopen.mem_nhds ht) fun s hs ↦
      ((hy s hs).hasDerivAt (hopen.mem_nhds hs)).unique (hx s)
    have h2 := (hy' t ht).2.hasDerivAt (hopen.mem_nhds ht)
    rw [hy_eq.eq_of_nhds] at h2
    exact (hx'' t).unique (h2.congr_of_eventuallyEq hy_eq.symm)
  have hclosure : ∀ t : ℝ, x'' t = rhs t := fun t ↦ by
    by_cases hcos_t : Real.cos (ω * (t + δ)) = 0
    · let seq : ℕ → ℝ := fun n ↦ t + (Real.pi / (2 * ω)) / ((n : ℝ) + 2)
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        simpa only [seq, add_zero] using (tendsto_const_nhds (x := t)).add
          ((tendsto_const_nhds (x := Real.pi / (2 * ω))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hseq_nz : ∀ n : ℕ, Real.cos (ω * (seq n + δ)) ≠ 0 := fun n ↦ by
        rw [show ω * (seq n + δ) = ω * (t + δ) + Real.pi / (2 * ((n : ℝ) + 2)) by
          dsimp only [seq]; field_simp [hω]; ring, Real.cos_add, hcos_t, zero_mul, zero_sub,
          neg_ne_zero]
        have hsin : Real.sin (ω * (t + δ)) ≠ 0 := fun h0 ↦ by
          have := Real.sin_sq_add_cos_sq (ω * (t + δ)); rw [h0, hcos_t] at this; norm_num at this
        exact mul_ne_zero hsin (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))).ne'
      exact tendsto_nhds_unique ((hx''_cont.tendsto t).comp hseq_tend)
        (((hrhs_cont.tendsto t).comp hseq_tend).congr fun n ↦ (heq_nz (seq n) (hseq_nz n)).symm)
    · exact heq_nz t hcos_t
  rw [isGeneralizedEmdenSolOn_iff]
  exact ⟨x', fun t _ ↦ (hx t).hasDerivWithinAt, fun t _ ↦ ⟨Or.inl rfl,
    (hx'' t).hasDerivWithinAt.congr_deriv (hclosure t)⟩⟩

/-- Sufficient bound ensuring `0 < emdenGlobalBracket k ω δ lam l m t` everywhere on `ℝ`. -/
theorem emdenGlobalBracket_pos_of_abs_lt {k ω δ lam : ℝ} {l m : ℕ}
    (hbound : |k * (2 * (l : ℝ) + 1) / ω| * (2 * Real.pi) < lam) (t : ℝ) :
    0 < emdenGlobalBracket k ω δ lam l m t := by
  rw [emdenGlobalBracket_apply]
  let c := k * (2 * (l : ℝ) + 1) / ω
  let I := emdenGlobalIntegral (emdenN l m) (ω * (t + δ))
  have hI := abs_emdenGlobalIntegral_le (emdenN_pos l m) (ω * (t + δ))
  have hmul := (abs_mul c I).trans_le (mul_le_mul_of_nonneg_left hI (abs_nonneg c))
  linarith [neg_abs_le (c * I), hmul]

/-- **Figure 2 global `2π`-periodic witness**: for `ω = 1`, `k = 1`, `δ = 0`,
`λ = 400`, `m = 2`, and `l ∈ {1, 2, 3, 4, 5}`, `emdenGlobalSol` is positive-denominator,
`2π`-periodic, globally differentiable, and solves `IsGeneralizedEmdenSolOn` on `{cos ≠ 0}`. -/
theorem emdenFig2_sol {l : ℕ} (hl1 : 1 ≤ l) (hl5 : l ≤ 5) :
    (∀ t : ℝ, 0 < emdenGlobalBracket 1 1 0 400 l 2 t) ∧
    Function.Periodic (emdenGlobalSol 1 1 0 400 l 2) (2 * Real.pi) ∧
    Differentiable ℝ (emdenGlobalSol 1 1 0 400 l 2) ∧
    IsGeneralizedEmdenSolOn 1 (-5) 0 (4 / 5) 0 (2 * l + 1) {t : ℝ | Real.cos t ≠ 0}
      (emdenGlobalSol 1 1 0 400 l 2) := by
  have hl_le : (2 * (l : ℝ) + 1) ≤ 11 := by linarith [show (l : ℝ) ≤ 5 by exact_mod_cast hl5]
  have hpos : ∀ t : ℝ, 0 < emdenGlobalBracket 1 1 0 400 l 2 t :=
    emdenGlobalBracket_pos_of_abs_lt (by
      rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_pos, Real.pi_lt_four])
  have hω : emdenOmega (-5) 0 (4 / 5) 0 = 1 := by
    rw [emdenOmega_apply, show (4 : ℝ) * ((4 / 5 : ℝ) - 1) * (-5) - (0 - 2 * 0) ^ 2 = 2 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsol := isGeneralizedEmdenSolOn_emdenGlobalSol (k := 1) (C₀ := -5) (C₁ := 0)
    (C₂ := 4 / 5) (c₁ := 0) (δ := 0) (lam := 400) (l := l) (m := 2)
    (S := {t : ℝ | Real.cos t ≠ 0}) (by norm_num) (by norm_num)
    (fun t (ht : Real.cos t ≠ 0) ↦ by rw [hω, add_zero, one_mul]; exact ht)
    (fun t _ ↦ by rw [hω]; exact hpos t)
  rw [hω] at hsol
  exact ⟨hpos, by simpa using periodic_emdenGlobalSol 1 1 0 400 l 2 one_ne_zero,
    differentiable_emdenGlobalSol one_ne_zero hpos, hsol⟩

end GlobalPeriodicSolution

end Papers.arxiv_2609_06932
