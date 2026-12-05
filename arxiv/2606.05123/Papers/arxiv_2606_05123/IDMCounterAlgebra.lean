module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2606_05123.IDMDefs

/-!
# Counter-Propagating Vector IDM Quartic, Ferrari–Cardano Theory, and Interaction Coefficient

Algebraic parameter reduction, depressed quartic `P₄`, Ferrari–Cardano discriminant theory,
Cardano errata counterexamples (`paper.tex:1156-1157`), non-real quartic root existence (`Δ > 0`),
equivalence of the two `γ` formulas, and universal `γ > 1` sum-of-squares bound for Section 3.1.2
of `arXiv:2606.05123v1` under standard Lean axioms.

## Source correspondence & errata

* `paper.tex:1050-1105`, `paper.tex:1114-1117`, `paper.tex:1133-1164`.
* Erratum (`paper.tex:1156-1157`): `1/532` (for `1/432`) and `-√Δ` in `v³` (for `+√Δ`), disproved
  by `not_idmCardano_printed_diff_at_zero` and `not_idmCardano_printed_at_neg_one`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex Polynomial

/-! ### Section 1: Background parameters, depressed quartic `P₄`, and constraint equivalence -/

/-- Total plane-wave background norm squared `ρ̃² = ρ₁² + ρ₂²`. -/
def idmBackgroundNormSq (ρ₁ ρ₂ : ℝ) : ℝ := ρ₁ ^ 2 + ρ₂ ^ 2
@[simp] theorem idmBackgroundNormSq_apply (ρ₁ ρ₂ : ℝ) :
    idmBackgroundNormSq ρ₁ ρ₂ = ρ₁ ^ 2 + ρ₂ ^ 2 := by rfl

/-- Background dispersion factor `R₀ = 1 - ρ₁² - ρ₂²`. -/
def idmR0 (ρ₁ ρ₂ : ℝ) : ℝ := 1 - ρ₁ ^ 2 - ρ₂ ^ 2
@[simp] theorem idmR0_apply (ρ₁ ρ₂ : ℝ) : idmR0 ρ₁ ρ₂ = 1 - ρ₁ ^ 2 - ρ₂ ^ 2 := by rfl

/-- Partition of unity `idmBackgroundNormSq ρ₁ ρ₂ + idmR0 ρ₁ ρ₂ = 1`. -/
theorem idmBackgroundNormSq_add_idmR0 (ρ₁ ρ₂ : ℝ) :
    idmBackgroundNormSq ρ₁ ρ₂ + idmR0 ρ₁ ρ₂ = 1 := by simp

/-- Constant coefficient `s₀ = R₀³ (cos² k₀ - cos² k)(cos² k₀ - R₀ cos² k)` of `P₄`. -/
noncomputable def idmQuarticS0 (ρ₁ ρ₂ k₀ k : ℝ) : ℝ :=
  idmR0 ρ₁ ρ₂ ^ 3 * (Real.cos k₀ ^ 2 - Real.cos k ^ 2) *
    (Real.cos k₀ ^ 2 - idmR0 ρ₁ ρ₂ * Real.cos k ^ 2)
@[simp] theorem idmQuarticS0_apply (ρ₁ ρ₂ k₀ k : ℝ) : idmQuarticS0 ρ₁ ρ₂ k₀ k =
    idmR0 ρ₁ ρ₂ ^ 3 * (Real.cos k₀ ^ 2 - Real.cos k ^ 2) *
      (Real.cos k₀ ^ 2 - idmR0 ρ₁ ρ₂ * Real.cos k ^ 2) := by rfl

/-- Linear coefficient `s₁ = -2 R₀² (ρ₁² - ρ₂²) cos² k₀ sin k₀ cos k` of `P₄`. -/
noncomputable def idmQuarticS1 (ρ₁ ρ₂ k₀ k : ℝ) : ℝ :=
  -2 * idmR0 ρ₁ ρ₂ ^ 2 * (ρ₁ ^ 2 - ρ₂ ^ 2) * Real.cos k₀ ^ 2 * Real.sin k₀ * Real.cos k
@[simp] theorem idmQuarticS1_apply (ρ₁ ρ₂ k₀ k : ℝ) : idmQuarticS1 ρ₁ ρ₂ k₀ k =
    -2 * idmR0 ρ₁ ρ₂ ^ 2 * (ρ₁ ^ 2 - ρ₂ ^ 2) *
      Real.cos k₀ ^ 2 * Real.sin k₀ * Real.cos k := by rfl

/-- Quadratic coefficient `s₂ = -R₀ (1 - R₀ cos(2k₀) cos(2k) - (ρ₁² + ρ₂²) sin² k₀)` of `P₄`. -/
noncomputable def idmQuarticS2 (ρ₁ ρ₂ k₀ k : ℝ) : ℝ :=
  -idmR0 ρ₁ ρ₂ * (1 - idmR0 ρ₁ ρ₂ * Real.cos (2 * k₀) * Real.cos (2 * k) -
    (ρ₁ ^ 2 + ρ₂ ^ 2) * Real.sin k₀ ^ 2)
@[simp] theorem idmQuarticS2_apply (ρ₁ ρ₂ k₀ k : ℝ) : idmQuarticS2 ρ₁ ρ₂ k₀ k = -idmR0 ρ₁ ρ₂ *
    (1 - idmR0 ρ₁ ρ₂ * Real.cos (2 * k₀) * Real.cos (2 * k) -
      (ρ₁ ^ 2 + ρ₂ ^ 2) * Real.sin k₀ ^ 2) := by rfl

/-- Depressed quartic polynomial `P₄(x) = x⁴ + s₂ x² + s₁ x + s₀` evaluated on `ℂ`. -/
noncomputable def idmQuarticPoly (ρ₁ ρ₂ k₀ k : ℝ) (x : ℂ) : ℂ :=
  x ^ 4 + (idmQuarticS2 ρ₁ ρ₂ k₀ k : ℂ) * x ^ 2 +
    (idmQuarticS1 ρ₁ ρ₂ k₀ k : ℂ) * x + (idmQuarticS0 ρ₁ ρ₂ k₀ k : ℂ)
@[simp] theorem idmQuarticPoly_apply (ρ₁ ρ₂ k₀ k : ℝ) (x : ℂ) : idmQuarticPoly ρ₁ ρ₂ k₀ k x =
    x ^ 4 + (idmQuarticS2 ρ₁ ρ₂ k₀ k : ℂ) * x ^ 2 +
      (idmQuarticS1 ρ₁ ρ₂ k₀ k : ℂ) * x + (idmQuarticS0 ρ₁ ρ₂ k₀ k : ℂ) := by rfl

/-- Depressed quartic polynomial `x⁴ + s₂ x² + s₁ x + s₀` in `ℂ[X]`. -/
noncomputable def idmQuarticPolyC (ρ₁ ρ₂ k₀ k : ℝ) : ℂ[X] :=
  X ^ 4 + C (idmQuarticS2 ρ₁ ρ₂ k₀ k : ℂ) * X ^ 2 +
    C (idmQuarticS1 ρ₁ ρ₂ k₀ k : ℂ) * X + C (idmQuarticS0 ρ₁ ρ₂ k₀ k : ℂ)
@[simp] theorem eval_idmQuarticPolyC (ρ₁ ρ₂ k₀ k : ℝ) (x : ℂ) :
    (idmQuarticPolyC ρ₁ ρ₂ k₀ k).eval x = idmQuarticPoly ρ₁ ρ₂ k₀ k x := by
  simp [idmQuarticPolyC, idmQuarticPoly]

/-- First-component Hirota amplitude `a = (Σ - R₀ sin(k₀ - k)) / (Σ - R₀ sin(k₀ + k))`. -/
noncomputable def idmCounterA (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) : ℂ :=
  (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) /
    (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ))
@[simp] theorem idmCounterA_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) : idmCounterA ρ₁ ρ₂ k₀ k sig =
    (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) /
      (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) := by rfl

/-- Second-component Hirota amplitude `b = (Σ + R₀ sin(k₀ + k)) / (Σ + R₀ sin(k₀ - k))`. -/
noncomputable def idmCounterB (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) : ℂ :=
  (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) /
    (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ))
@[simp] theorem idmCounterB_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) : idmCounterB ρ₁ ρ₂ k₀ k sig =
    (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) /
      (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) := by rfl

/-- Counter-propagating wavenumber symmetry `b(k₀) = a(-k₀)`. -/
theorem idmCounterB_eq_idmCounterA_neg (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) :
    idmCounterB ρ₁ ρ₂ k₀ k sig = idmCounterA ρ₁ ρ₂ (-k₀) k sig := by
  simp only [idmCounterB_apply, idmCounterA_apply, show -k₀ - k = -(k₀ + k) by ring,
    show -k₀ + k = -(k₀ - k) by ring, Real.sin_neg, mul_neg, ofReal_neg, sub_neg_eq_add]

/-- First linearized Hirota constraint polynomial for `(b, Σ)`. -/
noncomputable def idmCounterEq1 (ρ₁ ρ₂ k₀ k : ℝ) (sig b : ℂ) : ℂ :=
  4 * (1 + b) * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) * (Real.sin k : ℂ) ^ 2 + (1 - b) *
    (4 * sig * (Real.sin k : ℂ) + 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin (2 * k) : ℂ) *
      (Real.sin k₀ : ℂ))
@[simp] theorem idmCounterEq1_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig b : ℂ) :
    idmCounterEq1 ρ₁ ρ₂ k₀ k sig b = 4 * (1 + b) * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) *
      (Real.sin k : ℂ) ^ 2 + (1 - b) * (4 * sig * (Real.sin k : ℂ) +
        2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin (2 * k) : ℂ) * (Real.sin k₀ : ℂ)) := by rfl

/-- Second linearized Hirota constraint polynomial for `(a, Σ)`. -/
noncomputable def idmCounterEq2 (ρ₁ ρ₂ k₀ k : ℝ) (sig a : ℂ) : ℂ :=
  4 * (1 + a) * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) * (Real.sin k : ℂ) ^ 2 + (1 - a) *
    (4 * sig * (Real.sin k : ℂ) - 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin (2 * k) : ℂ) *
      (Real.sin k₀ : ℂ))
@[simp] theorem idmCounterEq2_apply (ρ₁ ρ₂ k₀ k : ℝ) (sig a : ℂ) :
    idmCounterEq2 ρ₁ ρ₂ k₀ k sig a = 4 * (1 + a) * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos k₀ : ℂ) *
      (Real.sin k : ℂ) ^ 2 + (1 - a) * (4 * sig * (Real.sin k : ℂ) -
        2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin (2 * k) : ℂ) * (Real.sin k₀ : ℂ)) := by rfl

/-- Symmetry `idmCounterEq1 k₀ sig b = idmCounterEq2 (-k₀) sig b`. -/
theorem idmCounterEq1_eq_idmCounterEq2_neg (ρ₁ ρ₂ k₀ k : ℝ) (sig b : ℂ) :
    idmCounterEq1 ρ₁ ρ₂ k₀ k sig b = idmCounterEq2 ρ₁ ρ₂ (-k₀) k sig b := by
  simp only [idmCounterEq1_apply, idmCounterEq2_apply, Real.cos_neg, Real.sin_neg, ofReal_neg]
  ring

/-- Quadratic amplitude-coupling constraint polynomial. -/
noncomputable def idmCounterEq3 (ρ₁ ρ₂ k : ℝ) (a b : ℂ) : ℂ :=
  -2 * a * b + (1 + a ^ 2) * b * (ρ₁ : ℂ) ^ 2 + a * (1 + b ^ 2) * (ρ₂ : ℂ) ^ 2 +
    2 * a * b * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos (2 * k) : ℂ)
@[simp] theorem idmCounterEq3_apply (ρ₁ ρ₂ k : ℝ) (a b : ℂ) : idmCounterEq3 ρ₁ ρ₂ k a b =
    -2 * a * b + (1 + a ^ 2) * b * (ρ₁ : ℂ) ^ 2 + a * (1 + b ^ 2) * (ρ₂ : ℂ) ^ 2 +
      2 * a * b * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos (2 * k) : ℂ) := by rfl

private lemma sub_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) : z - (r : ℂ) ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg Complex.im h)

private lemma add_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0) (r : ℝ) : z + (r : ℂ) ≠ 0 := by
  simpa [sub_neg_eq_add] using sub_ofReal_ne_zero hz (-r)

private lemma sin_sub_C (x y : ℝ) : (Real.sin (x - y) : ℂ) =
    Real.sin x * Real.cos y - Real.cos x * Real.sin y := by exact_mod_cast Real.sin_sub x y

private lemma sin_add_C (x y : ℝ) : (Real.sin (x + y) : ℂ) =
    Real.sin x * Real.cos y + Real.cos x * Real.sin y := by exact_mod_cast Real.sin_add x y

private lemma sin_sq_add_cos_sq_C (x : ℝ) :
    (Real.sin x : ℂ) ^ 2 + (Real.cos x : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq x

private lemma idmR0_C (ρ₁ ρ₂ : ℝ) :
    (idmR0 ρ₁ ρ₂ : ℂ) = 1 - (ρ₁ : ℂ) ^ 2 - (ρ₂ : ℂ) ^ 2 := by
  simp only [idmR0_apply, ofReal_sub, ofReal_one, ofReal_pow]

/-- Nonvanishing of `idmCounterA` whenever `sig.im ≠ 0`. -/
theorem idmCounterA_ne_zero (ρ₁ ρ₂ k₀ k : ℝ) {sig : ℂ} (hsig : sig.im ≠ 0) :
    idmCounterA ρ₁ ρ₂ k₀ k sig ≠ 0 :=
  div_ne_zero (sub_ofReal_ne_zero hsig _) (sub_ofReal_ne_zero hsig _)

/-- Nonvanishing of `idmCounterB` whenever `sig.im ≠ 0`. -/
theorem idmCounterB_ne_zero (ρ₁ ρ₂ k₀ k : ℝ) {sig : ℂ} (hsig : sig.im ≠ 0) :
    idmCounterB ρ₁ ρ₂ k₀ k sig ≠ 0 :=
  div_ne_zero (add_ofReal_ne_zero hsig _) (add_ofReal_ne_zero hsig _)

private lemma idmCounterEq2_factor (ρ₁ ρ₂ k₀ k : ℝ) (sig a : ℂ) :
    idmCounterEq2 ρ₁ ρ₂ k₀ k sig a = 4 * (Real.sin k : ℂ) *
      ((sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) -
        a * (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ))) := by
  simp only [idmCounterEq2_apply, ofReal_mul, sin_sub_C, sin_add_C]
  rw [show (Real.sin (2 * k) : ℂ) = 2 * Real.sin k * Real.cos k by
    exact_mod_cast Real.sin_two_mul k]; ring

/-- Nonvanishing of `sig - R₀ sin(k₀ + k)` when `idmCounterEq2 = 0`, `R₀, cos k₀, sin k ≠ 0`. -/
theorem idmCounterDenA_ne_zero_of_eq2 {ρ₁ ρ₂ k₀ k : ℝ} {sig a : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hc0 : Real.cos k₀ ≠ 0) (hsk : Real.sin k ≠ 0)
    (heq2 : idmCounterEq2 ρ₁ ρ₂ k₀ k sig a = 0) :
    sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ) ≠ 0 := by
  intro h0; rw [idmCounterEq2_factor, h0, mul_zero, sub_zero] at heq2
  have hd := (mul_eq_zero.mp heq2).resolve_left
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hsk))
  have hc : ((2 * idmR0 ρ₁ ρ₂ * Real.cos k₀ * Real.sin k : ℝ) : ℂ) = 0 := by
    rw [show 2 * idmR0 ρ₁ ρ₂ * Real.cos k₀ * Real.sin k = idmR0 ρ₁ ρ₂ *
      (Real.sin (k₀ + k) - Real.sin (k₀ - k)) by rw [Real.sin_add, Real.sin_sub]; ring]
    simp only [ofReal_mul, ofReal_sub] at hd h0 ⊢; linear_combination hd - h0
  exact absurd (ofReal_eq_zero.mp hc)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hc0) hsk)

/-- Nonvanishing of `sig + R₀ sin(k₀ - k)` when `idmCounterEq1 = 0`, `R₀, cos k₀, sin k ≠ 0`. -/
theorem idmCounterDenB_ne_zero_of_eq1 {ρ₁ ρ₂ k₀ k : ℝ} {sig b : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hc0 : Real.cos k₀ ≠ 0) (hsk : Real.sin k ≠ 0)
    (heq1 : idmCounterEq1 ρ₁ ρ₂ k₀ k sig b = 0) :
    sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ) ≠ 0 := by
  rw [idmCounterEq1_eq_idmCounterEq2_neg] at heq1
  have h := idmCounterDenA_ne_zero_of_eq2 hR (by simpa using hc0) hsk heq1
  rwa [show Real.sin (-k₀ + k) = -Real.sin (k₀ - k) by rw [show -k₀ + k = -(k₀ - k) by ring,
    Real.sin_neg], mul_neg, ofReal_neg, sub_neg_eq_add] at h

/-- Exact equivalence `idmCounterEq2 = 0 ↔ a = idmCounterA` under `sin k ≠ 0`. -/
theorem idmCounterEq2_eq_zero_iff {ρ₁ ρ₂ k₀ k : ℝ} {sig a : ℂ} (hsk : Real.sin k ≠ 0)
    (hDa : sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ) ≠ 0) :
    idmCounterEq2 ρ₁ ρ₂ k₀ k sig a = 0 ↔ a = idmCounterA ρ₁ ρ₂ k₀ k sig := by
  rw [idmCounterEq2_factor, mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hsk)), sub_eq_zero,
    idmCounterA_apply, eq_div_iff hDa]; exact ⟨Eq.symm, Eq.symm⟩

/-- Exact equivalence `idmCounterEq1 = 0 ↔ b = idmCounterB` under `sin k ≠ 0`. -/
theorem idmCounterEq1_eq_zero_iff {ρ₁ ρ₂ k₀ k : ℝ} {sig b : ℂ} (hsk : Real.sin k ≠ 0)
    (hDb : sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ) ≠ 0) :
    idmCounterEq1 ρ₁ ρ₂ k₀ k sig b = 0 ↔ b = idmCounterB ρ₁ ρ₂ k₀ k sig := by
  rw [idmCounterEq1_eq_idmCounterEq2_neg, idmCounterB_eq_idmCounterA_neg]
  refine idmCounterEq2_eq_zero_iff hsk ?_
  rwa [show Real.sin (-k₀ + k) = -Real.sin (k₀ - k) by rw [show -k₀ + k = -(k₀ - k) by ring,
    Real.sin_neg], mul_neg, ofReal_neg, sub_neg_eq_add]

private lemma na_mul_da_eq (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) :
    (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) *
        (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) =
      sig ^ 2 - 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) * (Real.cos k : ℂ) * sig +
        (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * ((Real.cos k : ℂ) ^ 2 - (Real.cos k₀ : ℂ) ^ 2) := by
  simp only [ofReal_mul, sin_sub_C, sin_add_C]
  linear_combination (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * (Real.cos k : ℂ) ^ 2 * sin_sq_add_cos_sq_C k₀ -
    (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * (Real.cos k₀ : ℂ) ^ 2 * sin_sq_add_cos_sq_C k

private lemma nb_mul_db_eq (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) :
    (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) *
        (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) =
      sig ^ 2 + 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) * (Real.cos k : ℂ) * sig +
        (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * ((Real.cos k : ℂ) ^ 2 - (Real.cos k₀ : ℂ) ^ 2) := by
  have h := na_mul_da_eq ρ₁ ρ₂ (-k₀) k sig
  rw [show -k₀ - k = -(k₀ + k) by ring, show -k₀ + k = -(k₀ - k) by ring,
    Real.sin_neg, Real.sin_neg, Real.cos_neg] at h
  simp only [mul_neg, ofReal_neg, sub_neg_eq_add] at h
  rw [show (-k₀ : ℝ) = -k₀ from rfl, Real.sin_neg, ofReal_neg] at h; linear_combination h

private lemma uv_quartic_id (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) :
    let R0 : ℂ := (idmR0 ρ₁ ρ₂ : ℂ); let K : ℂ := ((idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2 : ℝ) : ℂ)
    let u := (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) *
      (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ))
    let v := (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) *
      (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ))
    R0 * u * v - (ρ₁ : ℂ) ^ 2 * K * v - (ρ₂ : ℂ) ^ 2 * K * u =
      R0 * idmQuarticPoly ρ₁ ρ₂ k₀ k sig := by
  dsimp only; rw [na_mul_da_eq, nb_mul_db_eq]
  simp only [idmQuarticPoly_apply, idmQuarticS0_apply, idmQuarticS1_apply, idmQuarticS2_apply,
    ofReal_sub, ofReal_add, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_ofNat, idmR0_C]
  rw [show (Real.cos (2 * k₀) : ℂ) = 2 * (Real.cos k₀ : ℂ) ^ 2 - 1 by
      exact_mod_cast Real.cos_two_mul k₀,
    show (Real.cos (2 * k) : ℂ) = 2 * (Real.cos k : ℂ) ^ 2 - 1 by
      exact_mod_cast Real.cos_two_mul k]
  set r1 := (ρ₁ : ℂ); set r2 := (ρ₂ : ℂ); set ck := (Real.cos k : ℂ)
  linear_combination (-4 * (1 - r1 ^ 2 - r2 ^ 2) ^ 3 * ck ^ 2 * sig ^ 2 -
    (1 - r1 ^ 2 - r2 ^ 2) ^ 2 * (r1 ^ 2 + r2 ^ 2) * sig ^ 2) * sin_sq_add_cos_sq_C k₀

/-- Fundamental polynomial identity relating `(Na, Da, Nb, Db)` and the quartic `P₄(Σ)`. -/
theorem idmCounter_quartic_factor_id (ρ₁ ρ₂ k₀ k : ℝ) (sig : ℂ) :
    let R₀ : ℂ := (idmR0 ρ₁ ρ₂ : ℂ)
    let Na := sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)
    let Da := sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)
    let Nb := sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)
    let Db := sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)
    let Qm := sig ^ 2 - 2 * R₀ * (Real.sin k₀ : ℂ) * (Real.cos k : ℂ) * sig +
      R₀ ^ 2 * (Real.cos k : ℂ) ^ 2
    let Qp := sig ^ 2 + 2 * R₀ * (Real.sin k₀ : ℂ) * (Real.cos k : ℂ) * sig +
      R₀ ^ 2 * (Real.cos k : ℂ) ^ 2
    Na * Da * Nb * Db - (ρ₁ : ℂ) ^ 2 * Qm * Nb * Db - (ρ₂ : ℂ) ^ 2 * Qp * Na * Da =
      R₀ * idmQuarticPoly ρ₁ ρ₂ k₀ k sig := by
  dsimp only
  rw [show sig ^ 2 - 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) * (Real.cos k : ℂ) * sig +
      (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * (Real.cos k : ℂ) ^ 2 = (sig - ((idmR0 ρ₁ ρ₂ *
        Real.sin (k₀ - k) : ℝ) : ℂ)) * (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) +
      ((idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2 : ℝ) : ℂ) by rw [na_mul_da_eq]; push_cast; ring,
    show sig ^ 2 + 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.sin k₀ : ℂ) * (Real.cos k : ℂ) * sig +
      (idmR0 ρ₁ ρ₂ : ℂ) ^ 2 * (Real.cos k : ℂ) ^ 2 = (sig + ((idmR0 ρ₁ ρ₂ *
        Real.sin (k₀ + k) : ℝ) : ℂ)) * (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) +
      ((idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2 : ℝ) : ℂ) by rw [nb_mul_db_eq]; push_cast; ring]
  have hid := uv_quartic_id ρ₁ ρ₂ k₀ k sig; dsimp only at hid
  linear_combination hid - ((sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) *
    (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ))) *
    ((sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) *
      (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ))) * idmR0_C ρ₁ ρ₂

/-- Exact rational expression for `idmCounterEq3` at `(idmCounterA, idmCounterB)`. -/
theorem idmCounterEq3_at_AB (ρ₁ ρ₂ k₀ k : ℝ) {sig : ℂ}
    (hDa : sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ) ≠ 0)
    (hDb : sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ) ≠ 0) :
    idmCounterEq3 ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) =
      -4 * (Real.sin k : ℂ) ^ 2 * (idmR0 ρ₁ ρ₂ : ℂ) * idmQuarticPoly ρ₁ ρ₂ k₀ k sig /
        ((sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) ^ 2 *
          (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) ^ 2) := by
  have hc2k : (Real.cos (2 * k) : ℂ) = 1 - 2 * (Real.sin k : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.cos_two_mul' k, Real.sin_sq_add_cos_sq k] :
      Real.cos (2 * k) = 1 - 2 * Real.sin k ^ 2)
  have hsq : ∀ (x y : ℂ), x - y =
      ((idmR0 ρ₁ ρ₂ * (Real.sin (k₀ + k) - Real.sin (k₀ - k)) : ℝ) : ℂ) → y ^ 2 + x ^ 2 =
      2 * (x * y) + 4 * ((idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k₀ ^ 2 : ℝ) : ℂ) *
      (Real.sin k : ℂ) ^ 2 := fun x y h ↦ by
    rw [show Real.sin (k₀ + k) - Real.sin (k₀ - k) = 2 * Real.cos k₀ * Real.sin k by
      rw [Real.sin_add, Real.sin_sub]; ring] at h
    have h2 := congrArg (· ^ 2) h; simp only [ofReal_mul, ofReal_pow, ofReal_ofNat] at h2 ⊢
    linear_combination h2
  simp only [idmCounterEq3_apply, idmCounterA_apply, idmCounterB_apply]; field_simp [hDa, hDb]
  rw [mul_comm k 2, hc2k, hsq _ _ (by simp only [ofReal_sub, ofReal_mul]; ring),
    hsq _ _ (by simp only [ofReal_sub, ofReal_mul]; ring)]
  linear_combination -4 * (Real.sin k : ℂ) ^ 2 * uv_quartic_id ρ₁ ρ₂ k₀ k sig +
    2 * ((sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) *
      (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ))) *
      ((sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) *
        (sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ))) * idmR0_C ρ₁ ρ₂

/-- Equivalence `idmCounterEq3 (idmCounterA) (idmCounterB) = 0 ↔ P₄(Σ) = 0`. -/
theorem idmCounterEq3_eq_zero_iff {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hsk : Real.sin k ≠ 0)
    (hDa : sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ) ≠ 0)
    (hDb : sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ) ≠ 0) :
    idmCounterEq3 ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) = 0 ↔
      idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0 := by
  rw [idmCounterEq3_at_AB ρ₁ ρ₂ k₀ k hDa hDb, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (pow_ne_zero 2 hDa) (pow_ne_zero 2 hDb)), mul_eq_zero,
    or_iff_right (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ofReal_ne_zero.mpr hsk)))
      (ofReal_ne_zero.mpr hR))]

/-- Complete equivalence between `(1082)-(1084)` and `(a, b, P₄(Σ) = 0)`. -/
theorem idmCounterSystem_iff {ρ₁ ρ₂ k₀ k : ℝ} {sig a b : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hsk : Real.sin k ≠ 0)
    (hDa : sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ) ≠ 0)
    (hDb : sig + ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ) ≠ 0) :
    (idmCounterEq1 ρ₁ ρ₂ k₀ k sig b = 0 ∧ idmCounterEq2 ρ₁ ρ₂ k₀ k sig a = 0 ∧
        idmCounterEq3 ρ₁ ρ₂ k a b = 0) ↔
      (a = idmCounterA ρ₁ ρ₂ k₀ k sig ∧ b = idmCounterB ρ₁ ρ₂ k₀ k sig ∧
        idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) := by
  rw [idmCounterEq1_eq_zero_iff hsk hDb, idmCounterEq2_eq_zero_iff hsk hDa]
  exact ⟨fun ⟨hb, ha, h⟩ ↦ ⟨ha, hb, (idmCounterEq3_eq_zero_iff hR hsk hDa hDb).mp (ha ▸ hb ▸ h)⟩,
    fun ⟨ha, hb, h⟩ ↦ ⟨hb, ha, ha ▸ hb ▸ (idmCounterEq3_eq_zero_iff hR hsk hDa hDb).mpr h⟩⟩

/-- Non-real root equivalence `(1082)-(1084) ↔ (a, b, P₄(Σ) = 0)`. -/
theorem idmCounterSystem_of_im_ne_zero_iff {ρ₁ ρ₂ k₀ k : ℝ} {sig a b : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) :
    (idmCounterEq1 ρ₁ ρ₂ k₀ k sig b = 0 ∧ idmCounterEq2 ρ₁ ρ₂ k₀ k sig a = 0 ∧
        idmCounterEq3 ρ₁ ρ₂ k a b = 0) ↔
      (a = idmCounterA ρ₁ ρ₂ k₀ k sig ∧ b = idmCounterB ρ₁ ρ₂ k₀ k sig ∧
        idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) :=
  idmCounterSystem_iff hR hsk (sub_ofReal_ne_zero hsig _) (add_ofReal_ne_zero hsig _)

/-- In the symmetric case `ρ₁ = ρ₂`, the linear coefficient `s₁` of `P₄` vanishes identically. -/
theorem idmQuarticS1_eq_zero_of_eq (ρ k₀ k : ℝ) : idmQuarticS1 ρ ρ k₀ k = 0 := by
  simp [idmQuarticS1_apply]

/-- In the symmetric case `ρ₁ = ρ₂`, `P₄` reduces to the biquadratic `x⁴ + s₂ x² + s₀`. -/
theorem idmQuarticPoly_eq_biquadratic (ρ k₀ k : ℝ) (x : ℂ) : idmQuarticPoly ρ ρ k₀ k x =
    x ^ 4 + (idmQuarticS2 ρ ρ k₀ k : ℂ) * x ^ 2 + (idmQuarticS0 ρ ρ k₀ k : ℂ) := by
  simp [idmQuarticPoly_apply]

/-- Existence of a non-real root in the symmetric biquadratic case `ρ₁ = ρ₂` (`s₁ = 0`). -/
theorem idm_symmetric_exists_nonreal_root {ρ k₀ k : ℝ}
    (h : idmQuarticS0 ρ ρ k₀ k < 0 ∨ 0 < idmQuarticS2 ρ ρ k₀ k ∨
      idmQuarticS2 ρ ρ k₀ k ^ 2 - 4 * idmQuarticS0 ρ ρ k₀ k < 0) :
    ∃ sig : ℂ, idmQuarticPoly ρ ρ k₀ k sig = 0 ∧ sig.im ≠ 0 := by
  set s0 := idmQuarticS0 ρ ρ k₀ k; set s2 := idmQuarticS2 ρ ρ k₀ k; let D : ℝ := s2 ^ 2 - 4 * s0
  rcases lt_or_ge D 0 with hD | hD
  · let y : ℂ := ((-(s2 : ℂ)) + I * ((Real.sqrt (-D) : ℝ) : ℂ)) / 2
    obtain ⟨sig, hsig⟩ := IsAlgClosed.isSquare y
    have hy_im : y.im ≠ 0 := by
      have := Real.sqrt_pos.mpr (by linarith : 0 < -D)
      rw [show y.im = Real.sqrt (-D) / 2 by simp [y]]; linarith
    refine ⟨sig, ?_, fun him ↦ hy_im (by
      have h2 := congrArg Complex.im hsig
      rw [show (sig * sig).im = 2 * sig.re * sig.im by simp [mul_im]; ring, him, mul_zero] at h2
      exact h2)⟩
    have hsqC : (Real.sqrt (-D) : ℂ) ^ 2 = -((s2 : ℂ) ^ 2 - 4 * (s0 : ℂ)) := by
      exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -D)
    rw [idmQuarticPoly_eq_biquadratic, show sig ^ 4 = (sig ^ 2) ^ 2 by ring,
      show sig ^ 2 = y by rw [hsig, sq]]
    dsimp only [y]; rw [show ((-(s2 : ℂ) + I * (Real.sqrt (-D) : ℂ)) / 2) ^ 2 = ((s2 : ℂ) ^ 2 -
      2 * (s2 : ℂ) * I * (Real.sqrt (-D) : ℂ) + I ^ 2 * (Real.sqrt (-D) : ℂ) ^ 2) / 4 by ring,
      I_sq, hsqC]; ring
  · let y : ℝ := (-s2 - Real.sqrt D) / 2; have hrt_sq := Real.sq_sqrt hD
    have hy_neg : y < 0 := by
      have := Real.sqrt_nonneg D; rcases h with hs0 | hs2 | hD2
      · have : -s2 < Real.sqrt D := by by_contra! hle; nlinarith
        dsimp only [y]; linarith
      · dsimp only [y]; linarith
      · exact absurd hD2 (not_lt.mpr hD)
    refine ⟨I * ((Real.sqrt (-y) : ℝ) : ℂ), ?_,
      by simp [(Real.sqrt_pos.mpr (by linarith : 0 < -y)).ne']⟩
    rw [idmQuarticPoly_eq_biquadratic, show (I * ((Real.sqrt (-y) : ℝ) : ℂ)) ^ 4 =
        ((I * ((Real.sqrt (-y) : ℝ) : ℂ)) ^ 2) ^ 2 by ring,
      show (I * ((Real.sqrt (-y) : ℝ) : ℂ)) ^ 2 = (y : ℂ) by
        rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring]
    exact_mod_cast (by dsimp only [y]; linear_combination hrt_sq / 4 : y ^ 2 + s2 * y + s0 = 0)

/-! ### Section 2: Ferrari–Cardano resolvent cubic, discriminant `Δ`, errata, root existence -/

/-- Ferrari resolvent cubic `α³ + s₂ α² - (s₀ - s₂² / 4) α - s₁² / 8`. -/
noncomputable def idmResolventCubic (s₀ s₁ s₂ : ℝ) (α : ℂ) : ℂ :=
  α ^ 3 + (s₂ : ℂ) * α ^ 2 - ((s₀ - s₂ ^ 2 / 4 : ℝ) : ℂ) * α - ((s₁ ^ 2 / 8 : ℝ) : ℂ)
@[simp] theorem idmResolventCubic_apply (s₀ s₁ s₂ : ℝ) (α : ℂ) : idmResolventCubic s₀ s₁ s₂ α =
    α ^ 3 + (s₂ : ℂ) * α ^ 2 - ((s₀ - s₂ ^ 2 / 4 : ℝ) : ℂ) * α - ((s₁ ^ 2 / 8 : ℝ) : ℂ) := by rfl

/-- Depressed cubic `(α')³ - (s₀ + s₂² / 12) α' + (72 s₀ s₂ - 2 s₂³ - 27 s₁²) / 216`. -/
noncomputable def idmDepressedCubic (s₀ s₁ s₂ : ℝ) (α' : ℂ) : ℂ :=
  α' ^ 3 - ((s₀ + s₂ ^ 2 / 12 : ℝ) : ℂ) * α' +
    (((72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) / 216 : ℝ) : ℂ)
@[simp] theorem idmDepressedCubic_apply (s₀ s₁ s₂ : ℝ) (α' : ℂ) : idmDepressedCubic s₀ s₁ s₂ α' =
    α' ^ 3 - ((s₀ + s₂ ^ 2 / 12 : ℝ) : ℂ) * α' +
      (((72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) / 216 : ℝ) : ℂ) := by rfl

/-- Shifting `α = α' - s₂ / 3` transforms `idmResolventCubic` into `idmDepressedCubic`. -/
theorem idmResolventCubic_shift (s₀ s₁ s₂ : ℝ) (α' : ℂ) :
    idmResolventCubic s₀ s₁ s₂ (α' - (s₂ : ℂ) / 3) = idmDepressedCubic s₀ s₁ s₂ α' := by
  simp only [idmResolventCubic_apply, idmDepressedCubic_apply]; push_cast; ring

/-- Cardano discriminant `Δ` in terms of general depressed-quartic coefficients `(s₀, s₁, s₂)`. -/
noncomputable def idmDiscriminantOf (s₀ s₁ s₂ : ℝ) : ℝ :=
  (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) ^ 2 / (4 * 216 ^ 2) - (s₀ + s₂ ^ 2 / 12) ^ 3 / 27
@[simp] theorem idmDiscriminantOf_apply (s₀ s₁ s₂ : ℝ) : idmDiscriminantOf s₀ s₁ s₂ =
    (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) ^ 2 / (4 * 216 ^ 2) -
      (s₀ + s₂ ^ 2 / 12) ^ 3 / 27 := by rfl

/-- Quartic discriminant `Δ(ρ₁, ρ₂, k, k₀)` (`paper.tex:1162`). -/
noncomputable def idmDiscriminant (ρ₁ ρ₂ k₀ k : ℝ) : ℝ :=
  idmDiscriminantOf (idmQuarticS0 ρ₁ ρ₂ k₀ k) (idmQuarticS1 ρ₁ ρ₂ k₀ k) (idmQuarticS2 ρ₁ ρ₂ k₀ k)
@[simp] theorem idmDiscriminant_apply (ρ₁ ρ₂ k₀ k : ℝ) : idmDiscriminant ρ₁ ρ₂ k₀ k =
    idmDiscriminantOf (idmQuarticS0 ρ₁ ρ₂ k₀ k) (idmQuarticS1 ρ₁ ρ₂ k₀ k)
      (idmQuarticS2 ρ₁ ρ₂ k₀ k) := by rfl

/-- Symmetric discriminant formula `Δ = -s₀ (s₂² - 4 s₀)² / 432` when `s₁ = 0`. -/
theorem idmDiscriminantOf_zero_s1 (s₀ s₂ : ℝ) :
    idmDiscriminantOf s₀ 0 s₂ = -s₀ * (s₂ ^ 2 - 4 * s₀) ^ 2 / 432 := by
  simp only [idmDiscriminantOf_apply]; ring

/-- Ferrari factorization of a depressed quartic (`paper.tex:1135`). -/
theorem idm_ferrari_factorization {s₀ s₁ s₂ : ℝ} {x α w : ℂ} (hα : α ≠ 0)
    (hw : w ^ 2 = 2 * α) (hres : idmResolventCubic s₀ s₁ s₂ α = 0) :
    (x ^ 2 - w * x + (s₁ : ℂ) * w / (4 * α) + (s₂ : ℂ) / 2 + α) *
        (x ^ 2 + w * x - (s₁ : ℂ) * w / (4 * α) + (s₂ : ℂ) / 2 + α) =
      x ^ 4 + (s₂ : ℂ) * x ^ 2 + (s₁ : ℂ) * x + (s₀ : ℂ) := by
  rw [idmResolventCubic_apply] at hres; push_cast at hres
  rw [show (x ^ 2 - w * x + (s₁ : ℂ) * w / (4 * α) + (s₂ : ℂ) / 2 + α) *
      (x ^ 2 + w * x - (s₁ : ℂ) * w / (4 * α) + (s₂ : ℂ) / 2 + α) =
      (x ^ 2 + (s₂ : ℂ) / 2 + α) ^ 2 - w ^ 2 * (x - (s₁ : ℂ) / (4 * α)) ^ 2 by
    field_simp [hα]; ring, hw]
  apply sub_eq_zero.mp
  rw [show (x ^ 2 + (s₂ : ℂ) / 2 + α) ^ 2 - 2 * α * (x - (s₁ : ℂ) / (4 * α)) ^ 2 -
      (x ^ 4 + (s₂ : ℂ) * x ^ 2 + (s₁ : ℂ) * x + (s₀ : ℂ)) = (1 / α) * (α ^ 3 +
      (s₂ : ℂ) * α ^ 2 - ((s₀ : ℂ) - (s₂ : ℂ) ^ 2 / 4) * α - (s₁ : ℂ) ^ 2 / 8) by
    field_simp [hα]; ring, hres, mul_zero]

/-- Repaired Cardano quantity `u³ = -(1 / 432)(72 s₀ s₂ - 2 s₂³ - 27 s₁²) + √Δ`. -/
noncomputable def idmCardanoU3 (s₀ s₁ s₂ : ℝ) : ℝ :=
  -(1 / 432 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) +
    Real.sqrt (idmDiscriminantOf s₀ s₁ s₂)
@[simp] theorem idmCardanoU3_apply (s₀ s₁ s₂ : ℝ) : idmCardanoU3 s₀ s₁ s₂ =
    -(1 / 432 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) +
      Real.sqrt (idmDiscriminantOf s₀ s₁ s₂) := by rfl

/-- Repaired Cardano quantity `v³ = (1 / 432)(72 s₀ s₂ - 2 s₂³ - 27 s₁²) + √Δ`. -/
noncomputable def idmCardanoV3 (s₀ s₁ s₂ : ℝ) : ℝ :=
  (1 / 432 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) +
    Real.sqrt (idmDiscriminantOf s₀ s₁ s₂)
@[simp] theorem idmCardanoV3_apply (s₀ s₁ s₂ : ℝ) : idmCardanoV3 s₀ s₁ s₂ =
    (1 / 432 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) +
      Real.sqrt (idmDiscriminantOf s₀ s₁ s₂) := by rfl

/-- Verification of the repaired Cardano sum and product identities when `0 ≤ Δ`. -/
theorem idmCardano_repaired_eqs {s₀ s₁ s₂ : ℝ} (hΔ : 0 ≤ idmDiscriminantOf s₀ s₁ s₂) :
    idmCardanoU3 s₀ s₁ s₂ - idmCardanoV3 s₀ s₁ s₂ =
        -(1 / 216 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) ∧
      idmCardanoU3 s₀ s₁ s₂ * idmCardanoV3 s₀ s₁ s₂ =
        (-(1 / 3 : ℝ) * (s₀ + s₂ ^ 2 / 12)) ^ 3 := by
  set q := 72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2
  set r := Real.sqrt (idmDiscriminantOf s₀ s₁ s₂)
  simp only [idmCardanoU3_apply, idmCardanoV3_apply]; refine ⟨by ring, ?_⟩
  rw [show (-(1 / 432 : ℝ) * q + r) * ((1 / 432 : ℝ) * q + r) =
      r ^ 2 - (1 / 432 * q) ^ 2 by ring, Real.sq_sqrt hΔ, idmDiscriminantOf_apply]; ring

/-- Solving `u³ = idmCardanoU3`, `v³ = idmCardanoV3`, `u v = -(s₀ + s₂² / 12) / 3` produces a
root `α' = u - v` of `idmDepressedCubic`. -/
theorem idmCardano_depressedCubic_of_cube_roots {s₀ s₁ s₂ : ℝ} {u v : ℂ}
    (hu : u ^ 3 = (idmCardanoU3 s₀ s₁ s₂ : ℂ)) (hv : v ^ 3 = (idmCardanoV3 s₀ s₁ s₂ : ℂ))
    (huv : u * v = ((-(1 / 3 : ℝ) * (s₀ + s₂ ^ 2 / 12) : ℝ) : ℂ)) :
    idmDepressedCubic s₀ s₁ s₂ (u - v) = 0 := by
  rw [idmDepressedCubic_apply]
  have hdiff : u ^ 3 - v ^ 3 =
      ((-(1 / 216 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) : ℝ) : ℂ) := by
    rw [hu, hv]; simp only [idmCardanoU3_apply, idmCardanoV3_apply]; push_cast; ring
  push_cast at hdiff huv ⊢; linear_combination hdiff - 3 * (u - v) * huv

/-- Literally printed Cardano expression for `u³` at `paper.tex:1156` (`1 / 532`). -/
noncomputable def idmCardanoU3Printed (s₀ s₁ s₂ : ℝ) : ℝ :=
  -(1 / 532 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) +
    Real.sqrt (idmDiscriminantOf s₀ s₁ s₂)
@[simp] theorem idmCardanoU3Printed_apply (s₀ s₁ s₂ : ℝ) : idmCardanoU3Printed s₀ s₁ s₂ =
    -(1 / 532 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) +
      Real.sqrt (idmDiscriminantOf s₀ s₁ s₂) := by rfl

/-- Literally printed Cardano expression for `v³` at `paper.tex:1157` (`1 / 532` and `-√Δ`). -/
noncomputable def idmCardanoV3Printed (s₀ s₁ s₂ : ℝ) : ℝ :=
  (1 / 532 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) -
    Real.sqrt (idmDiscriminantOf s₀ s₁ s₂)
@[simp] theorem idmCardanoV3Printed_apply (s₀ s₁ s₂ : ℝ) : idmCardanoV3Printed s₀ s₁ s₂ =
    (1 / 532 : ℝ) * (72 * s₀ * s₂ - 2 * s₂ ^ 3 - 27 * s₁ ^ 2) -
      Real.sqrt (idmDiscriminantOf s₀ s₁ s₂) := by rfl

/-- Counterexample refuting `1 / 532` in `paper.tex:1156-1157` at `s₀ = 0, s₁ = 0, s₂ = 6`. -/
theorem not_idmCardano_printed_diff_at_zero :
    idmCardanoU3Printed 0 0 6 - idmCardanoV3Printed 0 0 6 ≠
      -(1 / 216 : ℝ) * (72 * 0 * 6 - 2 * 6 ^ 3 - 27 * 0 ^ 2) := by
  have hΔ : idmDiscriminantOf 0 0 6 = 0 := by norm_num [idmDiscriminantOf]
  simp only [idmCardanoU3Printed_apply, idmCardanoV3Printed_apply, hΔ, Real.sqrt_zero]; norm_num

/-- Counterexample refuting `-√Δ` in `paper.tex:1157` at `s₀ = -1, s₁ = 0, s₂ = 0`. -/
theorem not_idmCardano_printed_at_neg_one :
    0 < idmDiscriminantOf (-1) 0 0 ∧
      idmCardanoU3Printed (-1) 0 0 - idmCardanoV3Printed (-1) 0 0 ≠
        -(1 / 216 : ℝ) * (72 * (-1) * 0 - 2 * 0 ^ 3 - 27 * 0 ^ 2) ∧
      idmCardanoU3Printed (-1) 0 0 * idmCardanoV3Printed (-1) 0 0 ≠
        (-(1 / 3 : ℝ) * (-1 + 0 ^ 2 / 12)) ^ 3 := by
  have hΔ : idmDiscriminantOf (-1) 0 0 = 1 / 27 := by norm_num [idmDiscriminantOf]
  have hp : 0 < Real.sqrt (1 / 27) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (1 / 27) ^ 2 = 1 / 27 := Real.sq_sqrt (by norm_num)
  refine ⟨by rw [hΔ]; norm_num, ?_, ?_⟩ <;>
    simp only [idmCardanoU3Printed_apply, idmCardanoV3Printed_apply, hΔ] <;> [linarith; nlinarith]

private lemma real_vieta_cubic_disc (x1 x2 x3 s0 s1 s2 : ℝ)
    (hs2 : s2 = x1 * x2 + x1 * x3 + x1 * (-(x1 + x2 + x3)) + x2 * x3 +
      x2 * (-(x1 + x2 + x3)) + x3 * (-(x1 + x2 + x3)))
    (hs1 : s1 = -(x1 * x2 * x3 + x1 * x2 * (-(x1 + x2 + x3)) +
      x1 * x3 * (-(x1 + x2 + x3)) + x2 * x3 * (-(x1 + x2 + x3))))
    (hs0 : s0 = x1 * x2 * x3 * (-(x1 + x2 + x3))) :
    ((x1 + x2) ^ 2 / 2 - (x1 + x3) ^ 2 / 2) ^ 2 * ((x1 + x3) ^ 2 / 2 - (x2 + x3) ^ 2 / 2) ^ 2 *
        ((x2 + x3) ^ 2 / 2 - (x1 + x2) ^ 2 / 2) ^ 2 = -108 * idmDiscriminantOf s0 s1 s2 := by
  set t1 := (x1 + x2) ^ 2 / 2 + s2 / 3; set t2 := (x1 + x3) ^ 2 / 2 + s2 / 3
  set t3 := (x2 + x3) ^ 2 / 2 + s2 / 3
  have ht3 : t3 = -(t1 + t2) := by
    have : t1 + t2 + t3 = 0 := by dsimp only [t1, t2, t3]; rw [hs2]; ring
    linarith
  have hp : t1 * t2 + t2 * t3 + t3 * t1 = -(s0 + s2 ^ 2 / 12) := by
    dsimp only [t1, t2, t3]; rw [hs2, hs0]; ring
  have hq : t1 * t2 * t3 = -(72 * s0 * s2 - 2 * s2 ^ 3 - 27 * s1 ^ 2) / 216 := by
    dsimp only [t1, t2, t3]; rw [hs2, hs1, hs0]; ring
  rw [show ((x1 + x2) ^ 2 / 2 - (x1 + x3) ^ 2 / 2) ^ 2 *
      ((x1 + x3) ^ 2 / 2 - (x2 + x3) ^ 2 / 2) ^ 2 * ((x2 + x3) ^ 2 / 2 - (x1 + x2) ^ 2 / 2) ^ 2 =
      (t1 - t2) ^ 2 * (t2 - t3) ^ 2 * (t3 - t1) ^ 2 by dsimp only [t1, t2, t3]; ring,
    show (t1 - t2) ^ 2 * (t2 - t3) ^ 2 * (t3 - t1) ^ 2 =
      -4 * (t1 * t2 + t2 * t3 + t3 * t1) ^ 3 - 27 * (t1 * t2 * t3) ^ 2 by rw [ht3]; ring,
    hp, hq, idmDiscriminantOf_apply]; ring

/-- Every depressed real quartic `x⁴ + s₂ x² + s₁ x + s₀` with `0 < idmDiscriminantOf s₀ s₁ s₂`
possesses a root in `ℂ` with strictly positive imaginary part. -/
theorem exists_nonreal_root_of_quartic_disc_pos {s₀ s₁ s₂ : ℝ}
    (hΔ : 0 < idmDiscriminantOf s₀ s₁ s₂) :
    ∃ sig : ℂ, sig ^ 4 + (s₂ : ℂ) * sig ^ 2 + (s₁ : ℂ) * sig + (s₀ : ℂ) = 0 ∧ 0 < sig.im := by
  let P : ℂ[X] := X ^ 4 + C (s₂ : ℂ) * X ^ 2 + C (s₁ : ℂ) * X + C (s₀ : ℂ)
  have hmon : P.Monic := by
    rw [show P = X ^ 4 + (C (s₂ : ℂ) * X ^ 2 + C (s₁ : ℂ) * X + C (s₀ : ℂ)) by
      simp [P, add_assoc]]; exact monic_X_pow_add (by compute_degree!)
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = 4 :=
    hsp.natDegree_eq_card_roots.symm.trans (by dsimp [P]; compute_degree!)
  have hne : ∃ r ∈ P.roots, r.im ≠ 0 := by
    by_contra! hall; have hlen : P.roots.toList.length = 4 := by simpa using hcard
    match hL : P.roots.toList with
    | [r₁, r₂, r₃, r₄] =>
      have hr : ∀ r ∈ [r₁, r₂, r₃, r₄], r = (r.re : ℂ) := fun r hr ↦
        Complex.ext rfl (hall r (by rw [← Multiset.mem_toList, hL]; exact hr))
      set x₁ := r₁.re; set x₂ := r₂.re; set x₃ := r₃.re; set x₄ := r₄.re
      have hfac : P = X ^ 4 + C ((-(x₁ + x₂ + x₃ + x₄) : ℝ) : ℂ) * X ^ 3 +
          C ((x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄ : ℝ) : ℂ) * X ^ 2 +
          C ((-(x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄) : ℝ) : ℂ) * X +
          C ((x₁ * x₂ * x₃ * x₄ : ℝ) : ℂ) := by
        have hp := hsp.eq_prod_roots_of_monic hmon
        rw [← Multiset.coe_toList P.roots, hL, Multiset.map_coe, Multiset.prod_coe] at hp
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
        rw [hp, hr r₁ (by simp), hr r₂ (by simp), hr r₃ (by simp), hr r₄ (by simp)]
        simp only [ofReal_add, ofReal_mul, ofReal_neg, C_add, C_mul, C_neg]; ring
      have hc3 := congrArg (fun f : ℂ[X] ↦ (f.coeff 3).re) hfac
      have hc2 := congrArg (fun f : ℂ[X] ↦ (f.coeff 2).re) hfac
      have hc1 := congrArg (fun f : ℂ[X] ↦ (f.coeff 1).re) hfac
      have hc0 := congrArg (fun f : ℂ[X] ↦ (f.coeff 0).re) hfac
      simp only [P, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at hc3 hc2 hc1 hc0
      norm_num at hc3 hc2 hc1 hc0; have hx₄ : x₄ = -(x₁ + x₂ + x₃) := by linarith
      have hneg := real_vieta_cubic_disc x₁ x₂ x₃ s₀ s₁ s₂ (by rw [hc2, hx₄])
        (by rw [hc1, hx₄]; ring) (by rw [hc0, hx₄])
      have hsq_nn : 0 ≤ ((x₁ + x₂) ^ 2 / 2 - (x₁ + x₃) ^ 2 / 2) ^ 2 *
          ((x₁ + x₃) ^ 2 / 2 - (x₂ + x₃) ^ 2 / 2) ^ 2 *
          ((x₂ + x₃) ^ 2 / 2 - (x₁ + x₂) ^ 2 / 2) ^ 2 := by positivity
      linarith
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hL] at hlen
  rcases hne with ⟨r, hr_mem, hr_im⟩
  have hrt : r ^ 4 + (s₂ : ℂ) * r ^ 2 + (s₁ : ℂ) * r + (s₀ : ℂ) = 0 := by
    simpa [P] using (mem_roots hmon.ne_zero).mp hr_mem
  rcases lt_or_gt_of_ne hr_im with hn | hp
  · refine ⟨starRingEnd ℂ r, ?_, by simpa using neg_pos.mpr hn⟩
    simpa only [map_add, map_mul, map_pow, conj_ofReal, map_zero] using congrArg (starRingEnd ℂ) hrt
  · exact ⟨r, hrt, hp⟩

/-- Whenever `0 < idmDiscriminant ρ₁ ρ₂ k₀ k`, `idmQuarticPoly ρ₁ ρ₂ k₀ k` has a root with
strictly positive imaginary part. -/
theorem idm_exists_nonreal_root_of_disc_pos {ρ₁ ρ₂ k₀ k : ℝ}
    (hΔ : 0 < idmDiscriminant ρ₁ ρ₂ k₀ k) :
    ∃ sig : ℂ, idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0 ∧ 0 < sig.im := by
  simpa only [idmQuarticPoly_apply] using
    exists_nonreal_root_of_quartic_disc_pos (by simpa only [idmDiscriminant_apply] using hΔ)

/-! ### Section 3: Equivalence of `γ` formulas and universal `γ > 1` SOS theorem -/

/-- Real numerator of the second-order interaction coefficient `γ` in `paper.tex:1116`. -/
noncomputable def idmCounterGammaNum (ρ₁ ρ₂ k : ℝ) (a b : ℂ) : ℝ :=
  ρ₁ ^ 2 * ‖b‖ ^ 2 * (1 - 2 * Real.cos (4 * k) * ‖a‖ ^ 2 + ‖a‖ ^ 4) +
    ρ₂ ^ 2 * ‖a‖ ^ 2 * (1 - 2 * Real.cos (4 * k) * ‖b‖ ^ 2 + ‖b‖ ^ 4) -
    4 * ‖a * b‖ ^ 2 * Real.sin (2 * k) ^ 2
@[simp] theorem idmCounterGammaNum_apply (ρ₁ ρ₂ k : ℝ) (a b : ℂ) :
    idmCounterGammaNum ρ₁ ρ₂ k a b = ρ₁ ^ 2 * ‖b‖ ^ 2 * (1 - 2 * Real.cos (4 * k) * ‖a‖ ^ 2 +
      ‖a‖ ^ 4) + ρ₂ ^ 2 * ‖a‖ ^ 2 * (1 - 2 * Real.cos (4 * k) * ‖b‖ ^ 2 + ‖b‖ ^ 4) -
      4 * ‖a * b‖ ^ 2 * Real.sin (2 * k) ^ 2 := by rfl

/-- Real positive denominator `4 (ρ₁² (Im a)² ‖b‖² + ρ₂² (Im b)² ‖a‖²)` of `γ`. -/
noncomputable def idmCounterGammaDen (ρ₁ ρ₂ : ℝ) (a b : ℂ) : ℝ :=
  4 * (ρ₁ ^ 2 * a.im ^ 2 * ‖b‖ ^ 2 + ρ₂ ^ 2 * b.im ^ 2 * ‖a‖ ^ 2)
@[simp] theorem idmCounterGammaDen_apply (ρ₁ ρ₂ : ℝ) (a b : ℂ) : idmCounterGammaDen ρ₁ ρ₂ a b =
    4 * (ρ₁ ^ 2 * a.im ^ 2 * ‖b‖ ^ 2 + ρ₂ ^ 2 * b.im ^ 2 * ‖a‖ ^ 2) := by rfl

/-- Second-order Hirota interaction coefficient `γ` from `paper.tex:1116`. -/
noncomputable def idmCounterGamma (ρ₁ ρ₂ k : ℝ) (a b : ℂ) : ℝ :=
  idmCounterGammaNum ρ₁ ρ₂ k a b / idmCounterGammaDen ρ₁ ρ₂ a b
@[simp] theorem idmCounterGamma_apply (ρ₁ ρ₂ k : ℝ) (a b : ℂ) : idmCounterGamma ρ₁ ρ₂ k a b =
    idmCounterGammaNum ρ₁ ρ₂ k a b / idmCounterGammaDen ρ₁ ρ₂ a b := by rfl

/-- Exact agreement between `idmCounterGamma` and the complex-conjugate form `paper.tex:1116`. -/
theorem idmCounterGamma_eq_printed (ρ₁ ρ₂ k : ℝ) (a b : ℂ) :
    (idmCounterGamma ρ₁ ρ₂ k a b : ℂ) = -((idmCounterGammaNum ρ₁ ρ₂ k a b : ℂ)) /
      ((ρ₁ : ℂ) ^ 2 * (a - starRingEnd ℂ a) ^ 2 * ((‖b‖ ^ 2 : ℝ) : ℂ) +
        (ρ₂ : ℂ) ^ 2 * (b - starRingEnd ℂ b) ^ 2 * ((‖a‖ ^ 2 : ℝ) : ℂ)) := by
  have hsub : ∀ z : ℂ, (z - starRingEnd ℂ z) ^ 2 = ((-4 * z.im ^ 2 : ℝ) : ℂ) := fun z ↦ by
    apply Complex.ext <;> simp [sq, mul_im, mul_re]; ring
  rw [hsub a, hsub b, idmCounterGamma_apply, show (ρ₁ : ℂ) ^ 2 * ((-4 * a.im ^ 2 : ℝ) : ℂ) *
      ((‖b‖ ^ 2 : ℝ) : ℂ) + (ρ₂ : ℂ) ^ 2 * ((-4 * b.im ^ 2 : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) =
      -(((idmCounterGammaDen ρ₁ ρ₂ a b : ℝ) : ℂ)) by
      simp only [idmCounterGammaDen_apply]; push_cast; ring,
    neg_div_neg_eq, ← ofReal_div]

/-- Rational `Σ`-form of `γ`: `1 + sin² k (R₀² cos² k - ‖Σ‖²) / (Im Σ)²`. -/
noncomputable def idmCounterGammaS (ρ₁ ρ₂ k : ℝ) (sig : ℂ) : ℝ :=
  1 + Real.sin k ^ 2 * (idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k ^ 2 - ‖sig‖ ^ 2) / sig.im ^ 2
@[simp] theorem idmCounterGammaS_apply (ρ₁ ρ₂ k : ℝ) (sig : ℂ) : idmCounterGammaS ρ₁ ρ₂ k sig =
    1 + Real.sin k ^ 2 * (idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k ^ 2 - ‖sig‖ ^ 2) / sig.im ^ 2 := by rfl

private lemma mul_conj_normSq (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]

private lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma add_inv_norm_sq_sub_four (z : ℂ) (hz : z ≠ 0) :
    ‖z‖ ^ 2 * (‖z + z⁻¹‖ ^ 2 - 4) = 1 - 2 * ‖z‖ ^ 2 + ‖z‖ ^ 4 - 4 * z.im ^ 2 := by
  have hmul : ‖z‖ ^ 2 * ‖z + z⁻¹‖ ^ 2 = ‖z ^ 2 + 1‖ ^ 2 := by
    rw [← mul_pow, ← Complex.norm_mul, show z * (z + z⁻¹) = z ^ 2 + 1 by field_simp [hz]]
  rw [mul_sub, hmul, norm_sq_re_im (z ^ 2 + 1), show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring,
    norm_sq_re_im]; simp only [add_re, add_im, one_re, one_im, add_zero, sq, mul_re, mul_im]; ring

private lemma ratio_im_and_inv_norm {c : ℝ} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdiff : x - y = (c : ℂ)) (him : x.im = y.im) :
    (x / y).im = -(c * y.im) / ‖y‖ ^ 2 ∧
      (x / y).im ^ 2 / ‖x / y‖ ^ 2 = c ^ 2 * y.im ^ 2 / ‖x * y‖ ^ 2 ∧
      ‖(x / y) + (x / y)⁻¹‖ ^ 2 - 4 = c ^ 2 * (4 * (x * y).re + c ^ 2) / ‖x * y‖ ^ 2 := by
  have him_eq : (x / y).im = -(c * y.im) / ‖y‖ ^ 2 := by
    have hre : x.re - y.re = c := by simpa using congrArg Complex.re hdiff
    rw [Complex.div_im, Complex.normSq_eq_norm_sq, him, ← sub_div]; congr 1
    linear_combination -y.im * hre
  have hxn := norm_ne_zero_iff.mpr hx; have hyn := norm_ne_zero_iff.mpr hy
  have hw := mul_ne_zero hx hy; have hwn := norm_ne_zero_iff.mpr hw
  refine ⟨him_eq, by rw [him_eq, norm_div, div_pow, norm_mul, mul_pow]; field_simp [hxn, hyn], ?_⟩
  rw [show (x / y) + (x / y)⁻¹ = 2 + ((c ^ 2 : ℝ) : ℂ) / (x * y) by
      field_simp [hx, hy]; rw [ofReal_pow]; linear_combination (x - y + (c : ℂ)) * hdiff,
    eq_div_iff (pow_ne_zero 2 hwn), mul_comm _ (‖x * y‖ ^ 2), mul_sub,
    show ‖x * y‖ ^ 2 * ‖(2 : ℂ) + ((c ^ 2 : ℝ) : ℂ) / (x * y)‖ ^ 2 =
      ‖2 * (x * y) + ((c ^ 2 : ℝ) : ℂ)‖ ^ 2 by rw [← mul_pow, ← Complex.norm_mul,
        show (x * y) * ((2 : ℂ) + ((c ^ 2 : ℝ) : ℂ) / (x * y)) =
          2 * (x * y) + ((c ^ 2 : ℝ) : ℂ) by field_simp [hw]],
    norm_sq_re_im (2 * (x * y) + _), norm_sq_re_im (x * y)]
  simp only [add_re, add_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_zero]; ring

private lemma counterA_im_ne_zero {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hc0 : Real.cos k₀ ≠ 0) (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) :
    (idmCounterA ρ₁ ρ₂ k₀ k sig).im ≠ 0 := by
  set c := 2 * idmR0 ρ₁ ρ₂ * Real.cos k₀ * Real.sin k
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hc0) hsk
  have hDa := sub_ofReal_ne_zero hsig (idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k))
  have hdiff : (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ - k) : ℝ) : ℂ)) -
      (sig - ((idmR0 ρ₁ ρ₂ * Real.sin (k₀ + k) : ℝ) : ℂ)) = (c : ℂ) := by
    rw [show c = idmR0 ρ₁ ρ₂ * (Real.sin (k₀ + k) - Real.sin (k₀ - k)) by
      dsimp only [c]; rw [Real.sin_add, Real.sin_sub]; ring]
    simp only [ofReal_sub, ofReal_mul]; ring
  rw [idmCounterA_apply, (ratio_im_and_inv_norm (sub_ofReal_ne_zero hsig _) hDa hdiff
    (by simp only [sub_im, ofReal_im])).1, show (sig - ((idmR0 ρ₁ ρ₂ *
    Real.sin (k₀ + k) : ℝ) : ℂ)).im = sig.im by simp only [sub_im, ofReal_im, sub_zero]]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc_ne hsig))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hDa))

/-- Strict positivity of `idmCounterGammaDen` at `(idmCounterA, idmCounterB)`. -/
theorem idmCounterGammaDen_pos {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) :
    0 < idmCounterGammaDen ρ₁ ρ₂ (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) := by
  have hai := counterA_im_ne_zero hR hc0 hsk hsig
  have hbi : (idmCounterB ρ₁ ρ₂ k₀ k sig).im ≠ 0 := by
    rw [idmCounterB_eq_idmCounterA_neg]; exact counterA_im_ne_zero hR (by simpa using hc0) hsk hsig
  have ha2 : 0 < ‖idmCounterA ρ₁ ρ₂ k₀ k sig‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (idmCounterA_ne_zero ρ₁ ρ₂ k₀ k hsig))
  have hb2 : 0 < ‖idmCounterB ρ₁ ρ₂ k₀ k sig‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (idmCounterB_ne_zero ρ₁ ρ₂ k₀ k hsig))
  rw [idmCounterGammaDen_apply]; rcases ne_or_eq ρ₁ 0 with h1 | rfl
  · have hpos := mul_pos (mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero hai)) hb2
    have hnn : 0 ≤ ρ₂ ^ 2 * (idmCounterB ρ₁ ρ₂ k₀ k sig).im ^ 2 *
        ‖idmCounterA ρ₁ ρ₂ k₀ k sig‖ ^ 2 := by positivity
    linarith
  · have hpos := mul_pos (mul_pos (by linarith : 0 < ρ₂ ^ 2) (sq_pos_of_ne_zero hbi)) ha2
    have hnn : 0 ≤ (0 : ℝ) ^ 2 * (idmCounterA 0 ρ₂ k₀ k sig).im ^ 2 *
        ‖idmCounterB 0 ρ₂ k₀ k sig‖ ^ 2 := by positivity
    linarith

private lemma gamma_sub_den_div_norm (ρ₁ ρ₂ k : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (idmCounterGammaNum ρ₁ ρ₂ k a b - idmCounterGammaDen ρ₁ ρ₂ a b) / ‖a * b‖ ^ 2 =
      ρ₁ ^ 2 * (‖a + a⁻¹‖ ^ 2 - 4) + ρ₂ ^ 2 * (‖b + b⁻¹‖ ^ 2 - 4) -
        4 * idmR0 ρ₁ ρ₂ * Real.sin (2 * k) ^ 2 := by
  have han := norm_ne_zero_iff.mpr ha; have hbn := norm_ne_zero_iff.mpr hb
  have hcos4 : 1 - Real.cos (4 * k) = 2 * Real.sin (2 * k) ^ 2 := by
    have := Real.cos_two_mul' (2 * k); rw [show 2 * (2 * k) = 4 * k by ring] at this
    linarith [Real.sin_sq_add_cos_sq (2 * k)]
  have hq : ∀ {z : ℂ}, z ≠ 0 →
      (1 - 2 * Real.cos (4 * k) * ‖z‖ ^ 2 + ‖z‖ ^ 4 - 4 * z.im ^ 2) / ‖z‖ ^ 2 =
        ‖z + z⁻¹‖ ^ 2 - 4 + 4 * Real.sin (2 * k) ^ 2 := fun {z} hz ↦ by
    rw [show 1 - 2 * Real.cos (4 * k) * ‖z‖ ^ 2 + ‖z‖ ^ 4 - 4 * z.im ^ 2 = ‖z‖ ^ 2 *
        (‖z + z⁻¹‖ ^ 2 - 4 + 4 * Real.sin (2 * k) ^ 2) by
      linear_combination -(add_inv_norm_sq_sub_four z hz) + 2 * ‖z‖ ^ 2 * hcos4,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]
  rw [show (idmCounterGammaNum ρ₁ ρ₂ k a b - idmCounterGammaDen ρ₁ ρ₂ a b) / ‖a * b‖ ^ 2 =
      ρ₁ ^ 2 * ((1 - 2 * Real.cos (4 * k) * ‖a‖ ^ 2 + ‖a‖ ^ 4 - 4 * a.im ^ 2) / ‖a‖ ^ 2) +
      ρ₂ ^ 2 * ((1 - 2 * Real.cos (4 * k) * ‖b‖ ^ 2 + ‖b‖ ^ 4 - 4 * b.im ^ 2) / ‖b‖ ^ 2) -
      4 * Real.sin (2 * k) ^ 2 by
      rw [idmCounterGammaNum_apply, idmCounterGammaDen_apply, norm_mul, mul_pow]
      field_simp [han, hbn]; ring, hq ha, hq hb]; simp only [idmR0_apply]; ring

/-- Universal sum-of-squares identity for `idmCounterGamma - 1` (`paper.tex:1116`). -/
theorem idmCounter_sos_identity {ρ₁ ρ₂ k : ℝ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (heq3 : idmCounterEq3 ρ₁ ρ₂ k a b = 0) :
    let X := (a + a⁻¹).re; let Y := (a + a⁻¹).im; let U := (b + b⁻¹).re; let V := (b + b⁻¹).im
    (ρ₁ ^ 2 + ρ₂ ^ 2) * (idmCounterGammaNum ρ₁ ρ₂ k a b - idmCounterGammaDen ρ₁ ρ₂ a b) /
        ‖a * b‖ ^ 2 = (ρ₁ ^ 2 + ρ₂ ^ 2) * (ρ₁ ^ 2 * Y ^ 2 + ρ₂ ^ 2 * V ^ 2) +
        ρ₁ ^ 2 * ρ₂ ^ 2 * (X - U) ^ 2 + 4 * idmR0 ρ₁ ρ₂ * (1 - Real.cos (2 * k)) ^ 2 := by
  dsimp only
  have heq3_div : (ρ₁ : ℂ) ^ 2 * (a + a⁻¹) + (ρ₂ : ℂ) ^ 2 * (b + b⁻¹) =
      ((2 - 2 * idmR0 ρ₁ ρ₂ * Real.cos (2 * k) : ℝ) : ℂ) := by
    rw [idmCounterEq3_apply] at heq3
    have hdiv := congrArg (· / (a * b)) heq3; rw [zero_div] at hdiv
    rw [show (-2 * a * b + (1 + a ^ 2) * b * (ρ₁ : ℂ) ^ 2 + a * (1 + b ^ 2) * (ρ₂ : ℂ) ^ 2 +
        2 * a * b * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos (2 * k) : ℂ)) / (a * b) =
        (ρ₁ : ℂ) ^ 2 * (a + a⁻¹) + (ρ₂ : ℂ) ^ 2 * (b + b⁻¹) -
          (2 - 2 * (idmR0 ρ₁ ρ₂ : ℂ) * (Real.cos (2 * k) : ℂ)) by field_simp [ha, hb]; ring,
      sub_eq_zero] at hdiv; push_cast at hdiv ⊢; exact hdiv
  have hre : ρ₁ ^ 2 * (a + a⁻¹).re + ρ₂ ^ 2 * (b + b⁻¹).re =
      2 * (ρ₁ ^ 2 + ρ₂ ^ 2) + 2 * idmR0 ρ₁ ρ₂ * (1 - Real.cos (2 * k)) := by
    have h := congrArg Complex.re heq3_div
    simp only [add_re, mul_re, ← ofReal_pow, ofReal_re, ofReal_im, zero_mul, sub_zero,
      idmR0_apply] at h ⊢; linarith
  have hsin2 : Real.sin (2 * k) ^ 2 = (1 - Real.cos (2 * k)) * (1 + Real.cos (2 * k)) := by
    linarith [Real.sin_sq_add_cos_sq (2 * k)]
  rw [mul_div_assoc, gamma_sub_den_div_norm ρ₁ ρ₂ k ha hb, norm_sq_re_im (a + a⁻¹),
    norm_sq_re_im (b + b⁻¹)]
  linear_combination ((ρ₁ ^ 2 * (a + a⁻¹).re + ρ₂ ^ 2 * (b + b⁻¹).re) +
    (2 * (ρ₁ ^ 2 + ρ₂ ^ 2) + 2 * idmR0 ρ₁ ρ₂ * (1 - Real.cos (2 * k)))) * hre -
    4 * (ρ₁ ^ 2 + ρ₂ ^ 2) * idmR0 ρ₁ ρ₂ * hsin2 +
    4 * idmR0 ρ₁ ρ₂ * (1 - Real.cos (2 * k)) ^ 2 * (by simp [idmR0_apply] :
      ρ₁ ^ 2 + ρ₂ ^ 2 + idmR0 ρ₁ ρ₂ = 1)

/-- Universal strict bound `1 < idmCounterGamma`. -/
theorem one_lt_idmCounterGamma {ρ₁ ρ₂ k : ℝ} {a b : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hsk : Real.sin k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hden : 0 < idmCounterGammaDen ρ₁ ρ₂ a b)
    (heq3 : idmCounterEq3 ρ₁ ρ₂ k a b = 0) : 1 < idmCounterGamma ρ₁ ρ₂ k a b := by
  have hsos := idmCounter_sos_identity ha hb heq3; dsimp only at hsos
  have hcos_ne : 1 - Real.cos (2 * k) ≠ 0 := by
    rw [show 1 - Real.cos (2 * k) = 2 * Real.sin k ^ 2 by
      linarith [Real.cos_two_mul' k, Real.sin_sq_add_cos_sq k]]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hsk)
  have h3 : 0 < 4 * idmR0 ρ₁ ρ₂ * (1 - Real.cos (2 * k)) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hR) (sq_pos_of_ne_zero hcos_ne)
  have hab2 : 0 < ‖a * b‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mul_ne_zero ha hb))
  have hdiff : 0 < idmCounterGammaNum ρ₁ ρ₂ k a b - idmCounterGammaDen ρ₁ ρ₂ a b :=
    (mul_pos_iff_of_pos_left hρ).mp ((div_pos_iff_of_pos_right hab2).mp (by
      have h1 : 0 ≤ (ρ₁ ^ 2 + ρ₂ ^ 2) *
          (ρ₁ ^ 2 * (a + a⁻¹).im ^ 2 + ρ₂ ^ 2 * (b + b⁻¹).im ^ 2) := by positivity
      have h2 : 0 ≤ ρ₁ ^ 2 * ρ₂ ^ 2 * ((a + a⁻¹).re - (b + b⁻¹).re) ^ 2 := by positivity
      linarith))
  rw [idmCounterGamma_apply, one_lt_div hden]; linarith

private lemma cramer_uv_M_eq {ρ₁ ρ₂ R0 s0 c0 ck : ℝ} {sig u v : ℂ}
    (hR : R0 ≠ 0) (hsig : sig.im ≠ 0) (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hu_eq : u = sig ^ 2 - 2 * (R0 : ℂ) * (s0 : ℂ) * (ck : ℂ) * sig +
      (R0 : ℂ) ^ 2 * ((ck : ℂ) ^ 2 - (c0 : ℂ) ^ 2))
    (hv_eq : v = sig ^ 2 + 2 * (R0 : ℂ) * (s0 : ℂ) * (ck : ℂ) * sig +
      (R0 : ℂ) ^ 2 * ((ck : ℂ) ^ 2 - (c0 : ℂ) ^ 2))
    (heq_uv : ((R0 ^ 2 * c0 ^ 2 : ℝ) : ℂ) * ((ρ₁ : ℂ) ^ 2 / u + (ρ₂ : ℂ) ^ 2 / v) = (R0 : ℂ)) :
    R0 = (R0 ^ 2 * c0 ^ 2) * (R0 ^ 2 * ck ^ 2 - ‖sig‖ ^ 2 - R0 ^ 2 * c0 ^ 2) *
      (ρ₁ ^ 2 / ‖u‖ ^ 2 + ρ₂ ^ 2 / ‖v‖ ^ 2) := by
  set K := R0 ^ 2 * c0 ^ 2; set M := R0 ^ 2 * ck ^ 2 - ‖sig‖ ^ 2 - K
  set uc := starRingEnd ℂ u; set vc := starRingEnd ℂ v
  have hum := mul_conj_normSq u; have hvm := mul_conj_normSq v; have hsm := mul_conj_normSq sig
  apply Complex.ofReal_inj.mp; by_cases hskc : s0 * ck = 0
  · have hz : (s0 : ℂ) * (ck : ℂ) = 0 := by exact_mod_cast hskc
    have hvu : v = u := sub_eq_zero.mp (by
      rw [hu_eq, hv_eq]; linear_combination 4 * (R0 : ℂ) * sig * hz)
    have hequ : (K : ℂ) * (((ρ₁ : ℂ) ^ 2 + (ρ₂ : ℂ) ^ 2) / u) = (R0 : ℂ) := by
      rw [hvu] at heq_uv; linear_combination heq_uv
    have hur : u = ((K * (ρ₁ ^ 2 + ρ₂ ^ 2) / R0 : ℝ) : ℂ) := by
      have h1 := hequ; rw [mul_div_assoc', div_eq_iff hu_ne] at h1
      push_cast; rw [eq_div_iff (ofReal_ne_zero.mpr hR)]; linear_combination h1.symm
    have hre : sig.re = 0 := by
      have hi : u.im = 0 := by rw [hur, ofReal_im]
      rw [show u = sig ^ 2 + (R0 : ℂ) ^ 2 * ((ck : ℂ) ^ 2 - (c0 : ℂ) ^ 2) from by
        rw [hu_eq]; linear_combination -2 * (R0 : ℂ) * sig * hz] at hi
      simp only [add_im, sq, mul_im, ← ofReal_sub, ← ofReal_mul, ofReal_im, add_zero] at hi
      exact (mul_eq_zero.mp (by linarith)).resolve_right hsig
    have hsq : sig ^ 2 = ((-‖sig‖ ^ 2 : ℝ) : ℂ) := by
      rw [show ‖sig‖ ^ 2 = sig.im ^ 2 by rw [norm_sq_re_im, hre]; ring]
      apply Complex.ext <;> simp [sq, hre]
    have hMu : (M : ℂ) = u := by
      dsimp only [M, K]; rw [hu_eq, hsq]; push_cast; linear_combination 2 * (R0 : ℂ) * sig * hz
    have hu2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = u ^ 2 := by rw [← hum, hur, conj_ofReal]; ring
    simp only [ofReal_mul, ofReal_add, ofReal_div, ofReal_pow]
    rw [show (‖v‖ : ℂ) ^ 2 = u ^ 2 by rw [hvu, ← ofReal_pow]; exact hu2,
      show (‖u‖ : ℂ) ^ 2 = u ^ 2 by rw [← ofReal_pow]; exact hu2, hMu,
      show (K : ℂ) * u * ((ρ₁ : ℂ) ^ 2 / u ^ 2 + (ρ₂ : ℂ) ^ 2 / u ^ 2) =
        (K : ℂ) * (((ρ₁ : ℂ) ^ 2 + (ρ₂ : ℂ) ^ 2) / u) by field_simp [hu_ne], hequ]
  · have hucn : uc ≠ 0 := star_ne_zero.mpr hu_ne; have hvcn : vc ≠ 0 := star_ne_zero.mpr hv_ne
    have huce : uc = (starRingEnd ℂ sig) ^ 2 - 2 * (R0 : ℂ) * (s0 : ℂ) * (ck : ℂ) *
        (starRingEnd ℂ sig) + (R0 : ℂ) ^ 2 * ((ck : ℂ) ^ 2 - (c0 : ℂ) ^ 2) := by
      simp only [uc, hu_eq, map_add, map_sub, map_mul, map_pow, map_ofNat, conj_ofReal]
    have hvce : vc = (starRingEnd ℂ sig) ^ 2 + 2 * (R0 : ℂ) * (s0 : ℂ) * (ck : ℂ) *
        (starRingEnd ℂ sig) + (R0 : ℂ) ^ 2 * ((ck : ℂ) ^ 2 - (c0 : ℂ) ^ 2) := by
      simp only [vc, hv_eq, map_add, map_sub, map_mul, map_pow, map_ofNat, conj_ofReal]
    have hequc : (K : ℂ) * ((ρ₁ : ℂ) ^ 2 / uc + (ρ₂ : ℂ) ^ 2 / vc) = (R0 : ℂ) := by
      simpa only [map_mul, map_add, map_div₀, map_pow, conj_ofReal] using
        congrArg (starRingEnd ℂ) heq_uv
    have hcramer : (K : ℂ) * ((ρ₁ : ℂ) ^ 2 / (u * uc) + (ρ₂ : ℂ) ^ 2 / (v * vc)) *
        (v * uc - u * vc) = (R0 : ℂ) * ((v - u) - (vc - uc)) := by
      have h1 := congrArg (· * u * v) heq_uv; have h2 := congrArg (· * uc * vc) hequc
      field_simp [hu_ne, hv_ne, hucn, hvcn] at h1 h2 ⊢
      linear_combination uc * vc * (v - u) * h1 - u * v * (vc - uc) * h2
    have hde : (v - u) - (vc - uc) =
        4 * (R0 : ℂ) * (s0 : ℂ) * (ck : ℂ) * (sig - starRingEnd ℂ sig) := by
      rw [hu_eq, hv_eq, huce, hvce]; ring
    have hkey : v * uc - u * vc = ((v - u) - (vc - uc)) * (M : ℂ) := by
      rw [show (M : ℂ) = (R0 : ℂ) ^ 2 * (ck : ℂ) ^ 2 - ((‖sig‖ ^ 2 : ℝ) : ℂ) -
        (R0 : ℂ) ^ 2 * (c0 : ℂ) ^ 2 by simp only [M, K, ofReal_sub, ofReal_mul, ofReal_pow],
        hde, hu_eq, hv_eq, huce, hvce]
      linear_combination -4 * (R0 : ℂ) * (s0 : ℂ) * (ck : ℂ) * (sig - starRingEnd ℂ sig) * hsm
    have hdne : (v - u) - (vc - uc) ≠ 0 := by
      rw [hde, show sig - starRingEnd ℂ sig = 2 * I * (sig.im : ℂ) by
        apply Complex.ext <;> simp; ring]
      simp [hR, left_ne_zero_of_mul hskc, right_ne_zero_of_mul hskc, hsig]
    rw [hkey] at hcramer
    have hcan := mul_right_cancel₀ hdne (by linear_combination hcramer :
      (K : ℂ) * ((ρ₁ : ℂ) ^ 2 / (u * uc) + (ρ₂ : ℂ) ^ 2 / (v * vc)) * (M : ℂ) *
        ((v - u) - (vc - uc)) = (R0 : ℂ) * ((v - u) - (vc - uc)))
    rw [hum, hvm] at hcan; simp only [ofReal_mul, ofReal_add, ofReal_div, ofReal_pow]
    rw [← ofReal_pow ‖u‖ 2, ← ofReal_pow ‖v‖ 2]; linear_combination -hcan

/-- Exact equivalence `idmCounterGamma = idmCounterGammaS` on every non-real root `Σ` of
`P₄(Σ) = 0`. -/
theorem idmCounterGamma_eq_idmCounterGammaS {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : idmR0 ρ₁ ρ₂ ≠ 0) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) :
    idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) =
      idmCounterGammaS ρ₁ ρ₂ k sig := by
  let a := idmCounterA ρ₁ ρ₂ k₀ k sig; let b := idmCounterB ρ₁ ρ₂ k₀ k sig
  have han : a ≠ 0 := idmCounterA_ne_zero ρ₁ ρ₂ k₀ k hsig
  have hbn : b ≠ 0 := idmCounterB_ne_zero ρ₁ ρ₂ k₀ k hsig
  have hdp : 0 < idmCounterGammaDen ρ₁ ρ₂ a b := idmCounterGammaDen_pos hR hρ hc0 hsk hsig
  let R0 := idmR0 ρ₁ ρ₂; let K : ℝ := R0 ^ 2 * Real.cos k₀ ^ 2
  let Na := sig - ((R0 * Real.sin (k₀ - k) : ℝ) : ℂ)
  let Da := sig - ((R0 * Real.sin (k₀ + k) : ℝ) : ℂ)
  let Nb := sig + ((R0 * Real.sin (k₀ + k) : ℝ) : ℂ)
  let Db := sig + ((R0 * Real.sin (k₀ - k) : ℝ) : ℂ)
  let u := Na * Da; let v := Nb * Db
  have hNan : Na ≠ 0 := sub_ofReal_ne_zero hsig _; have hDan : Da ≠ 0 := sub_ofReal_ne_zero hsig _
  have hNbn : Nb ≠ 0 := add_ofReal_ne_zero hsig _; have hDbn : Db ≠ 0 := add_ofReal_ne_zero hsig _
  have hun : u ≠ 0 := mul_ne_zero hNan hDan; have hvn : v ≠ 0 := mul_ne_zero hNbn hDbn
  have hue := na_mul_da_eq ρ₁ ρ₂ k₀ k sig; have hve := nb_mul_db_eq ρ₁ ρ₂ k₀ k sig
  have hid := uv_quartic_id ρ₁ ρ₂ k₀ k sig; dsimp only at hid
  have huv : ((R0 ^ 2 * Real.cos k₀ ^ 2 : ℝ) : ℂ) * ((ρ₁ : ℂ) ^ 2 / u + (ρ₂ : ℂ) ^ 2 / v) =
      (R0 : ℂ) := by
    rw [hP4, mul_zero] at hid; field_simp [hun, hvn]; linear_combination -hid
  have hruv : K * (ρ₁ ^ 2 * u.re / ‖u‖ ^ 2 + ρ₂ ^ 2 * v.re / ‖v‖ ^ 2) = R0 := by
    have h := congrArg Complex.re huv
    have hmr : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) ^ 2 / z).re = r ^ 2 * z.re / ‖z‖ ^ 2 := fun r z ↦ by
      rw [← ofReal_pow, div_eq_mul_one_div, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        one_div, Complex.inv_re, ← Complex.normSq_eq_norm_sq]; ring
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, hmr, hmr] at h; exact h
  let c := 2 * R0 * Real.cos k₀ * Real.sin k
  have hc2 : c ^ 2 = 4 * K * Real.sin k ^ 2 := by dsimp only [c, K]; ring
  have hca : c = R0 * (Real.sin (k₀ + k) - Real.sin (k₀ - k)) := by
    dsimp only [c]; rw [Real.sin_add, Real.sin_sub]; ring
  have hA := ratio_im_and_inv_norm (c := c) hNan hDan
    (show Na - Da = (c : ℂ) by
      dsimp only [Na, Da]; rw [hca]; simp only [ofReal_sub, ofReal_mul]; ring)
    (by dsimp only [Na, Da]; simp only [sub_im, ofReal_im])
  have hB := ratio_im_and_inv_norm (c := c) hNbn hDbn
    (show Nb - Db = (c : ℂ) by
      dsimp only [Nb, Db]; rw [hca]; simp only [ofReal_sub, ofReal_mul]; ring)
    (by dsimp only [Nb, Db]; simp only [add_im, ofReal_im])
  have hs2 : Real.sin (2 * k) ^ 2 = 4 * Real.sin k ^ 2 * Real.cos k ^ 2 := by
    rw [Real.sin_two_mul]; ring
  have hnsd : (idmCounterGammaNum ρ₁ ρ₂ k a b - idmCounterGammaDen ρ₁ ρ₂ a b) / ‖a * b‖ ^ 2 =
      16 * Real.sin k ^ 4 * (R0 + K ^ 2 * (ρ₁ ^ 2 / ‖u‖ ^ 2 + ρ₂ ^ 2 / ‖v‖ ^ 2)) := by
    rw [gamma_sub_den_div_norm ρ₁ ρ₂ k han hbn, show a = Na / Da from rfl, hA.2.2,
      show b = Nb / Db from rfl, hB.2.2, hc2]
    linear_combination 16 * Real.sin k ^ 2 * hruv - 4 * R0 * hs2 -
      16 * R0 * Real.sin k ^ 2 * (Real.sin_sq_add_cos_sq k)
  have hdd : idmCounterGammaDen ρ₁ ρ₂ a b / ‖a * b‖ ^ 2 =
      16 * K * Real.sin k ^ 2 * sig.im ^ 2 * (ρ₁ ^ 2 / ‖u‖ ^ 2 + ρ₂ ^ 2 / ‖v‖ ^ 2) := by
    have hden : idmCounterGammaDen ρ₁ ρ₂ a b / ‖a * b‖ ^ 2 =
        4 * (ρ₁ ^ 2 * (a.im ^ 2 / ‖a‖ ^ 2) + ρ₂ ^ 2 * (b.im ^ 2 / ‖b‖ ^ 2)) := by
      rw [idmCounterGammaDen_apply, norm_mul, mul_pow]
      field_simp [norm_ne_zero_iff.mpr han, norm_ne_zero_iff.mpr hbn]
    rw [hden, show a = Na / Da from rfl, hA.2.1, show b = Nb / Db from rfl, hB.2.1,
      show Da.im = sig.im by dsimp only [Da]; simp only [sub_im, ofReal_im, sub_zero],
      show Db.im = sig.im by dsimp only [Db]; simp only [add_im, ofReal_im, add_zero], hc2]; ring
  have hu_n := norm_ne_zero_iff.mpr hun; have hv_n := norm_ne_zero_iff.mpr hvn
  have hab2 : ‖a * b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (mul_ne_zero han hbn))
  have hMc := congrArg ((‖u‖ ^ 2 * ‖v‖ ^ 2) * ·)
    (cramer_uv_M_eq hR hsig hun hvn hue hve huv); field_simp [hu_n, hv_n] at hMc
  have hdiv : (idmCounterGammaNum ρ₁ ρ₂ k a b - idmCounterGammaDen ρ₁ ρ₂ a b) / ‖a * b‖ ^ 2 =
      (idmCounterGammaS ρ₁ ρ₂ k sig - 1) * (idmCounterGammaDen ρ₁ ρ₂ a b / ‖a * b‖ ^ 2) := by
    rw [hnsd, hdd, idmCounterGammaS_apply]; field_simp [hsig, hu_n, hv_n]
    dsimp only [K, R0]; linear_combination Real.sin k ^ 2 * idmR0 ρ₁ ρ₂ * hMc
  have hgs := congrArg (· * ‖a * b‖ ^ 2) hdiv
  rw [div_mul_cancel₀ _ hab2, mul_assoc, div_mul_cancel₀ _ hab2] at hgs
  rw [show idmCounterGamma ρ₁ ρ₂ k (idmCounterA ρ₁ ρ₂ k₀ k sig) (idmCounterB ρ₁ ρ₂ k₀ k sig) =
    idmCounterGamma ρ₁ ρ₂ k a b from rfl, idmCounterGamma_apply, div_eq_iff hdp.ne']
  linear_combination hgs

/-- Universal strict inequality `1 < idmCounterGammaS` on every non-real quartic root `Σ`. -/
theorem one_lt_idmCounterGammaS {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) :
    1 < idmCounterGammaS ρ₁ ρ₂ k sig := by
  rw [← idmCounterGamma_eq_idmCounterGammaS hR.ne' hρ hc0 hsk hsig hP4]
  exact one_lt_idmCounterGamma hR hρ hsk (idmCounterA_ne_zero ρ₁ ρ₂ k₀ k hsig)
    (idmCounterB_ne_zero ρ₁ ρ₂ k₀ k hsig) (idmCounterGammaDen_pos hR.ne' hρ hc0 hsk hsig)
    ((idmCounterEq3_eq_zero_iff hR.ne' hsk (sub_ofReal_ne_zero hsig _)
      (add_ofReal_ne_zero hsig _)).mpr hP4)

/-- Spectral modulus bound `‖Σ‖² < R₀² cos² k` for any non-real root `Σ` of `P₄(Σ) = 0`. -/
theorem norm_sq_lt_r0_sq_cos_sq_of_quartic_root {ρ₁ ρ₂ k₀ k : ℝ} {sig : ℂ}
    (hR : 0 < idmR0 ρ₁ ρ₂) (hρ : 0 < ρ₁ ^ 2 + ρ₂ ^ 2) (hc0 : Real.cos k₀ ≠ 0)
    (hsk : Real.sin k ≠ 0) (hsig : sig.im ≠ 0) (hP4 : idmQuarticPoly ρ₁ ρ₂ k₀ k sig = 0) :
    ‖sig‖ ^ 2 < idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k ^ 2 := by
  have hgam := one_lt_idmCounterGammaS hR hρ hc0 hsk hsig hP4
  rw [idmCounterGammaS_apply, lt_add_iff_pos_right] at hgam
  have hmul : 0 < Real.sin k ^ 2 * (idmR0 ρ₁ ρ₂ ^ 2 * Real.cos k ^ 2 - ‖sig‖ ^ 2) :=
    (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hsig)).mp hgam
  linarith [(mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hsk)).mp hmul]

end Papers.arxiv_2606_05123

end
