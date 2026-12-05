module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Roberto Ricci, Tommaso
   Severati, "Umbral methods, function factorisation and generalisation of the Fourier transform
   method", arXiv:2606.05213 (v1), https://arxiv.org/abs/2606.05213. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import PaperLib.Analysis.SpecialFunctions.Dawson
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Core Definitions for Umbral Function Factorization (`arXiv:2606.05213v1`)

This module defines the umbral operators, Gaussian trigonometric functions, higher-order cyclic
Mittag--Leffler components, Mittag--Leffler Fourier transforms, and Mellin--Barnes jump kernels
and pairings studied in Dattoli, Ricci, and Severati (`arXiv:2606.05213v1`), built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

It also establishes the fundamental half-order Mittag--Leffler closed form
`E_{1/2, 1}(z) = exp(z^2) * erfc(-z)` and the connection between `Real.erfi` and Dawson's integral.
-/

namespace Papers.arxiv_2606_05213

public section

open Complex MeasureTheory Set
open scoped Real

/-! ### Imaginary Error Function and Dawson Connection -/

/-- Connection between `Real.erfi` and Dawson's integral `Real.dawson`. -/
theorem exp_neg_sq_mul_realErfi_eq_dawson (x : ℝ) :
    Real.exp (-x ^ 2) * Real.erfi x = (2 / Real.sqrt Real.pi) * Real.dawson x := by
  rw [Real.erfi_def, Real.dawson_def]
  ring

/-! ### Umbral Vacuum Actions and Gaussian Trigonometric Functions -/

/-- The umbral vacuum evaluation `ĉ^α φ₀ = 1 / Γ(1 + α)` (Section 1, Eq. (1)). -/
noncomputable def umbralC (α : ℂ) : ℂ :=
  (Complex.Gamma (1 + α))⁻¹

theorem umbralC_def (α : ℂ) : umbralC α = (Complex.Gamma (1 + α))⁻¹ := by
  rfl

/-- The exponential-type umbral vacuum evaluation `d̂^r φ₀ = r! / Γ(r/2 + 1)` (Section 3). -/
noncomputable def umbralD (r : ℕ) : ℂ :=
  (r.factorial : ℂ) / Complex.Gamma ((r : ℂ) / 2 + 1)

theorem umbralD_def (r : ℕ) :
    umbralD r = (r.factorial : ℂ) / Complex.Gamma ((r : ℂ) / 2 + 1) := by
  rfl

/-- The Gaussian exponential `e_g(z) = E_{1/2, 1}(i z)` (Section 1, Eq. (3)). -/
noncomputable def gaussianExp (z : ℂ) : ℂ :=
  Complex.mittagLeffler (1 / 2) 1 (Complex.I * z)

theorem gaussianExp_def (z : ℂ) :
    gaussianExp z = Complex.mittagLeffler (1 / 2) 1 (Complex.I * z) := by
  rfl

/-- The Gaussian cosine `C_g(z) = exp(-z^2)` (Section 1, Eqs. (1), (5)). -/
noncomputable def gaussianCos (z : ℂ) : ℂ :=
  Complex.exp (-z ^ 2)

theorem gaussianCos_def (z : ℂ) : gaussianCos z = Complex.exp (-z ^ 2) := by
  rfl

/-- The Gaussian sine `S_g(z) = exp(-z^2) * erfi(z)` (Section 1, Eq. (4)). -/
noncomputable def gaussianSin (z : ℂ) : ℂ :=
  Complex.exp (-z ^ 2) * Complex.erfi z

theorem gaussianSin_def (z : ℂ) : gaussianSin z = Complex.exp (-z ^ 2) * Complex.erfi z := by
  rfl

/-- Real-valued Gaussian cosine `C_g(x) = exp(-x^2)`. -/
noncomputable def realGaussianCos (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2)

theorem realGaussianCos_def (x : ℝ) : realGaussianCos x = Real.exp (-x ^ 2) := by
  rfl

/-- Real-valued Gaussian sine `S_g(x) = exp(-x^2) * Real.erfi(x) = (2/√π) dawson(x)`. -/
noncomputable def realGaussianSin (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2) * Real.erfi x

theorem realGaussianSin_def (x : ℝ) :
    realGaussianSin x = Real.exp (-x ^ 2) * Real.erfi x := by
  rfl

theorem gaussianCos_ofReal (x : ℝ) :
    gaussianCos (x : ℂ) = (realGaussianCos x : ℂ) := by
  simp [gaussianCos_def, realGaussianCos_def, Complex.ofReal_exp]

theorem gaussianSin_ofReal (x : ℝ) :
    gaussianSin (x : ℂ) = (realGaussianSin x : ℂ) := by
  simp [gaussianSin_def, realGaussianSin_def, Complex.erfi_ofReal, Complex.ofReal_exp]

/-! ### Roots of Unity and Higher-Order Cyclic Functions -/

/-- The primitive `n`-th root of unity `ω_n = exp(2πi / n)`. -/
noncomputable def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

theorem rootOfUnity_def (n : ℕ) :
    rootOfUnity n = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) := by
  rfl

/-- The primitive cube root of unity `ω = exp(2πi / 3)` (Section 2). -/
noncomputable def cubicRoot : ℂ :=
  rootOfUnity 3

theorem cubicRoot_def : cubicRoot = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := by
  change rootOfUnity 3 = _
  rw [rootOfUnity_def]
  norm_num

/-- The classical third-order trigonometric functions `C_0^3, C_1^3, C_2^3` (Section 2). -/
noncomputable def thirdOrderTrig (j : Fin 3) (z : ℂ) : ℂ :=
  (1 / 3 : ℂ) *
    (Complex.exp z + cubicRoot ^ (j : ℕ) * Complex.exp (cubicRoot * z) +
      cubicRoot ^ (2 * (j : ℕ)) * Complex.exp (cubicRoot ^ 2 * z))

theorem thirdOrderTrig_def (j : Fin 3) (z : ℂ) :
    thirdOrderTrig j z =
      (1 / 3 : ℂ) *
        (Complex.exp z + cubicRoot ^ (j : ℕ) * Complex.exp (cubicRoot * z) +
          cubicRoot ^ (2 * (j : ℕ)) * Complex.exp (cubicRoot ^ 2 * z)) := by
  rfl

/-- The `n`-fold cyclic exponential `I_n(η) = E_{1/n, 1}(η)` (Section 4). -/
noncomputable def cyclicExp (n : ℕ) (η : ℂ) : ℂ :=
  Complex.mittagLeffler (1 / (n : ℂ)) 1 η

theorem cyclicExp_def (n : ℕ) (η : ℂ) :
    cyclicExp n η = Complex.mittagLeffler (1 / (n : ℂ)) 1 η := by
  rfl

/-- The `(n, r)` cyclic component `I_{n, r}(η) = η^r * E_{1, 1 + r/n}(η^n)` (Section 4.4). -/
noncomputable def cyclicComp (n r : ℕ) (η : ℂ) : ℂ :=
  η ^ r * Complex.mittagLeffler 1 (1 + (r : ℂ) / (n : ℂ)) (η ^ n)

theorem cyclicComp_def (n r : ℕ) (η : ℂ) :
    cyclicComp n r η = η ^ r * Complex.mittagLeffler 1 (1 + (r : ℂ) / (n : ℂ)) (η ^ n) := by
  rfl

/-- The cubic Gaussian trigonometric components `C_j^{g_3}` (Section 2). -/
noncomputable def cubicGaussianComp (j : Fin 3) (z : ℂ) : ℂ :=
  (1 / 3 : ℂ) * ∑ k : Fin 3,
    cubicRoot ^ (3 - ((j : ℕ) * (k : ℕ)) % 3) *
      Complex.mittagLeffler (1 / 3) 1 (-(cubicRoot ^ (k : ℕ) * z))

theorem cubicGaussianComp_def (j : Fin 3) (z : ℂ) :
    cubicGaussianComp j z =
      (1 / 3 : ℂ) * ∑ k : Fin 3,
        cubicRoot ^ (3 - ((j : ℕ) * (k : ℕ)) % 3) *
          Complex.mittagLeffler (1 / 3) 1 (-(cubicRoot ^ (k : ℕ) * z)) := by
  rfl

/-- The quartic circular component `c^{g_4}(z) = (E_{1/4,1}(iz) + E_{1/4,1}(-iz)) / 2`. -/
noncomputable def quarticGaussianCos (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (Complex.mittagLeffler (1 / 4) 1 (Complex.I * z) +
      Complex.mittagLeffler (1 / 4) 1 (-Complex.I * z))

theorem quarticGaussianCos_def (z : ℂ) :
    quarticGaussianCos z =
      (1 / 2 : ℂ) *
        (Complex.mittagLeffler (1 / 4) 1 (Complex.I * z) +
          Complex.mittagLeffler (1 / 4) 1 (-Complex.I * z)) := by
  rfl

/-- The quartic hyperbolic component `ch^{g_4}(z) = (E_{1/4,1}(z) + E_{1/4,1}(-z)) / 2`. -/
noncomputable def quarticGaussianCosh (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (Complex.mittagLeffler (1 / 4) 1 z + Complex.mittagLeffler (1 / 4) 1 (-z))

theorem quarticGaussianCosh_def (z : ℂ) :
    quarticGaussianCosh z =
      (1 / 2 : ℂ) *
        (Complex.mittagLeffler (1 / 4) 1 z + Complex.mittagLeffler (1 / 4) 1 (-z)) := by
  rfl

/-! ### Mittag--Leffler Fourier Transforms and Mellin--Barnes Pairings -/

/-- The ordinary Fourier transform with the paper's convention
`∫_{-∞}^{∞} f(x) exp(-i ξ x) dx` (Sections 3 and 4.4). -/
noncomputable def ordinaryFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))

theorem ordinaryFourier_def (f : ℝ → ℂ) (ξ : ℝ) :
    ordinaryFourier f ξ = ∫ x : ℝ, f x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  rfl

/-- The Mittag--Leffler Fourier transform `ℱ_{1/n}[f](k) = ∫ f(x) E_{1/n,1}(ikx) dx`
(Section 3). -/
noncomputable def mlFourierTransform (n : ℕ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.mittagLeffler (1 / (n : ℂ)) 1 (Complex.I * (k : ℂ) * (x : ℂ))

theorem mlFourierTransform_def (n : ℕ) (f : ℝ → ℂ) (k : ℝ) :
    mlFourierTransform n f k =
      ∫ x : ℝ, f x * Complex.mittagLeffler (1 / (n : ℂ)) 1 (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

/-- The negative-frequency Mittag--Leffler Fourier transform
`∫ f(x) E_{1/n,1}(-ikx) dx` (Section 4.4). -/
noncomputable def mlFourierTransformNeg (n : ℕ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.mittagLeffler (1 / (n : ℂ)) 1 (-Complex.I * (k : ℂ) * (x : ℂ))

theorem mlFourierTransformNeg_def (n : ℕ) (f : ℝ → ℂ) (k : ℝ) :
    mlFourierTransformNeg n f k =
      ∫ x : ℝ, f x * Complex.mittagLeffler (1 / (n : ℂ)) 1 (-Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

/-- The exponential Borel jump kernel `J_exp(t; η) = (-η)^t Γ(-t)` (Section 4.1). -/
noncomputable def jumpKernelExp (t η : ℂ) : ℂ :=
  (-η) ^ t * Complex.Gamma (-t)

theorem jumpKernelExp_def (t η : ℂ) :
    jumpKernelExp t η = (-η) ^ t * Complex.Gamma (-t) := by
  rfl

/-- The rational Borel jump kernel `J_rat(t; η) = -(-η)^t π / sin(π t)` (Section 4.1). -/
noncomputable def jumpKernelRat (t η : ℂ) : ℂ :=
  -(-η) ^ t * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)

theorem jumpKernelRat_def (t η : ℂ) :
    jumpKernelRat t η = -(-η) ^ t * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t) := by
  rfl

/-- The vertical Mellin--Barnes pairing
`(2πi)⁻¹ ∫_{c - i∞}^{c + i∞} J(t) φ(t) dt` (Section 4.1). -/
noncomputable def mellinBarnesPairing (c : ℝ) (J φ : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ y : ℝ, J ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I) * Complex.I

theorem mellinBarnesPairing_def (c : ℝ) (J φ : ℂ → ℂ) :
    mellinBarnesPairing c J φ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ y : ℝ,
          J ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I) * Complex.I := by
  rfl

theorem mellinBarnesPairing_eq_inv_two_pi (c : ℝ) (J φ : ℂ → ℂ) :
    mellinBarnesPairing c J φ =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, J ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I) := by
  rw [mellinBarnesPairing_def, MeasureTheory.integral_mul_const]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- The spectral umbral Fourier transform
`𝔉_n[f](k) = ⟨ℱ[f](k e^u), Γ(1 + t) / Γ(1 + t / n)⟩` along vertical abscissa `c`
(Section 4.4). -/
noncomputable def spectralFourierTransform (c : ℝ) (n : ℕ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  mellinBarnesPairing c
    (fun t ↦ mellin (fun z : ℝ ↦ ordinaryFourier f (k * z)) (-t))
    (fun t ↦ Complex.Gamma (1 + t) / Complex.Gamma (1 + t / (n : ℂ)))

theorem spectralFourierTransform_def (c : ℝ) (n : ℕ) (f : ℝ → ℂ) (k : ℝ) :
    spectralFourierTransform c n f k =
      mellinBarnesPairing c
        (fun t ↦ mellin (fun z : ℝ ↦ ordinaryFourier f (k * z)) (-t))
        (fun t ↦ Complex.Gamma (1 + t) / Complex.Gamma (1 + t / (n : ℂ))) := by
  rfl

/-! ### Half-Order Mittag--Leffler Identity `E_{1/2, 1}(z) = exp(z^2) erfc(-z)` -/

private lemma half_re_pos : (0 : ℝ) < ((1 / 2 : ℂ)).re := by
  norm_num

private lemma summable_mittagLeffler_half (z : ℂ) :
    Summable fun n : ℕ ↦ z ^ n / Complex.Gamma ((1 / 2 : ℂ) * n + 1) :=
  (Complex.hasSum_mittagLeffler half_re_pos 1 z).summable

private lemma hasSum_even_part_half (z : ℂ) :
    HasSum (fun q : ℕ ↦ z ^ (2 * q) / Complex.Gamma ((1 / 2 : ℂ) * (2 * q : ℕ) + 1))
      (Complex.exp (z ^ 2)) := by
  have hterm : (fun q : ℕ ↦ z ^ (2 * q) / Complex.Gamma ((1 / 2 : ℂ) * (2 * q : ℕ) + 1)) =
      fun q : ℕ ↦ (z ^ 2) ^ q / (q.factorial : ℂ) := by
    ext q
    rw [pow_mul]
    congr 1
    have harg : (1 / 2 : ℂ) * (2 * q : ℕ) + 1 = (q : ℂ) + 1 := by
      push_cast; ring
    rw [harg, Complex.Gamma_nat_eq_factorial]
  rw [hterm, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (z ^ 2)

private lemma odd_part_hasSum (z : ℂ) :
    HasSum (fun q : ℕ ↦ z ^ (2 * q + 1) / Complex.Gamma ((q : ℂ) + 3 / 2))
      (Complex.mittagLeffler (1 / 2) 1 z - Complex.exp (z ^ 2)) := by
  let f : ℕ → ℂ := fun n ↦ z ^ n / Complex.Gamma ((1 / 2 : ℂ) * n + 1)
  have hfull : HasSum f (Complex.mittagLeffler (1 / 2) 1 z) :=
    Complex.hasSum_mittagLeffler half_re_pos 1 z
  have heven : HasSum (fun q : ℕ ↦ f (2 * q)) (Complex.exp (z ^ 2)) :=
    hasSum_even_part_half z
  have hinj : Function.Injective (fun q : ℕ ↦ 2 * q + 1) := fun a b h ↦ by dsimp at h; omega
  have hodd_sum : Summable (fun q : ℕ ↦ f (2 * q + 1)) :=
    hfull.summable.comp_injective hinj
  have hsplit : HasSum f (Complex.exp (z ^ 2) + ∑' q : ℕ, f (2 * q + 1)) :=
    heven.even_add_odd hodd_sum.hasSum
  have hEq : Complex.exp (z ^ 2) + ∑' q : ℕ, f (2 * q + 1) =
      Complex.mittagLeffler (1 / 2) 1 z :=
    hsplit.unique hfull
  have harg : (fun q : ℕ ↦ f (2 * q + 1)) =
      fun q : ℕ ↦ z ^ (2 * q + 1) / Complex.Gamma ((q : ℂ) + 3 / 2) := by
    ext q
    dsimp only [f]
    congr 2
    push_cast
    ring
  rw [← harg, ← eq_sub_of_add_eq' hEq]
  exact hodd_sum.hasSum

private lemma hasDerivAt_odd_part (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.mittagLeffler (1 / 2) 1 w - Complex.exp (w ^ 2))
      ((2 / Real.sqrt Real.pi : ℂ) +
        2 * z * (Complex.mittagLeffler (1 / 2) 1 z - Complex.exp (z ^ 2))) z := by
  let g : ℂ → ℂ := fun w ↦ Complex.mittagLeffler (1 / 2) 1 w - Complex.exp (w ^ 2)
  have hterm_deriv : ∀ q : ℕ, ∀ w : ℂ,
      HasDerivAt (fun u : ℂ ↦ u ^ (2 * q + 1) / Complex.Gamma ((q : ℂ) + 3 / 2))
        (((2 * q + 1 : ℕ) : ℂ) * w ^ (2 * q) / Complex.Gamma ((q : ℂ) + 3 / 2)) w := by
    intro q w
    have := (hasDerivAt_pow (2 * q + 1) w).div_const (Complex.Gamma ((q : ℂ) + 3 / 2))
    simpa [Nat.add_sub_cancel] using this
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hbound : Summable fun q : ℕ ↦
      ((2 * q + 1 : ℕ) : ℝ) * R ^ (2 * q) / ‖Complex.Gamma ((q : ℂ) + 3 / 2)‖ := by
    have hML : Summable fun n : ℕ ↦
        (2 * R) ^ n / ‖Complex.Gamma ((1 / 2 : ℂ) * n + 1)‖ :=
      Complex.summable_pow_div_norm_Gamma half_re_pos 1 (by positivity)
    have hinj : Function.Injective (fun q : ℕ ↦ 2 * q + 1) := fun a b h ↦ by dsimp at h; omega
    have hsub : Summable fun q : ℕ ↦
        (2 * R) ^ (2 * q + 1) / ‖Complex.Gamma ((1 / 2 : ℂ) * (2 * q + 1 : ℕ) + 1)‖ :=
      hML.comp_injective hinj
    refine Summable.of_nonneg_of_le (fun q ↦ by positivity) ?_ (hsub.mul_left (1 / R))
    intro q
    have harg : (1 / 2 : ℂ) * (2 * q + 1 : ℕ) + 1 = (q : ℂ) + 3 / 2 := by
      push_cast; ring
    rw [harg]
    have h2 : ((2 * q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * q + 1) := by
      have : 2 * q + 1 ≤ 2 ^ (2 * q + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have hpow : (2 * R) ^ (2 * q + 1) = (2 : ℝ) ^ (2 * q + 1) * R ^ (2 * q) * R := by
      rw [mul_pow, pow_succ (R : ℝ) (2 * q), mul_assoc]
    rw [hpow]
    have h1 : 1 / R * ((2 : ℝ) ^ (2 * q + 1) * R ^ (2 * q) * R /
        ‖Complex.Gamma ((q : ℂ) + 3 / 2)‖) =
        (2 : ℝ) ^ (2 * q + 1) * R ^ (2 * q) / ‖Complex.Gamma ((q : ℂ) + 3 / 2)‖ := by
      field_simp [hR.ne']
    rw [h1]
    gcongr
  have hderiv_sum : HasDerivAt (fun w : ℂ ↦ ∑' q : ℕ, w ^ (2 * q + 1) /
      Complex.Gamma ((q : ℂ) + 3 / 2))
      (∑' q : ℕ, ((2 * q + 1 : ℕ) : ℂ) * z ^ (2 * q) / Complex.Gamma ((q : ℂ) + 3 / 2)) z := by
    refine hasDerivAt_tsum_of_isPreconnected (y₀ := (0 : ℂ)) hbound Metric.isOpen_ball
      (convex_ball 0 R).isPreconnected (fun q w _ ↦ hterm_deriv q w) ?_
      (by simp [hR]) (odd_part_hasSum 0).summable (by simp [R])
    intro q w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have hwle : ‖w‖ ≤ R := hw.le
    gcongr
  have hfeq : (fun w : ℂ ↦ ∑' q : ℕ, w ^ (2 * q + 1) / Complex.Gamma ((q : ℂ) + 3 / 2)) = g := by
    ext w
    exact (odd_part_hasSum w).tsum_eq
  rw [hfeq] at hderiv_sum
  convert hderiv_sum using 1
  have hGamma_shift : ∀ q : ℕ,
      ((2 * (q + 1) + 1 : ℕ) : ℂ) * z ^ (2 * (q + 1)) /
          Complex.Gamma (((q + 1 : ℕ) : ℂ) + 3 / 2) =
        2 * z * (z ^ (2 * q + 1) / Complex.Gamma ((q : ℂ) + 3 / 2)) := by
    intro q
    have hne : ((q : ℂ) + 3 / 2) ≠ 0 := by
      intro h0
      have hre : (0 : ℝ) < ((q : ℂ) + 3 / 2).re := by
        simp only [add_re, natCast_re, div_ofNat_re, re_ofNat]; positivity
      rw [h0] at hre
      simp at hre
    have hG : Complex.Gamma (((q + 1 : ℕ) : ℂ) + 3 / 2) =
        ((q : ℂ) + 3 / 2) * Complex.Gamma ((q : ℂ) + 3 / 2) := by
      have : (((q + 1 : ℕ) : ℂ) + 3 / 2) = ((q : ℂ) + 3 / 2) + 1 := by push_cast; ring
      rw [this, Complex.Gamma_add_one _ hne]
    have h2q : ((2 * (q + 1) + 1 : ℕ) : ℂ) = 2 * ((q : ℂ) + 3 / 2) := by
      push_cast; ring
    have hpow : z ^ (2 * (q + 1)) = z * z ^ (2 * q + 1) := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, pow_succ']
    rw [h2q, hG, hpow]
    calc 2 * ((q : ℂ) + 3 / 2) * (z * z ^ (2 * q + 1)) /
          (((q : ℂ) + 3 / 2) * Complex.Gamma ((q : ℂ) + 3 / 2))
        = ((q : ℂ) + 3 / 2) * (2 * z * z ^ (2 * q + 1)) /
          (((q : ℂ) + 3 / 2) * Complex.Gamma ((q : ℂ) + 3 / 2)) := by ring
      _ = (2 * z * z ^ (2 * q + 1)) / Complex.Gamma ((q : ℂ) + 3 / 2) :=
          mul_div_mul_left _ _ hne
      _ = 2 * z * (z ^ (2 * q + 1) / Complex.Gamma ((q : ℂ) + 3 / 2)) := by ring
  have hs_deriv : Summable (fun q : ℕ ↦ ((2 * q + 1 : ℕ) : ℂ) * z ^ (2 * q) /
      Complex.Gamma ((q : ℂ) + 3 / 2)) := by
    refine Summable.of_norm_bounded (g := fun q : ℕ ↦
      ((2 * q + 1 : ℕ) : ℝ) * R ^ (2 * q) / ‖Complex.Gamma ((q : ℂ) + 3 / 2)‖) hbound ?_
    intro q
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
    linarith [norm_nonneg z]
  rw [hs_deriv.tsum_eq_zero_add]
  simp_rw [hGamma_shift]
  rw [tsum_mul_left, (odd_part_hasSum z).tsum_eq]
  have hG32 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    have h1 : Complex.Gamma ((1 / 2 : ℂ) + 1) = (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) :=
      Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    have hpi : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      norm_num
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, h1, Complex.Gamma_one_half_eq, hpi]
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, pow_zero, mul_one, hG32]
  have hsq : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]

/-- Closed-form identity `E_{1/2, 1}(z) = exp(z^2) * erfc(-z)` for all `z ∈ ℂ`
(Section 1, Eq. (7); Section 4.2). -/
theorem mittagLeffler_half_one_eq_exp_mul_erfc (z : ℂ) :
    Complex.mittagLeffler (1 / 2) 1 z = Complex.exp (z ^ 2) * Complex.erfc (-z) := by
  let g : ℂ → ℂ := fun w ↦ Complex.mittagLeffler (1 / 2) 1 w - Complex.exp (w ^ 2)
  let h : ℂ → ℂ := fun w ↦ Complex.exp (w ^ 2) * Complex.erf w
  have hg : ∀ w : ℂ, HasDerivAt (fun u ↦ Complex.exp (-u ^ 2) * (g u - h u)) 0 w := by
    intro w
    have hge : HasDerivAt (fun u ↦ Complex.exp (-u ^ 2))
        (Complex.exp (-w ^ 2) * (-2 * w)) w := by
      have hp : HasDerivAt (fun u : ℂ ↦ -(u ^ 2)) (-2 * w) w := by
        have h1 := (hasDerivAt_pow 2 w).neg
        convert h1 using 1
        simp [neg_mul]
      simpa using hp.cexp
    have hh : HasDerivAt h
        ((2 / Real.sqrt Real.pi : ℂ) + 2 * w * h w) w := by
      have he : HasDerivAt (fun u : ℂ ↦ Complex.exp (u ^ 2))
          (Complex.exp (w ^ 2) * (2 * w)) w := by
        simpa using (hasDerivAt_pow 2 w).cexp
      have hm := he.mul (Complex.hasDerivAt_erf w)
      have hfun : ((fun u : ℂ ↦ Complex.exp (u ^ 2)) * Complex.erf) = h := rfl
      rw [hfun] at hm
      convert hm using 1
      have hcancel : Complex.exp (w ^ 2) * Complex.exp (-w ^ 2) = 1 := by
        rw [← Complex.exp_add]; simp
      dsimp only [h]
      calc (2 / (Real.sqrt Real.pi : ℂ)) + 2 * w * (Complex.exp (w ^ 2) * Complex.erf w)
          = (2 / (Real.sqrt Real.pi : ℂ)) * (Complex.exp (w ^ 2) * Complex.exp (-w ^ 2)) +
              2 * w * (Complex.exp (w ^ 2) * Complex.erf w) := by rw [hcancel, mul_one]
        _ = Complex.exp (w ^ 2) * (2 * w) * Complex.erf w +
              Complex.exp (w ^ 2) * ((2 / (Real.sqrt Real.pi : ℂ)) * Complex.exp (-w ^ 2)) := by
            ring
    have hsub : HasDerivAt (fun u ↦ g u - h u) (2 * w * (g w - h w)) w := by
      have hs := (hasDerivAt_odd_part w).sub hh
      convert hs using 1
      dsimp only [g, h]
      ring
    have hprod := hge.mul hsub
    convert hprod using 1
    ring
  have hconst : ∀ w : ℂ,
      Complex.exp (-w ^ 2) * (g w - h w) = Complex.exp (-(0 : ℂ) ^ 2) * (g 0 - h 0) :=
    fun w ↦ is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt)
      (fun u ↦ (hg u).deriv) w 0
  have hz := hconst z
  have h0 : g 0 - h 0 = 0 := by
    simp [g, h, Complex.mittagLeffler_zero, Complex.erf_zero]
  rw [h0, mul_zero] at hz
  have hgh : g z = h z := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _))
  have hML : Complex.mittagLeffler (1 / 2) 1 z = Complex.exp (z ^ 2) + h z :=
    eq_add_of_sub_eq' hgh
  rw [hML, Complex.erfc_def, Complex.erf_neg]
  dsimp only [h]
  ring

/-- Real-valued closed form `E_{1/2, 1}(x) = exp(x^2) * erfc(-x)` for all `x ∈ ℝ`. -/
theorem real_mittagLeffler_half_one_eq_exp_mul_erfc (x : ℝ) :
    Real.mittagLeffler (1 / 2) 1 x = Real.exp (x ^ 2) * TauCeti.Real.erfc (-x) := by
  have h := mittagLeffler_half_one_eq_exp_mul_erfc (x : ℂ)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mittagLeffler, ← Complex.ofReal_neg,
    Complex.erfc_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Decomposition `e_g(z) = C_g(z) + i S_g(z)` of the Gaussian exponential. -/
theorem gaussianExp_eq_cos_add_I_sin (z : ℂ) :
    gaussianExp z = gaussianCos z + Complex.I * gaussianSin z := by
  rw [gaussianExp_def, mittagLeffler_half_one_eq_exp_mul_erfc, gaussianCos_def, gaussianSin_def,
    Complex.erfi_def, Complex.erfc_def, Complex.erf_neg]
  have hsq : (Complex.I * z) ^ 2 = -z ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hsq]
  ring_nf
  simp [Complex.I_sq]

end

end Papers.arxiv_2606_05213
