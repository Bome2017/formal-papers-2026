module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13539.Foundations
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Step 3: Scalar Rescaling for Strip-Holomorphic Multipliers (`arXiv:2608.13539`)

Formalization of Section 3.3 ("Step 3: Replace `F^♭` with `F`") of *HRT counterexamples with
exponential tails* (`arXiv:2608.13539`):

* `isDiophantinePair_double_snd`: if `(α, β)` is Diophantine, then `(α, 2β)` is Diophantine.
* `norm_one_sub_cexp_neg_two_pi_I_ge` and `diophantine_norm_one_sub_cexp_ge`: chord-to-arc
  small-divisor lower bounds for `‖1 - exp (-2π i (k · τ))‖`.
* `fourierCoeff2D`, `exists_bound_norm_fourierCoeff2D`, and
  `hasSum_fourierCoeff2D_of_differentiableOn`: exponential decay of Fourier coefficients and
  Fourier series expansion on `Ω_{ρ'}` for `ℤ²`-periodic strip-holomorphic functions.
* `exists_scalar_holo_eq`: existence of a nowhere-zero strip-holomorphic `ℤ²`-periodic scalar
  function `h` and `c ≠ 0` solving `q(z) h(z - τ) = c h(z)`.

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`, Section 3.3):
* Line 882 (`τ = (α, 2β)` Diophantine): `isDiophantinePair_double_snd`.
* Lines 922–925 (small-divisor lower bound): `norm_one_sub_cexp_neg_two_pi_I_ge`,
  `diophantine_norm_one_sub_cexp_ge`.
* `\label{lem:scalar}`: `exists_scalar_holo_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2608_13539

/-! ### Diophantine Preservation and Small-Divisor Chord Estimates -/

/-- Doubling the second coordinate preserves the Diophantine property: if `(α, β)` is
Diophantine, then so is `(α, 2 * β)`. -/
theorem isDiophantinePair_double_snd {α β : ℝ} (h : IsDiophantinePair (α, β)) :
    IsDiophantinePair (α, 2 * β) := by
  rcases isDiophantinePair_iff.mp h with ⟨C, hC, s, hs, hbd⟩
  rw [isDiophantinePair_iff]
  refine ⟨C * (2 : ℝ) ^ (-s), by positivity, s, hs, fun m n ℓ hmn ↦ ?_⟩
  have hmn2 : (m, 2 * n) ≠ (0, 0) := by
    intro h0
    apply hmn
    have hfst : m = 0 := congrArg Prod.fst h0
    have hsnd : 2 * n = 0 := congrArg Prod.snd h0
    exact Prod.ext hfst (by omega)
  have hweight_pos : 0 < 1 + |(m : ℝ)| + |((2 * n : ℤ) : ℝ)| := by positivity
  have hweight_le : 1 + |(m : ℝ)| + |((2 * n : ℤ) : ℝ)| ≤
      2 * (1 + |(m : ℝ)| + |(n : ℝ)|) := by
    push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (m : ℝ)]
  have hrpow : (2 : ℝ) ^ (-s) * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-s) ≤
      (1 + |(m : ℝ)| + |((2 * n : ℤ) : ℝ)|) ^ (-s) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hweight_pos hweight_le (by linarith)
  calc C * (2 : ℝ) ^ (-s) * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-s)
      = C * ((2 : ℝ) ^ (-s) * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-s)) := by ring
    _ ≤ C * (1 + |(m : ℝ)| + |((2 * n : ℤ) : ℝ)|) ^ (-s) :=
        mul_le_mul_of_nonneg_left hrpow hC.le
    _ ≤ |(m : ℝ) * α + ((2 * n : ℤ) : ℝ) * β - (ℓ : ℝ)| := hbd m (2 * n) ℓ hmn2
    _ = |(m : ℝ) * α + (n : ℝ) * (2 * β) - (ℓ : ℝ)| := by push_cast; ring_nf

/-- Small-divisor chord-to-arc estimate: when `|θ - ℓ| ≤ 1 / 2`, we have
`4 * |θ - ℓ| ≤ ‖1 - exp (-2π i θ)‖`. -/
theorem norm_one_sub_cexp_neg_two_pi_I_ge {θ : ℝ} {ℓ : ℤ} (h : |θ - ℓ| ≤ 1 / 2) :
    4 * |θ - ℓ| ≤ ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))‖ := by
  let x : ℝ := θ - ℓ
  have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * ((-2 * Real.pi * x : ℝ) : ℂ)) := by
    have hsplit : -(2 * Real.pi * Complex.I * (θ : ℂ)) =
        Complex.I * ((-2 * Real.pi * x : ℝ) : ℂ) + ((-ℓ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [x]
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [norm_sub_rev, hexp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have harg : -2 * Real.pi * x / 2 = -(Real.pi * x) := by ring
  rw [harg, Real.sin_neg, abs_neg]
  have hpi : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    change Real.pi * |θ - ℓ| ≤ Real.pi / 2
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hpi
  have hsimp : 2 / Real.pi * |Real.pi * x| = 2 * |x| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_pos.ne']
  linarith

/-- Lower bound for `‖1 - exp (-2π i (k · τ))‖` when `τ` is Diophantine. -/
theorem diophantine_norm_one_sub_cexp_ge {τ : ℝ × ℝ} (hτ : IsDiophantinePair τ) :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℝ, 0 < s ∧ ∀ k : ℤ × ℤ, k ≠ (0, 0) →
      C * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-s) ≤
        ‖1 - Complex.exp (-(2 * Real.pi * Complex.I *
          ((k.1 : ℂ) * (τ.1 : ℂ) + (k.2 : ℂ) * (τ.2 : ℂ))))‖ := by
  rcases isDiophantinePair_iff.mp hτ with ⟨C, hC, s, hs, hbd⟩
  refine ⟨4 * C, by positivity, s, hs, fun k hk ↦ ?_⟩
  let θ : ℝ := (k.1 : ℝ) * τ.1 + (k.2 : ℝ) * τ.2
  let ℓ : ℤ := round θ
  have hround : |θ - ℓ| ≤ 1 / 2 := abs_sub_round θ
  have hchord := norm_one_sub_cexp_neg_two_pi_I_ge hround
  have hcast : ((θ : ℝ) : ℂ) = (k.1 : ℂ) * (τ.1 : ℂ) + (k.2 : ℂ) * (τ.2 : ℂ) := by
    dsimp [θ]
    push_cast
    rfl
  rw [← hcast]
  have hdioph := hbd k.1 k.2 ℓ hk
  calc 4 * C * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-s)
      = 4 * (C * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-s)) := by ring
    _ ≤ 4 * |θ - ℓ| := mul_le_mul_of_nonneg_left hdioph (by norm_num)
    _ ≤ ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ)))‖ := hchord

/-- For a Diophantine pair `τ` and any nonzero `k ∈ ℤ × ℤ`, `1 - exp (-2π i (k · τ)) ≠ 0`. -/
theorem one_sub_cexp_neg_two_pi_I_ne_zero {τ : ℝ × ℝ} (hτ : IsDiophantinePair τ)
    {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    1 - Complex.exp (-(2 * Real.pi * Complex.I *
      ((k.1 : ℂ) * (τ.1 : ℂ) + (k.2 : ℂ) * (τ.2 : ℂ)))) ≠ 0 := by
  obtain ⟨C, hC, s, _, hbd⟩ := diophantine_norm_one_sub_cexp_ge hτ
  have hpos : 0 < C * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-s) := by positivity
  exact norm_pos_iff.mp (hpos.trans_le (hbd k hk))

/-! ### 2D Fourier Coefficients and Exponential Decay on Complex Strips -/

private def ofPairC (z₀ z₁ : ℂ) : Fin 2 → ℂ := fun i ↦ if i = 0 then z₀ else z₁

private lemma ofPairC_zero (z₀ z₁ : ℂ) : ofPairC z₀ z₁ 0 = z₀ := rfl

private lemma ofPairC_one (z₀ z₁ : ℂ) : ofPairC z₀ z₁ 1 = z₁ := rfl

private lemma ofPairC_self (z : Fin 2 → ℂ) : ofPairC (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

private lemma ofPairC_mem_omegaStrip_iff {ρ : ℝ} {z₀ z₁ : ℂ} :
    ofPairC z₀ z₁ ∈ omegaStrip ρ ↔ |z₀.im| < ρ ∧ |z₁.im| < ρ :=
  mem_omegaStrip_iff

private lemma ofPairC_add_one_fst (z₀ z₁ : ℂ) :
    ofPairC (z₀ + 1) z₁ = ofPairC z₀ z₁ + Pi.single 0 1 := by
  ext i
  fin_cases i <;> simp [ofPairC]

private lemma ofPairC_add_one_snd (z₀ z₁ : ℂ) :
    ofPairC z₀ (z₁ + 1) = ofPairC z₀ z₁ + Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [ofPairC]

private lemma add_single_zero_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ)
    (c : ℝ) : z + Pi.single 0 (c : ℂ) ∈ omegaStrip ρ := by
  rw [mem_omegaStrip_iff] at hz ⊢
  simpa [Complex.add_im, Complex.ofReal_im] using hz

private lemma add_single_one_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ)
    (c : ℝ) : z + Pi.single 1 (c : ℂ) ∈ omegaStrip ρ := by
  rw [mem_omegaStrip_iff] at hz ⊢
  simpa [Complex.add_im, Complex.ofReal_im] using hz

private lemma periodic_shift_zero_int {ρ : ℝ} {f : (Fin 2 → ℂ) → ℂ}
    (hf1 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 0 1) = f z) :
    ∀ (m : ℤ) {z : Fin 2 → ℂ}, z ∈ omegaStrip ρ → f (z + Pi.single 0 (m : ℂ)) = f z := by
  intro m
  induction m using Int.induction_on with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    have hsplit : z + Pi.single 0 (((m + 1 : ℤ) : ℝ) : ℂ) =
        (z + Pi.single 0 ((m : ℝ) : ℂ)) + Pi.single 0 1 := by
      ext i
      fin_cases i <;> simp [add_assoc]
    have hmem : z + Pi.single 0 ((m : ℝ) : ℂ) ∈ omegaStrip ρ :=
      add_single_zero_mem_omegaStrip hz m
    calc f (z + Pi.single 0 ((m + 1 : ℤ) : ℂ))
        = f (z + Pi.single 0 (((m + 1 : ℤ) : ℝ) : ℂ)) := by norm_cast
      _ = f ((z + Pi.single 0 ((m : ℝ) : ℂ)) + Pi.single 0 1) := by rw [hsplit]
      _ = f (z + Pi.single 0 ((m : ℝ) : ℂ)) := hf1 _ hmem
      _ = f (z + Pi.single 0 (m : ℂ)) := by norm_cast
      _ = f z := ih hz
  | pred m ih =>
    intro z hz
    have hmem : z + Pi.single 0 (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) ∈ omegaStrip ρ :=
      add_single_zero_mem_omegaStrip hz (-(m : ℤ) - 1 : ℤ)
    have hsplit : (z + Pi.single 0 (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ)) + Pi.single 0 1 =
        z + Pi.single 0 ((-(m : ℤ) : ℤ) : ℂ) := by
      ext i
      fin_cases i <;> simp [add_assoc]
    calc f (z + Pi.single 0 ((-(m : ℤ) - 1 : ℤ) : ℂ))
        = f (z + Pi.single 0 (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ)) := by norm_cast
      _ = f ((z + Pi.single 0 (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ)) + Pi.single 0 1) :=
          (hf1 _ hmem).symm
      _ = f (z + Pi.single 0 ((-(m : ℤ) : ℤ) : ℂ)) := by rw [hsplit]
      _ = f z := ih hz

private lemma periodic_shift_one_int {ρ : ℝ} {f : (Fin 2 → ℂ) → ℂ}
    (hf2 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 1 1) = f z) :
    ∀ (n : ℤ) {z : Fin 2 → ℂ}, z ∈ omegaStrip ρ → f (z + Pi.single 1 (n : ℂ)) = f z := by
  intro n
  induction n using Int.induction_on with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hsplit : z + Pi.single 1 (((n + 1 : ℤ) : ℝ) : ℂ) =
        (z + Pi.single 1 ((n : ℝ) : ℂ)) + Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp [add_assoc]
    have hmem : z + Pi.single 1 ((n : ℝ) : ℂ) ∈ omegaStrip ρ :=
      add_single_one_mem_omegaStrip hz n
    calc f (z + Pi.single 1 ((n + 1 : ℤ) : ℂ))
        = f (z + Pi.single 1 (((n + 1 : ℤ) : ℝ) : ℂ)) := by norm_cast
      _ = f ((z + Pi.single 1 ((n : ℝ) : ℂ)) + Pi.single 1 1) := by rw [hsplit]
      _ = f (z + Pi.single 1 ((n : ℝ) : ℂ)) := hf2 _ hmem
      _ = f (z + Pi.single 1 (n : ℂ)) := by norm_cast
      _ = f z := ih hz
  | pred n ih =>
    intro z hz
    have hmem : z + Pi.single 1 (((-(n : ℤ) - 1 : ℤ) : ℝ) : ℂ) ∈ omegaStrip ρ :=
      add_single_one_mem_omegaStrip hz (-(n : ℤ) - 1 : ℤ)
    have hsplit : (z + Pi.single 1 (((-(n : ℤ) - 1 : ℤ) : ℝ) : ℂ)) + Pi.single 1 1 =
        z + Pi.single 1 ((-(n : ℤ) : ℤ) : ℂ) := by
      ext i
      fin_cases i <;> simp [add_assoc]
    calc f (z + Pi.single 1 ((-(n : ℤ) - 1 : ℤ) : ℂ))
        = f (z + Pi.single 1 (((-(n : ℤ) - 1 : ℤ) : ℝ) : ℂ)) := by norm_cast
      _ = f ((z + Pi.single 1 (((-(n : ℤ) - 1 : ℤ) : ℝ) : ℂ)) + Pi.single 1 1) :=
          (hf2 _ hmem).symm
      _ = f (z + Pi.single 1 ((-(n : ℤ) : ℤ) : ℂ)) := by rw [hsplit]
      _ = f z := ih hz

private lemma periodic_shift_pair_int {ρ : ℝ} {f : (Fin 2 → ℂ) → ℂ}
    (hf1 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 0 1) = f z)
    (hf2 : ∀ z ∈ omegaStrip ρ, f (z + Pi.single 1 1) = f z)
    (m n : ℤ) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    f (ofPairC (z 0 + (m : ℂ)) (z 1 + (n : ℂ))) = f z := by
  have hsplit : ofPairC (z 0 + (m : ℂ)) (z 1 + (n : ℂ)) =
      (z + Pi.single 0 (m : ℂ)) + Pi.single 1 (n : ℂ) := by
    ext i
    fin_cases i <;> simp [ofPairC]
  have hmem : z + Pi.single 0 (m : ℂ) ∈ omegaStrip ρ := by
    simpa only [Complex.ofReal_intCast] using add_single_zero_mem_omegaStrip hz m
  rw [hsplit, periodic_shift_one_int hf2 n hmem, periodic_shift_zero_int hf1 m hz]

/-- The `(k₁, k₂)`-th Fourier coefficient of a function `f : (Fin 2 → ℂ) → ℂ` over `[0, 1]²`. -/
def fourierCoeff2D (f : (Fin 2 → ℂ) → ℂ) (k : ℤ × ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    f (fun i : Fin 2 ↦ if i = 0 then (x : ℂ) else (y : ℂ)) *
      Complex.exp (-(2 * Real.pi * Complex.I *
        ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))))

theorem fourierCoeff2D_def (f : (Fin 2 → ℂ) → ℂ) (k : ℤ × ℤ) :
    fourierCoeff2D f k =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        f (fun i : Fin 2 ↦ if i = 0 then (x : ℂ) else (y : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))) := by
  rfl

private lemma exists_bound_on_closedStrip {ρ' η : ℝ} (hη : η < ρ')
    {f : (Fin 2 → ℂ) → ℂ} (hf_cont : ContinuousOn f (omegaStrip ρ'))
    (hf_per1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin 2 → ℂ, |(z 0).im| ≤ η → |(z 1).im| ≤ η → ‖f z‖ ≤ M := by
  let K : Set (Fin 2 → ℂ) :=
    {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc 0 1 ∧ (z 1).re ∈ Set.Icc 0 1 ∧
      |(z 0).im| ≤ η ∧ |(z 1).im| ≤ η}
  have hK_sub : K ⊆ omegaStrip ρ' := fun z hz ↦
    mem_omegaStrip_iff.mpr ⟨hz.2.2.1.trans_lt hη, hz.2.2.2.trans_lt hη⟩
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℂ)]
    refine ⟨max 1 η + 1, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hre : |(z i).re| ≤ 1 := by
      fin_cases i
      · exact abs_le.mpr ⟨by change -1 ≤ (z 0).re; linarith [hz.1.1], hz.1.2⟩
      · exact abs_le.mpr ⟨by change -1 ≤ (z 1).re; linarith [hz.2.1.1], hz.2.1.2⟩
    have him : |(z i).im| ≤ η := by
      fin_cases i
      · exact hz.2.2.1
      · exact hz.2.2.2
    calc ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
      _ ≤ max 1 η + 1 := by linarith [le_max_left 1 η, le_max_right 1 η]
  have hK_closed : IsClosed K := by
    have hre0 : IsClosed {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc 0 1} :=
      isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_apply 0))
    have hre1 : IsClosed {z : Fin 2 → ℂ | (z 1).re ∈ Set.Icc 0 1} :=
      isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_apply 1))
    have him0 : IsClosed {z : Fin 2 → ℂ | |(z 0).im| ≤ η} :=
      isClosed_Iic.preimage (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 0)))
    have him1 : IsClosed {z : Fin 2 → ℂ | |(z 1).im| ≤ η} :=
      isClosed_Iic.preimage (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 1)))
    exact hre0.inter (hre1.inter (him0.inter him1))
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hf_cont.mono hK_sub)
  refine ⟨max M 0, le_max_right M 0, fun z hz0 hz1 ↦ ?_⟩
  let m : ℤ := -⌊(z 0).re⌋
  let n : ℤ := -⌊(z 1).re⌋
  let z' : Fin 2 → ℂ := ofPairC (z 0 + (m : ℂ)) (z 1 + (n : ℂ))
  have hz_mem : z ∈ omegaStrip ρ' := mem_omegaStrip_iff.mpr ⟨hz0.trans_lt hη, hz1.trans_lt hη⟩
  have hz'_mem : z' ∈ K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : (z' 0).re = (z 0).re - ⌊(z 0).re⌋ := by
        simp [z', ofPairC, m, sub_eq_add_neg]
      rw [h0]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
    · have h1 : (z' 1).re = (z 1).re - ⌊(z 1).re⌋ := by
        simp [z', ofPairC, n, sub_eq_add_neg]
      rw [h1]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
    · simpa [z', ofPairC] using hz0
    · simpa [z', ofPairC] using hz1
  have hper : f z' = f z := periodic_shift_pair_int hf_per1 hf_per2 m n hz_mem
  rw [← hper]
  exact (hM z' hz'_mem).trans (le_max_left M 0)

/-- Exponential decay of the 2D Fourier coefficients of a `ℤ²`-periodic holomorphic function on
`omegaStrip ρ'`, on any substrip `0 ≤ η < ρ'`. -/
theorem exists_bound_norm_fourierCoeff2D {ρ' η : ℝ} (hη0 : 0 ≤ η) (hη : η < ρ')
    {f : (Fin 2 → ℂ) → ℂ} (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ'))
    (hf_per1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ × ℤ,
      ‖fourierCoeff2D f k‖ ≤ M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_closedStrip hη hf_holo.continuousOn hf_per1 hf_per2
  refine ⟨M, hM0, fun k ↦ ?_⟩
  obtain ⟨y₁, hy₁_abs, hy₁⟩ : ∃ y : ℝ, |y| = η ∧ (k.1 : ℝ) * y = -(|(k.1 : ℝ)| * η) := by
    rcases le_or_gt 0 (k.1 : ℝ) with hk | hk
    · exact ⟨-η, by simp [abs_of_nonneg hη0], by rw [abs_of_nonneg hk]; ring⟩
    · exact ⟨η, abs_of_nonneg hη0, by rw [abs_of_neg hk]; ring⟩
  obtain ⟨y₂, hy₂_abs, hy₂⟩ : ∃ y : ℝ, |y| = η ∧ (k.2 : ℝ) * y = -(|(k.2 : ℝ)| * η) := by
    rcases le_or_gt 0 (k.2 : ℝ) with hk | hk
    · exact ⟨-η, by simp [abs_of_nonneg hη0], by rw [abs_of_nonneg hk]; ring⟩
    · exact ⟨η, abs_of_nonneg hη0, by rw [abs_of_neg hk]; ring⟩
  let E : ℂ → ℂ → ℂ := fun z₀ z₁ ↦
    Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 : ℂ) * z₀ + (k.2 : ℂ) * z₁)))
  have hE_diff : ∀ z₀ z₁ : ℂ, Differentiable ℂ (fun w ↦ E z₀ w) := fun z₀ _ ↦ by
    fun_prop
  have hE_diff' : ∀ z₁ : ℂ, Differentiable ℂ (fun w ↦ E w z₁) := fun z₁ ↦ by
    fun_prop
  have hshift_y : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        f (ofPairC (x : ℂ) (y : ℂ)) * E (x : ℂ) (y : ℂ)) =
      ∫ y in (0 : ℝ)..1,
        f (ofPairC (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
          E (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I) := by
    intro x
    let g : ℂ → ℂ := fun w ↦ f (ofPairC (x : ℂ) w) * E (x : ℂ) w
    have hg_per : ∀ w : ℂ, |w.im| ≤ |y₂| → g (w + (1 : ℝ)) = g w := by
      intro w hw
      have hmem : ofPairC (x : ℂ) w ∈ omegaStrip ρ' := by
        rw [ofPairC_mem_omegaStrip_iff]
        exact ⟨by simp [hη0.trans_lt hη], (hw.trans_eq hy₂_abs).trans_lt hη⟩
      dsimp [g, E]
      rw [ofPairC_add_one_snd, hf_per2 _ hmem]
      congr 1
      have hexp : -(2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (w + 1))) =
          -(2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * w)) +
            ((-k.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hg_diff : DifferentiableOn ℂ g {w : ℂ | |w.im| ≤ |y₂|} := by
      have hmap : Differentiable ℂ (fun w : ℂ ↦ ofPairC (x : ℂ) w) :=
        differentiable_pi.mpr fun i ↦ by
          fin_cases i <;> [exact differentiable_const _; exact differentiable_id]
      have hmaps : Set.MapsTo (fun w : ℂ ↦ ofPairC (x : ℂ) w) {w : ℂ | |w.im| ≤ |y₂|}
          (omegaStrip ρ') := fun w hw ↦ by
        rw [ofPairC_mem_omegaStrip_iff]
        exact ⟨by simp [hη0.trans_lt hη], (hw.trans_eq hy₂_abs).trans_lt hη⟩
      exact (hf_holo.comp hmap.differentiableOn hmaps).mul (hE_diff (x : ℂ) 0).differentiableOn
    simpa [g] using TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip (T := 1)
      hg_per hg_diff
  have hswap :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        f (ofPairC (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
          E (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        f (ofPairC (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
          E (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hmap : Continuous (fun p : ℝ × ℝ ↦
        ofPairC (p.1 : ℂ) ((p.2 : ℂ) + (y₂ : ℂ) * Complex.I)) :=
      continuous_pi fun i ↦ by
        fin_cases i
        · exact Complex.continuous_ofReal.comp continuous_fst
        · exact (Complex.continuous_ofReal.comp continuous_snd).add continuous_const
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        f (ofPairC (p.1 : ℂ) ((p.2 : ℂ) + (y₂ : ℂ) * Complex.I)) *
          E (p.1 : ℂ) ((p.2 : ℂ) + (y₂ : ℂ) * Complex.I)) := by
      refine (hf_holo.continuousOn.comp_continuous hmap fun p ↦ ?_).mul ?_
      · rw [ofPairC_mem_omegaStrip_iff]
        exact ⟨by simp [hη0.trans_lt hη], by simp [hy₂_abs, hη]⟩
      · fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
        (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self))
  have hshift_x : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1,
        f (ofPairC (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
          E (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) =
      ∫ x in (0 : ℝ)..1,
        f (ofPairC ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
          E ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I) := by
    intro y
    let g : ℂ → ℂ := fun z₀ ↦
      f (ofPairC z₀ ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
        E z₀ ((y : ℂ) + (y₂ : ℂ) * Complex.I)
    have hg_per : ∀ z₀ : ℂ, |z₀.im| ≤ |y₁| → g (z₀ + (1 : ℝ)) = g z₀ := by
      intro z₀ hz₀
      have hmem : ofPairC z₀ ((y : ℂ) + (y₂ : ℂ) * Complex.I) ∈ omegaStrip ρ' := by
        rw [ofPairC_mem_omegaStrip_iff]
        exact ⟨(hz₀.trans_eq hy₁_abs).trans_lt hη, by simp [hy₂_abs, hη]⟩
      dsimp [g, E]
      rw [ofPairC_add_one_fst, hf_per1 _ hmem]
      congr 1
      have hexp : -(2 * Real.pi * Complex.I *
            ((k.1 : ℂ) * (z₀ + 1) + (k.2 : ℂ) * ((y : ℂ) + (y₂ : ℂ) * Complex.I))) =
          -(2 * Real.pi * Complex.I *
            ((k.1 : ℂ) * z₀ + (k.2 : ℂ) * ((y : ℂ) + (y₂ : ℂ) * Complex.I))) +
            ((-k.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hg_diff : DifferentiableOn ℂ g {z₀ : ℂ | |z₀.im| ≤ |y₁|} := by
      have hmap : Differentiable ℂ (fun z₀ : ℂ ↦
          ofPairC z₀ ((y : ℂ) + (y₂ : ℂ) * Complex.I)) :=
        differentiable_pi.mpr fun i ↦ by
          fin_cases i <;> [exact differentiable_id; exact differentiable_const _]
      have hmaps : Set.MapsTo (fun z₀ : ℂ ↦ ofPairC z₀ ((y : ℂ) + (y₂ : ℂ) * Complex.I))
          {z₀ : ℂ | |z₀.im| ≤ |y₁|} (omegaStrip ρ') := fun z₀ hz₀ ↦ by
        rw [ofPairC_mem_omegaStrip_iff]
        exact ⟨(hz₀.trans_eq hy₁_abs).trans_lt hη, by simp [hy₂_abs, hη]⟩
      exact (hf_holo.comp hmap.differentiableOn hmaps).mul
        (hE_diff' ((y : ℂ) + (y₂ : ℂ) * Complex.I)).differentiableOn
    simpa [g] using TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip (T := 1)
      hg_per hg_diff
  have heq : fourierCoeff2D f k =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        f (ofPairC ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
          E ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I) := by
    calc fourierCoeff2D f k
        = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            f (ofPairC (x : ℂ) (y : ℂ)) * E (x : ℂ) (y : ℂ) := rfl
      _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            f (ofPairC (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
              E (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I) :=
          intervalIntegral.integral_congr fun x _ ↦ hshift_y x
      _ = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            f (ofPairC (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
              E (x : ℂ) ((y : ℂ) + (y₂ : ℂ) * Complex.I) := hswap
      _ = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            f (ofPairC ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
              E ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I) :=
          intervalIntegral.integral_congr fun y _ ↦ hshift_x y
  rw [heq]
  have hpt : ∀ x y : ℝ,
      ‖f (ofPairC ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I)) *
        E ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I)‖ ≤
      M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
    intro x y
    rw [norm_mul]
    have hf_le : ‖f (ofPairC ((x : ℂ) + (y₁ : ℂ) * Complex.I)
        ((y : ℂ) + (y₂ : ℂ) * Complex.I))‖ ≤ M :=
      hM _ (by simp [ofPairC, hy₁_abs]) (by simp [ofPairC, hy₂_abs])
    have hE_re : (-(2 * Real.pi * Complex.I *
        ((k.1 : ℂ) * ((x : ℂ) + (y₁ : ℂ) * Complex.I) +
          (k.2 : ℂ) * ((y : ℂ) + (y₂ : ℂ) * Complex.I)))).re =
        -2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := by
      have hre : (-(2 * Real.pi * Complex.I *
          ((k.1 : ℂ) * ((x : ℂ) + (y₁ : ℂ) * Complex.I) +
            (k.2 : ℂ) * ((y : ℂ) + (y₂ : ℂ) * Complex.I)))).re =
          2 * Real.pi * ((k.1 : ℝ) * y₁ + (k.2 : ℝ) * y₂) := by
        simp [mul_add, mul_re, mul_im, add_re]; ring
      rw [hre, hy₁, hy₂]
      ring
    have hE_norm : ‖E ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((y : ℂ) + (y₂ : ℂ) * Complex.I)‖ =
        Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
      dsimp [E]
      rw [Complex.norm_exp, hE_re]
    rw [hE_norm]
    exact mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) fun y _ ↦ ?_).trans_eq
    (by simp)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) fun x _ ↦
    hpt x y).trans_eq (by simp)

/-! ### 2D Fourier Series Expansion on Complex Strips -/

private lemma summable_cexp_neg_abs_int {γ : ℝ} (hγ : 0 < γ) :
    Summable fun m : ℤ ↦ Real.exp (-γ * |(m : ℝ)|) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun n : ℕ ↦ Real.exp (-γ * (n : ℝ)) := by
    have heq : (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-γ)) ^ n :=
      funext fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf
    rw [heq]
    exact summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  exact ⟨by simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat,
    by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat⟩

private lemma summable_cexp_neg_abs_pair {γ : ℝ} (hγ : 0 < γ) :
    Summable fun k : ℤ × ℤ ↦ Real.exp (-γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  let g : ℤ → ℝ := fun m ↦ Real.exp (-γ * |(m : ℝ)|)
  have hg : Summable g := summable_cexp_neg_abs_int hγ
  have hprod : Summable fun k : ℤ × ℤ ↦ g k.1 * g k.2 := by
    rw [summable_prod_of_nonneg (fun k ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    refine ⟨fun m ↦ hg.mul_left (g m), ?_⟩
    have ht : (fun x : ℤ ↦ ∑' y : ℤ, Real.exp (-γ * |(x : ℝ)|) * Real.exp (-γ * |(y : ℝ)|)) =
        fun x : ℤ ↦ Real.exp (-γ * |(x : ℝ)|) * ∑' y : ℤ, Real.exp (-γ * |(y : ℝ)|) :=
      funext fun x ↦ hg.tsum_mul_left (g x)
    rw [ht]
    exact hg.mul_right _
  refine hprod.congr fun k ↦ ?_
  dsimp [g]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma norm_fourierMode2D_le_of_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ}
    (hz : z ∈ omegaStrip ρ) (k : ℤ × ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))‖ ≤
      Real.exp (2 * Real.pi * ρ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  rw [mem_omegaStrip_iff] at hz
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)).re =
      -(2 * Real.pi * ((k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im)) := by
    simp [mul_add, mul_re, mul_im, add_re]; ring
  rw [hre]
  calc -(2 * Real.pi * ((k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im))
      ≤ |-(2 * Real.pi * ((k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im))| := le_abs_self _
    _ = 2 * Real.pi * |(k.1 : ℝ) * (z 0).im + (k.2 : ℝ) * (z 1).im| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
    _ ≤ 2 * Real.pi * (|(k.1 : ℝ)| * |(z 0).im| + |(k.2 : ℝ)| * |(z 1).im|) := by
        gcongr
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 2 * Real.pi * (|(k.1 : ℝ)| * ρ + |(k.2 : ℝ)| * ρ) := by
        gcongr
        · exact hz.1.le
        · exact hz.2.le
    _ = 2 * Real.pi * ρ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := by ring

private lemma eqOn_strip_of_ofReal_eq {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < ρ})
    (hG : DifferentiableOn ℂ G {ζ : ℂ | |ζ.im| < ρ})
    (hreal : ∀ t : ℝ, F (t : ℂ) = G (t : ℂ)) :
    Set.EqOn F G {ζ : ℂ | |ζ.im| < ρ} := by
  let S : Set ℂ := {ζ : ℂ | |ζ.im| < ρ}
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change |(a • u + b • v).im| < ρ
    have hu' : |u.im| < ρ := hu
    have hv' : |v.im| < ρ := hv
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |a * u.im + b * v.im|
        ≤ |a * u.im| + |b * v.im| := abs_add_le _ _
      _ = a * |u.im| + b * |v.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * ρ + b * ρ := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_mul, zero_add] at hab ⊢
            rw [hab]
            simpa only [one_mul] using hv'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu' ha')
              (mul_le_mul_of_nonneg_left hv'.le hb)
      _ = ρ := by rw [← add_mul, hab, one_mul]
  have h0 : (0 : ℂ) ∈ S := by simp [S, hρ]
  have hmaps : Set.MapsTo ((↑) : ℝ → ℂ) ({(0 : ℝ)}ᶜ) ({(0 : ℂ)}ᶜ) := fun t ht ↦ by
    simpa using ht
  have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (x := (0 : ℝ)) hmaps
  exact (hF.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd hS_open) hS_conv.isPreconnected h0
    (htend.frequently (Frequently.of_forall hreal))

private lemma eqOn_omegaStrip_of_ofReal_eq {ρ : ℝ} (hρ : 0 < ρ) {f g : (Fin 2 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (omegaStrip ρ)) (hg : DifferentiableOn ℂ g (omegaStrip ρ))
    (hreal : ∀ x : Fin 2 → ℝ, f (fun i ↦ (x i : ℂ)) = g (fun i ↦ (x i : ℂ))) :
    Set.EqOn f g (omegaStrip ρ) := by
  have hstep1 : ∀ (z₀ : ℂ), |z₀.im| < ρ → ∀ x₁ : ℝ,
      f (ofPairC z₀ (x₁ : ℂ)) = g (ofPairC z₀ (x₁ : ℂ)) := by
    intro z₀ hz₀ x₁
    have hmap : Differentiable ℂ (fun ζ : ℂ ↦ ofPairC ζ (x₁ : ℂ)) :=
      differentiable_pi.mpr fun i ↦ by
        fin_cases i <;> [exact differentiable_id; exact differentiable_const _]
    have hmaps : Set.MapsTo (fun ζ : ℂ ↦ ofPairC ζ (x₁ : ℂ)) {ζ : ℂ | |ζ.im| < ρ}
        (omegaStrip ρ) := fun ζ hζ ↦ by
      rw [ofPairC_mem_omegaStrip_iff]
      exact ⟨hζ, by simp [hρ]⟩
    refine eqOn_strip_of_ofReal_eq hρ (hf.comp hmap.differentiableOn hmaps)
      (hg.comp hmap.differentiableOn hmaps) (fun t ↦ ?_) hz₀
    have heq : ofPairC (t : ℂ) (x₁ : ℂ) = fun i : Fin 2 ↦ ((if i = 0 then t else x₁ : ℝ) : ℂ) := by
      ext i; fin_cases i <;> rfl
    simpa only [Function.comp_def, heq] using hreal (fun i ↦ if i = 0 then t else x₁)
  intro z hz
  rw [mem_omegaStrip_iff] at hz
  have hmap : Differentiable ℂ (fun ζ : ℂ ↦ ofPairC (z 0) ζ) :=
    differentiable_pi.mpr fun i ↦ by
      fin_cases i <;> [exact differentiable_const _; exact differentiable_id]
  have hmaps : Set.MapsTo (fun ζ : ℂ ↦ ofPairC (z 0) ζ) {ζ : ℂ | |ζ.im| < ρ}
      (omegaStrip ρ) := fun ζ hζ ↦ by
    rw [ofPairC_mem_omegaStrip_iff]
    exact ⟨hz.1, hζ⟩
  have hres := eqOn_strip_of_ofReal_eq hρ (hf.comp hmap.differentiableOn hmaps)
    (hg.comp hmap.differentiableOn hmaps) (fun x₁ ↦ hstep1 (z 0) hz.1 x₁) hz.2
  simpa [ofPairC_self] using hres

private lemma hasSum_fourierCoeff2D_real {ρ' : ℝ} (hρ' : 0 < ρ')
    {f : (Fin 2 → ℂ) → ℂ} (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ'))
    (hf_per1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z)
    (x : Fin 2 → ℝ) :
    HasSum (fun k : ℤ × ℤ ↦ fourierCoeff2D f k *
        Complex.exp (2 * Real.pi * Complex.I *
          ((k.1 : ℂ) * (x 0 : ℂ) + (k.2 : ℂ) * (x 1 : ℂ))))
      (f (fun i ↦ (x i : ℂ))) := by
  let fR : (Fin 2 → ℝ) → ℂ := fun y ↦ f (fun i ↦ (y i : ℂ))
  have hf_contDiff : ContDiff ℝ 3 fR := by
    have hfc : ContDiffOn ℂ ⊤ f (omegaStrip ρ') :=
      hf_holo.contDiffOn_of_finiteDimensional (isOpen_omegaStrip ρ')
    have hfr : ContDiffOn ℝ ⊤ f (omegaStrip ρ') := hfc.restrict_scalars ℝ
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
    have hmaps : ∀ y : Fin 2 → ℝ, L y ∈ omegaStrip ρ' := fun y ↦ by
      rw [mem_omegaStrip_iff]
      simp [L, hρ']
    have htop : ContDiff ℝ ⊤ fR := by
      simpa [fR, Function.comp_def, L] using
        contDiff_iff_contDiffAt.mpr fun y ↦
          ((hfr _ (hmaps y)).contDiffAt ((isOpen_omegaStrip ρ').mem_nhds (hmaps y))).comp y
            L.contDiff.contDiffAt
    exact htop.of_le (by simp)
  have hf_perR : ∀ m : Fin 2 → ℤ, Function.Periodic fR fun i ↦ (m i : ℝ) := fun m y ↦ by
    have hmem : (fun i : Fin 2 ↦ (y i : ℂ)) ∈ omegaStrip ρ' := by
      rw [mem_omegaStrip_iff]
      simp [hρ']
    have hshift : (fun i : Fin 2 ↦ ((y i + m i : ℝ) : ℂ)) =
        ofPairC ((y 0 : ℂ) + (m 0 : ℂ)) ((y 1 : ℂ) + (m 1 : ℂ)) := by
      ext i; fin_cases i <;> simp [ofPairC]
    have hself : f (ofPairC (y 0 : ℂ) (y 1 : ℂ)) = fR y := by
      congr 1; ext i; fin_cases i <;> rfl
    dsimp [fR]
    rw [hshift, periodic_shift_pair_int hf_per1 hf_per2 (m 0) (m 1) hmem]
  obtain ⟨F, hFcont, hFeq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    hf_contDiff.continuous hf_perR
  have hFc : ContDiff ℝ 3 fun y : Fin 2 → ℝ ↦ F fun i ↦ (y i : UnitAddCircle) := by
    simpa [funext hFeq] using hf_contDiff
  have hsum := TauCeti.UnitAddTorus.hasSum_mFourier_series_of_contDiff (f := ⟨F, hFcont⟩)
    (k := 3) (by simp) hFc
  have heval := hsum.map (ContinuousMap.evalCLM ℂ fun i : Fin 2 ↦ (x i : UnitAddCircle))
    (ContinuousMap.evalCLM ℂ _).continuous
  have hcoeff : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff F n = fourierCoeff2D f (n 0, n 1) := by
    intro n
    rw [UnitAddTorus.mFourierCoeff_eq_integral F n 0]
    simp only [Pi.zero_apply, zero_add]
    let eR : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
    let H : (Fin 2 → ℝ) → ℂ := fun y ↦
      UnitAddTorus.mFourier (-n) (fun i ↦ (y i : UnitAddCircle)) •
        F (fun i ↦ (y i : UnitAddCircle))
    have hpre : eR ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) =
        {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1} := by
      ext y
      change (y 0, y 1) ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 ↔
        ∀ i : Fin 2, y i ∈ Set.Ioc (0 : ℝ) 1
      simp [Fin.forall_fin_two]
    have h1 : (∫ y : Fin 2 → ℝ in {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1}, H y) =
        ∫ p : ℝ × ℝ in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1, H (eR.symm p) := by
      rw [← hpre]
      have hcongr : (∫ y : Fin 2 → ℝ in eR ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1), H y) =
          ∫ y : Fin 2 → ℝ in eR ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1), H (eR.symm (eR y)) :=
        MeasureTheory.setIntegral_congr_fun
          (eR.measurable (measurableSet_Ioc.prod measurableSet_Ioc))
          fun y _ ↦ by rw [eR.symm_apply_apply]
      rw [hcongr]
      exact hmp.setIntegral_preimage_emb eR.measurableEmbedding (fun p ↦ H (eR.symm p))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)
    have hHcont : Continuous (fun p : ℝ × ℝ ↦ H (eR.symm p)) := by
      have heval_symm : ∀ p : ℝ × ℝ, H (eR.symm p) =
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((n 0 : ℂ) * (p.1 : ℂ) + (n 1 : ℂ) * (p.2 : ℂ)))) *
            f (ofPairC (p.1 : ℂ) (p.2 : ℂ)) := fun p ↦ by
        dsimp [H]
        rw [hFeq, TauCeti.UnitAddTorus.mFourier_coe_apply]
        have hp0 : eR.symm p 0 = p.1 := rfl
        have hp1 : eR.symm p 1 = p.2 := rfl
        have harg : 2 * Real.pi * Complex.I *
            ∑ i : Fin 2, (((-n) i : ℤ) : ℂ) * (eR.symm p i : ℂ) =
            -(2 * Real.pi * Complex.I * ((n 0 : ℂ) * (p.1 : ℂ) + (n 1 : ℂ) * (p.2 : ℂ))) := by
          rw [Fin.sum_univ_two, Pi.neg_apply, Pi.neg_apply, hp0, hp1]
          push_cast
          ring
        have hpair : (fun i : Fin 2 ↦ (eR.symm p i : ℂ)) = ofPairC (p.1 : ℂ) (p.2 : ℂ) := by
          ext i
          fin_cases i
          · exact congrArg ((↑) : ℝ → ℂ) hp0
          · exact congrArg ((↑) : ℝ → ℂ) hp1
        rw [harg]
        dsimp [fR]
        rw [hpair, mul_comm]
      simp_rw [heval_symm]
      refine Continuous.mul (by fun_prop) (hf_holo.continuousOn.comp_continuous ?_ fun p ↦ ?_)
      · exact continuous_pi fun i ↦ by
          fin_cases i <;> [exact Complex.continuous_ofReal.comp continuous_fst;
            exact Complex.continuous_ofReal.comp continuous_snd]
      · rw [ofPairC_mem_omegaStrip_iff]; exact ⟨by simp [hρ'], by simp [hρ']⟩
    have hint : IntegrableOn (fun p : ℝ × ℝ ↦ H (eR.symm p))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hHcont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [h1, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint,
      ← intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := 1) zero_le_one]
    simp_rw [← intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := 1) zero_le_one]
    refine intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [H]
    rw [hFeq, TauCeti.UnitAddTorus.mFourier_coe_apply]
    have hp0 : eR.symm (t, u) 0 = t := rfl
    have hp1 : eR.symm (t, u) 1 = u := rfl
    have harg : 2 * Real.pi * Complex.I *
        ∑ i : Fin 2, (((-n) i : ℤ) : ℂ) * (eR.symm (t, u) i : ℂ) =
        -(2 * Real.pi * Complex.I * ((n 0 : ℂ) * (t : ℂ) + (n 1 : ℂ) * (u : ℂ))) := by
      rw [Fin.sum_univ_two, Pi.neg_apply, Pi.neg_apply, hp0, hp1]
      push_cast
      ring
    have hpair : (fun i : Fin 2 ↦ (eR.symm (t, u) i : ℂ)) =
        fun i : Fin 2 ↦ if i = 0 then (t : ℂ) else (u : ℂ) := by
      ext i
      fin_cases i
      · exact congrArg ((↑) : ℝ → ℂ) hp0
      · exact congrArg ((↑) : ℝ → ℂ) hp1
    rw [harg]
    dsimp [fR]
    rw [hpair, mul_comm]
  have heval' : HasSum (fun n : Fin 2 → ℤ ↦
      UnitAddTorus.mFourierCoeff F n *
        UnitAddTorus.mFourier n (fun i : Fin 2 ↦ (x i : UnitAddCircle)))
      (f (fun i : Fin 2 ↦ (x i : ℂ))) := by
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul,
      ContinuousMap.coe_mk, Pi.smul_apply, smul_eq_mul, hFeq, fR] using heval
  let eZ : ℤ × ℤ ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm
  rw [← eZ.hasSum_iff] at heval'
  refine heval'.congr_fun fun k ↦ ?_
  dsimp [Function.comp_def]
  have hk0 : eZ k 0 = k.1 := rfl
  have hk1 : eZ k 1 = k.2 := rfl
  rw [hcoeff, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_two, hk0, hk1]

private lemma eqOn_tsum_fourierCoeff2D {ρ' ρ'' η : ℝ} (hρ'' : 0 < ρ'') (hη : ρ'' < η)
    (hηρ' : η < ρ') {f : (Fin 2 → ℂ) → ℂ} (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ'))
    (hf_per1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z) :
    Set.EqOn
      (fun z ↦ ∑' k : ℤ × ℤ, fourierCoeff2D f k *
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)))
      f (omegaStrip ρ'') := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_norm_fourierCoeff2D (hρ''.trans hη).le hηρ'
    hf_holo hf_per1 hf_per2
  let term : (ℤ × ℤ) → (Fin 2 → ℂ) → ℂ := fun k z ↦
    fourierCoeff2D f k *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))
  let γ : ℝ := 2 * Real.pi * (η - ρ'')
  have hγ : 0 < γ := by
    have : 0 < η - ρ'' := sub_pos.mpr hη
    positivity
  let u : ℤ × ℤ → ℝ := fun k ↦ M * Real.exp (-γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))
  have hu : Summable u := (summable_cexp_neg_abs_pair hγ).mul_left M
  have hbound : ∀ k (z : Fin 2 → ℂ), z ∈ omegaStrip ρ'' → ‖term k z‖ ≤ u k := by
    intro k z hz
    dsimp [term, u]
    rw [norm_mul]
    have h1 := hM k
    have h2 := norm_fourierMode2D_le_of_mem_omegaStrip hz k
    calc ‖fourierCoeff2D f k‖ *
          ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))‖
        ≤ (M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
            Real.exp (2 * Real.pi * ρ'' * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hM0 (Real.exp_pos _).le)
      _ = M * Real.exp (-γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp [γ]
          ring
  have htend : TendstoUniformlyOn (fun t : Finset (ℤ × ℤ) ↦ fun z ↦ ∑ k ∈ t, term k z)
      (fun z ↦ ∑' k : ℤ × ℤ, term k z) atTop (omegaStrip ρ'') :=
    tendstoUniformlyOn_tsum hu hbound
  have hdiff_sum : DifferentiableOn ℂ (fun z ↦ ∑' k : ℤ × ℤ, term k z) (omegaStrip ρ'') :=
    htend.differentiableOn (Eventually.of_forall fun t ↦
      DifferentiableOn.fun_sum fun k _ ↦ by
        refine Differentiable.differentiableOn ?_
        have hlin : Differentiable ℂ fun z : Fin 2 → ℂ ↦
            2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1) :=
          (differentiable_const _).mul
            (((differentiable_const _).mul (differentiable_apply 0)).add
              ((differentiable_const _).mul (differentiable_apply 1)))
        exact (differentiable_const _).mul hlin.cexp)
      (isOpen_omegaStrip ρ'')
  have hsub : omegaStrip ρ'' ⊆ omegaStrip ρ' := omegaStrip_mono (hη.trans hηρ').le
  refine eqOn_omegaStrip_of_ofReal_eq hρ'' hdiff_sum (hf_holo.mono hsub) fun x ↦ ?_
  exact (hasSum_fourierCoeff2D_real (hρ''.trans (hη.trans hηρ')) hf_holo hf_per1 hf_per2 x).tsum_eq

/-- 2D Fourier series expansion on `omegaStrip ρ'` for any `ℤ²`-periodic holomorphic function on
`omegaStrip ρ'`. -/
theorem hasSum_fourierCoeff2D_of_differentiableOn {ρ' : ℝ} {f : (Fin 2 → ℂ) → ℂ}
    (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ'))
    (hf_per1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z)
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    HasSum (fun k : ℤ × ℤ ↦ fourierCoeff2D f k *
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)))
      (f z) := by
  rw [mem_omegaStrip_iff] at hz
  let m : ℝ := max |(z 0).im| |(z 1).im|
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmρ' : m < ρ' := max_lt hz.1 hz.2
  let ρ'' : ℝ := (m + ρ') / 2
  let η : ℝ := (ρ'' + ρ') / 2
  have hρ''0 : 0 < ρ'' := by dsimp [ρ'']; linarith
  have hmρ'' : m < ρ'' := by dsimp [ρ'']; linarith
  have hρ''η : ρ'' < η := by dsimp [η, ρ'']; linarith
  have hηρ' : η < ρ' := by dsimp [η, ρ'']; linarith
  have hz_mem : z ∈ omegaStrip ρ'' :=
    mem_omegaStrip_iff.mpr ⟨(le_max_left _ _).trans_lt hmρ'', (le_max_right _ _).trans_lt hmρ''⟩
  have htsum := eqOn_tsum_fourierCoeff2D hρ''0 hρ''η hηρ' hf_holo hf_per1 hf_per2 hz_mem
  obtain ⟨M, hM0, hM⟩ := exists_bound_norm_fourierCoeff2D (hρ''0.trans hρ''η).le hηρ'
    hf_holo hf_per1 hf_per2
  let γ : ℝ := 2 * Real.pi * (η - ρ'')
  have hγ : 0 < γ := by
    have : 0 < η - ρ'' := sub_pos.mpr hρ''η
    positivity
  have hsumm : Summable fun k : ℤ × ℤ ↦ fourierCoeff2D f k *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) := by
    refine Summable.of_norm_bounded ((summable_cexp_neg_abs_pair hγ).mul_left M) fun k ↦ ?_
    rw [norm_mul]
    calc ‖fourierCoeff2D f k‖ *
          ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))‖
        ≤ (M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
            Real.exp (2 * Real.pi * ρ'' * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) :=
          mul_le_mul (hM k) (norm_fourierMode2D_le_of_mem_omegaStrip hz_mem k)
            (norm_nonneg _) (mul_nonneg hM0 (Real.exp_pos _).le)
      _ = M * Real.exp (-γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp [γ]
          ring
  simpa only [htsum] using hsumm.hasSum

/-- Pointwise `tsum` equality for the 2D Fourier expansion of a `ℤ²`-periodic holomorphic
function on `omegaStrip ρ'`. -/
theorem tsum_fourierCoeff2D_eq_of_differentiableOn {ρ' : ℝ} {f : (Fin 2 → ℂ) → ℂ}
    (hf_holo : DifferentiableOn ℂ f (omegaStrip ρ'))
    (hf_per1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z)
    (hf_per2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z)
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    ∑' k : ℤ × ℤ, fourierCoeff2D f k *
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) = f z :=
  (hasSum_fourierCoeff2D_of_differentiableOn hf_holo hf_per1 hf_per2 hz).tsum_eq

/-! ### Step 3 Scalar Rescaling Lemma (`lem:scalar`) -/

private lemma one_add_rpow_mul_exp_neg_le {a s : ℝ} (ha : 0 < a) {r : ℝ}
    (hr : 0 ≤ r) :
    (1 + r) ^ s * Real.exp (-a * r) ≤
      (Nat.factorial (Nat.ceil s) : ℝ) / a ^ (Nat.ceil s) * Real.exp a := by
  let N : ℕ := Nat.ceil s
  have h1r : 1 ≤ 1 + r := by linarith
  have hsN : s ≤ (N : ℝ) := Nat.le_ceil s
  have hrpow : (1 + r) ^ s ≤ (1 + r) ^ N := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le h1r hsN
  have hpow : (1 + r) ^ N * Real.exp (-a * r) ≤ (N.factorial : ℝ) / a ^ N * Real.exp a := by
    have hexp_le := Real.pow_div_factorial_le_exp (x := a * (1 + r)) (by positivity) N
    rw [div_le_iff₀ (by positivity), mul_pow] at hexp_le
    have h1 : (1 + r) ^ N ≤ (N.factorial : ℝ) / a ^ N * Real.exp (a * (1 + r)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc (1 + r) ^ N * a ^ N = a ^ N * (1 + r) ^ N := by ring
        _ ≤ Real.exp (a * (1 + r)) * (N.factorial : ℝ) := hexp_le
        _ = (N.factorial : ℝ) * Real.exp (a * (1 + r)) := mul_comm _ _
    calc (1 + r) ^ N * Real.exp (-a * r)
        ≤ ((N.factorial : ℝ) / a ^ N * Real.exp (a * (1 + r))) * Real.exp (-a * r) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (N.factorial : ℝ) / a ^ N * (Real.exp (a * (1 + r)) * Real.exp (-a * r)) := by ring
      _ = (N.factorial : ℝ) / a ^ N * Real.exp a := by
          rw [← Real.exp_add]
          congr 2
          ring
  exact (mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le).trans hpow

/-- **Scalar rescaling lemma.** Given a Diophantine vector `τ ∈ ℝ²` and a `ℤ²`-periodic
holomorphic function `q` on `Ω_{ρ'}` taking values in the open unit disc `B(1, 1)`, there exist
`ρ'' ∈ (0, ρ']`, a nowhere-zero `ℤ²`-periodic holomorphic function `h` on `Ω_{ρ''}`, and a
nonzero constant `c ∈ ℂ` satisfying `q(z) h(z - τ) = c h(z)` on `Ω_{ρ''}`. -/
theorem exists_scalar_holo_eq {τ : ℝ × ℝ} (hτ : IsDiophantinePair τ) {ρ' : ℝ} (hρ' : 0 < ρ')
    {q : (Fin 2 → ℂ) → ℂ} (hq_holo : DifferentiableOn ℂ q (omegaStrip ρ'))
    (hq_per1 : ∀ z ∈ omegaStrip ρ', q (z + Pi.single 0 1) = q z)
    (hq_per2 : ∀ z ∈ omegaStrip ρ', q (z + Pi.single 1 1) = q z)
    (hq_ball : ∀ z ∈ omegaStrip ρ', ‖q z - 1‖ < 1) :
    ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ' ∧
      ∃ h : (Fin 2 → ℂ) → ℂ, ∃ c : ℂ,
        c ≠ 0 ∧
        DifferentiableOn ℂ h (omegaStrip ρ'') ∧
        (∀ z ∈ omegaStrip ρ'', h z ≠ 0) ∧
        (∀ z ∈ omegaStrip ρ'', h (z + Pi.single 0 1) = h z) ∧
        (∀ z ∈ omegaStrip ρ'', h (z + Pi.single 1 1) = h z) ∧
        (∀ z ∈ omegaStrip ρ'',
          q z * h (z - fun i : Fin 2 ↦ if i = 0 then (τ.1 : ℂ) else (τ.2 : ℂ)) = c * h z) := by
  let ℓ : (Fin 2 → ℂ) → ℂ := fun z ↦ Complex.log (q z)
  have hq_slit : ∀ z ∈ omegaStrip ρ', q z ∈ Complex.slitPlane := fun z hz ↦
    Or.inl (TauCeti.re_pos_of_norm_sub_one_lt_one (hq_ball z hz))
  have hq_ne : ∀ z ∈ omegaStrip ρ', q z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hq_slit z hz)
  have hℓ_holo : DifferentiableOn ℂ ℓ (omegaStrip ρ') := hq_holo.clog hq_slit
  have hℓ_per1 : ∀ z ∈ omegaStrip ρ', ℓ (z + Pi.single 0 1) = ℓ z := fun z hz ↦ by
    simp only [ℓ, hq_per1 z hz]
  have hℓ_per2 : ∀ z ∈ omegaStrip ρ', ℓ (z + Pi.single 1 1) = ℓ z := fun z hz ↦ by
    simp only [ℓ, hq_per2 z hz]
  let ρ'' : ℝ := ρ' / 2
  let η : ℝ := 3 * ρ' / 4
  have hρ''0 : 0 < ρ'' := by dsimp [ρ'']; linarith
  have hρ''le : ρ'' ≤ ρ' := by dsimp [ρ'']; linarith
  have hρ''η : ρ'' < η := by dsimp [η, ρ'']; linarith
  have hηρ' : η < ρ' := by dsimp [η]; linarith
  obtain ⟨M, hM0, hM⟩ := exists_bound_norm_fourierCoeff2D (hρ''0.trans hρ''η).le hηρ'
    hℓ_holo hℓ_per1 hℓ_per2
  obtain ⟨C, hC0, s, _, hdioph⟩ := diophantine_norm_one_sub_cexp_ge hτ
  let denom : ℤ × ℤ → ℂ := fun k ↦
    1 - Complex.exp (-(2 * Real.pi * Complex.I *
      ((k.1 : ℂ) * (τ.1 : ℂ) + (k.2 : ℂ) * (τ.2 : ℂ))))
  let uTerm : (ℤ × ℤ) → (Fin 2 → ℂ) → ℂ := fun k z ↦
    if k = (0, 0) then 0
    else (fourierCoeff2D ℓ k / denom k) *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))
  let u : (Fin 2 → ℂ) → ℂ := fun z ↦ ∑' k : ℤ × ℤ, uTerm k z
  let γ : ℝ := 2 * Real.pi * (η - ρ'')
  have hγ : 0 < γ := by
    have : 0 < η - ρ'' := sub_pos.mpr hρ''η
    positivity
  let a : ℝ := γ / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let B : ℝ := (M / C) * ((Nat.factorial (Nat.ceil s) : ℝ) / a ^ (Nat.ceil s) * Real.exp a)
  let maj : ℤ × ℤ → ℝ := fun k ↦ B * Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))
  have hmaj : Summable maj := (summable_cexp_neg_abs_pair ha).mul_left B
  have hbound : ∀ k (z : Fin 2 → ℂ), z ∈ omegaStrip ρ'' → ‖uTerm k z‖ ≤ maj k := by
    intro k z hz
    by_cases hk : k = (0, 0)
    · simp only [uTerm, hk, ↓reduceIte, norm_zero]
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      exact mul_nonneg hB0 (Real.exp_pos _).le
    · simp only [uTerm, hk, ↓reduceIte, norm_mul, norm_div]
      have hd_pos : 0 < C * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-s) := by positivity
      have hd_le := hdioph k hk
      have hinv : ‖denom k‖⁻¹ ≤ C⁻¹ * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ s := by
        have h1 : ‖denom k‖⁻¹ ≤ (C * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-s))⁻¹ :=
          inv_anti₀ hd_pos hd_le
        refine h1.trans_eq ?_
        rw [mul_inv, Real.rpow_neg (by positivity), inv_inv]
      have hdiv : ‖fourierCoeff2D ℓ k‖ / ‖denom k‖ ≤
          (M / C) * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ s *
            Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
        rw [div_eq_mul_inv]
        calc ‖fourierCoeff2D ℓ k‖ * ‖denom k‖⁻¹
            ≤ (M * Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
                (C⁻¹ * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ s) :=
              mul_le_mul (hM k) hinv (inv_nonneg.mpr (norm_nonneg _))
                (mul_nonneg hM0 (Real.exp_pos _).le)
          _ = (M / C) * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ s *
                Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
              rw [div_eq_mul_inv]; ring
      have hexp := norm_fourierMode2D_le_of_mem_omegaStrip hz k
      have hcomb : ‖fourierCoeff2D ℓ k‖ / ‖denom k‖ *
            ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))‖ ≤
          (M / C) * ((1 + (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ s *
            Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
            Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
        have hsplit : Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) *
            Real.exp (2 * Real.pi * ρ'' * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) =
            Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) *
              Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp [a, γ]
          ring
        calc ‖fourierCoeff2D ℓ k‖ / ‖denom k‖ *
              ‖Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1))‖
            ≤ ((M / C) * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ s *
                  Real.exp (-2 * Real.pi * η * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
                Real.exp (2 * Real.pi * ρ'' * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) :=
              mul_le_mul hdiv hexp (norm_nonneg _) (by positivity)
          _ = (M / C) * (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ s *
                (Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) *
                  Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) := by
              rw [mul_assoc ((M / C) * _), hsplit]
          _ = (M / C) * ((1 + (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ s *
                  Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
                Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
              rw [add_assoc (1 : ℝ)]
              ring
      have hpoly := one_add_rpow_mul_exp_neg_le ha (s := s)
        (r := |(k.1 : ℝ)| + |(k.2 : ℝ)|) (by positivity)
      have hBstep : (M / C) * ((1 + (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ s *
            Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) *
          Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ≤
          B * Real.exp (-a * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly (div_nonneg hM0 hC0.le))
          (Real.exp_pos _).le
      exact hcomb.trans hBstep
  have htend : TendstoUniformlyOn (fun t : Finset (ℤ × ℤ) ↦ fun z ↦ ∑ k ∈ t, uTerm k z)
      u atTop (omegaStrip ρ'') :=
    tendstoUniformlyOn_tsum hmaj hbound
  have hu_holo : DifferentiableOn ℂ u (omegaStrip ρ'') := by
    refine htend.differentiableOn (Eventually.of_forall fun t ↦
      DifferentiableOn.fun_sum fun k _ ↦ ?_) (isOpen_omegaStrip ρ'')
    by_cases hk : k = (0, 0)
    · simp only [uTerm, hk, ↓reduceIte]
      exact differentiableOn_const _
    · have hterm : uTerm k = fun z : Fin 2 → ℂ ↦
          (fourierCoeff2D ℓ k / denom k) *
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) :=
        funext fun z ↦ by simp [uTerm, hk]
      rw [hterm]
      refine Differentiable.differentiableOn ?_
      have hlin : Differentiable ℂ fun z : Fin 2 → ℂ ↦
          2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1) :=
        (differentiable_const _).mul
          (((differentiable_const _).mul (differentiable_apply 0)).add
            ((differentiable_const _).mul (differentiable_apply 1)))
      exact (differentiable_const _).mul hlin.cexp
  have hu_summ : ∀ z ∈ omegaStrip ρ'', Summable fun k : ℤ × ℤ ↦ uTerm k z := fun z hz ↦
    Summable.of_norm_bounded hmaj fun k ↦ hbound k z hz
  have hu_per1 : ∀ z, u (z + Pi.single 0 1) = u z := fun z ↦ by
    dsimp [u]
    congr 1 with k
    by_cases hk : k = (0, 0)
    · simp [uTerm, hk]
    · simp only [uTerm, hk, ↓reduceIte, Pi.add_apply, Pi.single_eq_same, Fin.isValue,
        ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, add_zero]
      congr 1
      have hsplit : 2 * Real.pi * Complex.I * ((k.1 : ℂ) * (z 0 + 1) + (k.2 : ℂ) * z 1) =
          2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1) +
            (k.1 : ℤ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hu_per2 : ∀ z, u (z + Pi.single 1 1) = u z := fun z ↦ by
    dsimp [u]
    congr 1 with k
    by_cases hk : k = (0, 0)
    · simp [uTerm, hk]
    · simp only [uTerm, hk, ↓reduceIte, Pi.add_apply, Pi.single_eq_same, Fin.isValue,
        ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, add_zero]
      congr 1
      have hsplit : 2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * (z 1 + 1)) =
          2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1) +
            (k.2 : ℤ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let τC : Fin 2 → ℂ := fun i : Fin 2 ↦ if i = 0 then (τ.1 : ℂ) else (τ.2 : ℂ)
  have hshift_mem : ∀ z ∈ omegaStrip ρ'', z - τC ∈ omegaStrip ρ'' := fun z hz ↦ by
    rw [mem_omegaStrip_iff] at hz ⊢
    simpa [τC, Complex.sub_im, Complex.ofReal_im] using hz
  have hdiff_eq : ∀ z ∈ omegaStrip ρ'',
      ℓ z + u (z - τC) = fourierCoeff2D ℓ (0, 0) + u z := by
    intro z hz
    have hz' : z ∈ omegaStrip ρ' := omegaStrip_mono hρ''le hz
    have hfour := hasSum_fourierCoeff2D_of_differentiableOn hℓ_holo hℓ_per1 hℓ_per2 hz'
    have hsplit_ℓ : ℓ z = fourierCoeff2D ℓ (0, 0) +
        ∑' k : ℤ × ℤ, if k = (0, 0) then 0 else
          fourierCoeff2D ℓ k *
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) := by
      have hs0 := hfour.summable.tsum_eq_add_tsum_ite (0, 0)
      rw [hfour.tsum_eq] at hs0
      simpa only [Int.cast_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one] using hs0
    have hsub_u : u z - u (z - τC) =
        ∑' k : ℤ × ℤ, if k = (0, 0) then 0 else
          fourierCoeff2D ℓ k *
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) := by
      dsimp [u]
      rw [← (hu_summ z hz).tsum_sub (hu_summ (z - τC) (hshift_mem z hz))]
      congr 1 with k
      by_cases hk : k = (0, 0)
      · simp [uTerm, hk]
      · simp only [uTerm, hk, ↓reduceIte, Pi.sub_apply]
        have hd_ne : denom k ≠ 0 := one_sub_cexp_neg_two_pi_I_ne_zero hτ hk
        have hexp_shift :
            Complex.exp (2 * Real.pi * Complex.I *
              ((k.1 : ℂ) * (z 0 - τC 0) + (k.2 : ℂ) * (z 1 - τC 1))) =
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) *
              Complex.exp (-(2 * Real.pi * Complex.I *
                ((k.1 : ℂ) * (τ.1 : ℂ) + (k.2 : ℂ) * (τ.2 : ℂ)))) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [τC, ↓reduceIte, Fin.isValue, one_ne_zero]
          ring
        rw [hexp_shift, ← mul_sub]
        have hfactor :
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) -
              Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) *
                Complex.exp (-(2 * Real.pi * Complex.I *
                  ((k.1 : ℂ) * (τ.1 : ℂ) + (k.2 : ℂ) * (τ.2 : ℂ)))) =
            denom k *
              Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z 0 + (k.2 : ℂ) * z 1)) := by
          dsimp [denom]
          ring
        rw [hfactor]
        field_simp [hd_ne]
    rw [hsplit_ℓ, ← hsub_u]
    ring
  refine ⟨ρ'', hρ''0, hρ''le, fun z ↦ Complex.exp (u z), Complex.exp (fourierCoeff2D ℓ (0, 0)),
    Complex.exp_ne_zero _, Complex.differentiable_exp.comp_differentiableOn hu_holo,
    fun z _ ↦ Complex.exp_ne_zero _, fun z _ ↦ congrArg Complex.exp (hu_per1 z),
    fun z _ ↦ congrArg Complex.exp (hu_per2 z), fun z hz ↦ ?_⟩
  have hqz : Complex.exp (ℓ z) = q z := Complex.exp_log (hq_ne z (omegaStrip_mono hρ''le hz))
  calc q z * Complex.exp (u (z - τC))
      = Complex.exp (ℓ z) * Complex.exp (u (z - τC)) := by rw [hqz]
    _ = Complex.exp (ℓ z + u (z - τC)) := (Complex.exp_add _ _).symm
    _ = Complex.exp (fourierCoeff2D ℓ (0, 0) + u z) := by rw [hdiff_eq z hz]
    _ = Complex.exp (fourierCoeff2D ℓ (0, 0)) * Complex.exp (u z) := Complex.exp_add _ _

end Papers.arxiv_2608_13539
