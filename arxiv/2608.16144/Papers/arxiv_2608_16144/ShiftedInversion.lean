module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.LaplaceEstimates

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Shifted Fourier Inversion on Lattices via Entire MGF Extensions

This module establishes the entire complex extension, periodicity, and horizontal contour-shift
inversion formulas from Section 6 (`lem:phi-phi_n-extension`, `lem:periodicity of F_n`, `lem:+iy`,
and `eq:inversion 1`) of Zhen Fu and Jiange Li, *"Central limit theorem in Rényi divergence for
lattice random variables"* (`arXiv:2608.16144`):

## Main declarations

* `Papers.arxiv_2608_16144.shiftedInvIntegrand`: complex integrand
  $F_{n,k}(z) = e^{-i z x_{n,k}} L(i z / \sqrt{n})^n$.
* `Papers.arxiv_2608_16144.differentiable_complexCharFun_of_integrable`: entire analyticity of
  $\phi(z) = \mathbb{E}[e^{i z X}]$ and $\phi_n(z) = \mathbb{E}[e^{i z S_n}]$ whenever all real
  exponential moments of $X$ are finite (`lem:phi-phi_n-extension`).
* `Papers.arxiv_2608_16144.shiftedInvIntegrand_periodic`: $2\pi / \delta_n$-periodicity of
  $F_{n,k}(z)$ (`lem:periodicity of F_n`).
* `Papers.arxiv_2608_16144.intervalIntegral_shiftedInvIntegrand_add_mul_I`: horizontal contour
  shift identity along $[-\pi / \delta_n, \pi / \delta_n]$ (`lem:+iy`).
* `Papers.arxiv_2608_16144.sumMass_eq_shifted_fourier_integral`: shifted Fourier inversion formula
  for $p_{n,k}$ (`eq:inversion 1`).

## Source correspondence

* Section 6 (`lem:phi-phi_n-extension`, `lem:periodicity of F_n`, `lem:+iy`, `eq:+iy`, and
  `eq:inversion 1`), lines 1342--1460 of `Renyi_CLT.tex`
  (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Entire Extensions of Characteristic Functions (`lem:phi-phi_n-extension`) -/

/-- Entire complex characteristic function integrand
`F_{n,k}(z) = exp(-I * z * x_{n,k}) * (complexMGF id μ (I * z / √n)) ^ n`. -/
def shiftedInvIntegrand (μ : Measure ℝ) (a h : ℝ) (n : ℕ) (k : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * z * (latticePoint a h n k : ℂ)) *
    (complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ))) ^ n

/-- Definitional unfolding of `shiftedInvIntegrand`. -/
theorem shiftedInvIntegrand_def (μ : Measure ℝ) (a h : ℝ) (n : ℕ) (k : ℤ) (z : ℂ) :
    shiftedInvIntegrand μ a h n k z =
      Complex.exp (-Complex.I * z * (latticePoint a h n k : ℂ)) *
        (complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ))) ^ n := rfl

/-- Complex characteristic function `z ↦ ∫ ω, exp(I * z * X 0 ω) ∂P` agrees with
`complexMGF (X 0) P (I * z)` and is entire whenever all real exponential moments exist. -/
theorem differentiable_complexCharFun_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ}
    (h_law : ∀ i, P.map (X i) = μ)
    (hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) :
    Differentiable ℂ (fun z : ℂ ↦ complexMGF id μ (Complex.I * z)) ∧
      ∀ n : ℕ,
        Differentiable ℂ (fun z : ℂ ↦ (complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ))) ^ n) ∧
        ∀ z : ℂ, complexMGF id μ (Complex.I * z) =
          ∫ ω, Complex.exp (Complex.I * z * (X 0 ω : ℂ)) ∂P := by
  have hd : Differentiable ℂ (complexMGF id μ) := differentiable_complexMGF_id hint
  have h1 : Differentiable ℂ (fun z : ℂ ↦ complexMGF id μ (Complex.I * z)) :=
    hd.comp (differentiable_id.const_mul Complex.I)
  refine ⟨h1, fun n ↦ ⟨(hd.comp ((differentiable_id.const_mul Complex.I).div_const _)).pow n,
    fun z ↦ ?_⟩⟩
  rw [← h_law 0, complexMGF]
  simp only [id_eq]
  have hc : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ)) := by fun_prop
  rw [integral_map (hX 0) hc.aestronglyMeasurable]

/-- Entire differentiability of `shiftedInvIntegrand μ a h n k` under all-real exponential
integrability of `μ`. -/
theorem differentiable_shiftedInvIntegrand {μ : Measure ℝ}
    (hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ)
    (a h : ℝ) (n : ℕ) (k : ℤ) :
    Differentiable ℂ (shiftedInvIntegrand μ a h n k) := by
  have hd : Differentiable ℂ (complexMGF id μ) := differentiable_complexMGF_id hint
  rw [show shiftedInvIntegrand μ a h n k = fun z : ℂ ↦
      Complex.exp (-Complex.I * z * (latticePoint a h n k : ℂ)) *
        (complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ))) ^ n from
    funext (shiftedInvIntegrand_def μ a h n k)]
  exact (((differentiable_id.const_mul (-Complex.I)).mul_const _).cexp).mul
    ((hd.comp ((differentiable_id.const_mul Complex.I).div_const _)).pow n)

/-- On real arguments `u : ℝ`, `complexMGF id μ (I * u / √n) ^ n` equals
`charFun (normalizedSumLaw P X n) u`. -/
theorem complexMGF_pow_eq_charFun_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (u : ℝ) :
    (complexMGF id μ (Complex.I * (u : ℂ) / (Real.sqrt n : ℂ))) ^ n =
      charFun (normalizedSumLaw P X n) u := by
  rw [charFun_normalizedSumLaw h_indep hX h_law u]
  congr 1
  rw [charFun_apply_real, complexMGF]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, Complex.ofReal_div]
  ring_nf

/-- On `z = u + I * y` (`u, y : ℝ`), `shiftedInvIntegrand` agrees with
`exp(-I * (u + I * y) * x_{n,k}) * (complexMGF id μ ((I * u - y) / √n)) ^ n`. -/
theorem complexMGF_I_mul_add_mul_I (μ : Measure ℝ) (u y : ℝ) (n : ℕ) :
    complexMGF id μ (Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I) / (Real.sqrt n : ℂ)) =
      complexMGF id μ ((-(y / Real.sqrt n) : ℝ) + ((u / Real.sqrt n : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ### 2. Lattice Periodicity (`lem:periodicity of F_n`) -/

private lemma cexp_two_pi_mul_I_div_h_ae {μ : Measure ℝ} {a h : ℝ} (hlat : IsLatticeLaw μ a h) :
    ∀ᵐ x : ℝ ∂μ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (h : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (h : ℂ)) := by
  filter_upwards [hlat.ae_mem_range] with x hx
  rcases hx with ⟨m, rfl⟩
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlat.pos_span.ne'
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a + (m : ℝ) * h : ℝ) : ℂ) / (h : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (h : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hh_ne]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of `complexMGF id μ (I * z / √n) ^ n` under horizontal shifts by `2π / δ_n`. -/
theorem complexMGF_pow_add_period {μ : Measure ℝ} {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (complexMGF id μ
        (Complex.I * (z + (2 * Real.pi / latticeSpanN h n : ℂ)) / (Real.sqrt n : ℂ))) ^ n =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (a : ℂ) / (h : ℂ)) *
        (complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ))) ^ n := by
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlat.pos_span.ne'
  have hsqn_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hterm : Complex.I * (z + (2 * Real.pi / latticeSpanN h n : ℂ)) / (Real.sqrt n : ℂ) =
      Complex.I * z / (Real.sqrt n : ℂ) + 2 * (Real.pi : ℂ) * Complex.I / (h : ℂ) := by
    rw [latticeSpanN_def]
    push_cast
    field_simp [hh_ne, hsqn_ne]
  have hint_eq : complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I / (h : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (h : ℂ)) *
        complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ)) := by
    rw [complexMGF, complexMGF, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [cexp_two_pi_mul_I_div_h_ae hlat] with x hx
    simp only [id_eq]
    have hadd : (Complex.I * z / (Real.sqrt n : ℂ) + 2 * (Real.pi : ℂ) * Complex.I / (h : ℂ)) *
        (x : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (h : ℂ) +
          (Complex.I * z / (Real.sqrt n : ℂ)) * (x : ℂ) := by ring
    rw [hadd, Complex.exp_add, hx]
  rw [hterm, hint_eq, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- `shiftedInvIntegrand μ a h n k` is `2π / δ_n`-periodic in `ℂ` (`lem:periodicity of F_n`). -/
theorem shiftedInvIntegrand_periodic {μ : Measure ℝ} {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (z : ℂ) :
    shiftedInvIntegrand μ a h n k (z + (2 * Real.pi / latticeSpanN h n : ℂ)) =
      shiftedInvIntegrand μ a h n k z := by
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlat.pos_span.ne'
  have hsqn_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [shiftedInvIntegrand_def, shiftedInvIntegrand_def, complexMGF_pow_add_period hlat hn z]
  have harg : -Complex.I * (z + (2 * Real.pi / latticeSpanN h n : ℂ)) *
      (latticePoint a h n k : ℂ) =
      -Complex.I * z * (latticePoint a h n k : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (a : ℂ) / (h : ℂ) -
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [latticePoint_def, latticeSpanN_def]
    push_cast
    field_simp [hh_ne, hsqn_ne]
    ring
  rw [harg, sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
    show -((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc Complex.exp (-Complex.I * z * (latticePoint a h n k : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (a : ℂ) / (h : ℂ))) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (a : ℂ) / (h : ℂ)) *
          (complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ))) ^ n)
      = Complex.exp (-Complex.I * z * (latticePoint a h n k : ℂ)) *
          (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (a : ℂ) / (h : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (a : ℂ) / (h : ℂ))) *
          (complexMGF id μ (Complex.I * z / (Real.sqrt n : ℂ))) ^ n := by ring
    _ = _ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### 3. Horizontal Contour Shift and Shifted Inversion (`lem:+iy`, `eq:inversion 1`) -/

/-- Horizontal contour-shift identity (`lem:+iy`, `eq:+iy`):
`∫ u in (-π/δ_n)..(π/δ_n), F_{n,k}(u) = ∫ u in (-π/δ_n)..(π/δ_n), F_{n,k}(u + I * y)`. -/
theorem intervalIntegral_shiftedInvIntegrand_add_mul_I {μ : Measure ℝ}
    (hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (y : ℝ) :
    ∫ u in (-Real.pi / latticeSpanN h n)..(Real.pi / latticeSpanN h n),
        shiftedInvIntegrand μ a h n k u =
      ∫ u in (-Real.pi / latticeSpanN h n)..(Real.pi / latticeSpanN h n),
        shiftedInvIntegrand μ a h n k ((u : ℂ) + (y : ℂ) * Complex.I) := by
  let δ : ℝ := latticeSpanN h n
  let F : ℂ → ℂ := shiftedInvIntegrand μ a h n k
  have hF_diff : Differentiable ℂ F := differentiable_shiftedInvIntegrand hint a h n k
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((-Real.pi / δ : ℝ) : ℂ) ((Real.pi / δ : ℝ) + (y : ℂ) * Complex.I) hF_diff.differentiableOn
  have hre1 : ((-Real.pi / δ : ℝ) : ℂ).re = -Real.pi / δ := rfl
  have him1 : ((-Real.pi / δ : ℝ) : ℂ).im = 0 := rfl
  have hre2 : (((Real.pi / δ : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = Real.pi / δ := by simp
  have him2 : (((Real.pi / δ : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [hre1, him1, hre2, him2] at hcauchy
  have hδ_ne : δ ≠ 0 := (latticeSpanN_pos hlat.pos_span hn).ne'
  have hper_vert : ∀ s : ℝ,
      F ((Real.pi : ℂ) / (δ : ℂ) + (s : ℂ) * Complex.I) =
        F (-(Real.pi : ℂ) / (δ : ℂ) + (s : ℂ) * Complex.I) := fun s ↦ by
    have hshift : (Real.pi : ℂ) / (δ : ℂ) + (s : ℂ) * Complex.I =
        (-(Real.pi : ℂ) / (δ : ℂ) + (s : ℂ) * Complex.I) + (2 * Real.pi / δ : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr hδ_ne]; ring
    rw [hshift]
    simpa [F, δ] using shiftedInvIntegrand_periodic hlat hn k
      (-(Real.pi : ℂ) / (δ : ℂ) + (s : ℂ) * Complex.I)
  have hvert : (Complex.I • ∫ s in (0 : ℝ)..y, F ((Real.pi : ℂ) / (δ : ℂ) + (s : ℂ) * Complex.I)) -
      (Complex.I • ∫ s in (0 : ℝ)..y, F (-(Real.pi : ℂ) / (δ : ℂ) + (s : ℂ) * Complex.I)) = 0 := by
    simp_rw [hper_vert, sub_self]
  have hbot : (fun u : ℝ ↦ F ((u : ℂ) + (0 : ℝ) * Complex.I)) = fun u : ℝ ↦ F u := by
    ext u; simp
  simp only [Complex.ofReal_div, Complex.ofReal_neg, hbot, smul_eq_mul] at hcauchy hvert
  linear_combination hcauchy - hvert

/-- Shifted Fourier inversion formula (`eq:inversion 1`): for every `y : ℝ`,
`(p_{n,k} : ℂ) = exp(y * x_{n,k}) * (δ_n / (2π)) *
  ∫ u in (-π/δ_n)..(π/δ_n), exp(-I * u * x_{n,k}) * (complexMGF id μ ((I * u - y) / √n)) ^ n`. -/
theorem sumMass_eq_shifted_fourier_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ}
    (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (y : ℝ) :
    (sumMass P X a h n k : ℂ) =
      (Real.exp (y * latticePoint a h n k) : ℂ) * ((latticeSpanN h n / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u in (-Real.pi / latticeSpanN h n)..(Real.pi / latticeSpanN h n),
          Complex.exp (-Complex.I * (u : ℂ) * (latticePoint a h n k : ℂ)) *
            (complexMGF id μ
              ((Complex.I * (u : ℂ) - (y : ℂ)) / (Real.sqrt n : ℂ))) ^ n := by
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hlat_n := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
  have hinv := hlat_n.ofReal_measureReal_singleton_eq_inv_two_pi_mul_intervalIntegral_charFun k
  rw [← latticePoint_eq_add, ← sumMass_def] at hinv
  have hcf : ∫ u in (-Real.pi / latticeSpanN h n)..(Real.pi / latticeSpanN h n),
      Complex.exp (-Complex.I * (u : ℂ) * (latticePoint a h n k : ℂ)) *
        charFun (normalizedSumLaw P X n) u =
      ∫ u in (-Real.pi / latticeSpanN h n)..(Real.pi / latticeSpanN h n),
        shiftedInvIntegrand μ a h n k u := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [shiftedInvIntegrand_def, complexMGF_pow_eq_charFun_normalizedSumLaw h_indep hX h_law u]
  rw [hcf, intervalIntegral_shiftedInvIntegrand_add_mul_I hint hlat hn k y] at hinv
  rw [hinv]
  have hrewrite : (fun u : ℝ ↦ shiftedInvIntegrand μ a h n k ((u : ℂ) + (y : ℂ) * Complex.I)) =
      fun u : ℝ ↦ (Real.exp (y * latticePoint a h n k) : ℂ) *
        (Complex.exp (-Complex.I * (u : ℂ) * (latticePoint a h n k : ℂ)) *
          (complexMGF id μ
            ((Complex.I * (u : ℂ) - (y : ℂ)) / (Real.sqrt n : ℂ))) ^ n) := by
    ext u
    rw [shiftedInvIntegrand_def]
    have h1 : -Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I) * (latticePoint a h n k : ℂ) =
        ((y * latticePoint a h n k : ℝ) : ℂ) +
          -Complex.I * (u : ℂ) * (latticePoint a h n k : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    have h2 : Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I) / (Real.sqrt n : ℂ) =
        (Complex.I * (u : ℂ) - (y : ℂ)) / (Real.sqrt n : ℂ) := by
      ring_nf; simp only [Complex.I_sq]; ring
    rw [h1, Complex.exp_add, Complex.ofReal_exp, h2, mul_assoc]
  rw [hrewrite, intervalIntegral.integral_const_mul]
  push_cast
  ring

end Papers.arxiv_2608_16144
