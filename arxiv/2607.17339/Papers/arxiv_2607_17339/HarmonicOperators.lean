module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schütz, Fabia Bayer, Remco I.
   Leine, "Koopman-based stability analysis of differential-algebraic equations with applications
   to frictional multibody systems", arXiv:2607.17339v1, https://arxiv.org/abs/2607.17339v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2607_17339.MultibodyDAE
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.FourierCoeffOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Periodic DAE Solutions and Harmonic Balance Fourier Operators

Formalization of the first half of Section 3 (`\label{ch:HBM}`) of Alexander Schütz, Fabia Bayer,
and Remco I. Leine, *Koopman-based stability analysis of differential-algebraic equations with
applications to frictional multibody systems* (`arXiv:2607.17339`,
`main.tex`, lines 173–207).

## Main declarations

* `IsPeriodicDAESol`, `isPeriodicDAESol_const`, `isPeriodicDAESol_nat_mul`,
  `common_period_subharmonic`: periodic DAE solutions, equilibria, and subharmonic common periods.
* `harmFreq`, `harmFreqEquiv`, `angularFreq`, `fourierSynthesis`, `fourierAnalysis`:
  harmonic index, angular frequency `2π / T`, Fourier synthesis `ℱ⁻¹`, and truncated analysis `ℱ`.
* `realFourierSynthesis`, `complexToRealHBM`, `realToComplexHBM`,
  `fourierSynthesis_eq_realFourierSynthesis`, `complexToRealHBM_im_eq_zero_iff`: complex/real
  `LinearEquiv` and Hermitian reality equivalence.
* `fourierAnalysis_fourierSynthesis`, `fourierProj`, `fourierProj_idempotent`,
  `fourierAnalysis_sub_fourierProj`, `integral_conj_fourierSynthesis_dot_sub_fourierProj`,
  `integral_conj_fourierProj_dot_eq`: left inversion `ℱ ∘ ℱ⁻¹ = id` and self-adjoint projection.

## Source correspondence

* Lines 180–183: `IsPeriodicDAESol`, `isPeriodicDAESol_const`, `common_period_subharmonic`.
* `\label{eq:def_xp:cplx}`, `\label{eq:def_xp:real}` (lines 191–201): `harmFreq`, `angularFreq`,
  `fourierSynthesis`, `fourierAnalysis`, `realFourierSynthesis`, `complexToRealHBM`,
  `realToComplexHBM`, `fourierSynthesis_eq_realFourierSynthesis`, `complexToRealHBM_im_eq_zero_iff`.
* Line 205: `fourierAnalysis_fourierSynthesis`, `fourierProj`, `fourierProj_idempotent`,
  `fourierAnalysis_sub_fourierProj`, `integral_conj_fourierProj_dot_eq`.
-/

public section

namespace Papers.arxiv_2607_17339

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate Interval

private theorem continuous_finsetSum' {α M ι' : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι')
    {g : ι' → α → M} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finsetSum' {E ι' : Type*} [NormedAddCommGroup E]
    (s : Finset ι') {a b : ℝ} {g : ι' → ℝ → E}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a₀ s ha₀ ih =>
    simp_rw [Finset.sum_insert ha₀]
    exact (hg a₀ (Finset.mem_insert_self a₀ s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem continuous_fourier_coe (T : ℝ) (m : ℤ) :
    Continuous (fun t : ℝ ↦ fourier m (t : AddCircle T)) :=
  (fourier m).continuous.comp (AddCircle.continuous_mk' T)

/-! ## 1. Periodic, Equilibrium, and Subharmonic DAE Solutions -/

section PeriodicSolutions

/-- A `T`-periodic classical solution of the first-order DAE `A *ᵥ ẋ = f(t, x)`. -/
def IsPeriodicDAESol {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (f : ℝ → (ι → ℝ) → (ι → ℝ)) (T : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  IsFirstOrderDAESol A f x ∧ Function.Periodic x T

theorem isPeriodicDAESol_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (f : ℝ → (ι → ℝ) → (ι → ℝ)) (T : ℝ) (x : ℝ → ι → ℝ) :
    IsPeriodicDAESol A f T x = (IsFirstOrderDAESol A f x ∧ Function.Periodic x T) := by rfl

@[simp, grind =] theorem isPeriodicDAESol_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (f : ℝ → (ι → ℝ) → (ι → ℝ)) (T : ℝ) (x : ℝ → ι → ℝ) :
    IsPeriodicDAESol A f T x ↔ IsFirstOrderDAESol A f x ∧ Function.Periodic x T := Iff.rfl

/-- A `T`-periodic DAE solution satisfies `x (t + T) = x t` for every `t : ℝ`. -/
theorem IsPeriodicDAESol.periodic {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {f : ℝ → (ι → ℝ) → (ι → ℝ)} {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsPeriodicDAESol A f T x)
    (t : ℝ) : x (t + T) = x t := hx.2 t

/-- Time-shifting a solution of a `T`-periodic DAE by `T` yields another DAE solution. -/
theorem isFirstOrderDAESol_shift_period {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {f : ℝ → (ι → ℝ) → (ι → ℝ)} {T : ℝ} (hf : ∀ y, Function.Periodic (fun t ↦ f t y) T)
    {x : ℝ → ι → ℝ} (hx : IsFirstOrderDAESol A f x) :
    IsFirstOrderDAESol A f (fun t ↦ x (t + T)) := by
  rw [isFirstOrderDAESol_iff] at hx ⊢
  intro t; obtain ⟨dx, hdx, heq⟩ := hx (t + T)
  exact ⟨dx, hasDerivAt_pi.mpr fun i ↦ (hasDerivAt_pi.mp hdx i).comp_add_const t T,
    heq.trans (hf (x (t + T)) t)⟩

/-- Forward uniqueness propagates `x T = x 0` to `x (t + T) = x t` for all `t ≥ 0`. -/
theorem periodic_nonneg_of_forward_unique {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {f : ℝ → (ι → ℝ) → (ι → ℝ)} {T : ℝ} (hf : ∀ y, Function.Periodic (fun t ↦ f t y) T)
    (huniq : ∀ x₁ x₂ : ℝ → ι → ℝ, IsFirstOrderDAESol A f x₁ → IsFirstOrderDAESol A f x₂ →
      x₁ 0 = x₂ 0 → ∀ t ≥ 0, x₁ t = x₂ t)
    {x : ℝ → ι → ℝ} (hx : IsFirstOrderDAESol A f x) (hx0 : x T = x 0) :
    ∀ t ≥ 0, x (t + T) = x t :=
  huniq (fun t ↦ x (t + T)) x (isFirstOrderDAESol_shift_period hf hx) hx (by simpa using hx0)

/-- Constant equilibria `x(t) ≡ xStar` with `f t xStar = 0` solve `IsPeriodicDAESol A f T`. -/
theorem isPeriodicDAESol_const {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (f : ℝ → (ι → ℝ) → (ι → ℝ)) {xStar : ι → ℝ} (hf : ∀ t : ℝ, f t xStar = 0) (T : ℝ) :
    IsPeriodicDAESol A f T (fun _ ↦ xStar) :=
  ⟨(isFirstOrderDAESol_iff _ _ _).mpr fun t ↦ ⟨0, hasDerivAt_const t xStar, by simp [hf t]⟩,
    fun _ ↦ rfl⟩

/-- Any `T`-periodic DAE solution is also `(q * T)`-periodic for every `q : ℕ`. -/
theorem isPeriodicDAESol_nat_mul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {f : ℝ → (ι → ℝ) → (ι → ℝ)} {T : ℝ} {x : ℝ → ι → ℝ} (hx : IsPeriodicDAESol A f T x)
    (q : ℕ) : IsPeriodicDAESol A f ((q : ℝ) * T) x := ⟨hx.1, hx.2.nat_mul q⟩

/-- Subharmonic/superharmonic common period when `p * T_f = q * T_x`. -/
theorem common_period_subharmonic {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {f : ℝ → (ι → ℝ) → (ι → ℝ)} {T_f T_x : ℝ} {x : ℝ → ι → ℝ}
    (hf : ∀ y, Function.Periodic (fun t ↦ f t y) T_f) (hx : IsPeriodicDAESol A f T_x x)
    {p q : ℕ} (hratio : (p : ℝ) * T_f = (q : ℝ) * T_x) :
    (∀ y, Function.Periodic (fun t ↦ f t y) ((p : ℝ) * T_f)) ∧
      IsPeriodicDAESol A f ((p : ℝ) * T_f) x :=
  ⟨fun y ↦ (hf y).nat_mul p, hratio ▸ isPeriodicDAESol_nat_mul hx q⟩

end PeriodicSolutions

/-! ## 2. Harmonic Index, Fourier Synthesis, and Truncated Fourier Analysis -/

section HarmonicOperators

/-- Signed harmonic frequency `(k : ℤ) - N` corresponding to index `k : Fin (2 * N + 1)`. -/
def harmFreq (N : ℕ) (k : Fin (2 * N + 1)) : ℤ := (k : ℤ) - (N : ℤ)
theorem harmFreq_def (N : ℕ) (k : Fin (2 * N + 1)) : harmFreq N k = (k : ℤ) - (N : ℤ) := by rfl
@[simp] theorem harmFreq_apply (N : ℕ) (k : Fin (2 * N + 1)) :
    harmFreq N k = (k : ℤ) - (N : ℤ) := by rfl
theorem harmFreq_zero (N : ℕ) : harmFreq N 0 = -(N : ℤ) := by simp
theorem harmFreq_mid (N : ℕ) : harmFreq N ⟨N, by omega⟩ = 0 := by simp
theorem harmFreq_last (N : ℕ) : harmFreq N ⟨2 * N, by omega⟩ = (N : ℤ) := by simp; omega
theorem strictMono_harmFreq (N : ℕ) : StrictMono (harmFreq N) :=
  fun _ _ h ↦ by simp only [harmFreq_def]; omega
theorem harmFreq_injective (N : ℕ) : Function.Injective (harmFreq N) :=
  (strictMono_harmFreq N).injective
theorem harmFreq_mem_Icc (N : ℕ) (k : Fin (2 * N + 1)) :
    harmFreq N k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  simp only [harmFreq_def, Finset.mem_Icc]; omega
theorem exists_harmFreq_of_mem_Icc {N : ℕ} {m : ℤ} (hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    ∃ k : Fin (2 * N + 1), harmFreq N k = m := by
  rw [Finset.mem_Icc] at hm
  exact ⟨⟨(m + N).toNat, by omega⟩, by simp only [harmFreq_def]; omega⟩

/-- Explicit equivalence between `Fin (2 * N + 1)` and `Finset.Icc (-(N : ℤ)) (N : ℤ)`. -/
def harmFreqEquiv (N : ℕ) : Fin (2 * N + 1) ≃ Finset.Icc (-(N : ℤ)) (N : ℤ) where
  toFun k := ⟨harmFreq N k, harmFreq_mem_Icc N k⟩
  invFun m := ⟨(m.1 + N).toNat, by have := Finset.mem_Icc.mp m.2; omega⟩
  left_inv k := by ext; simp only [harmFreq_def]; omega
  right_inv m := by ext; have := Finset.mem_Icc.mp m.2; simp only [harmFreq_def]; omega

theorem harmFreqEquiv_def (N : ℕ) (k : Fin (2 * N + 1)) :
    (harmFreqEquiv N k : ℤ) = harmFreq N k := by rfl
@[simp] theorem harmFreqEquiv_apply (N : ℕ) (k : Fin (2 * N + 1)) :
    (harmFreqEquiv N k : ℤ) = harmFreq N k := by rfl

/-- Angular frequency `ω = 2π / T` for period `T`. -/
noncomputable def angularFreq (T : ℝ) : ℝ := 2 * Real.pi / T
theorem angularFreq_def (T : ℝ) : angularFreq T = 2 * Real.pi / T := by rfl
theorem angularFreq_pos {T : ℝ} (hT : 0 < T) : 0 < angularFreq T := div_pos Real.two_pi_pos hT
theorem angularFreq_ne_zero {T : ℝ} (hT : T ≠ 0) : angularFreq T ≠ 0 :=
  div_ne_zero Real.two_pi_pos.ne' hT
theorem angularFreq_mul_period {T : ℝ} (hT : T ≠ 0) : angularFreq T * T = 2 * Real.pi :=
  div_mul_cancel₀ _ hT

theorem fourier_coe_eq_exp (T : ℝ) (m : ℤ) (t : ℝ) : fourier m (t : AddCircle T) =
    Complex.exp (Complex.I * (m : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply, angularFreq_def]; push_cast; ring_nf

/-- Complex Fourier synthesis `\eqref{eq:def_xp:cplx}`. -/
noncomputable def fourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ)
    (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  ∑ k : Fin (2 * N + 1),
    X (k, i) * Complex.exp (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * (t : ℂ))
theorem fourierSynthesis_def {ι : Type*} (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ)
    (i : ι) : fourierSynthesis N T X t i = ∑ k : Fin (2 * N + 1), X (k, i) *
      Complex.exp (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) := by rfl
@[simp] theorem fourierSynthesis_apply {ι : Type*} (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ)
    (t : ℝ) (i : ι) : fourierSynthesis N T X t i = ∑ k : Fin (2 * N + 1), X (k, i) *
      Complex.exp (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) := by rfl

theorem fourierSynthesis_eq_sum_fourier {ι : Type*} (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ)
    (t : ℝ) (i : ι) : fourierSynthesis N T X t i =
      ∑ k : Fin (2 * N + 1), X (k, i) * fourier (harmFreq N k) (t : AddCircle T) := by
  simp only [fourierSynthesis_def, fourier_coe_eq_exp]

theorem fourierSynthesis_add {ι : Type*} (N : ℕ) (T : ℝ) (X Y : Fin (2 * N + 1) × ι → ℂ) :
    fourierSynthesis N T (X + Y) = fourierSynthesis N T X + fourierSynthesis N T Y := by
  ext t i; simp [add_mul, Finset.sum_add_distrib]

theorem fourierSynthesis_smul {ι : Type*} (N : ℕ) (T : ℝ) (c : ℂ) (X : Fin (2 * N + 1) × ι → ℂ) :
    fourierSynthesis N T (c • X) = c • fourierSynthesis N T X := by
  ext t i; simp [mul_assoc, Finset.mul_sum]

@[simp] theorem fourierSynthesis_zero {ι : Type*} (N : ℕ) (T : ℝ) :
    fourierSynthesis (ι := ι) N T 0 = 0 := by ext t i; simp

theorem periodic_fourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) :
    Function.Periodic (fourierSynthesis N T X) T := by
  intro t; ext i; simp only [fourierSynthesis_eq_sum_fourier, AddCircle.coe_add_period]

theorem continuous_fourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) :
    Continuous (fourierSynthesis N T X) := continuous_pi fun i ↦ by
  simp_rw [fourierSynthesis_eq_sum_fourier]
  exact continuous_finsetSum' _ fun k _ ↦ continuous_const.mul (continuous_fourier_coe T _)

theorem contDiff_fourierSynthesis {ι : Type*} [Fintype ι] (N : ℕ) (T : ℝ)
    (X : Fin (2 * N + 1) × ι → ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fourierSynthesis N T X) :=
  contDiff_pi.mpr fun i ↦ by
    simp only [fourierSynthesis_def]
    exact ContDiff.sum fun k _ ↦
      contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)

theorem hasDerivAt_fourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ)
    (t : ℝ) : HasDerivAt (fun s ↦ fourierSynthesis N T X s) (fun i ↦ ∑ k : Fin (2 * N + 1),
      (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) * X (k, i) *
        Complex.exp (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * (t : ℂ))) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_; simp only [fourierSynthesis_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦
      Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * (s : ℂ))
      (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul _
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    ((Complex.hasDerivAt_exp _).comp t hlin).const_mul (X (k, i))

theorem deriv_fourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) :
    deriv (fun s ↦ fourierSynthesis N T X s) t = fun i ↦ ∑ k : Fin (2 * N + 1),
      (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ)) * X (k, i) *
        Complex.exp (Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * (t : ℂ)) := by
  have h := hasDerivAt_pi.mp (hasDerivAt_fourierSynthesis N T X t)
  rw [deriv_pi fun i ↦ (h i).differentiableAt]; exact funext fun i ↦ (h i).deriv

/-- Truncated Fourier analysis operator `ℱ` via `fourierCoeffOn` on `[0, T]`. -/
noncomputable def fourierAnalysis {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ → ι → ℂ)
    (ki : Fin (2 * N + 1) × ι) : ℂ := fourierCoeffOn hT (fun t ↦ x t ki.2) (harmFreq N ki.1)
theorem fourierAnalysis_def {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ → ι → ℂ)
    (ki : Fin (2 * N + 1) × ι) :
    fourierAnalysis hT N x ki = fourierCoeffOn hT (fun t ↦ x t ki.2) (harmFreq N ki.1) := by rfl
@[simp] theorem fourierAnalysis_apply {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ → ι → ℂ)
    (ki : Fin (2 * N + 1) × ι) :
    fourierAnalysis hT N x ki = fourierCoeffOn hT (fun t ↦ x t ki.2) (harmFreq N ki.1) := by rfl

theorem fourierAnalysis_add {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) {x y : ℝ → ι → ℂ}
    (hx : ∀ i, IntervalIntegrable (fun t ↦ x t i) volume 0 T)
    (hy : ∀ i, IntervalIntegrable (fun t ↦ y t i) volume 0 T) :
    fourierAnalysis hT N (x + y) = fourierAnalysis hT N x + fourierAnalysis hT N y := by
  ext ⟨k, i⟩; simpa [fourierAnalysis_def] using TauCeti.fourierCoeffOn_add hT (hx i) (hy i) _

theorem fourierAnalysis_sub {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) {x y : ℝ → ι → ℂ}
    (hx : ∀ i, IntervalIntegrable (fun t ↦ x t i) volume 0 T)
    (hy : ∀ i, IntervalIntegrable (fun t ↦ y t i) volume 0 T) :
    fourierAnalysis hT N (x - y) = fourierAnalysis hT N x - fourierAnalysis hT N y := by
  ext ⟨k, i⟩; simpa [fourierAnalysis_def] using TauCeti.fourierCoeffOn_sub hT (hx i) (hy i) _

theorem fourierAnalysis_smul {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (c : ℂ) (x : ℝ → ι → ℂ) :
    fourierAnalysis hT N (c • x) = c • fourierAnalysis hT N x := by
  ext ⟨k, i⟩
  simpa [fourierAnalysis_def, smul_eq_mul] using fourierCoeffOn.const_mul (fun t ↦ x t i) c _ hT

end HarmonicOperators

/-! ## 3. Real vs Complex Fourier Series Equivalence -/

section RealComplexEquivalence

/-- Index `N` of the constant (`k = 0`) harmonic mode in `Fin (2 * N + 1)`. -/
def harmMidIdx (N : ℕ) : Fin (2 * N + 1) := ⟨N, by omega⟩
/-- Index `N + 1 + k` of the `(k + 1)`-th positive harmonic mode in `Fin (2 * N + 1)`. -/
def harmPosIdx (N : ℕ) (k : Fin N) : Fin (2 * N + 1) := ⟨N + 1 + k.1, by omega⟩
/-- Index `N - 1 - k` of the `(k + 1)`-th negative harmonic mode in `Fin (2 * N + 1)`. -/
def harmNegIdx (N : ℕ) (k : Fin N) : Fin (2 * N + 1) := ⟨N - 1 - k.1, by omega⟩
theorem harmMidIdx_def (N : ℕ) : harmMidIdx N = ⟨N, by omega⟩ := by rfl
theorem harmPosIdx_def (N : ℕ) (k : Fin N) : harmPosIdx N k = ⟨N + 1 + k.1, by omega⟩ := by rfl
theorem harmNegIdx_def (N : ℕ) (k : Fin N) : harmNegIdx N k = ⟨N - 1 - k.1, by omega⟩ := by rfl

theorem harmFreq_harmMidIdx (N : ℕ) : harmFreq N (harmMidIdx N) = 0 := by
  simp only [harmFreq_def, harmMidIdx_def]; omega
theorem harmFreq_harmPosIdx (N : ℕ) (k : Fin N) :
    harmFreq N (harmPosIdx N k) = (k.1 : ℤ) + 1 := by
  simp only [harmFreq_def, harmPosIdx_def]; omega
theorem harmFreq_harmNegIdx (N : ℕ) (k : Fin N) :
    harmFreq N (harmNegIdx N k) = -((k.1 : ℤ) + 1) := by
  simp only [harmFreq_def, harmNegIdx_def]; omega

private def harmIndexEquiv (N : ℕ) : Unit ⊕ Fin N ⊕ Fin N ≃ Fin (2 * N + 1) where
  toFun
    | Sum.inl () => harmMidIdx N
    | Sum.inr (Sum.inl k) => harmPosIdx N k
    | Sum.inr (Sum.inr k) => harmNegIdx N k
  invFun p :=
    if h₁ : p.1 < N then Sum.inr (Sum.inr ⟨N - 1 - p.1, by omega⟩)
    else if h₂ : p.1 = N then Sum.inl ()
    else Sum.inr (Sum.inl ⟨p.1 - (N + 1), by have hp := p.isLt; omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | k | k
    · simp [harmMidIdx_def]
    · have hk := k.isLt
      have h1 : ¬ (N + 1 + k.1 < N) := by omega
      have h2 : N + 1 + k.1 ≠ N := by omega
      simp only [harmPosIdx_def, dite_eq_right h1, dite_eq_right h2]
      congr 1; congr 1; exact Fin.ext (by dsimp; omega)
    · have hk := k.isLt
      have h1 : N - 1 - k.1 < N := by omega
      simp only [harmNegIdx_def, dite_eq_left h1]
      congr 1; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    have hp := p.isLt; simp only [harmNegIdx_def, harmMidIdx_def, harmPosIdx_def]
    split_ifs <;> exact Fin.ext (by dsimp; omega)

/-- Real-trigonometric Fourier synthesis `\eqref{eq:def_xp:real}`. -/
noncomputable def realFourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ) (X₀ : ι → ℂ)
    (Xc Xs : Fin N → ι → ℂ) (t : ℝ) (i : ι) : ℂ := X₀ i + ∑ k : Fin N,
  (Xc k i * (Real.cos ((k.1 + 1 : ℝ) * angularFreq T * t) : ℂ) +
    Xs k i * (Real.sin ((k.1 + 1 : ℝ) * angularFreq T * t) : ℂ))
theorem realFourierSynthesis_def {ι : Type*} (N : ℕ) (T : ℝ) (X₀ : ι → ℂ) (Xc Xs : Fin N → ι → ℂ)
    (t : ℝ) (i : ι) : realFourierSynthesis N T X₀ Xc Xs t i = X₀ i + ∑ k : Fin N,
      (Xc k i * (Real.cos ((k.1 + 1 : ℝ) * angularFreq T * t) : ℂ) +
        Xs k i * (Real.sin ((k.1 + 1 : ℝ) * angularFreq T * t) : ℂ)) := by rfl
@[simp] theorem realFourierSynthesis_apply {ι : Type*} (N : ℕ) (T : ℝ) (X₀ : ι → ℂ)
    (Xc Xs : Fin N → ι → ℂ) (t : ℝ) (i : ι) : realFourierSynthesis N T X₀ Xc Xs t i =
      X₀ i + ∑ k : Fin N, (Xc k i * (Real.cos ((k.1 + 1 : ℝ) * angularFreq T * t) : ℂ) +
        Xs k i * (Real.sin ((k.1 + 1 : ℝ) * angularFreq T * t) : ℂ)) := by rfl

/-- Explicit `LinearEquiv` mapping complex `(X_k)_{k=-N}^N` to real `(X₀, Xc, Xs)`. -/
noncomputable def complexToRealHBM {ι : Type*} (N : ℕ) :
    (Fin (2 * N + 1) × ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) × (Fin N → ι → ℂ) × (Fin N → ι → ℂ) where
  toFun X := (fun i ↦ X (harmMidIdx N, i),
    fun k i ↦ X (harmPosIdx N k, i) + X (harmNegIdx N k, i),
    fun k i ↦ Complex.I * (X (harmPosIdx N k, i) - X (harmNegIdx N k, i)))
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp [smul_eq_mul] <;> ring
  invFun Z p :=
    if h₁ : p.1.1 < N then (1 / 2 : ℂ) *
      (Z.2.1 ⟨N - 1 - p.1.1, by omega⟩ p.2 + Complex.I * Z.2.2 ⟨N - 1 - p.1.1, by omega⟩ p.2)
    else if h₂ : p.1.1 = N then Z.1 p.2
    else (1 / 2 : ℂ) * (Z.2.1 ⟨p.1.1 - (N + 1), by have hp := p.1.isLt; omega⟩ p.2 -
      Complex.I * Z.2.2 ⟨p.1.1 - (N + 1), by have hp := p.1.isLt; omega⟩ p.2)
  left_inv X := by
    ext ⟨p, i⟩; dsimp only; have hlt := p.isLt
    by_cases h₁ : p.1 < N
    · have hp : harmNegIdx N ⟨N - 1 - p.1, by omega⟩ = p :=
        Fin.ext (by simp [harmNegIdx_def]; omega)
      rw [dite_eq_left h₁]; simp only [hp]; ring_nf; simp [Complex.I_sq]; ring
    · by_cases h₂ : p.1 = N
      · have hp : harmMidIdx N = p := Fin.ext (by simp [harmMidIdx_def, h₂])
        rw [dite_eq_right h₁, dite_eq_left h₂, hp]
      · have hp : harmPosIdx N ⟨p.1 - (N + 1), by omega⟩ = p :=
          Fin.ext (by simp [harmPosIdx_def]; omega)
        rw [dite_eq_right h₁, dite_eq_right h₂]; simp only [hp]; ring_nf; simp [Complex.I_sq]; ring
  right_inv Z := by
    rcases Z with ⟨X₀, Xc, Xs⟩
    refine Prod.ext (funext fun i ↦ by simp [harmMidIdx_def]) (Prod.ext ?_ ?_)
    · funext k i; have hk := k.isLt; simp only [harmPosIdx_def, harmNegIdx_def]
      split_ifs <;> try omega
      have ha : (⟨N + 1 + k.1 - (N + 1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
      have hb : (⟨N - 1 - (N - 1 - k.1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
      rw [ha, hb]; ring
    · funext k i; have hk := k.isLt; simp only [harmPosIdx_def, harmNegIdx_def]
      split_ifs <;> try omega
      have ha : (⟨N + 1 + k.1 - (N + 1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
      have hb : (⟨N - 1 - (N - 1 - k.1), by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
      rw [ha, hb]; ring_nf; simp [Complex.I_sq]

/-- Inverse linear equivalence converting `(X₀, Xc, Xs)` to complex Fourier coefficients. -/
noncomputable def realToComplexHBM {ι : Type*} (N : ℕ) :
    ((ι → ℂ) × (Fin N → ι → ℂ) × (Fin N → ι → ℂ)) ≃ₗ[ℂ] (Fin (2 * N + 1) × ι → ℂ) :=
  (complexToRealHBM (ι := ι) N).symm

theorem complexToRealHBM_def {ι : Type*} (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ) :
    complexToRealHBM N X = (fun i ↦ X (harmMidIdx N, i),
      fun k i ↦ X (harmPosIdx N k, i) + X (harmNegIdx N k, i),
      fun k i ↦ Complex.I * (X (harmPosIdx N k, i) - X (harmNegIdx N k, i))) := by rfl
theorem realToComplexHBM_def {ι : Type*} (N : ℕ)
    (Z : (ι → ℂ) × (Fin N → ι → ℂ) × (Fin N → ι → ℂ)) :
    realToComplexHBM N Z = (complexToRealHBM (ι := ι) N).symm Z := by rfl
@[simp] theorem complexToRealHBM_fst {ι : Type*} (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ) (i : ι) :
    (complexToRealHBM N X).1 i = X (harmMidIdx N, i) := by rfl
@[simp] theorem complexToRealHBM_snd_fst {ι : Type*} (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ)
    (k : Fin N) (i : ι) :
    (complexToRealHBM N X).2.1 k i = X (harmPosIdx N k, i) + X (harmNegIdx N k, i) := by rfl
@[simp] theorem complexToRealHBM_snd_snd {ι : Type*} (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ)
    (k : Fin N) (i : ι) : (complexToRealHBM N X).2.2 k i =
      Complex.I * (X (harmPosIdx N k, i) - X (harmNegIdx N k, i)) := by rfl

private theorem complex_pair_solve {a b c s : ℂ} (hc : a + b = c)
    (hs : Complex.I * (a - b) = s) :
    a = (1 / 2 : ℂ) * (c - Complex.I * s) ∧ b = (1 / 2 : ℂ) * (c + Complex.I * s) :=
  ⟨by linear_combination (1 / 2 : ℂ) * hc - (1 / 2 : ℂ) * Complex.I * hs +
      (1 / 2 : ℂ) * (a - b) * Complex.I_mul_I,
   by linear_combination (1 / 2 : ℂ) * hc + (1 / 2 : ℂ) * Complex.I * hs -
      (1 / 2 : ℂ) * (a - b) * Complex.I_mul_I⟩

@[simp] theorem realToComplexHBM_mid {ι : Type*} (N : ℕ) (X₀ : ι → ℂ) (Xc Xs : Fin N → ι → ℂ)
    (i : ι) : realToComplexHBM N (X₀, Xc, Xs) (harmMidIdx N, i) = X₀ i :=
  congrFun (congrArg Prod.fst ((complexToRealHBM (ι := ι) N).apply_symm_apply (X₀, Xc, Xs))) i

@[simp] theorem realToComplexHBM_pos {ι : Type*} (N : ℕ) (X₀ : ι → ℂ) (Xc Xs : Fin N → ι → ℂ)
    (k : Fin N) (i : ι) : realToComplexHBM N (X₀, Xc, Xs) (harmPosIdx N k, i) =
      (1 / 2 : ℂ) * (Xc k i - Complex.I * Xs k i) := by
  have h := (complexToRealHBM (ι := ι) N).apply_symm_apply (X₀, Xc, Xs)
  exact (complex_pair_solve (congrFun (congrFun (congrArg (fun z ↦ z.2.1) h) k) i)
    (congrFun (congrFun (congrArg (fun z ↦ z.2.2) h) k) i)).1

@[simp] theorem realToComplexHBM_neg {ι : Type*} (N : ℕ) (X₀ : ι → ℂ) (Xc Xs : Fin N → ι → ℂ)
    (k : Fin N) (i : ι) : realToComplexHBM N (X₀, Xc, Xs) (harmNegIdx N k, i) =
      (1 / 2 : ℂ) * (Xc k i + Complex.I * Xs k i) := by
  have h := (complexToRealHBM (ι := ι) N).apply_symm_apply (X₀, Xc, Xs)
  exact (complex_pair_solve (congrFun (congrFun (congrArg (fun z ↦ z.2.1) h) k) i)
    (congrFun (congrFun (congrArg (fun z ↦ z.2.2) h) k) i)).2

/-- Equivalence of `\eqref{eq:def_xp:cplx}` and real `\eqref{eq:def_xp:real}` synthesis. -/
theorem fourierSynthesis_eq_realFourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ)
    (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) :
    fourierSynthesis N T X t = realFourierSynthesis N T (complexToRealHBM N X).1
      (complexToRealHBM N X).2.1 (complexToRealHBM N X).2.2 t := by
  ext i
  rw [fourierSynthesis_def, realFourierSynthesis_def, ← (harmIndexEquiv N).sum_comp (fun p ↦
    X (p, i) * Complex.exp (Complex.I * (harmFreq N p : ℂ) * (angularFreq T : ℂ) * (t : ℂ)))]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, harmIndexEquiv, Equiv.coe_fn_mk, harmFreq_harmMidIdx, Int.cast_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, complexToRealHBM_fst]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : Complex.I * (harmFreq N (harmPosIdx N k) : ℂ) * (angularFreq T : ℂ) * (t : ℂ) =
      (((k.1 + 1 : ℝ) * angularFreq T * t : ℝ) : ℂ) * Complex.I := by
    simp only [harmFreq_harmPosIdx]; push_cast; ring
  have hn : Complex.I * (harmFreq N (harmNegIdx N k) : ℂ) * (angularFreq T : ℂ) * (t : ℂ) =
      ((-((k.1 + 1 : ℝ) * angularFreq T * t) : ℝ) : ℂ) * Complex.I := by
    simp only [harmFreq_harmNegIdx]; push_cast; ring
  rw [hp, hn, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, complexToRealHBM_snd_fst, complexToRealHBM_snd_snd]
  ring

/-- Real Fourier synthesis recovers complex Fourier synthesis via `realToComplexHBM`. -/
theorem realFourierSynthesis_eq_fourierSynthesis {ι : Type*} (N : ℕ) (T : ℝ)
    (X₀ : ι → ℂ) (Xc Xs : Fin N → ι → ℂ) (t : ℝ) : realFourierSynthesis N T X₀ Xc Xs t =
      fourierSynthesis N T (realToComplexHBM N (X₀, Xc, Xs)) t := by
  rw [fourierSynthesis_eq_realFourierSynthesis, realToComplexHBM_def,
    (complexToRealHBM (ι := ι) N).apply_symm_apply]

/-- Reality equivalence: `(X₀, Xc, Xs)` have zero imaginary parts iff `X` is Hermitian. -/
theorem complexToRealHBM_im_eq_zero_iff {ι : Type*} (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ) :
    ((∀ i, ((complexToRealHBM N X).1 i).im = 0) ∧
      (∀ k i, ((complexToRealHBM N X).2.1 k i).im = 0 ∧
        ((complexToRealHBM N X).2.2 k i).im = 0)) ↔
      ((∀ i, (X (harmMidIdx N, i)).im = 0) ∧
        (∀ k i, X (harmNegIdx N k, i) = star (X (harmPosIdx N k, i)))) := by
  refine ⟨fun ⟨h0, hcs⟩ ↦ ⟨h0, fun k i ↦ ?_⟩, fun ⟨h0, hstar⟩ ↦ ⟨h0, fun k i ↦ ?_⟩⟩
  · obtain ⟨hc, hs⟩ := hcs k i
    simp only [complexToRealHBM_snd_fst, complexToRealHBM_snd_snd, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.sub_re] at hc hs
    exact Complex.ext (by simp [sub_eq_zero.mp hs]) (by simp [add_eq_zero_iff_eq_neg.mp hc])
  · simp only [complexToRealHBM_snd_fst, complexToRealHBM_snd_snd, hstar k i]
    constructor <;> simp

/-- Hermitian-symmetric complex Fourier coefficients synthesize real-valued signals (`im = 0`). -/
theorem fourierSynthesis_im_eq_zero_of_hermitian {ι : Type*} (N : ℕ) (T : ℝ)
    {X : Fin (2 * N + 1) × ι → ℂ} (h0 : ∀ i, (X (harmMidIdx N, i)).im = 0)
    (hstar : ∀ k i, X (harmNegIdx N k, i) = star (X (harmPosIdx N k, i))) (t : ℝ) (i : ι) :
    (fourierSynthesis N T X t i).im = 0 := by
  obtain ⟨h₀, hcs⟩ := (complexToRealHBM_im_eq_zero_iff N X).mpr ⟨h0, hstar⟩
  rw [congrFun (fourierSynthesis_eq_realFourierSynthesis N T X t) i, realFourierSynthesis_def,
    Complex.add_im, h₀ i, zero_add, Complex.im_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      zero_add]
    rw [(hcs k i).1, (hcs k i).2]; ring

end RealComplexEquivalence

/-! ## 4. Fourier Inversion and `L²([0, T])` Orthogonal Projection -/

section InversionAndProjection

theorem fourierCoeffOn_finset_sum {ι' : Type*} {a b : ℝ} (hab : a < b) (s : Finset ι')
    (g : ι' → ℝ → ℂ) (hg : ∀ m ∈ s, IntervalIntegrable (g m) volume a b) (n : ℤ) :
    fourierCoeffOn hab (fun t ↦ ∑ m ∈ s, g m t) n = ∑ m ∈ s, fourierCoeffOn hab (g m) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierCoeffOn_eq_integral]
  | insert a₀ s ha₀ ih =>
    have ha₀_int := hg a₀ (Finset.mem_insert_self a₀ s)
    have hs_int := fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)
    simp_rw [Finset.sum_insert ha₀]
    rw [TauCeti.fourierCoeffOn_add hab ha₀_int (intervalIntegrable_finsetSum' s hs_int) n,
      ih hs_int]

theorem fourierCoeffOn_zero_fourier {T : ℝ} (hT : 0 < T) (m n : ℤ) :
    fourierCoeffOn hT (fun t : ℝ ↦ fourier m (t : AddCircle T)) n =
      (Pi.single m 1 : ℤ → ℂ) n := by
  have h := TauCeti.fourierCoeffOn_fourier hT m n; rwa [sub_zero] at h

theorem intervalIntegrable_fourier (T : ℝ) (m : ℤ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ fourier m (t : AddCircle T)) volume a b :=
  (continuous_fourier_coe T m).intervalIntegrable a b

/-- Exact left inversion `ℱ ∘ ℱ⁻¹ = id` on `Fin (2 * N + 1) × ι → ℂ`. -/
theorem fourierAnalysis_fourierSynthesis {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ)
    (X : Fin (2 * N + 1) × ι → ℂ) : fourierAnalysis hT N (fourierSynthesis N T X) = X := by
  ext ⟨k, i⟩
  rw [fourierAnalysis_def, show (fun t ↦ fourierSynthesis N T X t i) = fun t : ℝ ↦
      ∑ m : Fin (2 * N + 1), X (m, i) * fourier (harmFreq N m) (t : AddCircle T) from
    funext fun t ↦ fourierSynthesis_eq_sum_fourier N T X t i,
    fourierCoeffOn_finset_sum hT _ _ fun m _ ↦
      (intervalIntegrable_fourier T (harmFreq N m) 0 T).const_mul _]
  have hterm (m : Fin (2 * N + 1)) :
      fourierCoeffOn hT (fun t ↦ X (m, i) * fourier (harmFreq N m) (t : AddCircle T))
        (harmFreq N k) = if m = k then X (k, i) else 0 := by
    rw [fourierCoeffOn.const_mul, fourierCoeffOn_zero_fourier hT]
    simp only [Pi.single_apply, (harmFreq_injective N).eq_iff]
    by_cases h : m = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]; simp

/-- Orthogonal projection `ℱ⁻¹ ∘ ℱ` onto the span of harmonics `{-N, ..., N}`. -/
noncomputable def fourierProj {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ → ι → ℂ)
    (t : ℝ) (i : ι) : ℂ := fourierSynthesis N T (fourierAnalysis hT N x) t i
theorem fourierProj_def {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ → ι → ℂ) (t : ℝ) (i : ι) :
    fourierProj hT N x t i = fourierSynthesis N T (fourierAnalysis hT N x) t i := by rfl
@[simp] theorem fourierProj_apply {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ → ι → ℂ)
    (t : ℝ) (i : ι) :
    fourierProj hT N x t i = fourierSynthesis N T (fourierAnalysis hT N x) t i := by rfl

@[simp] theorem fourierAnalysis_fourierProj {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ)
    (x : ℝ → ι → ℂ) : fourierAnalysis hT N (fourierProj hT N x) = fourierAnalysis hT N x :=
  fourierAnalysis_fourierSynthesis hT N (fourierAnalysis hT N x)

/-- Idempotency `(ℱ⁻¹ ∘ ℱ)² = ℱ⁻¹ ∘ ℱ`. -/
theorem fourierProj_idempotent {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ → ι → ℂ) :
    fourierProj hT N (fourierProj hT N x) = fourierProj hT N x := by ext t i; simp

/-- The projection residual `x - ℱ⁻¹(ℱ(x))` vanishes under `ℱ`. -/
theorem fourierAnalysis_sub_fourierProj {ι : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ) {x : ℝ → ι → ℂ}
    (hx : ∀ i, IntervalIntegrable (fun t ↦ x t i) volume 0 T) :
    fourierAnalysis hT N (fun t i ↦ x t i - fourierProj hT N x t i) = 0 := by
  have hp : ∀ i, IntervalIntegrable (fun t ↦ fourierProj hT N x t i) volume 0 T :=
    fun i ↦ ((continuous_apply i).comp (continuous_fourierSynthesis N T _)).intervalIntegrable 0 T
  rw [show (fun t i ↦ x t i - fourierProj hT N x t i) = x - fourierProj hT N x from rfl,
    fourierAnalysis_sub hT N hx hp, fourierAnalysis_fourierProj, sub_self]

private theorem star_fourier_coe (T : ℝ) (m : ℤ) (t : ℝ) :
    star (fourier m (t : AddCircle T)) = fourier (-m) (t : AddCircle T) := by
  rw [Complex.star_def, ← fourier_neg]

private theorem integral_fourier_neg_mul {T : ℝ} (hT : 0 < T) (m : ℤ) (g : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..T, star (fourier m (t : AddCircle T)) * g t =
      (T : ℂ) * fourierCoeffOn hT g m := by
  rw [fourierCoeffOn_eq_integral, sub_zero]
  simp only [star_fourier_coe, smul_eq_mul, real_smul, Complex.ofReal_div, Complex.ofReal_one]
  rw [← mul_assoc, mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hT.ne'), one_mul]

/-- `L²([0, T])` inner product with a bandlimited signal equals coefficient pairing. -/
theorem integral_conj_fourierSynthesis_dot {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T) (N : ℕ)
    (Y : Fin (2 * N + 1) × ι → ℂ) {g : ℝ → ι → ℂ}
    (hg : ∀ i, IntervalIntegrable (fun t ↦ g t i) volume 0 T) :
    ∫ t in (0 : ℝ)..T, star (fourierSynthesis N T Y t) ⬝ᵥ g t =
      (T : ℂ) * (star Y ⬝ᵥ fourierAnalysis hT N g) := by
  have hdot (t : ℝ) : star (fourierSynthesis N T Y t) ⬝ᵥ g t = ∑ i : ι, ∑ k : Fin (2 * N + 1),
      star (Y (k, i)) * (star (fourier (harmFreq N k) (t : AddCircle T)) * g t i) := by
    simp only [dotProduct, Pi.star_apply, star_sum, fourierSynthesis_eq_sum_fourier, star_mul']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint (i : ι) (k : Fin (2 * N + 1)) : IntervalIntegrable
      (fun t ↦ star (Y (k, i)) * (star (fourier (harmFreq N k) (t : AddCircle T)) * g t i))
      volume 0 T := IntervalIntegrable.const_mul (by
    simpa only [star_fourier_coe, smul_eq_mul] using (hg i).fourier_smul T (-harmFreq N k)) _
  simp_rw [hdot]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    intervalIntegrable_finsetSum' _ fun k _ ↦ hint i k]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint i k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_fourier_neg_mul hT, fourierAnalysis_def]; ring

/-- `L²([0, T])` orthogonality of `x - fourierProj hT N x` to every bandlimited mode. -/
theorem integral_conj_fourierSynthesis_dot_sub_fourierProj {ι : Type*} [Fintype ι] {T : ℝ}
    (hT : 0 < T) (N : ℕ) (Y : Fin (2 * N + 1) × ι → ℂ) {x : ℝ → ι → ℂ}
    (hx : ∀ i, IntervalIntegrable (fun t ↦ x t i) volume 0 T) :
    ∫ t in (0 : ℝ)..T, star (fourierSynthesis N T Y t) ⬝ᵥ (x t - fourierProj hT N x t) = 0 := by
  have hsub : ∀ i, IntervalIntegrable (fun t ↦ (x - fourierProj hT N x) t i) volume 0 T :=
    fun i ↦ (hx i).sub (((continuous_apply i).comp
      (continuous_fourierSynthesis N T _)).intervalIntegrable 0 T)
  change ∫ t in (0 : ℝ)..T, star (fourierSynthesis N T Y t) ⬝ᵥ (x - fourierProj hT N x) t = 0
  rw [integral_conj_fourierSynthesis_dot hT N Y hsub,
    show fourierAnalysis hT N (x - fourierProj hT N x) = 0 from
      fourierAnalysis_sub_fourierProj hT N hx]; simp

/-- Self-adjointness of `fourierProj` in the `L²([0, T])` inner product. -/
theorem integral_conj_fourierProj_dot_eq {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T) (N : ℕ)
    {x y : ℝ → ι → ℂ} (hx : ∀ i, IntervalIntegrable (fun t ↦ x t i) volume 0 T)
    (hy : ∀ i, IntervalIntegrable (fun t ↦ y t i) volume 0 T) :
    ∫ t in (0 : ℝ)..T, star (fourierProj hT N x t) ⬝ᵥ y t =
      ∫ t in (0 : ℝ)..T, star (x t) ⬝ᵥ fourierProj hT N y t := by
  have hlhs := integral_conj_fourierSynthesis_dot hT N (fourierAnalysis hT N x) hy
  have hrhs_conj : star (∫ t in (0 : ℝ)..T, star (x t) ⬝ᵥ fourierProj hT N y t) =
      ∫ t in (0 : ℝ)..T, star (fourierProj hT N y t) ⬝ᵥ x t := by
    simp only [Complex.star_def]; rw [← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [dotProduct, mul_comm]
  have hconj : star (∫ t in (0 : ℝ)..T, star (x t) ⬝ᵥ fourierProj hT N y t) =
      star ((T : ℂ) * (star (fourierAnalysis hT N x) ⬝ᵥ fourierAnalysis hT N y)) := by
    rw [hrhs_conj]
    change ∫ t in (0 : ℝ)..T, star (fourierSynthesis N T (fourierAnalysis hT N y) t) ⬝ᵥ x t = _
    rw [integral_conj_fourierSynthesis_dot hT N (fourierAnalysis hT N y) hx]
    simp [dotProduct, mul_comm]
  exact hlhs.trans (star_injective hconj).symm

/-- Self-adjointness of `fourierProj` on `[0, T]` for `ContinuousOn` vector-valued signals. -/
theorem integral_conj_fourierProj_dot_eq_of_continuousOn {ι : Type*} [Fintype ι] {T : ℝ}
    (hT : 0 < T) (N : ℕ) {x y : ℝ → ι → ℂ} (hx : ContinuousOn x [[(0 : ℝ), T]])
    (hy : ContinuousOn y [[(0 : ℝ), T]]) :
    ∫ t in (0 : ℝ)..T, star (fourierProj hT N x t) ⬝ᵥ y t =
      ∫ t in (0 : ℝ)..T, star (x t) ⬝ᵥ fourierProj hT N y t :=
  integral_conj_fourierProj_dot_eq hT N
    (fun i ↦ ((continuous_apply i).comp_continuousOn hx).intervalIntegrable)
    (fun i ↦ ((continuous_apply i).comp_continuousOn hy).intervalIntegrable)

end InversionAndProjection

end Papers.arxiv_2607_17339
