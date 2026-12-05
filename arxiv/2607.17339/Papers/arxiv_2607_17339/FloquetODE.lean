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
public import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
public import PaperLib.Analysis.ODE.ComplexFloquet
public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2607_17339.MultibodyDAE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Floquet Theory for Linear Time-Periodic ODEs

Formalization of Section 4.1 (`\label{sec:floquet}`) of Alexander Schütz, Fabia Bayer, and
Remco I. Leine, *Koopman-based stability analysis of differential-algebraic equations with
applications to frictional multibody systems* (`arXiv:2607.17339`,
`main.tex`, lines 248–290).

## Main declarations

* `norm_exp_mul_lt_one_iff_re_lt_zero`, `forall_norm_exp_mul_lt_one_iff`,
  `floquetExponent_shift_eq`: multiplier–exponent equivalence and `i * k * ω` shift symmetry.
* `odePropagator_self`, `odePropagator_mul_swap`, `odePropagator_isUnit`, `odePropagator_eq_inv`,
  `odeMonodromy_isUnit`, `det_odeMonodromy_ne_zero`, `odeFloquetMultiplier_ne_zero`,
  `ode_eq_linearPropagator_mulVec`: ODE propagator invertibility and nonzero multipliers.
* `exp_smul_mulVec_of_mulVec_eq_smul`, `tendsto_exp_periodic_smul_zero`,
  `floquetSol_periodic_factor`, `dysonSeriesLeft_mulVec_of_eigenvector`, `floquetSol_hasDerivAt`,
  `monodromy_mulVec`, `eq_sum_floquetSol_of_span`, `tendsto_zero_of_re_lt_zero`:
  ODE Floquet form solutions, semi-simple spanning, and asymptotic stability.
* `linearPropagator_map_ofReal`, `monodromyOp_map_ofReal`: real-to-complex lifting.

## Source correspondence

* Section 4.1 (`main.tex`, lines 248–290): `norm_exp_mul_lt_one_iff_re_lt_zero` to
  `monodromyOp_map_ofReal`.
-/

public section

open Filter Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2607_17339

section Helpers

private lemma isUnit_inv_matrix {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M) : IsUnit M⁻¹ :=
  let hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hd, Matrix.mul_nonsing_inv M hd⟩, rfl⟩

private lemma inv_mul_self_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma mul_inv_self_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma inv_mulVec_mulVec_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) (v : n → ℂ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, inv_mul_self_of_isUnit_matrix hM, Matrix.one_mulVec]

private lemma mul_inv_mulVec_of_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) (v : n → ℂ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, mul_inv_self_of_isUnit_matrix hM, Matrix.one_mulVec]

/-- Exponential eigenvector identity `exp(c • Q) *ᵥ ξ = exp(α * c) • ξ` for `Q *ᵥ ξ = α • ξ`. -/
lemma exp_smul_mulVec_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} {α : ℂ} {ξ : n → ℂ} (hQ : Q *ᵥ ξ = α • ξ) (c : ℂ) :
    NormedSpace.exp (c • Q) *ᵥ ξ = Complex.exp (α * c) • ξ := by
  have hpow : ∀ k : ℕ, ((c • Q) ^ k) *ᵥ ξ = (α * c) ^ k • ξ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((c • Q) ^ (k + 1)) *ᵥ ξ
          = ((c • Q) ^ k * (c • Q)) *ᵥ ξ := by rw [pow_succ]
        _ = ((c • Q) ^ k) *ᵥ ((c • Q) *ᵥ ξ) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = ((c • Q) ^ k) *ᵥ (c • (α • ξ)) := by rw [Matrix.smul_mulVec, hQ]
        _ = (c * α) • (((c • Q) ^ k) *ᵥ ξ) := by rw [smul_smul, Matrix.mulVec_smul]
        _ = (α * c) ^ (k + 1) • ξ := by rw [ih, smul_smul, pow_succ]; congr 1; ring
  open scoped Matrix.Norms.Operator in
  let L : Matrix n n ℂ →L[ℂ] (n → ℂ) := ((Matrix.mulVecBilin ℂ ℂ).flip ξ).toContinuousLinearMap
  open scoped Matrix.Norms.Operator in
  have hexp := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • Q)).mapL L
  have hexp' : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * (α * c) ^ k) • ξ)
      (NormedSpace.exp (c • Q) *ᵥ ξ) := hexp.congr_fun fun k ↦ by
    have hL : ∀ M : Matrix n n ℂ, L M = M *ᵥ ξ := fun _ ↦ rfl
    rw [map_smul, hL, hpow k, smul_smul]
  exact hexp'.unique <| by
    simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (α * c)).smul_const ξ

private lemma periodic_continuous_norm_bounded {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖f t‖ ≤ C := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le)
    hf.norm.continuousOn
  refine ⟨max 0 ‖f x₀‖, le_max_left _ _, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / T⌋
  have hk1 : (k : ℝ) * T ≤ t := by
    simpa [div_mul_cancel₀ t hT.ne'] using mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
  have hk2 : t < ((k : ℝ) + 1) * T := by
    simpa [div_mul_cancel₀ t hT.ne'] using
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
  have hpeq : f (t - (k : ℝ) * T) = f t := by
    simpa [sub_add_cancel] using (hper.int_mul k (t - (k : ℝ) * T)).symm
  rw [← hpeq]; exact le_trans (hx₀ ⟨by linarith, by linarith⟩) (le_max_right _ _)

/-- Exponentially damped `T`-periodic curves with `α.re < 0` decay to `0` as `t → ∞`. -/
lemma tendsto_exp_periodic_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : ℝ} (hT : 0 < T) {α : ℂ} (hre : α.re < 0) {p : ℝ → E}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p T) (c : ℂ) :
    Tendsto (fun t : ℝ ↦ c • (Complex.exp (α * (t : ℂ)) • p t)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := periodic_continuous_norm_bounded hp_cont hT hp_per
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (α.re * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hre)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ ?_) (by simpa using (hexp.const_mul ‖c‖).mul_const C))
  rw [norm_smul, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le)
    (norm_nonneg _)

end Helpers

/-! ## 1. Floquet Theory for Linear Time-Periodic ODEs -/

section ODEFloquet

/-- Multiplier-exponent stability equivalence (`\eqref{eq:KHDAE:MultExp}`). -/
theorem norm_exp_mul_lt_one_iff_re_lt_zero {T : ℝ} (hT : 0 < T) (α : ℂ) :
    ‖Complex.exp (α * (T : ℂ))‖ < 1 ↔ α.re < 0 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Real.exp_lt_one_iff, mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.left, fun h ↦ Or.inr ⟨h, hT⟩⟩

/-- Equivalence between `\eqref{eq:KHDAE:MultCondition}` and `\eqref{eq:KHDAE:ExpCondition}`. -/
theorem forall_norm_exp_mul_lt_one_iff {ι : Type*} {T : ℝ} (hT : 0 < T) (α : ι → ℂ) :
    (∀ l, ‖Complex.exp (α l * (T : ℂ))‖ < 1) ↔ ∀ l, (α l).re < 0 :=
  forall_congr' fun l ↦ norm_exp_mul_lt_one_iff_re_lt_zero hT (α l)

/-- Exponent shift symmetry (`main.tex:289`): `α ↦ α + i * k * ω` preserves `Re(α)`,
`exp(α * T)`, `T`-periodicity of `p`, and `y t = exp(α * t) • p t`. -/
theorem floquetExponent_shift_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T : ℝ} (hT : T ≠ 0) (k : ℤ) (α : ℂ) {p : ℝ → E} (hp : Function.Periodic p T) :
    let ω : ℝ := 2 * Real.pi / T
    let α' : ℂ := α + Complex.I * (k : ℂ) * (ω : ℂ)
    let p' : ℝ → E := fun t ↦ Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • p t
    Function.Periodic p' T ∧ α'.re = α.re ∧
      Complex.exp (α' * (T : ℂ)) = Complex.exp (α * (T : ℂ)) ∧
      ∀ t : ℝ, Complex.exp (α' * (t : ℂ)) • p' t = Complex.exp (α * (t : ℂ)) • p t := by
  intro ω α' p'
  have hωT : (ω : ℂ) * (T : ℂ) = (2 * Real.pi : ℂ) := by
    dsimp only [ω]; push_cast; exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hT)
  have hmul : Complex.I * (k : ℂ) * (ω : ℂ) * (T : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc Complex.I * (k : ℂ) * (ω : ℂ) * (T : ℂ)
        = (k : ℂ) * ((ω : ℂ) * (T : ℂ) * Complex.I) := by ring
      _ = (k : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by rw [hωT]
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  refine ⟨fun t ↦ ?_, by simp [α'], ?_, fun t ↦ ?_⟩
  · have hadd : -Complex.I * (k : ℂ) * (ω : ℂ) * ((t + T : ℝ) : ℂ) =
        -Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ) +
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      calc -Complex.I * (k : ℂ) * (ω : ℂ) * ((t : ℂ) + (T : ℂ))
          = -Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ) -
              (Complex.I * (k : ℂ) * (ω : ℂ) * (T : ℂ)) := by ring
        _ = _ := by rw [hmul]; ring
    dsimp only [p']; rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hp t]
  · dsimp only [α']; rw [add_mul, Complex.exp_add, hmul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · dsimp only [α', p']; rw [smul_smul, ← Complex.exp_add]; congr 2; ring

open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `TauCeti.linearPropagator J t₁ t₁ = 1` (`\eqref{eq:KHDAE:Phiproperties}`). -/
theorem odePropagator_self {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (t₁ : ℝ) :
    TauCeti.linearPropagator J t₁ t₁ = 1 := TauCeti.linearPropagator_self hJ t₁

/-- `Φ(t₁, t₂) * Φ(t₂, t₁) = 1` (`\eqref{eq:KHDAE:Phiproperties}`). -/
theorem odePropagator_mul_swap {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (t₁ t₂ : ℝ) :
    TauCeti.linearPropagator J t₁ t₂ * TauCeti.linearPropagator J t₂ t₁ = 1 :=
  TauCeti.linearPropagator_mul_swap hJ t₁ t₂

/-- The ODE fundamental solution matrix is invertible for all `t₁, t₂ : ℝ`. -/
theorem odePropagator_isUnit {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (t₁ t₂ : ℝ) :
    IsUnit (TauCeti.linearPropagator J t₂ t₁) := TauCeti.isUnit_linearPropagator hJ t₂ t₁

/-- Time-reversal inversion `Φ(t₁, t₂) = Φ(t₂, t₁)⁻¹` (`\eqref{eq:KHDAE:Phiproperties}`). -/
theorem odePropagator_eq_inv {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (t₁ t₂ : ℝ) :
    TauCeti.linearPropagator J t₁ t₂ = (TauCeti.linearPropagator J t₂ t₁)⁻¹ := by
  rw [← Matrix.mul_one (TauCeti.linearPropagator J t₁ t₂),
    ← mul_inv_self_of_isUnit_matrix (odePropagator_isUnit hJ t₁ t₂), ← Matrix.mul_assoc,
    odePropagator_mul_swap hJ t₁ t₂, Matrix.one_mul]

/-- The ODE monodromy matrix `TauCeti.monodromyOp J T 0` is invertible (`main.tex:268`). -/
theorem odeMonodromy_isUnit {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (T : ℝ) :
    IsUnit (TauCeti.monodromyOp J T 0) := TauCeti.isUnit_monodromyOp hJ T 0

/-- The ODE monodromy matrix has nonzero determinant (`main.tex:268`). -/
theorem det_odeMonodromy_ne_zero {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (T : ℝ) :
    (TauCeti.monodromyOp J T 0).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (odeMonodromy_isUnit hJ T)).ne_zero

/-- Every ODE Floquet multiplier is nonzero (`main.tex:268`). -/
theorem odeFloquetMultiplier_ne_zero {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (T : ℝ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (TauCeti.monodromyOp J T 0)) : μ ≠ 0 := by
  rintro rfl; rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hμ
  exact hμ (odeMonodromy_isUnit hJ T)

/-- Trajectory evolution along the flow: `y t₂ = Φ(t₂, t₁) *ᵥ y t₁` (`main.tex:257`). -/
theorem ode_eq_linearPropagator_mulVec {J : ℝ → Matrix n n ℂ} (hJ : Continuous J)
    {y : ℝ → n → ℂ} (hy : ∀ t, HasDerivAt y (J t *ᵥ y t) t) (t₁ t₂ : ℝ) :
    y t₂ = TauCeti.linearPropagator J t₂ t₁ *ᵥ y t₁ := by
  have h1 := TauCeti.eq_dysonSeriesLeft_mulVec_complex hJ hy t₁
  have h2 := TauCeti.eq_dysonSeriesLeft_mulVec_complex hJ hy t₂
  rw [TauCeti.linearPropagator_def]
  calc y t₂
      = TauCeti.dysonSeriesLeft J t₂ *ᵥ y 0 := h2
    _ = TauCeti.dysonSeriesLeft J t₂ *ᵥ
          ((TauCeti.dysonSeries (-J) t₁ * TauCeti.dysonSeriesLeft J t₁) *ᵥ y 0) := by
        rw [TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hJ t₁, Matrix.one_mulVec]
    _ = (TauCeti.dysonSeriesLeft J t₂ * TauCeti.dysonSeries (-J) t₁) *ᵥ y t₁ := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]

/-- The periodic factor `p t = P t *ᵥ v` is `T`-periodic (`\eqref{eq:KHDAE:FloquetFormSolution}`).
-/
theorem floquetSol_periodic_factor {J : ℝ → Matrix n n ℂ} {T : ℝ} {P : ℝ → Matrix n n ℂ}
    {Q : Matrix n n ℂ} (hPQ : TauCeti.IsFloquetRepresentation J T P Q) (v : n → ℂ) :
    Function.Periodic (fun t ↦ P t *ᵥ v) T := fun t ↦ by
  rw [TauCeti.isFloquetRepresentation_iff] at hPQ; dsimp only; rw [hPQ.1 t]

/-- `dysonSeriesLeft J t *ᵥ v = exp(α * t) • (P t *ᵥ v)` for `Q *ᵥ v = α • v`. -/
theorem dysonSeriesLeft_mulVec_of_eigenvector {J : ℝ → Matrix n n ℂ} {T : ℝ}
    {P : ℝ → Matrix n n ℂ} {Q : Matrix n n ℂ} (hPQ : TauCeti.IsFloquetRepresentation J T P Q)
    {α : ℂ} {v : n → ℂ} (hv : Q *ᵥ v = α • v) (t : ℝ) :
    TauCeti.dysonSeriesLeft J t *ᵥ v = Complex.exp (α * (t : ℂ)) • (P t *ᵥ v) := by
  rw [TauCeti.isFloquetRepresentation_iff] at hPQ
  have hsmul : t • Q = (t : ℂ) • Q := by ext i j; simp [Complex.real_smul]
  rw [hPQ.2.2 t, ← Matrix.mulVec_mulVec, hsmul]
  change P t *ᵥ (NormedSpace.exp ((t : ℂ) • Q) *ᵥ v) = _
  rw [exp_smul_mulVec_of_mulVec_eq_smul hv (t : ℂ), Matrix.mulVec_smul]

/-- An ODE Floquet form solution solves `y' = J *ᵥ y` (`\eqref{eq:KHDAE:FloquetFormSolution}`). -/
theorem floquetSol_hasDerivAt {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) {T : ℝ}
    {P : ℝ → Matrix n n ℂ} {Q : Matrix n n ℂ} (hPQ : TauCeti.IsFloquetRepresentation J T P Q)
    {α : ℂ} {v : n → ℂ} (hv : Q *ᵥ v = α • v) :
    ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) • (P s *ᵥ v))
      (J t *ᵥ (Complex.exp (α * (t : ℂ)) • (P t *ᵥ v))) t := by
  have heq : (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) • (P s *ᵥ v)) =
      fun s : ℝ ↦ TauCeti.dysonSeriesLeft J s *ᵥ v :=
    funext fun s ↦ (dysonSeriesLeft_mulVec_of_eigenvector hPQ hv s).symm
  intro t; rw [heq, congrFun heq t]
  exact TauCeti.hasDerivAt_dysonSeriesLeft_mulVec_complex hJ v t

/-- `TauCeti.monodromyOp J T 0 *ᵥ v = exp(α * T) • v` (`\eqref{eq:KHDAE:MultExp}`). -/
theorem monodromy_mulVec {J : ℝ → Matrix n n ℂ} {T : ℝ} {P : ℝ → Matrix n n ℂ}
    {Q : Matrix n n ℂ} (hPQ : TauCeti.IsFloquetRepresentation J T P Q) {α : ℂ} {v : n → ℂ}
    (hv : Q *ᵥ v = α • v) :
    TauCeti.monodromyOp J T 0 *ᵥ v = Complex.exp (α * (T : ℂ)) • v := by
  have hP0 : P 0 = 1 := hPQ.apply_zero
  rw [TauCeti.isFloquetRepresentation_iff] at hPQ
  have hPT : P T = 1 := by simpa only [zero_add] using (hPQ.1 0).trans hP0
  rw [TauCeti.monodromyOp_zero_right, dysonSeriesLeft_mulVec_of_eigenvector
    (TauCeti.isFloquetRepresentation_iff.mpr hPQ) hv T, hPT, Matrix.one_mulVec]

/-- In the semi-simple case, every ODE solution is a linear combination of Floquet forms. -/
theorem eq_sum_floquetSol_of_span {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) {T : ℝ}
    {P : ℝ → Matrix n n ℂ} {Q : Matrix n n ℂ} (hPQ : TauCeti.IsFloquetRepresentation J T P Q)
    {α : n → ℂ} {v : n → n → ℂ} (hv : ∀ l, Q *ᵥ v l = α l • v l)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤) {w : ℝ → n → ℂ}
    (hw : ∀ t, HasDerivAt w (J t *ᵥ w t) t) :
    ∃ c : n → ℂ, ∀ t : ℝ, w t = ∑ l : n, c l • (Complex.exp (α l * (t : ℂ)) • (P t *ᵥ v l)) := by
  have hmem : w 0 ∈ Submodule.span ℂ (Set.range v) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
  refine ⟨c, fun t ↦ ?_⟩
  rw [TauCeti.eq_dysonSeriesLeft_mulVec_complex hJ hw t, ← hc, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.mulVec_smul, dysonSeriesLeft_mulVec_of_eigenvector hPQ (hv l) t]

/-- Asymptotic stability in the semi-simple ODE case (`main.tex:285–288`). -/
theorem tendsto_zero_of_re_lt_zero {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) {T : ℝ}
    (hT : 0 < T) {P : ℝ → Matrix n n ℂ} {Q : Matrix n n ℂ}
    (hPQ : TauCeti.IsFloquetRepresentation J T P Q) {α : n → ℂ} {v : n → n → ℂ}
    (hv : ∀ l, Q *ᵥ v l = α l • v l) (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (hre : ∀ l, (α l).re < 0) {w : ℝ → n → ℂ} (hw : ∀ t, HasDerivAt w (J t *ᵥ w t) t) :
    Tendsto w atTop (𝓝 0) := by
  have hP_cont : Continuous P := by
    have hPQ' := TauCeti.isFloquetRepresentation_iff.mp hPQ
    have hP_eq : P = fun t ↦ TauCeti.dysonSeriesLeft J t * NormedSpace.exp ((-t) • Q) := by
      ext t i j
      have he : NormedSpace.exp (t • Q) * NormedSpace.exp ((-t) • Q) = 1 := by
        rw [← Matrix.exp_add_of_commute (t • Q) ((-t) • Q)
          (((Commute.refl Q).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel,
          zero_smul, NormedSpace.exp_zero]
      have h := congrArg (· * NormedSpace.exp ((-t) • Q)) (hPQ'.2.2 t)
      rw [mul_assoc] at h
      change TauCeti.dysonSeriesLeft J t * NormedSpace.exp ((-t) • Q) =
        P t * (NormedSpace.exp (t • Q) * NormedSpace.exp ((-t) • Q)) at h
      rw [he, mul_one] at h
      exact congrFun (congrFun h.symm i) j
    rw [hP_eq]
    exact (TauCeti.continuous_dysonSeriesLeft hJ).mul
      (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const))
  obtain ⟨c, hc⟩ := eq_sum_floquetSol_of_span hJ hPQ hv hspan hw
  rw [show w = fun t : ℝ ↦ ∑ l : n, c l • (Complex.exp (α l * (t : ℂ)) • (P t *ᵥ v l)) from
    funext hc]
  have hp_cont (l : n) : Continuous (fun t ↦ P t *ᵥ v l) := by
    change Continuous fun t i ↦ ∑ j : n, P t i j * v l j
    exact continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hP_cont)).mul continuous_const
  simpa using tendsto_finsetSum Finset.univ fun l _ ↦
    tendsto_exp_periodic_smul_zero hT (hre l) (hp_cont l) (floquetSol_periodic_factor hPQ (v l))
      (c l)

/-- Real-to-complex lifting of `TauCeti.linearPropagator`. -/
theorem linearPropagator_map_ofReal {J : ℝ → Matrix n n ℝ} (hJ : Continuous J) (t₂ t₁ : ℝ) :
    (TauCeti.linearPropagator J t₂ t₁).map Complex.ofReal =
      TauCeti.linearPropagator (fun s ↦ (J s).map Complex.ofReal) t₂ t₁ := by
  let Jc : ℝ → Matrix n n ℂ := fun s ↦ (J s).map Complex.ofReal
  have hJc : Continuous Jc := continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp hJ))
  let Y : ℝ → Matrix n n ℂ := fun s ↦ (TauCeti.linearPropagator J s t₁).map Complex.ofReal
  have hYt₁ : Y t₁ = 1 := by
    ext i j; simp [Y, TauCeti.linearPropagator_self hJ t₁, Matrix.one_apply]; split_ifs <;> simp
  have hY_deriv (s : ℝ) : HasDerivAt Y (Jc s * Y s) s := by
    have hD := hasDerivAt_pi.mp (TauCeti.hasDerivAt_linearPropagator_left hJ s t₁)
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    exact ((hasDerivAt_pi.mp (hD i)) j).ofReal_comp.congr_deriv
      (by simp [Y, Jc, Matrix.mul_apply])
  simpa [hYt₁] using TauCeti.eq_linearPropagator_mul hJc hY_deriv t₂ t₁

/-- Real-to-complex lifting of `TauCeti.monodromyOp`. -/
theorem monodromyOp_map_ofReal {J : ℝ → Matrix n n ℝ} (hJ : Continuous J) (T t₀ : ℝ) :
    (TauCeti.monodromyOp J T t₀).map Complex.ofReal =
      TauCeti.monodromyOp (fun s ↦ (J s).map Complex.ofReal) T t₀ := by
  rw [TauCeti.monodromyOp_def, TauCeti.monodromyOp_def]
  exact linearPropagator_map_ofReal hJ (t₀ + T) t₀

end ODEFloquet

end Papers.arxiv_2607_17339
