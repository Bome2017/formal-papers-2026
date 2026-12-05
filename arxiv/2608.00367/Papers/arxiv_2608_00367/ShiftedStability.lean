module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James M. Hyman, "Sylvester's Theorem and
   Reduced Linear Systems: From Three-Factor Products to Small Dynamical Models",
   arXiv:2608.00367 (v1), https://arxiv.org/abs/2608.00367v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2608_00367.ODEReduction
public import Papers.arxiv_2608_00367.ThreeFactors
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_00367.Sylvester

/-!
# Shifted Low-Rank Systems, Stability Criterion, Forcing, and Nonnormal Transient Growth

This module formalizes Section 10 (Theorem 10.1, Corollary 10.2, Example 10.3, Section 10.1),
Section 13.3, and Exercise 14.12 of `arXiv:2608.00367v1` for shifted low-rank generators
`J = -γ • 1 + T * S * W` and reduced operators `B = (W * T) * S` and `C = S * (W * T)`:

* Unshifted instability when `card n < card m`: existence of nonzero constant trajectories in
  `ker (T * S * W)`.
* Exact shifted characteristic polynomial `J.charpoly = (X + C γ)^(card m - card n) *
  B.charpoly.comp (X + C γ)`, scalar determinant identity, exact multiplicity of `-γ` equal to
  `(card m - card n) + rootMultiplicity 0 B.charpoly`, shifted multiplicities for `λ ≠ -γ`, and
  exact complex spectrum description (`thm:shifted-spectrum`).
* Full-space asymptotic stability criterion (`cor:stability-criterion`): for `γ > 0` and
  `card n ≤ card m`, every solution of `x' = J *ᵥ x` tends to `0` as `t → ∞` if and only if
  `∀ z ∈ spectrum ℂ B.toComplex, z.re < γ` (equivalently `B.spectralAbscissa < γ` when
  `[Nonempty n]`, and over `ℝ` also equivalently `J.IsHurwitzStable` and
  `ODE.IsUniformlyAsymptoticallyStable (Matrix.toEuclideanCLM J) 0 0`).
* Example 10.3 (`J = -1 + workedA ℝ` with eigenvalues `-1, -3, -7`) and Exercise 14.12 (reduced
  spectrum `{1 + 2i, 1 - 2i, -3}` yielding stability iff `γ > 1`, with an explicit `3 × 3` real
  realization).
* Forced linear systems (§10.1): exact observable reduction `q' = (-γ • 1 + B) *ᵥ q + W *ᵥ f`,
  full-state reconstruction `x' = -γ • x + (T * S) *ᵥ q + f`, and lifted-coordinate reduction
  `y' = (-γ • 1 + C) *ᵥ y + h` under injective `T.mulVec` and `f = T *ᵥ h`.
* Nonnormal transient growth (§13.3): an explicit Hurwitz-stable `2 × 2` matrix with double
  eigenvalue `-1` that is reactive and attains `‖exp (t • M)‖ > 1` for some `t > 0`, contrasting
  with the normal matrix `-1` sharing the exact same characteristic polynomial.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `unshifted_not_asymptotically_stable`.
* `charpoly_neg_smul_one_add`, `shifted_charpoly`, `shifted_det_sub_eq`,
  `shifted_rootMultiplicity_neg_gamma`, `shifted_rootMultiplicity_of_ne`,
  `shifted_rootMultiplicity_shift`, `shifted_spectrum_toComplex`.
* `forall_sol_tendsto_zero_iff_forall_re_lt_zero`, `shifted_stability_criterion`,
  `shifted_stability_criterion_spectralAbscissa`, `shifted_stability_criterion_real`.
* `worked_shifted_stability_ex`, `shifted_stability_exercise`,
  `shifted_stability_exercise_witness`.
* `forced_observable_reduction`, `forced_lifted_reduction`.
* `nonnormalTransientMat`, `nonnormalTransientMat_def`, `nonnormal_transient_growth_ex`.

## Source correspondence

- `hyman2026sylvester.tex` (`arXiv:2608.00367v1`):
  - Section 10 opening: `unshifted_not_asymptotically_stable`.
  - `\label{thm:shifted-spectrum}`,
    `\label{eq:shifted-characteristic}`–`\label{eq:shifted-active-eigs}`:
    `charpoly_neg_smul_one_add`, `shifted_charpoly`, `shifted_det_sub_eq`,
    `shifted_rootMultiplicity_neg_gamma`, `shifted_rootMultiplicity_of_ne`,
    `shifted_rootMultiplicity_shift`, `shifted_spectrum_toComplex`.
  - `\label{cor:stability-criterion}`, `\label{eq:stability-criterion}`:
    `shifted_stability_criterion`, `shifted_stability_criterion_spectralAbscissa`,
    `shifted_stability_criterion_real`.
  - Example 10.3: `worked_shifted_stability_ex`.
  - `\label{ex:shifted-stability-exercise}`: `shifted_stability_exercise`,
    `shifted_stability_exercise_witness`.
  - `\label{eq:forced-full-ode}`–`\label{eq:forced-reduced-y}`:
    `forced_observable_reduction`, `forced_lifted_reduction`.
  - Section 13.3 (Equal eigenvalues do not imply equal transient behavior):
    `nonnormalTransientMat`, `nonnormal_transient_growth_ex`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00367

/-! ### Unshifted Low-Rank Instability -/

section UnshiftedInstability

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- When `card n < card m`, a pure three-factor generator `A = T * S * W` has a nontrivial kernel
and admits nonzero constant trajectories that do not tend to `0` as `t → ∞`. -/
theorem unshifted_not_asymptotically_stable
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜)
    (hmn : Fintype.card n < Fintype.card m) :
    ∃ x₀ : m → 𝕜, x₀ ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x₀) ((T * S * W) *ᵥ x₀) t) ∧
      ¬ Tendsto (fun _ : ℝ ↦ x₀) atTop (𝓝 (0 : m → 𝕜)) := by
  have hrank : (T * S * W).rank ≤ Fintype.card n := rank_threeFactor_le_card T S W
  have hrn := LinearMap.finrank_range_add_finrank_ker (T * S * W).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hker_pos : 0 < Module.finrank 𝕜 (LinearMap.ker (T * S * W).mulVecLin) := by
    rw [Matrix.rank] at hrank
    omega
  have hker_ne : LinearMap.ker (T * S * W).mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨x₀, hx₀_ne, fun t ↦ ?_, fun hlim ↦ ?_⟩
  · have hAx0 : (T * S * W) *ᵥ x₀ = 0 := hx₀_ker
    simpa [hAx0] using hasDerivAt_const t x₀
  · exact hx₀_ne (tendsto_nhds_unique tendsto_const_nhds hlim)

end UnshiftedInstability

/-! ### Theorem 10.1: Spectrum of a Shifted Low-Rank System -/

section ShiftedSpectrum

variable {m n R F : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Shifting a square matrix `A` by `-γ • 1` shifts its characteristic polynomial by `X ↦ X + C γ`:
`(-γ • 1 + A).charpoly = A.charpoly.comp (X + C γ)`. -/
theorem charpoly_neg_smul_one_add [CommRing R] (A : Matrix m m R) (γ : R) :
    (-γ • (1 : Matrix m m R) + A).charpoly =
      A.charpoly.comp (Polynomial.X + Polynomial.C γ) := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C γ)
  have hφ : ∀ p : R[X], φ p = p.comp (Polynomial.X + Polynomial.C γ) := fun _ ↦ rfl
  have hcm : (-γ • (1 : Matrix m m R) + A).charmatrix = φ.mapMatrix A.charmatrix := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        hφ, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_neg]
      ring
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_add,
        hφ, Polynomial.neg_comp, Polynomial.C_comp]
  rw [Matrix.charpoly, hcm, ← RingHom.map_det φ A.charmatrix, ← Matrix.charpoly, hφ]

/-- **Characteristic polynomial of a shifted low-rank system**: for `J = -γ • 1 + T * S * W`
with `card n ≤ card m`, `J.charpoly = (X + C γ)^(card m - card n) * B.charpoly.comp (X + C γ)`
and likewise with `C = S * (W * T)`. -/
theorem shifted_charpoly [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (γ : R)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    (-γ • (1 : Matrix m m R) + T * S * W).charpoly =
      (Polynomial.X + Polynomial.C γ) ^ (Fintype.card m - Fintype.card n) *
        ((W * T) * S).charpoly.comp (Polynomial.X + Polynomial.C γ) ∧
    (-γ • (1 : Matrix m m R) + T * S * W).charpoly =
      (Polynomial.X + Polynomial.C γ) ^ (Fintype.card m - Fintype.card n) *
        (S * (W * T)).charpoly.comp (Polynomial.X + Polynomial.C γ) := by
  obtain ⟨hB, hC⟩ := threeFactor_charpoly T S W hmn
  constructor
  · rw [charpoly_neg_smul_one_add, hB, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  · rw [charpoly_neg_smul_one_add, hC, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

/-- Scalar determinant identity for a shifted three-factor operator:
`det (λ • 1 - (-γ • 1 + T * S * W)) = (λ + γ)^(card m - card n) * det ((λ + γ) • 1 - B)`. -/
theorem shifted_det_sub_eq [CommRing R]
    (T : Matrix m n R) (S : Matrix n n R) (W : Matrix n m R) (γ lam : R)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    Matrix.det (lam • (1 : Matrix m m R) - (-γ • (1 : Matrix m m R) + T * S * W)) =
      (lam + γ) ^ (Fintype.card m - Fintype.card n) *
        Matrix.det ((lam + γ) • (1 : Matrix n n R) - (W * T) * S) := by
  have h1 : lam • (1 : Matrix m m R) - (-γ • (1 : Matrix m m R) + T * S * W) =
      (lam + γ) • (1 : Matrix m m R) - T * S * W := by
    rw [add_smul, neg_smul]
    abel
  rw [h1]
  exact (threeFactor_det_sub_eq T S W hmn (lam + γ)).1

private lemma comp_X_add_C_comp_X_sub_C [CommRing R] (p : R[X]) (γ : R) :
    (p.comp (Polynomial.X + Polynomial.C γ)).comp (Polynomial.X - Polynomial.C γ) = p := by
  rw [Polynomial.comp_assoc]
  have h : (Polynomial.X + Polynomial.C γ).comp (Polynomial.X - Polynomial.C γ) = Polynomial.X := by
    simp
  rw [h, Polynomial.comp_X]

private lemma rootMultiplicity_comp_X_add_C [Field F] (p : F[X]) (γ lam : F) :
    (p.comp (Polynomial.X + Polynomial.C γ)).rootMultiplicity lam =
      p.rootMultiplicity (lam + γ) := by
  by_cases hp : p = 0
  · subst hp; simp
  have hp' : p.comp (Polynomial.X + Polynomial.C γ) ≠ 0 := by
    intro h0
    have h := congrArg (fun q : F[X] ↦ q.comp (Polynomial.X - Polynomial.C γ)) h0
    rw [comp_X_add_C_comp_X_sub_C, Polynomial.zero_comp] at h
    exact hp h
  have hdvd : ∀ k : ℕ,
      (Polynomial.X - Polynomial.C lam) ^ k ∣ p.comp (Polynomial.X + Polynomial.C γ) ↔
      (Polynomial.X - Polynomial.C (lam + γ)) ^ k ∣ p := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (Polynomial.X - Polynomial.C γ), ?_⟩
      have h := congrArg (fun r : F[X] ↦ r.comp (Polynomial.X - Polynomial.C γ)) hq
      rw [comp_X_add_C_comp_X_sub_C, Polynomial.mul_comp, Polynomial.pow_comp] at h
      have hlin : (Polynomial.X - Polynomial.C lam).comp (Polynomial.X - Polynomial.C γ) =
          Polynomial.X - Polynomial.C (lam + γ) := by
        simp [map_add, sub_sub, add_comm]
      rwa [hlin] at h
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (Polynomial.X + Polynomial.C γ), ?_⟩
      have h := congrArg (fun r : F[X] ↦ r.comp (Polynomial.X + Polynomial.C γ)) hq
      rw [Polynomial.mul_comp, Polynomial.pow_comp] at h
      have hlin : (Polynomial.X - Polynomial.C (lam + γ)).comp (Polynomial.X + Polynomial.C γ) =
          Polynomial.X - Polynomial.C lam := by
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
        ring
      rwa [hlin] at h
  apply le_antisymm
  · rw [Polynomial.le_rootMultiplicity_iff hp, ← hdvd]
    exact Polynomial.pow_rootMultiplicity_dvd _ _
  · rw [Polynomial.le_rootMultiplicity_iff hp', hdvd]
    exact Polynomial.pow_rootMultiplicity_dvd _ _

/-- Exact algebraic multiplicity of `-γ` in `J = -γ • 1 + T * S * W`: it equals
`(card m - card n) + rootMultiplicity 0 B.charpoly`. -/
theorem shifted_rootMultiplicity_neg_gamma [Field F]
    (T : Matrix m n F) (S : Matrix n n F) (W : Matrix n m F) (γ : F)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    (-γ • (1 : Matrix m m F) + T * S * W).charpoly.rootMultiplicity (-γ) =
      (Fintype.card m - Fintype.card n) + ((W * T) * S).charpoly.rootMultiplicity 0 := by
  have hcp := (shifted_charpoly T S W γ hmn).1
  have hB_ne : ((W * T) * S).charpoly.comp (Polynomial.X + Polynomial.C γ) ≠ 0 := by
    intro h0
    have h := congrArg (fun q : F[X] ↦ q.comp (Polynomial.X - Polynomial.C γ)) h0
    rw [comp_X_add_C_comp_X_sub_C, Polynomial.zero_comp] at h
    exact (Matrix.charpoly_monic ((W * T) * S)).ne_zero h
  have hX_eq : Polynomial.X + Polynomial.C γ = Polynomial.X - Polynomial.C (-γ) := by
    simp [sub_neg_eq_add]
  have hpow_ne : (Polynomial.X - Polynomial.C (-γ)) ^ (Fintype.card m - Fintype.card n) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (-γ))
  rw [hcp, hX_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne (hX_eq ▸ hB_ne)),
    Polynomial.rootMultiplicity_X_sub_C_pow, ← hX_eq, rootMultiplicity_comp_X_add_C,
    neg_add_cancel]

/-- For every `λ ≠ -γ`, the algebraic multiplicity of `λ` in `J = -γ • 1 + T * S * W` equals the
algebraic multiplicity of `λ + γ` in `B = (W * T) * S`. -/
theorem shifted_rootMultiplicity_of_ne [Field F]
    (T : Matrix m n F) (S : Matrix n n F) (W : Matrix n m F) (γ : F) {lam : F}
    (hlam : lam ≠ -γ) (hmn : Fintype.card n ≤ Fintype.card m) :
    (-γ • (1 : Matrix m m F) + T * S * W).charpoly.rootMultiplicity lam =
      ((W * T) * S).charpoly.rootMultiplicity (lam + γ) := by
  have hcp := (shifted_charpoly T S W γ hmn).1
  have hB_ne : ((W * T) * S).charpoly.comp (Polynomial.X + Polynomial.C γ) ≠ 0 := by
    intro h0
    have h := congrArg (fun q : F[X] ↦ q.comp (Polynomial.X - Polynomial.C γ)) h0
    rw [comp_X_add_C_comp_X_sub_C, Polynomial.zero_comp] at h
    exact (Matrix.charpoly_monic ((W * T) * S)).ne_zero h
  have hX_eq : Polynomial.X + Polynomial.C γ = Polynomial.X - Polynomial.C (-γ) := by
    simp [sub_neg_eq_add]
  have hpow_ne : (Polynomial.X - Polynomial.C (-γ)) ^ (Fintype.card m - Fintype.card n) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (-γ))
  have hpow_zero :
      ((Polynomial.X - Polynomial.C (-γ)) ^ (Fintype.card m - Fintype.card n)).rootMultiplicity
        lam = 0 :=
    Polynomial.rootMultiplicity_eq_zero fun h ↦ by
      simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, pow_eq_zero_iff'] at h
      exact hlam (sub_eq_zero.mp h.1)
  rw [hcp, hX_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne (hX_eq ▸ hB_ne)),
    hpow_zero, zero_add, ← hX_eq, rootMultiplicity_comp_X_add_C]

/-- Shifted-eigenvalue multiplicity transfer: for every nonzero `μ`, the algebraic multiplicity of
`-γ + μ` in `J = -γ • 1 + T * S * W` equals that of `μ` in `B`. -/
theorem shifted_rootMultiplicity_shift [Field F]
    (T : Matrix m n F) (S : Matrix n n F) (W : Matrix n m F) (γ : F) {μ : F}
    (hμ : μ ≠ 0) (hmn : Fintype.card n ≤ Fintype.card m) :
    (-γ • (1 : Matrix m m F) + T * S * W).charpoly.rootMultiplicity (-γ + μ) =
      ((W * T) * S).charpoly.rootMultiplicity μ := by
  have hne : -γ + μ ≠ -γ := fun h ↦ hμ (by linear_combination h)
  simpa using shifted_rootMultiplicity_of_ne T S W γ hne hmn

/-- Exact complex spectrum description of `J = -γ • 1 + T * S * W` for `γ : ℝ` and
`card n ≤ card m`: `z ∈ spectrum ℂ J.toComplex` iff either `card n < card m` and `z = -γ`, or
`z + γ ∈ spectrum ℂ B.toComplex`. -/
theorem shifted_spectrum_toComplex {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (γ : ℝ)
    (hmn : Fintype.card n ≤ Fintype.card m) (z : ℂ) :
    z ∈ spectrum ℂ (-(γ : 𝕜) • (1 : Matrix m m 𝕜) + T * S * W).toComplex ↔
      (Fintype.card n < Fintype.card m ∧ z = -(γ : ℂ)) ∨
        z + (γ : ℂ) ∈ spectrum ℂ ((W * T) * S).toComplex := by
  have hJ : (-(γ : 𝕜) • (1 : Matrix m m 𝕜) + T * S * W).toComplex =
      -(γ : ℂ) • (1 : Matrix m m ℂ) + T.toComplex * S.toComplex * W.toComplex := by
    simp only [Matrix.toComplex_add, Matrix.toComplex_mul, Matrix.toComplex_one,
      neg_smul, Matrix.toComplex_neg, Matrix.toComplex_smul_real]
  have hB : ((W * T) * S).toComplex = (W.toComplex * T.toComplex) * S.toComplex := by
    simp only [Matrix.toComplex_mul]
  rw [hJ, hB, Matrix.mem_spectrum_iff_charpoly_eval_eq_zero,
    Matrix.mem_spectrum_iff_charpoly_eval_eq_zero,
    (shifted_charpoly T.toComplex S.toComplex W.toComplex (γ : ℂ) hmn).1,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff']
  constructor
  · rintro (⟨hadd, hsub⟩ | hroot)
    · left
      exact ⟨by omega, eq_neg_of_add_eq_zero_left hadd⟩
    · right
      exact hroot
  · rintro (⟨hlt, rfl⟩ | hroot)
    · left
      exact ⟨neg_add_cancel _, by omega⟩
    · right
      exact hroot

end ShiftedSpectrum

/-! ### Corollary 10.2: Stability Criterion for Shifted Low-Rank Systems -/

section StabilityCriterion

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
private lemma pi_norm_le_toLp (v : m → 𝕜) : ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 v) i

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma l2_opNorm_le_sum_norm (E : Matrix m m 𝕜) :
    ‖E‖ ≤ ∑ i : m, ∑ j : m, ‖E i j‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h1 : ‖E.toEuclideanLin x‖ ≤ ∑ i : m, ‖(E.toEuclideanLin x).ofLp i‖ := by
    have hsq : ‖E.toEuclideanLin x‖ ^ 2 ≤ (∑ i : m, ‖(E.toEuclideanLin x).ofLp i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc
    ‖E.toEuclideanLin x‖ ≤ ∑ i : m, ‖(E.toEuclideanLin x).ofLp i‖ := h1
    _ = ∑ i : m, ‖∑ j : m, E i j * x.ofLp j‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : m, ∑ j : m, ‖E i j‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc
            ‖∑ j : m, E i j * x.ofLp j‖ ≤ ∑ j : m, ‖E i j * x.ofLp j‖ := norm_sum_le _ _
            _ ≤ ∑ j : m, ‖E i j‖ * ‖x‖ := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ = (∑ i : m, ∑ j : m, ‖E i j‖) * ‖x‖ := by
          simp [Finset.sum_mul]

/-- Global asymptotic stability of `x' = M *ᵥ x` over `[RCLike 𝕜]` holds if and only if every
complex eigenvalue of `M.toComplex` has strictly negative real part. -/
theorem forall_sol_tendsto_zero_iff_forall_re_lt_zero (M : Matrix m m 𝕜) :
    (∀ x : ℝ → m → 𝕜, (∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) → Tendsto x atTop (𝓝 (0 : m → 𝕜))) ↔
      ∀ z ∈ spectrum ℂ M.toComplex, z.re < 0 := by
  rcases isEmpty_or_nonempty m with _ | hne
  · constructor
    · intro _ z hz
      exfalso
      have hsub : Subsingleton (Matrix m m ℂ) := inferInstance
      simp [spectrum.of_subsingleton] at hz
    · intro _ x _
      have hx0 : x = fun _ ↦ (0 : m → 𝕜) := funext fun _ ↦ Subsingleton.elim _ _
      rw [hx0]
      exact tendsto_const_nhds
  constructor
  · intro hstab
    rw [← Matrix.spectralAbscissa_lt_iff_forall_re_lt]
    by_contra hnot
    push Not at hnot
    have hcol : ∀ j : m,
        Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • M) *ᵥ Pi.single j (1 : 𝕜))
          atTop (𝓝 (0 : m → 𝕜)) := fun j ↦
      hstab _ (fun t ↦ hasDerivAt_exp_smul_mulVec M (Pi.single j 1) t)
    have hentry : ∀ i j : m,
        Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((t : 𝕜) • M) i j‖) atTop (𝓝 (0 : ℝ)) := by
      intro i j
      have hi : Tendsto (fun t : ℝ ↦ ‖(NormedSpace.exp ((t : 𝕜) • M) *ᵥ Pi.single j (1 : 𝕜)) i‖)
          atTop (𝓝 (0 : ℝ)) := by
        simpa [Pi.zero_apply] using (tendsto_pi_nhds.mp (hcol j) i).norm
      refine hi.congr fun t ↦ ?_
      simp [Matrix.mulVec_single]
    have hsum : Tendsto (fun t : ℝ ↦ ∑ i : m, ∑ j : m, ‖NormedSpace.exp ((t : 𝕜) • M) i j‖)
        atTop (𝓝 (0 : ℝ)) :=
      tendsto_sum_zero Finset.univ fun i _ ↦ tendsto_sum_zero Finset.univ fun j _ ↦ hentry i j
    have hnorm0 : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((t : 𝕜) • M)‖) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ l2_opNorm_le_sum_norm _) hsum
    have hev_lt : ∀ᶠ t : ℝ in atTop, ‖NormedSpace.exp ((t : 𝕜) • M)‖ < 1 :=
      hnorm0.eventually (Iio_mem_nhds one_pos)
    obtain ⟨t, ht0, hlt⟩ := (eventually_ge_atTop (0 : ℝ) |>.and hev_lt).exists
    have hge : 1 ≤ ‖NormedSpace.exp ((t : 𝕜) • M)‖ := by
      calc
        (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (t * M.spectralAbscissa) :=
              Real.exp_le_exp.mpr (mul_nonneg ht0 hnot)
        _ ≤ ‖NormedSpace.exp ((t : 𝕜) • M)‖ :=
              Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp M ht0
    linarith
  · intro hspec x hx
    have hα : M.spectralAbscissa < 0 :=
      (Matrix.spectralAbscissa_lt_iff_forall_re_lt M 0).mpr hspec
    have hlim_log := Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop M
    have hev_log : ∀ᶠ t : ℝ in atTop,
        t⁻¹ * Real.log ‖NormedSpace.exp ((t : 𝕜) • M)‖ < M.spectralAbscissa / 2 :=
      hlim_log.eventually (Iio_mem_nhds (by linarith))
    have hexp_decay : Tendsto (fun t : ℝ ↦ Real.exp (t * (M.spectralAbscissa / 2)))
        atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.atTop_mul_const_of_neg (by linarith : M.spectralAbscissa / 2 < 0)
          tendsto_id)
    have hnorm_exp : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((t : 𝕜) • M)‖) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_decay
      filter_upwards [eventually_gt_atTop (0 : ℝ), hev_log] with t ht hlt
      have hpos : 0 < ‖NormedSpace.exp ((t : 𝕜) • M)‖ :=
        lt_of_lt_of_le (Real.exp_pos _) (Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp M ht.le)
      have hmul : Real.log ‖NormedSpace.exp ((t : 𝕜) • M)‖ < t * (M.spectralAbscissa / 2) := by
        have h1 := mul_lt_mul_of_pos_left hlt ht
        rwa [mul_inv_cancel_left₀ ht.ne'] at h1
      calc
        ‖NormedSpace.exp ((t : 𝕜) • M)‖ = Real.exp (Real.log ‖NormedSpace.exp ((t : 𝕜) • M)‖) :=
          (Real.exp_log hpos).symm
        _ ≤ Real.exp (t * (M.spectralAbscissa / 2)) := Real.exp_le_exp.mpr hmul.le
    have hx_norm : Tendsto (fun t : ℝ ↦ ‖x t‖) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        (by simpa only [zero_mul] using hnorm_exp.mul_const (‖WithLp.toLp 2 (x 0)‖))
      rw [eq_exp_smul_mulVec_of_hasDerivAt M (x 0) x rfl hx t]
      let E := NormedSpace.exp ((t : 𝕜) • M)
      have hvec : WithLp.toLp 2 (E *ᵥ x 0) = E.toEuclideanLin (WithLp.toLp 2 (x 0)) := rfl
      calc
        ‖E *ᵥ x 0‖ ≤ ‖WithLp.toLp 2 (E *ᵥ x 0)‖ := pi_norm_le_toLp (E *ᵥ x 0)
        _ = ‖E.toEuclideanLin (WithLp.toLp 2 (x 0))‖ := by rw [hvec]
        _ ≤ ‖E‖ * ‖WithLp.toLp 2 (x 0)‖ := Matrix.l2_opNorm_mulVec E (WithLp.toLp 2 (x 0))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hx_norm

/-- **Shifted stability criterion**: for `γ > 0` and `card n ≤ card m`, every solution of
`x' = (-γ • 1 + T * S * W) *ᵥ x` tends to `0` as `t → ∞` if and only if every complex eigenvalue
of `B = (W * T) * S` has real part strictly less than `γ`. -/
theorem shifted_stability_criterion
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    (∀ x : ℝ → m → 𝕜,
      (∀ t : ℝ, HasDerivAt x ((-(γ : 𝕜) • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 (0 : m → 𝕜))) ↔
      ∀ z ∈ spectrum ℂ ((W * T) * S).toComplex, z.re < γ := by
  rw [forall_sol_tendsto_zero_iff_forall_re_lt_zero]
  constructor
  · intro hJ z hz
    have hmem : z - (γ : ℂ) ∈ spectrum ℂ (-(γ : 𝕜) • (1 : Matrix m m 𝕜) + T * S * W).toComplex := by
      rw [shifted_spectrum_toComplex T S W γ hmn]
      right
      simpa using hz
    have hre := hJ (z - (γ : ℂ)) hmem
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  · intro hB z hz
    rw [shifted_spectrum_toComplex T S W γ hmn] at hz
    rcases hz with ⟨_, rfl⟩ | hmem
    · simp only [Complex.neg_re, Complex.ofReal_re]
      linarith
    · have hre := hB (z + (γ : ℂ)) hmem
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith

/-- Spectral-abscissa form of the shifted stability criterion for `[Nonempty n]`: asymptotic
stability of `x' = (-γ • 1 + T * S * W) *ᵥ x` (`γ > 0`) holds iff
`((W * T) * S).spectralAbscissa < γ`. -/
theorem shifted_stability_criterion_spectralAbscissa [Nonempty n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    (∀ x : ℝ → m → 𝕜,
      (∀ t : ℝ, HasDerivAt x ((-(γ : 𝕜) • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 (0 : m → 𝕜))) ↔
      ((W * T) * S).spectralAbscissa < γ := by
  rw [shifted_stability_criterion T S W hγ hmn, Matrix.spectralAbscissa_lt_iff_forall_re_lt]

/-- Real-space equivalence of the shifted stability criterion with canonical
`Matrix.IsHurwitzStable` and `ODE.IsUniformlyAsymptoticallyStable` on `EuclideanSpace ℝ m`. -/
theorem shifted_stability_criterion_real [Nonempty n]
    (T : Matrix m n ℝ) (S : Matrix n n ℝ) (W : Matrix n m ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hmn : Fintype.card n ≤ Fintype.card m) :
    let J : Matrix m m ℝ := -γ • (1 : Matrix m m ℝ) + T * S * W
    (J.IsHurwitzStable ↔ ((W * T) * S).spectralAbscissa < γ) ∧
    (ODE.IsUniformlyAsymptoticallyStable (Matrix.toEuclideanCLM (𝕜 := ℝ) J) 0 0 ↔
      ((W * T) * S).spectralAbscissa < γ) := by
  intro J
  have hm : Nonempty m := Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hmn)
  have hHur : J.IsHurwitzStable ↔ ((W * T) * S).spectralAbscissa < γ := by
    rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
      Matrix.spectralAbscissa_lt_iff_forall_re_lt,
      ← forall_sol_tendsto_zero_iff_forall_re_lt_zero]
    exact shifted_stability_criterion_spectralAbscissa T S W hγ hmn
  refine ⟨hHur, ?_⟩
  constructor
  · intro huas
    rw [← hHur, Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
      Matrix.spectralAbscissa_lt_iff_forall_re_lt,
      ← forall_sol_tendsto_zero_iff_forall_re_lt_zero]
    intro x hx
    obtain ⟨_, δ₀, hδ₀, hconv⟩ := ODE.isUniformlyAsymptoticallyStable_iff.mp huas
    let e : (m → ℝ) ≃L[ℝ] EuclideanSpace ℝ m :=
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toContinuousLinearEquiv
    have hx_e : ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) J) 0 (fun t ↦ e (x t)) := by
      rw [ODE.isLinearSol_iff]
      intro t
      have hd := (e : (m → ℝ) →L[ℝ] EuclideanSpace ℝ m).hasFDerivAt.comp_hasDerivAt t (hx t)
      refine hd.congr_deriv ?_
      ext i
      simp [e, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    let c : ℝ := δ₀ / (2 * (‖e (x 0)‖ + 1))
    have hc_pos : 0 < c := by positivity
    have hcx_sol : ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) J) 0
        (fun t ↦ c • e (x t)) := by
      rw [ODE.isLinearSol_iff]
      intro t
      have hd := (ODE.isLinearSol_iff.mp hx_e t).const_smul c
      refine hd.congr_deriv ?_
      simp [map_smul]
    have hcx0 : ‖(fun t ↦ c • e (x t)) 0 - (0 : ℝ → EuclideanSpace ℝ m) 0‖ < δ₀ := by
      simp only [Pi.zero_apply, sub_zero, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have h1 : ‖e (x 0)‖ < ‖e (x 0)‖ + 1 := lt_add_one _
      have h2 : c * ‖e (x 0)‖ < c * (‖e (x 0)‖ + 1) := mul_lt_mul_of_pos_left h1 hc_pos
      have h3 : c * (‖e (x 0)‖ + 1) = δ₀ / 2 := by
        dsimp only [c]
        field_simp
      linarith
    have hlim_c : Tendsto (fun t : ℝ ↦ c • e (x t)) atTop (𝓝 (0 : EuclideanSpace ℝ m)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T₀, _, hT₀⟩ := hconv ε hε
      refine ⟨T₀, fun t ht ↦ ?_⟩
      simpa [dist_zero_right] using hT₀ 0 (fun s ↦ c • e (x s)) hcx_sol hcx0 t (by linarith)
    have hlim_e : Tendsto (fun t : ℝ ↦ e (x t)) atTop (𝓝 (0 : EuclideanSpace ℝ m)) := by
      have h1 := hlim_c.const_smul c⁻¹
      simpa [inv_smul_smul₀ hc_pos.ne'] using h1
    have hfun : x = e.symm ∘ (fun t ↦ e (x t)) := funext fun t ↦ (e.symm_apply_apply (x t)).symm
    rw [hfun]
    simpa using (e.symm.continuous.tendsto 0).comp hlim_e
  · intro hα
    exact ODE.isUniformlyAsymptoticallyStable_of_isHurwitzStable
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff J).mpr (hHur.mpr hα))
      (ODE.isLinearSol_zero_zero _)

end StabilityCriterion

/-! ### Example 10.3 and Exercise 14.12 -/

section StabilityExamples

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Shifting `workedA ℝ` by `-1` yields `J = -1 + workedA ℝ` with characteristic polynomial
`(X + 1)(X + 3)(X + 7)`, spectrum `{-1, -3, -7}`, Hurwitz stability, and decay of all
trajectories to `0`. -/
theorem worked_shifted_stability_ex :
    let J : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ) + workedA ℝ
    J.charpoly = (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 3) *
      (Polynomial.X + Polynomial.C 7) ∧
    spectrum ℂ J.toComplex = {-1, -3, -7} ∧
    J.IsHurwitzStable ∧
    (∀ x : ℝ → Fin 3 → ℝ, (∀ t : ℝ, HasDerivAt x (J *ᵥ x t) t) →
      Tendsto x atTop (𝓝 (0 : Fin 3 → ℝ))) := by
  intro J
  obtain ⟨hM, hB, _, hA⟩ := worked_products ℝ
  have hcp : J.charpoly = (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 3) *
      (Polynomial.X + Polynomial.C 7) := by
    have h1 := (shifted_charpoly (workedT ℝ) (workedS ℝ) (workedW ℝ) (1 : ℝ) (by decide)).1
    rw [neg_smul, one_smul, hA, hM, hB, worked_charpoly_B] at h1
    rw [show J = -(1 : Matrix (Fin 3) (Fin 3) ℝ) + workedA ℝ from rfl, h1]
    rw [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.C_comp]
    simp only [Fintype.card_fin, Nat.reduceSub, pow_one, map_one, map_ofNat]
    ring
  have hspec : spectrum ℂ J.toComplex = {-1, -3, -7} := by
    ext z
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, hcp]
    simp only [map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, Complex.ofReal_one, Complex.ofReal_ofNat,
      mul_one, mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((h1 | h3) | h7)
      · left; linear_combination h1
      · right; left; linear_combination h3
      · right; right; linear_combination h7
    · rintro (rfl | rfl | rfl)
      · left; left; norm_num
      · left; right; norm_num
      · right; norm_num
  have hHur : J.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
      Matrix.spectralAbscissa_lt_iff_forall_re_lt, hspec]
    rintro z (rfl | rfl | rfl) <;> norm_num
  have hdecay : ∀ x : ℝ → Fin 3 → ℝ, (∀ t : ℝ, HasDerivAt x (J *ᵥ x t) t) →
      Tendsto x atTop (𝓝 (0 : Fin 3 → ℝ)) := by
    rw [forall_sol_tendsto_zero_iff_forall_re_lt_zero, hspec]
    rintro z (rfl | rfl | rfl) <;> norm_num
  exact ⟨hcp, hspec, hHur, hdecay⟩

/-- If the reduced operator `B = (W * T) * S` has complex eigenvalues `{1 + 2i, 1 - 2i, -3}`,
then for any `γ > 0` and `card n ≤ card m`, the shifted system `x' = (-γ • 1 + T * S * W) *ᵥ x` is
asymptotically stable iff `1 < γ`. -/
theorem shifted_stability_exercise {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) {γ : ℝ} (hγ : 0 < γ)
    (hmn : Fintype.card n ≤ Fintype.card m)
    (hspec : spectrum ℂ ((W * T) * S).toComplex =
      {1 + 2 * Complex.I, 1 - 2 * Complex.I, -3}) :
    (∀ x : ℝ → m → 𝕜,
      (∀ t : ℝ, HasDerivAt x ((-(γ : 𝕜) • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 (0 : m → 𝕜))) ↔
      1 < γ := by
  rw [shifted_stability_criterion T S W hγ hmn, hspec]
  constructor
  · intro h
    have h1 := h (1 + 2 * Complex.I) (by simp)
    simpa using h1
  · intro hgt z hz
    rcases hz with rfl | rfl | rfl <;> simp <;> linarith

/-- Explicit `3 × 3` real matrix realizing the spectrum `{1 + 2i, 1 - 2i, -3}` with spectral
abscissa `1`, demonstrating non-vacuity of `shifted_stability_exercise`. -/
theorem shifted_stability_exercise_witness :
    let B₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -2, 0], ![2, 1, 0], ![0, 0, -3]]
    B₀.charpoly =
      ((Polynomial.X - Polynomial.C 1) ^ 2 + Polynomial.C 4) * (Polynomial.X + Polynomial.C 3) ∧
    spectrum ℂ B₀.toComplex = {1 + 2 * Complex.I, 1 - 2 * Complex.I, -3} ∧
    B₀.spectralAbscissa = 1 := by
  intro B₀
  have hcp : B₀.charpoly =
      ((Polynomial.X - Polynomial.C 1) ^ 2 + Polynomial.C 4) * (Polynomial.X + Polynomial.C 3) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [B₀, Matrix.charmatrix, map_ofNat]
    ring
  have hspec : spectrum ℂ B₀.toComplex = {1 + 2 * Complex.I, 1 - 2 * Complex.I, -3} := by
    ext z
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, hcp]
    simp only [map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, Complex.ofReal_one, Complex.ofReal_ofNat,
      mul_one, mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hq | h3)
      · have hfac : (z - (1 + 2 * Complex.I)) * (z - (1 - 2 * Complex.I)) = 0 := by
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination hq - 4 * hI
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; left; exact sub_eq_zero.mp h2
      · right; right; linear_combination h3
    · rintro (rfl | rfl | rfl)
      · left
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 4 * hI
      · left
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 4 * hI
      · right; norm_num
  have hα : B₀.spectralAbscissa = 1 := by
    apply le_antisymm
    · rw [Matrix.spectralAbscissa_le_iff_forall_re_le, hspec]
      rintro z (rfl | rfl | rfl) <;> simp; norm_num
    · have hmem : 1 + 2 * Complex.I ∈ spectrum ℂ B₀.toComplex := by
        rw [hspec]
        exact Set.mem_insert _ _
      have h1 := Matrix.re_le_spectralAbscissa (A := B₀) hmem
      simpa using h1
  exact ⟨hcp, hspec, hα⟩

end StabilityExamples

/-! ### Section 10.1: Forced Systems -/

section ForcedSystems

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private noncomputable def mulVecCLM (A : Matrix m n 𝕜) : (n → 𝕜) →L[ℝ] (m → 𝕜) :=
  let L : (n → 𝕜) →ₗ[ℝ] (m → 𝕜) :=
    { toFun := fun v ↦ A *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add A u v
      map_smul' := fun r v ↦ by
        change A *ᵥ (r • v) = r • (A *ᵥ v)
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
          Matrix.mulVec_smul] }
  L.toContinuousLinearMap

/-- **Forced observable reduction**: for any forcing `f : ℝ → m → 𝕜`, if `x` solves
`x' = (-γ • 1 + T * S * W) *ᵥ x + f`, then `q = W *ᵥ x` solves
`q' = (-γ • 1 + B) *ᵥ q + W *ᵥ f`, and `x' = -γ • x + (T * S) *ᵥ q + f`. -/
theorem forced_observable_reduction [DecidableEq m] [DecidableEq n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (γ : 𝕜)
    (f x : ℝ → m → 𝕜)
    (hx : ∀ t : ℝ, HasDerivAt x ((-γ • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t + f t) t) :
    let q : ℝ → n → 𝕜 := fun t ↦ W *ᵥ x t
    (∀ t : ℝ, HasDerivAt q ((-γ • (1 : Matrix n n 𝕜) + (W * T) * S) *ᵥ q t + W *ᵥ f t) t) ∧
    (∀ t : ℝ, HasDerivAt x (-γ • x t + (T * S) *ᵥ q t + f t) t) := by
  intro q
  constructor
  · intro t
    have hd := (mulVecCLM W).hasFDerivAt.comp_hasDerivAt t (hx t)
    refine hd.congr_deriv ?_
    change W *ᵥ ((-γ • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t + f t) =
      (-γ • (1 : Matrix n n 𝕜) + (W * T) * S) *ᵥ (W *ᵥ x t) + W *ᵥ f t
    rw [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_add]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
  · intro t
    refine (hx t).congr_deriv ?_
    simp only [q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- **Forced lifted-coordinate reduction**: if `T` has full column rank
(`Function.Injective T.mulVec`), the forcing lies in `range T` (`f t = T *ᵥ h t`), and `x` solves
`x' = (-γ • 1 + T * S * W) *ᵥ x + T *ᵥ h` from an initial state `x 0 = T *ᵥ y₀ ∈ range T`, then
`x` remains in `range T` for all `t : ℝ` and there exists a unique reduced trajectory
`y : ℝ → n → 𝕜` with `y 0 = y₀`, `x t = T *ᵥ y t`, and
`y' = (-γ • 1 + C) *ᵥ y + h`. -/
theorem forced_lifted_reduction [DecidableEq m] [DecidableEq n]
    (T : Matrix m n 𝕜) (S : Matrix n n 𝕜) (W : Matrix n m 𝕜) (γ : 𝕜)
    (hT : Function.Injective T.mulVec) (y₀ : n → 𝕜) (h : ℝ → n → 𝕜) (x : ℝ → m → 𝕜)
    (hx0 : x 0 = T *ᵥ y₀)
    (hx : ∀ t : ℝ, HasDerivAt x
      ((-γ • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t + T *ᵥ h t) t) :
    ∃! y : ℝ → n → 𝕜,
      y 0 = y₀ ∧
      (∀ t : ℝ, x t = T *ᵥ y t) ∧
      (∀ t : ℝ, HasDerivAt y ((-γ • (1 : Matrix n n 𝕜) + S * (W * T)) *ᵥ y t + h t) t) := by
  have hker : LinearMap.ker T.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hT
  obtain ⟨Llin, hLlin⟩ := T.mulVecLin.exists_leftInverse_of_injective hker
  let L : (m → 𝕜) →L[ℝ] (n → 𝕜) := (Llin.restrictScalars ℝ).toContinuousLinearMap
  have hLT : ∀ v : n → 𝕜, L (T *ᵥ v) = v := fun v ↦ by
    change Llin (T.mulVecLin v) = v
    exact LinearMap.congr_fun hLlin v
  have hLsmul : ∀ (c : 𝕜) (v : m → 𝕜), L (c • v) = c • L v := fun c v ↦ Llin.map_smul c v
  let Q : (m → 𝕜) →L[ℝ] (m → 𝕜) := ContinuousLinearMap.id ℝ (m → 𝕜) - (mulVecCLM T).comp L
  have hQT : ∀ v : n → 𝕜, Q (T *ᵥ v) = 0 := fun v ↦ by
    simp [Q, mulVecCLM, hLT v]
  let r : ℝ → m → 𝕜 := fun t ↦ Q (x t)
  have hr0 : r 0 = 0 := by simp [r, hx0, hQT y₀]
  have hr_deriv : ∀ t : ℝ, HasDerivAt r ((-γ • (1 : Matrix m m 𝕜)) *ᵥ r t) t := by
    intro t
    have hd := Q.hasFDerivAt.comp_hasDerivAt t (hx t)
    refine hd.congr_deriv ?_
    change Q ((-γ • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t + T *ᵥ h t) =
      (-γ • (1 : Matrix m m 𝕜)) *ᵥ Q (x t)
    have hsplit : (-γ • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t + T *ᵥ h t =
        (-γ • (1 : Matrix m m 𝕜)) *ᵥ x t + T *ᵥ ((S * W) *ᵥ x t + h t) := by
      rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rw [hsplit, map_add, hQT, add_zero]
    simp [Q, mulVecCLM, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hLsmul, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_sub]
    abel
  have hxr : ∀ t : ℝ, x t = T *ᵥ (L (x t)) := by
    intro t
    have hr_zero : r t = 0 := by
      have h1 := eq_exp_smul_mulVec_of_hasDerivAt (-γ • (1 : Matrix m m 𝕜)) 0 r hr0 hr_deriv t
      simpa using h1
    exact sub_eq_zero.mp hr_zero
  let y : ℝ → n → 𝕜 := fun t ↦ L (x t)
  have hy0 : y 0 = y₀ := by simp [y, hx0, hLT y₀]
  have hy_deriv : ∀ t : ℝ,
      HasDerivAt y ((-γ • (1 : Matrix n n 𝕜) + S * (W * T)) *ᵥ y t + h t) t := by
    intro t
    have hd := L.hasFDerivAt.comp_hasDerivAt t (hx t)
    refine hd.congr_deriv ?_
    change L ((-γ • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ x t + T *ᵥ h t) =
      (-γ • (1 : Matrix n n 𝕜) + S * (W * T)) *ᵥ y t + h t
    rw [hxr t]
    have hrhs : (-γ • (1 : Matrix m m 𝕜) + T * S * W) *ᵥ (T *ᵥ y t) + T *ᵥ h t =
        T *ᵥ ((-γ • (1 : Matrix n n 𝕜) + S * (W * T)) *ᵥ y t + h t) := by
      rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_add]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hrhs, hLT]
  refine ⟨y, ⟨hy0, hxr, hy_deriv⟩, ?_⟩
  rintro y' ⟨_, hxy', _⟩
  funext t
  exact hT ((hxy' t).symm.trans (hxr t))

end ForcedSystems

/-! ### Section 13.3: Nonnormal Transient Growth Despite Hurwitz Stability -/

section NonnormalTransientGrowth

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Nonnormal `2 × 2` Hurwitz-stable matrix `![![-1, 4], ![0, -1]]` exhibiting transient growth
despite sharing its characteristic polynomial `(X + 1)^2` with the normal matrix `-1`. -/
def nonnormalTransientMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 4], ![0, -1]]

/-- Definitional matrix entries of `nonnormalTransientMat`. -/
theorem nonnormalTransientMat_def :
    nonnormalTransientMat = Matrix.of ![![-1, 4], ![0, -1]] := by rfl

/-- Nonnormal transient growth counterexample: `nonnormalTransientMat` and
`-(1 : Matrix (Fin 2) (Fin 2) ℝ)` share the exact same characteristic polynomial `(X + 1)^2` and
are both Hurwitz stable, yet `nonnormalTransientMat` is reactive and attains
`‖exp (t • nonnormalTransientMat)‖ > 1` for some `t > 0`, whereas `‖exp (t • (-1))‖ ≤ 1` for
all `t ≥ 0`. -/
theorem nonnormal_transient_growth_ex :
    nonnormalTransientMat.charpoly = (Polynomial.X + Polynomial.C 1) ^ 2 ∧
    (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = (Polynomial.X + Polynomial.C 1) ^ 2 ∧
    nonnormalTransientMat.IsHurwitzStable ∧
    nonnormalTransientMat.IsReactive ∧
    (∃ t : ℝ, 0 < t ∧ 1 < ‖NormedSpace.exp (t • nonnormalTransientMat)‖) ∧
    (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • (-(1 : Matrix (Fin 2) (Fin 2) ℝ)))‖ ≤ 1) := by
  have hcpM : nonnormalTransientMat.charpoly = (Polynomial.X + Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [nonnormalTransientMat, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  have hcp1 : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = (Polynomial.X + Polynomial.C 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two, map_ofNat]
    ring
  have hHur : nonnormalTransientMat.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    rw [hcpM] at hz
    simp only [map_pow, map_add, Polynomial.aeval_X, map_one, sq_eq_zero_iff] at hz
    have hre := congrArg Complex.re hz
    simp at hre
    linarith
  have hReact : nonnormalTransientMat.IsReactive := by
    rw [Matrix.isReactive_iff]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, div_pow, one_pow, hsq2]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hinner : RCLike.re ⟪u, nonnormalTransientMat.toEuclideanLin u⟫_ℝ = 1 := by
      simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, nonnormalTransientMat,
        u, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]
      nlinarith
    have hle := Matrix.re_inner_le_reactivity nonnormalTransientMat u
    rw [hinner, hu_norm, one_pow, mul_one] at hle
    linarith
  have htrans : ∃ t : ℝ, 0 < t ∧ 1 < ‖NormedSpace.exp (t • nonnormalTransientMat)‖ :=
    (Matrix.isReactive_iff_exists_one_lt_l2_opNorm_exp nonnormalTransientMat).mp hReact
  have hnorm_neg1 : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (-(1 : Matrix (Fin 2) (Fin 2) ℝ)))‖ ≤ 1 := by
    intro t ht
    have hreact_le : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).reactivity ≤ -1 := by
      obtain ⟨u, hu1, hu_eq⟩ :=
        Matrix.exists_norm_one_re_inner_eq_reactivity (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
      rw [← hu_eq]
      have hneg : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin u = -u := by
        ext i
        simp
      rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, hu1]
      norm_num
    calc
      ‖NormedSpace.exp (t • (-(1 : Matrix (Fin 2) (Fin 2) ℝ)))‖
          ≤ Real.exp (t * (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).reactivity) :=
            Matrix.l2_opNorm_exp_le_exp_smul_reactivity (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) ht
      _ ≤ Real.exp (t * (-1)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hreact_le ht)
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨hcpM, hcp1, hHur, hReact, htrans, hnorm_neg1⟩

end NonnormalTransientGrowth

end Papers.arxiv_2608_00367
