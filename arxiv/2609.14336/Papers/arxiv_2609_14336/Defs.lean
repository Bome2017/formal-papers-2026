module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e
   feedback systems", arXiv:2609.14336v1, https://arxiv.org/abs/2609.14336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Discrete-Time Lur'e Feedback Systems and Circulant Operators

Core definitions for the formalization of Tong, Grussler, and Chong,
*Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e feedback
systems* (`arXiv:2609.14336v1`).

## Main declarations

- Periodic sequences & truncation/extension: `IsPeriodicSeq`, `truncVec`, `periodicExtend`.
- Vector and induced matrix norms & singular values: `vecL1Norm`, `realVecL1Norm`, `vecL2Norm`,
  `realVecL2Norm`, `vecLinftyNorm`, `realVecLinftyNorm`, `inducedL2Norm`, `inducedLinftyNorm`,
  `inducedLpNorm`, `singularValueAt`, `maxSingularValue`, `minPosSingularValue`.
- Nonlinear feedback & continuous completion: `relayFn`, `IsPassive`, `HasBoundedRange`,
  `rangeBound`, `continuousCompletion`.
- Discrete-time LTI systems, DFT circulant matrices & Lur'e fixed points: `transferFun`,
  `convOp`, `periodicSum`, `dftRoot`, `dftMatrix`, `freqRespDiag`, `freqCirculantVec`,
  `pinvCirculantVec`, `IsLureFixedPoint`, `IsNontrivialPeriodicFixedPoint`, `IsSelfOscillation`,
  `IsMatrixLureFixedPoint`.

## Source correspondence

`main.tex` (`arXiv:2609.14336v1`):
- Section II (`\label{sec:prelim}`, lines 96–234): `IsPeriodicSeq`, `truncVec`, `periodicExtend`,
  `vecL1Norm`, `vecL2Norm`, `vecLinftyNorm`, `inducedL2Norm`, `inducedLinftyNorm`, `inducedLpNorm`,
  `relayFn`, `IsPassive`, `continuousCompletion`, `transferFun`, `convOp`, `dftMatrix`,
  `freqRespDiag`, `freqCirculantVec`, `periodicSum`.
- Section III (`\label{sec:prob}`, lines 237–247, `\eqref{eq:Lure_sys_seq}`):
  `IsLureFixedPoint`, `IsNontrivialPeriodicFixedPoint`, `IsSelfOscillation`.
- Section IV (`\label{sec:circ_mat_alge}`, lines 275–356, `\eqref{eq:cal_g_P_pinv}`):
  `maxSingularValue`, `minPosSingularValue`, `pinvCirculantVec`.
- Section V (`\label{sec:main}`, lines 385–453, `\eqref{eq:Lure_sys_mat}`,
  `\label{ass:psi_cond_bound}`): `IsMatrixLureFixedPoint`, `HasBoundedRange`, `rangeBound`.

## Formalization notes

In `pinvCirculantVec`, the inverse DFT factor `F_P⁻¹` is used in place of `F_P` in Equation (13)
so that `H_{ḡ^P}† = H_{g̃^P}`. See `README.md#formalization-notes` for full details on this and
the theorem-level adjustments in `NecessaryConditions.lean` and `AmplitudeBounds.lean`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2609_14336

/-! ### Periodic Sequences and Finite Truncations -/

/-- A sequence `x : ℤ → ℝ` is `P`-periodic if `x (t + P) = x t` for all `t : ℤ`. -/
def IsPeriodicSeq (P : ℕ) (x : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, x (t + (P : ℤ)) = x t

theorem isPeriodicSeq_def (P : ℕ) (x : ℤ → ℝ) :
    IsPeriodicSeq P x = ∀ t : ℤ, x (t + (P : ℤ)) = x t := rfl

@[simp]
theorem isPeriodicSeq_iff (P : ℕ) (x : ℤ → ℝ) :
    IsPeriodicSeq P x ↔ ∀ t : ℤ, x (t + (P : ℤ)) = x t := Iff.rfl

/-- The `P`-truncation vector `x^P = [x(0), ..., x(P - 1)]ᵀ` of a sequence `x : ℤ → ℝ`. -/
def truncVec (P : ℕ) (x : ℤ → ℝ) : Fin P → ℝ :=
  fun i ↦ x (i : ℤ)

theorem truncVec_def (P : ℕ) (x : ℤ → ℝ) :
    truncVec P x = fun i : Fin P ↦ x (i : ℤ) := rfl

@[simp]
theorem truncVec_apply (P : ℕ) (x : ℤ → ℝ) (i : Fin P) :
    truncVec P x i = x (i : ℤ) := rfl

/-- The unique `P`-periodic extension of a vector `v : Fin P → ℝ` to `ℤ → ℝ`. -/
def periodicExtend (P : ℕ) [NeZero P] (v : Fin P → ℝ) : ℤ → ℝ :=
  fun t ↦ v ⟨Int.natMod t P, Int.natMod_lt (NeZero.ne P)⟩

theorem periodicExtend_def (P : ℕ) [NeZero P] (v : Fin P → ℝ) :
    periodicExtend P v = fun t ↦ v ⟨Int.natMod t P, Int.natMod_lt (NeZero.ne P)⟩ := rfl

@[simp]
theorem periodicExtend_apply (P : ℕ) [NeZero P] (v : Fin P → ℝ) (t : ℤ) :
    periodicExtend P v t = v ⟨Int.natMod t P, Int.natMod_lt (NeZero.ne P)⟩ := rfl

theorem isPeriodicSeq_periodicExtend (P : ℕ) [NeZero P] (v : Fin P → ℝ) :
    IsPeriodicSeq P (periodicExtend P v) := by
  intro t
  simp only [periodicExtend_apply, Int.natMod, Int.add_emod_right]

@[simp]
theorem truncVec_periodicExtend (P : ℕ) [NeZero P] (v : Fin P → ℝ) :
    truncVec P (periodicExtend P v) = v := by
  ext i
  have hi : (i : ℤ) < P := Nat.cast_lt.mpr i.isLt
  simp only [truncVec_apply, periodicExtend_apply, Int.natMod,
    Int.emod_eq_of_lt (Nat.cast_nonneg _) hi, Int.toNat_natCast, Fin.eta]

theorem IsPeriodicSeq.periodicExtend_truncVec {P : ℕ} [NeZero P] {x : ℤ → ℝ}
    (hx : IsPeriodicSeq P x) : periodicExtend P (truncVec P x) = x := by
  funext t
  have hP : (0 : ℤ) < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne P))
  have hmod_nonneg : 0 ≤ t % (P : ℤ) := Int.emod_nonneg t (ne_of_gt hP)
  have hcast : ((Int.natMod t P : ℕ) : ℤ) = t % (P : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  simp only [periodicExtend_apply, truncVec_apply, hcast]
  have hdiv : (t % (P : ℤ)) + (P : ℤ) * (t / (P : ℤ)) = t := Int.emod_add_mul_ediv t P
  have hshift : ∀ k : ℤ, ∀ s : ℤ, x (s + (P : ℤ) * k) = x s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have heq : s + (P : ℤ) * ((n : ℤ) + 1) = (s + (P : ℤ) * n) + (P : ℤ) := by ring
      rw [heq, hx, ih]
    | pred n ih =>
      intro s
      have heq : s + (P : ℤ) * (-(n : ℤ)) = (s + (P : ℤ) * (-(n : ℤ) - 1)) + (P : ℤ) := by ring
      have := hx (s + (P : ℤ) * (-(n : ℤ) - 1))
      rw [← heq] at this
      rw [← this, ih]
  calc x (t % (P : ℤ)) = x ((t % (P : ℤ)) + (P : ℤ) * (t / (P : ℤ))) :=
        (hshift (t / (P : ℤ)) (t % (P : ℤ))).symm
    _ = x t := by rw [hdiv]

theorem IsPeriodicSeq.truncVec_eq_zero_iff {P : ℕ} [NeZero P] {x : ℤ → ℝ}
    (hx : IsPeriodicSeq P x) : truncVec P x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← hx.periodicExtend_truncVec, h]
    ext t
    simp
  · intro h
    subst h
    ext i
    simp

/-! ### Vector and Induced Matrix Norms, and Singular Values -/

/-- The `ℓ₁` norm `∑ i, ‖v i‖` of a complex vector `v : Fin P → ℂ`. -/
noncomputable def vecL1Norm {P : ℕ} (v : Fin P → ℂ) : ℝ :=
  ∑ i : Fin P, ‖v i‖

theorem vecL1Norm_def {P : ℕ} (v : Fin P → ℂ) :
    vecL1Norm v = ∑ i : Fin P, ‖v i‖ := rfl

theorem vecL1Norm_nonneg {P : ℕ} (v : Fin P → ℂ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The `ℓ₁` norm `∑ i, |v i|` of a real vector `v : Fin P → ℝ`. -/
def realVecL1Norm {P : ℕ} (v : Fin P → ℝ) : ℝ :=
  ∑ i : Fin P, |v i|

theorem realVecL1Norm_def {P : ℕ} (v : Fin P → ℝ) :
    realVecL1Norm v = ∑ i : Fin P, |v i| := rfl

theorem realVecL1Norm_nonneg {P : ℕ} (v : Fin P → ℝ) : 0 ≤ realVecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The Euclidean `ℓ₂` norm `√(∑ i, ‖v i‖ ^ 2)` of a complex vector `v : Fin P → ℂ`. -/
noncomputable def vecL2Norm {P : ℕ} (v : Fin P → ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin P, ‖v i‖ ^ 2)

theorem vecL2Norm_def {P : ℕ} (v : Fin P → ℂ) :
    vecL2Norm v = Real.sqrt (∑ i : Fin P, ‖v i‖ ^ 2) := rfl

theorem vecL2Norm_nonneg {P : ℕ} (v : Fin P → ℂ) : 0 ≤ vecL2Norm v :=
  Real.sqrt_nonneg _

/-- The Euclidean `ℓ₂` norm `√(∑ i, (v i) ^ 2)` of a real vector `v : Fin P → ℝ`. -/
noncomputable def realVecL2Norm {P : ℕ} (v : Fin P → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin P, (v i) ^ 2)

theorem realVecL2Norm_def {P : ℕ} (v : Fin P → ℝ) :
    realVecL2Norm v = Real.sqrt (∑ i : Fin P, (v i) ^ 2) := rfl

theorem realVecL2Norm_nonneg {P : ℕ} (v : Fin P → ℝ) : 0 ≤ realVecL2Norm v :=
  Real.sqrt_nonneg _

theorem realVecL2Norm_sq {P : ℕ} (v : Fin P → ℝ) :
    realVecL2Norm v ^ 2 = ∑ i : Fin P, (v i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The `ℓ_∞` norm `max_i ‖v i‖` of a complex vector `v : Fin P → ℂ`. -/
noncomputable def vecLinftyNorm {P : ℕ} (v : Fin P → ℂ) : ℝ :=
  ((Finset.univ.sup fun i : Fin P ↦ ‖v i‖₊ : ℝ≥0) : ℝ)

theorem vecLinftyNorm_def {P : ℕ} (v : Fin P → ℂ) :
    vecLinftyNorm v = ((Finset.univ.sup fun i : Fin P ↦ ‖v i‖₊ : ℝ≥0) : ℝ) := rfl

theorem vecLinftyNorm_nonneg {P : ℕ} (v : Fin P → ℂ) : 0 ≤ vecLinftyNorm v :=
  NNReal.coe_nonneg _

/-- The `ℓ_∞` norm `max_i |v i|` of a real vector `v : Fin P → ℝ`. -/
noncomputable def realVecLinftyNorm {P : ℕ} (v : Fin P → ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin P ↦ ‖v i‖₊ : ℝ≥0) : ℝ)

theorem realVecLinftyNorm_def {P : ℕ} (v : Fin P → ℝ) :
    realVecLinftyNorm v = ((Finset.univ.sup fun i : Fin P ↦ ‖v i‖₊ : ℝ≥0) : ℝ) := rfl

theorem realVecLinftyNorm_nonneg {P : ℕ} (v : Fin P → ℝ) : 0 ≤ realVecLinftyNorm v :=
  NNReal.coe_nonneg _

theorem abs_le_realVecLinftyNorm {P : ℕ} (v : Fin P → ℝ) (i : Fin P) :
    |v i| ≤ realVecLinftyNorm v := by
  rw [realVecLinftyNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin P ↦ ‖v j‖₊) (Finset.mem_univ i))

theorem realVecLinftyNorm_le_iff {P : ℕ} (v : Fin P → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    realVecLinftyNorm v ≤ c ↔ ∀ i : Fin P, |v i| ≤ c := by
  constructor
  · intro h i
    exact (abs_le_realVecLinftyNorm v i).trans h
  · intro h
    rw [realVecLinftyNorm_def]
    lift c to ℝ≥0 using hc
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact h i

/-- The induced matrix `2`-norm `‖M‖₂ = sup_{v ≠ 0} ‖M v‖₂ / ‖v‖₂`. -/
noncomputable def inducedL2Norm {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) : ℝ :=
  ‖M.toEuclideanLin.toContinuousLinearMap‖

theorem inducedL2Norm_def {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    inducedL2Norm M = ‖M.toEuclideanLin.toContinuousLinearMap‖ := rfl

theorem inducedL2Norm_nonneg {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) : 0 ≤ inducedL2Norm M :=
  norm_nonneg _

/-- The induced matrix `∞`-norm `‖M‖_∞ = max_i ∑_j ‖M i j‖`. -/
noncomputable def inducedLinftyNorm {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) : ℝ :=
  ((Finset.univ.sup fun i : Fin P ↦ ∑ j : Fin P, ‖M i j‖₊ : ℝ≥0) : ℝ)

theorem inducedLinftyNorm_def {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    inducedLinftyNorm M =
      ((Finset.univ.sup fun i : Fin P ↦ ∑ j : Fin P, ‖M i j‖₊ : ℝ≥0) : ℝ) := rfl

theorem inducedLinftyNorm_nonneg {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    0 ≤ inducedLinftyNorm M :=
  NNReal.coe_nonneg _

theorem inducedLinftyNorm_eq_linfty_opNorm {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    @Norm.norm (Matrix (Fin P) (Fin P) ℂ) Matrix.linftyOpNormedAddCommGroup.toNorm M =
      inducedLinftyNorm M := by
  let _ : NormedAddCommGroup (Matrix (Fin P) (Fin P) ℂ) := Matrix.linftyOpNormedAddCommGroup
  exact Matrix.linfty_opNorm_def M

/-- The `ℂ`-linear action of a matrix `M` on `PiLp p (fun _ : Fin P ↦ ℂ)`. -/
noncomputable def piLpMulVecLin {P : ℕ} (p : ℝ≥0∞)
    (M : Matrix (Fin P) (Fin P) ℂ) :
    PiLp p (fun _ : Fin P ↦ ℂ) →ₗ[ℂ] PiLp p (fun _ : Fin P ↦ ℂ) where
  toFun x := WithLp.toLp p (M.mulVec (WithLp.ofLp x))
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

/-- The induced matrix `p`-norm `‖M‖_p` for `1 ≤ p` on `PiLp p (fun _ : Fin P ↦ ℂ)`. -/
noncomputable def inducedLpNorm {P : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Matrix (Fin P) (Fin P) ℂ) : ℝ :=
  ‖(piLpMulVecLin p M).toContinuousLinearMap‖

theorem inducedLpNorm_def {P : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix (Fin P) (Fin P) ℂ) :
    inducedLpNorm p M = ‖(piLpMulVecLin p M).toContinuousLinearMap‖ := rfl

/-- The `k`-th singular value (0-indexed) of `M : Matrix (Fin P) (Fin P) ℂ` in descending order. -/
noncomputable def singularValueAt {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) (k : ℕ) : ℝ :=
  M.toEuclideanLin.singularValues k

theorem singularValueAt_def {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) (k : ℕ) :
    singularValueAt M k = M.toEuclideanLin.singularValues k := rfl

theorem singularValueAt_nonneg {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) (k : ℕ) :
    0 ≤ singularValueAt M k :=
  M.toEuclideanLin.singularValues_nonneg k

/-- The maximum singular value `σ₁(M)` of `M : Matrix (Fin P) (Fin P) ℂ`. -/
noncomputable def maxSingularValue {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) : ℝ :=
  singularValueAt M 0

theorem maxSingularValue_def {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    maxSingularValue M = singularValueAt M 0 := rfl

/-- The minimum positive singular value `σ_r(M)` (`r = rank M`) of `M`. -/
noncomputable def minPosSingularValue {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) : ℝ :=
  singularValueAt M (M.rank - 1)

theorem minPosSingularValue_def {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    minPosSingularValue M = singularValueAt M (M.rank - 1) := rfl

/-! ### Memoryless Nonlinearities, Passivity, Relay Function, and Continuous Completion -/

/-- The relay function with symmetric dead zone `[-χ₀, χ₀]` for `χ₀ ≥ 0`. -/
noncomputable def relayFn (χ₀ u : ℝ) : ℝ :=
  if u < -χ₀ then -1 else if χ₀ < u then 1 else 0

theorem relayFn_def (χ₀ u : ℝ) :
    relayFn χ₀ u = if u < -χ₀ then -1 else if χ₀ < u then 1 else 0 := rfl

theorem relayFn_of_lt_neg {χ₀ u : ℝ} (hu : u < -χ₀) : relayFn χ₀ u = -1 := by
  simp [relayFn, hu]

theorem relayFn_of_gt {χ₀ u : ℝ} (hu : χ₀ < u) (hχ : 0 ≤ χ₀) : relayFn χ₀ u = 1 := by
  have h1 : ¬ u < -χ₀ := by linarith
  simp [relayFn, h1, hu]

theorem relayFn_of_mem_Icc {χ₀ u : ℝ} (hlo : -χ₀ ≤ u) (hhi : u ≤ χ₀) : relayFn χ₀ u = 0 := by
  simp [relayFn, not_lt.mpr hlo, not_lt.mpr hhi]

/-- A memoryless function `ψ : ℝ → ℝ` is passive if `ψ(x) * x ≥ 0` for all `x ∈ ℝ`. -/
def IsPassive (ψ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ ψ x * x

theorem isPassive_def (ψ : ℝ → ℝ) : IsPassive ψ = ∀ x : ℝ, 0 ≤ ψ x * x := rfl

@[simp]
theorem isPassive_iff (ψ : ℝ → ℝ) : IsPassive ψ ↔ ∀ x : ℝ, 0 ≤ ψ x * x := Iff.rfl

/-- `HasBoundedRange ψ` states that `sup_{x ∈ ℝ} |ψ(x)| < ∞`. -/
def HasBoundedRange (ψ : ℝ → ℝ) : Prop :=
  BddAbove (Set.range fun x : ℝ ↦ |ψ x|)

theorem hasBoundedRange_def (ψ : ℝ → ℝ) :
    HasBoundedRange ψ = BddAbove (Set.range fun x : ℝ ↦ |ψ x|) := rfl

/-- The supremum bound `B(ψ) := sup_{x ∈ ℝ} |ψ(x)|` of a bounded memoryless function `ψ`. -/
noncomputable def rangeBound (ψ : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ |ψ x|)

theorem rangeBound_def (ψ : ℝ → ℝ) :
    rangeBound ψ = sSup (Set.range fun x : ℝ ↦ |ψ x|) := rfl

theorem abs_apply_le_rangeBound {ψ : ℝ → ℝ} (hψ : HasBoundedRange ψ) (x : ℝ) :
    |ψ x| ≤ rangeBound ψ :=
  le_csSup hψ ⟨x, rfl⟩

/-- The continuous completion `Γ_ψ ⊆ ℝ × ℝ` of `ψ : ℝ → ℝ`, defined as the intersection of all
closed and connected subsets of `ℝ × ℝ` containing the graph of `ψ`. -/
def continuousCompletion (ψ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  ⋂₀ {S : Set (ℝ × ℝ) | IsClosed S ∧ IsConnected S ∧ (Set.range fun x : ℝ ↦ (x, ψ x)) ⊆ S}

theorem continuousCompletion_def (ψ : ℝ → ℝ) :
    continuousCompletion ψ =
      ⋂₀ {S : Set (ℝ × ℝ) | IsClosed S ∧ IsConnected S ∧ (Set.range fun x : ℝ ↦ (x, ψ x)) ⊆ S} :=
  rfl

theorem graph_subset_continuousCompletion (ψ : ℝ → ℝ) :
    (Set.range fun x : ℝ ↦ (x, ψ x)) ⊆ continuousCompletion ψ :=
  Set.subset_sInter fun _ hS ↦ hS.2.2

theorem mem_continuousCompletion_self (ψ : ℝ → ℝ) (x : ℝ) :
    (x, ψ x) ∈ continuousCompletion ψ :=
  graph_subset_continuousCompletion ψ ⟨x, rfl⟩

theorem isClosed_continuousCompletion (ψ : ℝ → ℝ) :
    IsClosed (continuousCompletion ψ) :=
  isClosed_sInter fun _ hS ↦ hS.1

theorem continuousCompletion_subset_of_isClosed_isConnected {ψ : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hclosed : IsClosed S) (hconn : IsConnected S)
    (hgraph : (Set.range fun x : ℝ ↦ (x, ψ x)) ⊆ S) :
    continuousCompletion ψ ⊆ S :=
  Set.sInter_subset_of_mem ⟨hclosed, hconn, hgraph⟩

/-! ### Discrete-Time LTI Systems, DFT Circulants, and Lur'e Fixed-Points -/

/-- The transfer function `G(z) = ∑_{t=0}^∞ g(t) z^{-t}` of an impulse response `g : ℤ → ℝ`. -/
noncomputable def transferFun (g : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑' t : ℕ, (g (t : ℤ) : ℂ) * z ^ (-(t : ℤ))

theorem transferFun_def (g : ℤ → ℝ) (z : ℂ) :
    transferFun g z = ∑' t : ℕ, (g (t : ℤ) : ℂ) * z ^ (-(t : ℤ)) := rfl

/-- The discrete-time convolution operator `(C_g u)(t) = ∑_{τ = -∞}^∞ g(τ) u(t - τ)`. -/
noncomputable def convOp (g : ℤ → ℝ) (u : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' τ : ℤ, g τ * u (t - τ)

theorem convOp_def (g : ℤ → ℝ) (u : ℤ → ℝ) (t : ℤ) :
    convOp g u t = ∑' τ : ℤ, g τ * u (t - τ) := rfl

/-- The `P`-periodic summation `ḡ^P_r = ∑_{m = -∞}^∞ g(r + m P)` for `r : Fin P`. -/
noncomputable def periodicSum (g : ℤ → ℝ) (P : ℕ) : Fin P → ℝ :=
  fun r ↦ ∑' m : ℤ, g ((r : ℤ) + m * (P : ℤ))

theorem periodicSum_def (g : ℤ → ℝ) (P : ℕ) :
    periodicSum g P = fun r : Fin P ↦ ∑' m : ℤ, g ((r : ℤ) + m * (P : ℤ)) := rfl

/-- The primitive Fourier root `exp(-2 π i k n / P)`. -/
noncomputable def dftRoot (P : ℕ) (k n : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (P : ℂ))

theorem dftRoot_def (P : ℕ) (k n : ℕ) :
    dftRoot P k n =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (P : ℂ)) := rfl

/-- The discrete Fourier transform matrix `F_P` of order `P`, with entries
`(F_P)_{k,n} = exp(-2π i k n / P)`. -/
noncomputable def dftMatrix (P : ℕ) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.of fun k n ↦ dftRoot P k.val n.val

theorem dftMatrix_def (P : ℕ) :
    dftMatrix P = Matrix.of fun k n : Fin P ↦ dftRoot P k.val n.val := rfl

@[simp]
theorem dftMatrix_apply (P : ℕ) (k n : Fin P) :
    dftMatrix P k n = dftRoot P k.val n.val := rfl

/-- The diagonal frequency response matrix `Λ_G^P = diag(G(1), G(e^{-2π i/P}), ...)`. -/
noncomputable def freqRespDiag (G : ℂ → ℂ) (P : ℕ) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun k : Fin P ↦ G (dftRoot P k.val 1)

theorem freqRespDiag_def (G : ℂ → ℂ) (P : ℕ) :
    freqRespDiag G P = Matrix.diagonal fun k : Fin P ↦ G (dftRoot P k.val 1) := rfl

/-- The generating vector `ḡ^P = F_P⁻¹ Λ_G^P 1_P` of the circulant transfer matrix `H_{ḡ^P}`. -/
noncomputable def freqCirculantVec (G : ℂ → ℂ) (P : ℕ) : Fin P → ℂ :=
  fun m ↦ (1 / (P : ℂ)) * ∑ k : Fin P,
    Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
      G (dftRoot P k.val 1)

theorem freqCirculantVec_def (G : ℂ → ℂ) (P : ℕ) :
    freqCirculantVec G P = fun m ↦ (1 / (P : ℂ)) * ∑ k : Fin P,
      Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
        G (dftRoot P k.val 1) := rfl

/-- The generating vector `g̃^P = F_P⁻¹ (Λ_G^P)† 1_P` of the pseudoinverse circulant matrix
`H_{ḡ^P}† = H_{g̃^P}`. -/
noncomputable def pinvCirculantVec (G : ℂ → ℂ) (P : ℕ) : Fin P → ℂ :=
  fun m ↦ (1 / (P : ℂ)) * ∑ k : Fin P,
    Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
      (G (dftRoot P k.val 1))⁻¹

theorem pinvCirculantVec_def (G : ℂ → ℂ) (P : ℕ) :
    pinvCirculantVec G P = fun m ↦ (1 / (P : ℂ)) * ∑ k : Fin P,
      Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (P : ℂ)) *
        (G (dftRoot P k.val 1))⁻¹ := rfl

/-- A sequence `u : ℤ → ℝ` is a fixed-point of the discrete-time Lur'e feedback system
`u(t) = -C_g(ψ(u))(t)` for all `t ∈ ℤ`. -/
def IsLureFixedPoint (g : ℤ → ℝ) (ψ : ℝ → ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ t : ℤ, u t = -convOp g (ψ ∘ u) t

theorem isLureFixedPoint_def (g : ℤ → ℝ) (ψ : ℝ → ℝ) (u : ℤ → ℝ) :
    IsLureFixedPoint g ψ u = ∀ t : ℤ, u t = -convOp g (ψ ∘ u) t := rfl

/-- A sequence `u : ℤ → ℝ` is a nontrivial `P`-periodic fixed-point if `P ≥ 1`, `u` is
`P`-periodic, `u ≠ 0`, and `u` satisfies the Lur'e feedback equation. -/
def IsNontrivialPeriodicFixedPoint (g : ℤ → ℝ) (ψ : ℝ → ℝ) (P : ℕ) (u : ℤ → ℝ) : Prop :=
  0 < P ∧ IsPeriodicSeq P u ∧ u ≠ 0 ∧ IsLureFixedPoint g ψ u

theorem isNontrivialPeriodicFixedPoint_def (g : ℤ → ℝ) (ψ : ℝ → ℝ) (P : ℕ) (u : ℤ → ℝ) :
    IsNontrivialPeriodicFixedPoint g ψ P u =
      (0 < P ∧ IsPeriodicSeq P u ∧ u ≠ 0 ∧ IsLureFixedPoint g ψ u) := rfl

/-- A nontrivial `P`-periodic fixed-point `u` is a self-oscillation if it is nonconstant. -/
def IsSelfOscillation (g : ℤ → ℝ) (ψ : ℝ → ℝ) (P : ℕ) (u : ℤ → ℝ) : Prop :=
  IsNontrivialPeriodicFixedPoint g ψ P u ∧ ¬∃ c : ℝ, ∀ t : ℤ, u t = c

theorem isSelfOscillation_def (g : ℤ → ℝ) (ψ : ℝ → ℝ) (P : ℕ) (u : ℤ → ℝ) :
    IsSelfOscillation g ψ P u =
      (IsNontrivialPeriodicFixedPoint g ψ P u ∧ ¬∃ c : ℝ, ∀ t : ℤ, u t = c) := rfl

/-- The finite-dimensional circulant matrix Lur'e fixed-point equation `u^P = -H_{ḡ^P} ψ(u^P)`. -/
def IsMatrixLureFixedPoint {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) (ψ : ℝ → ℝ) (v : Fin P → ℝ) :
    Prop :=
  v = -H.mulVec (ψ ∘ v)

theorem isMatrixLureFixedPoint_def {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) (ψ : ℝ → ℝ)
    (v : Fin P → ℝ) :
    IsMatrixLureFixedPoint H ψ v = (v = -H.mulVec (ψ ∘ v)) := rfl

end Papers.arxiv_2609_14336
