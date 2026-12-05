module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Measurement.Classical
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Register
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum States, CPTP Channels, Measurements, and Quantum Circuits

Foundational finite-dimensional quantum state, channel, measurement, and universal gate-set
circuit infrastructure for `Papers.arxiv_2605_27647` (*A Note on Boosting Uncloneable
Encryption in Microcrypt*, `arXiv:2605.27647`), built directly on canonical `CslibFrontier`
and `Mathlib` carriers.

## Main definitions

* `DensityState`, `QubitState`: bundled finite-dimensional density matrices.
* `pureDensity`, `basisState`, `zeroState`, `maxMixed`, `maxMixedQubits`, `tensorState`,
  `tensorPow`, `reindexState`, `mixState`, `uniformMixState`: state constructors.
* `CPTPChannel`: completely positive trace-preserving linear maps with finite Kraus witnesses,
  closed under composition, tensoring, partial traces, mixtures, and projective branches.
* `CPTPChannel.ChannelClose`: diamond-norm-style closeness with arbitrary finite references.
* `PhaseCircuit`, `QuantumCircuit`: well-formed circuits over `Cslib.Quantum.PhaseGateCode`
  with exact adjoint inversion, idle padding, and CPTP evaluation semantics.

## Main results

* `CPTPChannel.traceDistance_le`: data-processing inequality for trace distance.
* `game_advantage_measureMap_le_traceDistance`: operational POVM distinguishing bound.
* `PhaseCircuit.matrix_padIdle`: idle NOT-pair padding preserves the denoted unitary.
-/

public section

namespace Papers.arxiv_2605_27647

open Matrix Finset Cslib.Quantum Cslib.Crypto Cslib.Probability
open scoped Kronecker ComplexOrder MatrixOrder NNReal ENNReal

/-! ### Bundled Density States -/

/-- A quantum state (density matrix) on a finite-dimensional computational basis `ι`. -/
@[ext]
structure DensityState (ι : Type*) [Fintype ι] where
  /-- The underlying density matrix. -/
  mat : Matrix ι ι ℂ
  /-- Positivity and unit-trace proof. -/
  isDensity : IsDensityMatrix mat

/-- An `n`-qubit density matrix on basis `Fin n → Bool`. -/
abbrev QubitState (n : ℕ) := DensityState (Fin n → Bool)

namespace DensityState

variable {ι : Type*} [Fintype ι]

/-- A density state is positive semidefinite. -/
theorem posSemidef (ρ : DensityState ι) : ρ.mat.PosSemidef :=
  ρ.isDensity.posSemidef

/-- A density state has trace one. -/
@[simp]
theorem trace_eq_one (ρ : DensityState ι) : ρ.mat.trace = 1 :=
  ρ.isDensity.trace_eq_one

/-- A density state is Hermitian. -/
theorem isHermitian (ρ : DensityState ι) : ρ.mat.IsHermitian :=
  ρ.posSemidef.isHermitian

/-- Trace distance between two density states. -/
noncomputable def dist [DecidableEq ι] (ρ σ : DensityState ι) : ℝ :=
  traceDistance ρ.mat σ.mat

/-- Definitional unfolding of `DensityState.dist` as matrix `traceDistance`. -/
theorem dist_eq [DecidableEq ι] (ρ σ : DensityState ι) :
    ρ.dist σ = traceDistance ρ.mat σ.mat := by
  rfl

/-- Trace distance is nonnegative. -/
theorem dist_nonneg [DecidableEq ι] (ρ σ : DensityState ι) : 0 ≤ ρ.dist σ :=
  traceDistance_nonneg ρ.mat σ.mat

/-- Trace distance to self is zero. -/
@[simp]
theorem dist_self [DecidableEq ι] (ρ : DensityState ι) : ρ.dist ρ = 0 :=
  traceDistance_self ρ.mat

/-- Trace distance is symmetric. -/
theorem dist_comm [DecidableEq ι] (ρ σ : DensityState ι) : ρ.dist σ = σ.dist ρ :=
  traceDistance_comm ρ.mat σ.mat

/-- Triangle inequality for trace distance on density states. -/
theorem dist_triangle [DecidableEq ι] (ρ τ σ : DensityState ι) :
    ρ.dist σ ≤ ρ.dist τ + τ.dist σ :=
  traceDistance_triangle ρ.mat τ.mat σ.mat

/-- Trace distance between density states is at most one. -/
theorem dist_le_one [DecidableEq ι] (ρ σ : DensityState ι) : ρ.dist σ ≤ 1 :=
  traceDistance_le_one ρ.isDensity σ.isDensity

end DensityState

/-- Construct a pure density state `|ψ⟩⟨ψ|` from a unit vector `ψ`. -/
noncomputable def pureDensity {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) : DensityState ι where
  mat := pureState ψ
  isDensity := isDensityMatrix_pureState hψ

@[simp]
theorem pureDensity_mat {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    (pureDensity ψ hψ).mat = pureState ψ := by
  rfl

/-- The computational basis state `|x⟩⟨x|`. -/
noncomputable def basisState {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) : DensityState ι :=
  pureDensity (ket x) (norm_ket x)

theorem basisState_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    (basisState x).mat = pureState (ket x) := by
  rfl

theorem basisState_mat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x i j : ι) :
    (basisState x).mat i j = if i = x ∧ j = x then 1 else 0 := by
  rw [basisState_mat, pureState_apply]
  by_cases hi : i = x <;> by_cases hj : j = x <;> simp [ket_apply, hi, hj]

/-- The all-zero computational basis state `|0ⁿ⟩⟨0ⁿ|` on `n` qubits. -/
noncomputable def zeroState (n : ℕ) : QubitState n :=
  basisState (fun _ : Fin n => false)

@[simp]
theorem zeroState_eq (n : ℕ) : zeroState n = basisState (fun _ : Fin n => false) := by
  rfl

/-- The maximally mixed state `I / |ι|` on a nonempty finite basis `ι`. -/
noncomputable def maxMixed (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    DensityState ι where
  mat := ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)
  isDensity := by
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨?_, ?_⟩
    · have hsmul : ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) =
          ((Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ) := by
        ext i j
        simp [Complex.real_smul]
      rw [hsmul]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hcard.le)
    · rw [trace_smul, trace_one, smul_eq_mul]
      have hne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      exact inv_mul_cancel₀ hne

theorem maxMixed_mat (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    (maxMixed ι).mat = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
  rfl

/-- The maximally mixed state `I / 2ⁿ` on `n` qubits. -/
noncomputable def maxMixedQubits (n : ℕ) : QubitState n :=
  maxMixed (Fin n → Bool)

theorem maxMixedQubits_mat (n : ℕ) :
    (maxMixedQubits n).mat = ((2 ^ n : ℂ)⁻¹) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [maxMixedQubits, maxMixed_mat]
  simp [Fintype.card_bool]

/-- Reindex a density state along an equivalence of computational bases. -/
noncomputable def reindexState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ρ : DensityState ι) : DensityState κ where
  mat := ρ.mat.submatrix e.symm e.symm
  isDensity := by
    refine ⟨ρ.posSemidef.submatrix e.symm, ?_⟩
    simpa only [Matrix.trace, Matrix.diag, submatrix_apply] using
      (Fintype.sum_equiv e.symm (fun k => ρ.mat (e.symm k) (e.symm k)) (fun i => ρ.mat i i)
        (fun _ => rfl)).trans ρ.trace_eq_one

@[simp]
theorem reindexState_mat {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ρ : DensityState ι) :
    (reindexState e ρ).mat = ρ.mat.submatrix e.symm e.symm := by
  rfl

/-- Tensor product `ρ ⊗ σ` of two density states. -/
noncomputable def tensorState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : DensityState ι) (σ : DensityState κ) : DensityState (ι × κ) where
  mat := ρ.mat ⊗ₖ σ.mat
  isDensity := by
    refine ⟨ρ.posSemidef.kronecker σ.posSemidef, ?_⟩
    rw [trace_kronecker, ρ.trace_eq_one, σ.trace_eq_one, mul_one]

@[simp]
theorem tensorState_mat {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : DensityState ι) (σ : DensityState κ) :
    (tensorState ρ σ).mat = ρ.mat ⊗ₖ σ.mat := by
  rfl

/-- The sum of real weights of a finite `PMF` equals one. -/
theorem sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ => p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional α),
    p.tsum_coe, ENNReal.toReal_one]

/-- Convex mixture `∑ a, p(a) • f(a)` of density states over a finite `PMF`. -/
noncomputable def mixState {α ι : Type*} [Fintype α] [Fintype ι]
    (p : PMF α) (f : α → DensityState ι) : DensityState ι where
  mat := ∑ a, (p a).toReal • (f a).mat
  isDensity := by
    refine ⟨?_, ?_⟩
    · exact Matrix.posSemidef_sum Finset.univ fun a _ =>
        (f a).posSemidef.smul ENNReal.toReal_nonneg
    · rw [trace_sum]
      have hterm : ∀ a : α, ((p a).toReal • (f a).mat).trace = ((p a).toReal : ℂ) := by
        intro a
        rw [trace_smul, (f a).trace_eq_one, Complex.real_smul, mul_one]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, sum_pmf_toReal p, Complex.ofReal_one]

@[simp]
theorem mixState_mat {α ι : Type*} [Fintype α] [Fintype ι]
    (p : PMF α) (f : α → DensityState ι) :
    (mixState p f).mat = ∑ a, (p a).toReal • (f a).mat := by
  rfl

/-- Uniform mixture of density states over a nonempty finite index type. -/
noncomputable def uniformMixState {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (f : α → DensityState ι) : DensityState ι :=
  mixState (PMF.uniformOfFintype α) f

/-- Unfolding `uniformMixState` as `mixState` with the uniform PMF. -/
theorem uniformMixState_eq {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (f : α → DensityState ι) :
    uniformMixState f = mixState (PMF.uniformOfFintype α) f := by
  rfl

@[simp]
theorem uniformMixState_mat {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (f : α → DensityState ι) :
    (uniformMixState f).mat =
      ∑ a : α, ((Fintype.card α : ℝ)⁻¹) • (f a).mat := by
  rw [uniformMixState, mixState_mat]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Entrywise `t`-fold tensor power `A^{\otimes t}` of a square matrix. -/
def tensorPowMat {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun x y => ∏ i : Fin t, A (x i) (y i)

@[simp]
theorem tensorPowMat_apply {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) (x y : Fin t → ι) :
    tensorPowMat t A x y = ∏ i : Fin t, A (x i) (y i) := by
  rfl

theorem tensorPowMat_posSemidef {ι : Type*} (t : ℕ) {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : (tensorPowMat t A).PosSemidef := by
  induction t with
  | zero =>
    have h1 : tensorPowMat 0 A = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) := (Fin.consEquiv (fun _ => ι)).symm
    have hsub : tensorPowMat (n + 1) A = (A ⊗ₖ tensorPowMat n A).submatrix e e := by
      ext x y
      simp only [tensorPowMat_apply, submatrix_apply, kroneckerMap_apply, Fin.prod_univ_succ]
      rfl
    rw [hsub]
    exact (hA.kronecker ih).submatrix e

theorem tensorPowMat_trace {ι : Type*} [Fintype ι] (t : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPowMat t A).trace = A.trace ^ t := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, tensorPowMat_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (a : ι) => A a a)]
  simp [Matrix.trace, Matrix.diag_apply]

theorem tensorPowMat_mul {ι : Type*} [Fintype ι] (t : ℕ) (A B : Matrix ι ι ℂ) :
    tensorPowMat t (A * B) = tensorPowMat t A * tensorPowMat t B := by
  ext x y
  simp only [tensorPowMat_apply, Matrix.mul_apply]
  have hps := Fintype.prod_sum (fun (i : Fin t) (z : ι) => A (x i) z * B z (y i))
  simpa only [Finset.prod_mul_distrib] using hps

theorem tensorPowMat_conjTranspose {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPowMat t A)ᴴ = tensorPowMat t Aᴴ := by
  ext x y
  simp [conjTranspose_apply, tensorPowMat_apply]

/-- The `t`-fold i.i.d. tensor power `ρ^{\otimes t}` of a density state `ρ`. -/
noncomputable def tensorPow {ι : Type*} [Fintype ι] (t : ℕ) (ρ : DensityState ι) :
    DensityState (Fin t → ι) where
  mat := tensorPowMat t ρ.mat
  isDensity := ⟨tensorPowMat_posSemidef t ρ.posSemidef, by
    rw [tensorPowMat_trace, ρ.trace_eq_one, one_pow]⟩

@[simp]
theorem tensorPow_mat {ι : Type*} [Fintype ι] (t : ℕ) (ρ : DensityState ι) :
    (tensorPow t ρ).mat = tensorPowMat t ρ.mat := by
  rfl

/-! ### CPTP Quantum Channels -/

/-- A completely positive trace-preserving (CPTP) quantum channel between finite-dimensional
systems, witnessed by a finite family of Kraus operators satisfying `∑ K_aᴴ K_a = 1`. -/
@[ext]
structure CPTPChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] where
  /-- The underlying `ℂ`-linear superoperator on matrices. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  /-- Finite Kraus representation witness indexed by `Fin k`. -/
  hasKraus : ∃ (k : ℕ) (K : Fin k → Matrix κ ι ℂ),
    (∑ a, (K a)ᴴ * K a = 1) ∧ ∀ ρ, toLinearMap ρ = ∑ a, K a * ρ * (K a)ᴴ

namespace CPTPChannel

/-- Construct a `Fin`-indexed Kraus witness from any finite index type `α`. -/
theorem hasKraus_of_fintype {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α]
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (K : α → Matrix κ ι ℂ) (hsum : ∑ a, (K a)ᴴ * K a = 1)
    (hK : ∀ ρ, L ρ = ∑ a, K a * ρ * (K a)ᴴ) :
    ∃ (k : ℕ) (K' : Fin k → Matrix κ ι ℂ),
      (∑ a, (K' a)ᴴ * K' a = 1) ∧ ∀ ρ, L ρ = ∑ a, K' a * ρ * (K' a)ᴴ := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine ⟨Fintype.card α, fun i => K (e.symm i), ?_, ?_⟩
  · simpa only [← hsum] using
      Fintype.sum_equiv e.symm (fun i => (K (e.symm i))ᴴ * K (e.symm i))
        (fun a => (K a)ᴴ * K a) (fun _ => rfl)
  · intro ρ
    rw [hK ρ]
    exact (Fintype.sum_equiv e.symm (fun i => K (e.symm i) * ρ * (K (e.symm i))ᴴ)
      (fun a => K a * ρ * (K a)ᴴ) (fun _ => rfl)).symm

variable {ι κ τ σ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]

/-- Apply a CPTP channel to a matrix. -/
noncomputable def applyMat (Φ : CPTPChannel ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  Φ.toLinearMap ρ

/-- A CPTP channel preserves positive semidefiniteness. -/
theorem posSemidef (Φ : CPTPChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Φ.applyMat ρ).PosSemidef := by
  rcases Φ.hasKraus with ⟨k, K, _, hK⟩
  rw [applyMat, hK]
  exact Matrix.posSemidef_sum Finset.univ fun a _ => hρ.mul_mul_conjTranspose_same (K a)

/-- A CPTP channel preserves trace. -/
@[simp]
theorem trace_applyMat (Φ : CPTPChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Φ.applyMat ρ).trace = ρ.trace := by
  rcases Φ.hasKraus with ⟨k, K, hsum, hK⟩
  rw [applyMat, hK, trace_sum]
  have hterm : ∀ a : Fin k, (K a * ρ * (K a)ᴴ).trace = ((K a)ᴴ * K a * ρ).trace := fun a => by
    rw [trace_mul_comm (K a * ρ), ← Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← trace_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]

/-- Apply a CPTP channel to a density state. -/
noncomputable def applyState (Φ : CPTPChannel ι κ) (ρ : DensityState ι) : DensityState κ where
  mat := Φ.applyMat ρ.mat
  isDensity := ⟨Φ.posSemidef ρ.posSemidef, by rw [Φ.trace_applyMat, ρ.trace_eq_one]⟩

@[simp]
theorem applyState_mat (Φ : CPTPChannel ι κ) (ρ : DensityState ι) :
    (Φ.applyState ρ).mat = Φ.toLinearMap ρ.mat := by
  rfl

/-- CPTP channels commute with convex mixtures of states. -/
theorem applyState_mixState {α : Type*} [Fintype α] (Φ : CPTPChannel ι κ)
    (p : PMF α) (f : α → DensityState ι) :
    Φ.applyState (mixState p f) = mixState p (fun a => Φ.applyState (f a)) := by
  ext i j
  simp only [applyState_mat, mixState_mat, map_sum, LinearMap.map_smul_of_tower]

/-- CPTP channels commute with uniform mixtures of states. -/
theorem applyState_uniformMixState {α : Type*} [Fintype α] [Nonempty α]
    (Φ : CPTPChannel ι κ) (f : α → DensityState ι) :
    Φ.applyState (uniformMixState f) = uniformMixState (fun a => Φ.applyState (f a)) :=
  Φ.applyState_mixState (PMF.uniformOfFintype α) f

/-- Data-processing inequality: every CPTP channel contracts trace distance. -/
theorem traceDistance_le (Φ : CPTPChannel ι κ) (ρ₁ ρ₂ : DensityState ι) :
    (Φ.applyState ρ₁).dist (Φ.applyState ρ₂) ≤ ρ₁.dist ρ₂ := by
  rcases Φ.hasKraus with ⟨k, K, hsum, hK⟩
  change traceDistance (Φ.toLinearMap ρ₁.mat) (Φ.toLinearMap ρ₂.mat) ≤
    traceDistance ρ₁.mat ρ₂.mat
  rw [hK, hK]
  exact traceDistance_kraus_le Finset.univ K hsum ρ₁.mat ρ₂.mat

/-- Identity CPTP channel. -/
noncomputable def id : CPTPChannel ι ι where
  toLinearMap := LinearMap.id
  hasKraus := ⟨1, fun _ => 1, by simp, fun ρ => by simp⟩

@[simp]
theorem id_applyState (ρ : DensityState ι) : (CPTPChannel.id : CPTPChannel ι ι).applyState ρ = ρ :=
  DensityState.ext rfl

/-- Sequential composition of CPTP channels. -/
noncomputable def comp (Ψ : CPTPChannel κ τ) (Φ : CPTPChannel ι κ) : CPTPChannel ι τ where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  hasKraus := by
    rcases Φ.hasKraus with ⟨k, K, hKsum, hK⟩
    rcases Ψ.hasKraus with ⟨m, L, hLsum, hL⟩
    refine hasKraus_of_fintype (α := Fin m × Fin k) (fun p => L p.1 * K p.2) ?_ ?_
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ b : Fin m, ∑ a : Fin k, (L b * K a)ᴴ * (L b * K a) =
          ∑ a : Fin k, (K a)ᴴ * ((L b)ᴴ * L b) * K a := fun b =>
        Finset.sum_congr rfl fun a _ => by
          rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hfactor : ∀ a : Fin k, ∑ b : Fin m, (K a)ᴴ * ((L b)ᴴ * L b) * K a =
          (K a)ᴴ * (∑ b : Fin m, (L b)ᴴ * L b) * K a := fun a => by
        rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      simp_rw [hfactor, hLsum, Matrix.mul_one, hKsum]
    · intro ρ
      simp only [LinearMap.comp_apply, hL, hK, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]

@[simp]
theorem comp_applyState (Ψ : CPTPChannel κ τ) (Φ : CPTPChannel ι κ) (ρ : DensityState ι) :
    (Ψ.comp Φ).applyState ρ = Ψ.applyState (Φ.applyState ρ) :=
  DensityState.ext rfl

theorem id_toLinearMap : (CPTPChannel.id (ι := ι)).toLinearMap = LinearMap.id := by
  rfl

theorem comp_toLinearMap (Ψ : CPTPChannel κ τ) (Φ : CPTPChannel ι κ) :
    (Ψ.comp Φ).toLinearMap = Ψ.toLinearMap.comp Φ.toLinearMap := by
  rfl

theorem comp_assoc {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (h : CPTPChannel γ δ) (g : CPTPChannel β γ) (f : CPTPChannel α β) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  CPTPChannel.ext rfl

@[simp]
theorem comp_id (Φ : CPTPChannel ι κ) : Φ.comp CPTPChannel.id = Φ :=
  CPTPChannel.ext rfl

@[simp]
theorem id_comp (Φ : CPTPChannel ι κ) : CPTPChannel.id.comp Φ = Φ :=
  CPTPChannel.ext rfl

/-- Channel induced by an isometry `V : Matrix κ ι ℂ` with `Vᴴ * V = 1`. -/
noncomputable def ofIsometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) : CPTPChannel ι κ where
  toLinearMap := densityConj V
  hasKraus := ⟨1, fun _ => V, by simpa using hV,
    fun ρ => by simp [densityConj_apply]⟩

/-- Channel induced by a unitary `U ∈ unitaryGroup ι ℂ`. -/
noncomputable def ofUnitary (U : unitaryGroup ι ℂ) : CPTPChannel ι ι :=
  ofIsometry (U : Matrix ι ι ℂ) (UnitaryGroup.star_mul_self U)

theorem ofUnitary_applyState_mat (U : unitaryGroup ι ℂ) (ρ : DensityState ι) :
    ((ofUnitary U).applyState ρ).mat = (U : Matrix ι ι ℂ) * ρ.mat * (U : Matrix ι ι ℂ)ᴴ :=
  densityConj_apply _ _

theorem ofUnitary_toLinearMap (U : unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (ofUnitary U).toLinearMap M = (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)ᴴ :=
  densityConj_apply _ _

/-- Channel induced by a basis equivalence `e : ι ≃ κ`. -/
noncomputable def reindex (e : ι ≃ κ) : CPTPChannel ι κ :=
  ofIsometry (Matrix.of fun k i => if e i = k then 1 else 0) (by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (e.injective h).symm
        simp [hij, hne]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h)

@[simp]
theorem reindex_applyState (e : ι ≃ κ) (ρ : DensityState ι) :
    (reindex e).applyState ρ = reindexState e ρ := by
  ext k₁ k₂
  simp only [applyState_mat, reindex, ofIsometry, densityConj_apply, reindexState_mat,
    submatrix_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  have h1 : ∀ x : ι, (∑ y : ι, (if e y = k₁ then (1 : ℂ) else 0) * ρ.mat y x) =
      ρ.mat (e.symm k₁) x := by
    intro x
    rw [Finset.sum_eq_single (e.symm k₁)]
    · simp
    · intro y _ hy
      have hne : e y ≠ k₁ := fun h => hy (by rw [← h, e.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (e.symm k₂)]
  · simp
  · intro x _ hx
    have hne : e x ≠ k₂ := fun h => hx (by rw [← h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise formula for `reindex`. -/
theorem reindex_toLinearMap_apply (e : ι ≃ κ) (M : Matrix ι ι ℂ) (k₁ k₂ : κ) :
    (reindex e).toLinearMap M k₁ k₂ = M (e.symm k₁) (e.symm k₂) := by
  simp only [reindex, ofIsometry, densityConj_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply]
  have h1 : ∀ x : ι, (∑ y : ι, (if e y = k₁ then (1 : ℂ) else 0) * M y x) =
      M (e.symm k₁) x := by
    intro x
    rw [Finset.sum_eq_single (e.symm k₁)]
    · simp
    · intro y _ hy
      have hne : e y ≠ k₁ := fun h => hy (by rw [← h, e.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (e.symm k₂)]
  · simp
  · intro x _ hx
    have hne : e x ≠ k₂ := fun h => hx (by rw [← h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Partial trace over the right subsystem `κ`, retaining `ι`. -/
noncomputable def partialTraceRight : CPTPChannel (ι × κ) ι where
  toLinearMap :=
    { toFun := Cslib.Quantum.partialTraceRight
      map_add' := Cslib.Quantum.partialTraceRight_add
      map_smul' := fun c ρ => by simp [Cslib.Quantum.partialTraceRight_smul] }
  hasKraus := by
    refine hasKraus_of_fintype (α := κ)
      (fun k => Matrix.of fun i p => if p = (i, k) then 1 else 0) ?_ ?_
    · ext p q
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single p.2]
      · rw [Finset.sum_eq_single p.1]
        · rcases p with ⟨i₁, k₁⟩; rcases q with ⟨i₂, k₂⟩
          by_cases h : (i₁, k₁) = (i₂, k₂)
          · cases h; simp
          · simp [h, Ne.symm h]
        · intro i _ hi
          have hne : p ≠ (i, p.2) := fun h => hi (congrArg Prod.fst h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : p ≠ (i, k) := fun h => hk (congrArg Prod.snd h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ρ
      ext i j
      simp only [LinearMap.coe_mk, AddHom.coe_mk, partialTraceRight_apply, Matrix.sum_apply,
        Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (j, k)]
      · rw [Finset.sum_eq_single (i, k)]
        · simp
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem partialTraceRight_applyState_mat (ρ : DensityState (ι × κ)) :
    (partialTraceRight.applyState ρ).mat = Cslib.Quantum.partialTraceRight ρ.mat := by
  rfl

theorem partialTraceRight_toLinearMap (M : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight.toLinearMap M = Cslib.Quantum.partialTraceRight M := by
  rfl

/-- Partial trace over the left subsystem `ι`, retaining `κ`. -/
noncomputable def partialTraceLeft : CPTPChannel (ι × κ) κ :=
  partialTraceRight.comp (reindex (Equiv.prodComm ι κ))

theorem partialTraceLeft_applyState_mat (ρ : DensityState (ι × κ)) :
    (partialTraceLeft.applyState ρ).mat = Cslib.Quantum.partialTraceLeft ρ.mat := by
  simp only [partialTraceLeft, comp_applyState, partialTraceRight_applyState_mat,
    reindex_applyState, reindexState_mat]
  exact partialTraceRight_reindex_prodComm ρ.mat

/-- Act with `Φ` on the first subsystem and identity on a reference system `τ'`. -/
noncomputable def onLeft (Φ : CPTPChannel ι κ) (τ' : Type*) [Fintype τ'] [DecidableEq τ'] :
    CPTPChannel (ι × τ') (κ × τ') where
  toLinearMap :=
    { toFun := fun ρ => Matrix.of fun p q =>
        Φ.toLinearMap (Matrix.of fun i i' => ρ (i, p.2) (i', q.2)) p.1 q.1
      map_add' := fun ρ₁ ρ₂ => by
        ext p q
        have h : (Matrix.of fun i i' => (ρ₁ + ρ₂) (i, p.2) (i', q.2)) =
            Matrix.of (fun i i' => ρ₁ (i, p.2) (i', q.2)) +
            Matrix.of (fun i i' => ρ₂ (i, p.2) (i', q.2)) := rfl
        simp only [Matrix.of_apply, Matrix.add_apply]
        change Φ.toLinearMap (Matrix.of fun i i' => (ρ₁ + ρ₂) (i, p.2) (i', q.2)) p.1 q.1 = _
        rw [h, map_add, Matrix.add_apply]
      map_smul' := fun c ρ => by
        ext p q
        have h : (Matrix.of fun i i' => (c • ρ) (i, p.2) (i', q.2)) =
            c • Matrix.of (fun i i' => ρ (i, p.2) (i', q.2)) := rfl
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        change Φ.toLinearMap (Matrix.of fun i i' => (c • ρ) (i, p.2) (i', q.2)) p.1 q.1 = _
        rw [h, map_smul, Matrix.smul_apply, smul_eq_mul] }
  hasKraus := by
    rcases Φ.hasKraus with ⟨k, K, hsum, hK⟩
    refine ⟨k, fun a => K a ⊗ₖ (1 : Matrix τ' τ' ℂ), ?_, ?_⟩
    · ext p q
      simp only [Matrix.sum_apply, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.mul_one, kroneckerMap_apply, Matrix.one_apply]
      rw [← Finset.sum_mul]
      have h1 : (∑ a : Fin k, ((K a)ᴴ * K a) p.1 q.1) = (1 : Matrix ι ι ℂ) p.1 q.1 := by
        rw [← Matrix.sum_apply, hsum]
      rw [h1, Matrix.one_apply]
      by_cases h1eq : p.1 = q.1 <;> by_cases h2eq : p.2 = q.2 <;>
        simp [h1eq, h2eq, Prod.ext_iff]
    · intro ρ
      ext p q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hK, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      symm
      rw [Finset.sum_comm, Finset.sum_eq_single q.2]
      · simp only [ite_true, mul_one]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [Finset.sum_comm, Finset.sum_eq_single p.2]
        · simp [Matrix.of_apply]
        · intro t _ ht
          refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht
        refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise formula for `onLeft`. -/
theorem onLeft_toLinearMap_apply (Φ : CPTPChannel ι κ) (τ' : Type*) [Fintype τ'] [DecidableEq τ']
    (M : Matrix (ι × τ') (ι × τ') ℂ) (p q : κ × τ') :
    (Φ.onLeft τ').toLinearMap M p q =
      Φ.toLinearMap (Matrix.of fun i i' => M (i, p.2) (i', q.2)) p.1 q.1 := by
  rfl

/-- `Φ.onLeft τ` acts as `Φ(ρ) ⊗ σ` on product states. -/
theorem onLeft_tensorState (Φ : CPTPChannel ι κ) (ρ : DensityState ι) (σ : DensityState τ) :
    (Φ.onLeft τ).applyState (tensorState ρ σ) = tensorState (Φ.applyState ρ) σ := by
  ext p q
  simp only [applyState_mat, onLeft, tensorState_mat, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, kroneckerMap_apply]
  have hmat : (Matrix.of fun i i' => ρ.mat i i' * σ.mat p.2 q.2) =
      σ.mat p.2 q.2 • ρ.mat := by
    ext i i'
    simp [mul_comm]
  rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Act with `Φ` on the second subsystem and identity on a reference system `τ'`. -/
noncomputable def onRight (τ' : Type*) [Fintype τ'] [DecidableEq τ'] (Φ : CPTPChannel ι κ) :
    CPTPChannel (τ' × ι) (τ' × κ) :=
  (reindex (Equiv.prodComm κ τ')).comp ((Φ.onLeft τ').comp (reindex (Equiv.prodComm τ' ι)))

/-- Entrywise formula for `onRight`. -/
theorem onRight_toLinearMap_apply (τ' : Type*) [Fintype τ'] [DecidableEq τ'] (Φ : CPTPChannel ι κ)
    (M : Matrix (τ' × ι) (τ' × ι) ℂ) (p q : τ' × κ) :
    (onRight τ' Φ).toLinearMap M p q =
      Φ.toLinearMap (Matrix.of fun i i' => M (p.1, i) (q.1, i')) p.2 q.2 := by
  simp only [onRight, comp_toLinearMap, LinearMap.comp_apply, reindex_toLinearMap_apply,
    onLeft_toLinearMap_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap]
  rfl

/-- `onRight τ Φ` acts as `σ ⊗ Φ(ρ)` on product states. -/
theorem onRight_tensorState (Φ : CPTPChannel ι κ) (σ : DensityState τ) (ρ : DensityState ι) :
    (onRight τ Φ).applyState (tensorState σ ρ) = tensorState σ (Φ.applyState ρ) := by
  have h1 : (reindex (Equiv.prodComm τ ι)).applyState (tensorState σ ρ) = tensorState ρ σ := by
    ext p q
    simp [reindex_applyState, reindexState_mat, mul_comm]
  simp only [onRight, comp_applyState, h1, onLeft_tensorState]
  ext p q
  simp [reindex_applyState, reindexState_mat, mul_comm]

/-- Tensor product `Φ ⊗ Ψ` of two CPTP channels. -/
noncomputable def tensor (Φ : CPTPChannel ι κ) (Ψ : CPTPChannel τ σ) :
    CPTPChannel (ι × τ) (κ × σ) :=
  (onRight κ Ψ).comp (Φ.onLeft τ)

@[simp]
theorem tensor_tensorState (Φ : CPTPChannel ι κ) (Ψ : CPTPChannel τ σ)
    (ρ : DensityState ι) (ω : DensityState τ) :
    (Φ.tensor Ψ).applyState (tensorState ρ ω) =
      tensorState (Φ.applyState ρ) (Ψ.applyState ω) := by
  simp only [tensor, comp_applyState, onLeft_tensorState, onRight_tensorState]

/-- Factoring `Φ ⊗ Ψ` into `(id ⊗ Ψ) ∘ (Φ ⊗ id)`. -/
theorem tensor_eq (Φ : CPTPChannel ι κ) (Ψ : CPTPChannel τ σ) :
    Φ.tensor Ψ = (onRight κ Ψ).comp (Φ.onLeft τ) := by
  rfl

/-- Tensoring with the identity channel on the left equals `onRight`. -/
theorem tensor_id_left (ι' : Type*) [Fintype ι'] [DecidableEq ι'] (Ψ : CPTPChannel τ σ) :
    (CPTPChannel.id (ι := ι')).tensor Ψ = onRight ι' Ψ := by
  apply CPTPChannel.ext
  ext M p q
  simp only [tensor, comp_toLinearMap, LinearMap.comp_apply, onRight_toLinearMap_apply,
    onLeft_toLinearMap_apply, id_toLinearMap, LinearMap.id_apply, Matrix.of_apply]

/-- Tensoring with the identity channel on the right equals `onLeft`. -/
theorem tensor_id_right (Φ : CPTPChannel ι κ) (τ' : Type*) [Fintype τ'] [DecidableEq τ'] :
    Φ.tensor (CPTPChannel.id (ι := τ')) = Φ.onLeft τ' := by
  apply CPTPChannel.ext
  ext M p q
  simp only [tensor, onRight, comp_toLinearMap, LinearMap.comp_apply,
    reindex_toLinearMap_apply, onLeft_toLinearMap_apply, id_toLinearMap, LinearMap.id_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.of_apply]

/-- Append a pure ancilla state `|ψ⟩⟨ψ|` on the right: `ρ ↦ ρ ⊗ |ψ⟩⟨ψ|`. -/
noncomputable def appendPureRight (ψ : EuclideanSpace ℂ κ) (hψ : ‖ψ‖ = 1) :
    CPTPChannel ι (ι × κ) :=
  ofIsometry (Matrix.of fun p i => if p.1 = i then ψ.ofLp p.2 else 0) (by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have hnorm : ∑ k : κ, star (ψ.ofLp k) * ψ.ofLp k = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
          have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq ψ
          simpa only [dotProduct, Pi.star_apply, Complex.ofReal_pow] using h
        rw [hnorm, hψ, one_pow, Complex.ofReal_one]
      · simp [hij]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hi']
    · intro h; exact absurd (Finset.mem_univ _) h)

@[simp]
theorem appendPureRight_applyState (ψ : EuclideanSpace ℂ κ) (hψ : ‖ψ‖ = 1)
    (ρ : DensityState ι) :
    (appendPureRight ψ hψ).applyState ρ = tensorState ρ (pureDensity ψ hψ) := by
  ext p q
  simp only [applyState_mat, appendPureRight, ofIsometry, densityConj_apply, tensorState_mat,
    pureDensity_mat, kroneckerMap_apply, pureState_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single q.1]
  · rw [Finset.sum_eq_single p.1]
    · simp only [ite_true]; ring
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Convex mixture of CPTP channels over a finite `PMF`. -/
noncomputable def ofPMF {α : Type*} [Fintype α] (p : PMF α)
    (Φ : α → CPTPChannel ι κ) : CPTPChannel ι κ where
  toLinearMap := ∑ a : α, ((p a).toReal : ℂ) • (Φ a).toLinearMap
  hasKraus := by
    classical
    choose k K hKsum hK using fun a => (Φ a).hasKraus
    refine hasKraus_of_fintype (α := Σ a : α, Fin (k a))
      (fun s => (Real.sqrt (p s.1).toReal : ℂ) • K s.1 s.2) ?_ ?_
    · rw [Fintype.sum_sigma]
      have hterm : ∀ a : α, ∑ b : Fin (k a),
          ((Real.sqrt (p a).toReal : ℂ) • K a b)ᴴ * ((Real.sqrt (p a).toReal : ℂ) • K a b) =
          ((p a).toReal : ℂ) • (1 : Matrix ι ι ℂ) := by
        intro a
        have hsq : star (Real.sqrt (p a).toReal : ℂ) * (Real.sqrt (p a).toReal : ℂ) =
            ((p a).toReal : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt ENNReal.toReal_nonneg]
        simp_rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
          ← Finset.smul_sum, hKsum a]
      simp_rw [hterm, ← Finset.sum_smul]
      have hsum : ∑ a : α, ((p a).toReal : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, sum_pmf_toReal p, Complex.ofReal_one]
      rw [hsum, one_smul]
    · intro ρ
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hK, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsq : star (Real.sqrt (p a).toReal : ℂ) * (Real.sqrt (p a).toReal : ℂ) =
          ((p a).toReal : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt ENNReal.toReal_nonneg]
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq]

@[simp]
theorem ofPMF_applyState {α : Type*} [Fintype α] (p : PMF α)
    (Φ : α → CPTPChannel ι κ) (ρ : DensityState ι) :
    (ofPMF p Φ).applyState ρ = mixState p (fun a => (Φ a).applyState ρ) := by
  ext i j
  simp only [applyState_mat, ofPMF, mixState_mat, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Append an arbitrary mixed ancilla state `σ` on the right: `ρ ↦ ρ ⊗ σ`. -/
noncomputable def appendAncilla (σ : DensityState κ) : CPTPChannel ι (ι × κ) where
  toLinearMap :=
    { toFun := fun ρ => ρ ⊗ₖ σ.mat
      map_add' := fun ρ₁ ρ₂ => add_kronecker ρ₁ ρ₂ σ.mat
      map_smul' := fun c ρ => by simp [smul_kronecker] }
  hasKraus := by
    have hH := σ.isHermitian
    let e := hH.eigenvalues
    let U : Matrix κ κ ℂ := hH.eigenvectorUnitary
    have he_nonneg : ∀ k : κ, 0 ≤ e k := σ.posSemidef.eigenvalues_nonneg
    have hspec : σ.mat = ∑ k : κ, (e k : ℂ) • pureState (WithLp.toLp 2 fun j => U j k) := by
      have h1 := hH.spectral_theorem
      ext a b
      have h1ab := congrFun (congrFun h1 a) b
      simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Unitary.conjStarAlgAut_apply,
        Matrix.sum_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul, U, e] at h1ab ⊢
      rw [h1ab]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (hH.eigenvectorUnitary : Matrix κ κ ℂ) a k * (hH.eigenvalues k : ℂ) *
          star ((hH.eigenvectorUnitary : Matrix κ κ ℂ) b k) =
        (hH.eigenvalues k : ℂ) * ((hH.eigenvectorUnitary : Matrix κ κ ℂ) a k *
          star ((hH.eigenvectorUnitary : Matrix κ κ ℂ) b k))
      ring
    refine hasKraus_of_fintype (α := κ)
      (fun k => Matrix.of fun p i =>
        if p.1 = i then (Real.sqrt (e k) : ℂ) * U p.2 k else 0) ?_ ?_
    · ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      have hinner : ∀ k : κ, ∑ a : ι, ∑ b : κ,
          star (if a = i then (Real.sqrt (e k) : ℂ) * U b k else 0) *
            (if a = j then (Real.sqrt (e k) : ℂ) * U b k else 0) =
          if i = j then (e k : ℂ) else 0 := by
        intro k
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij
            simp only [ite_true, star_mul']
            have hcol : ∑ b : κ, star (U b k) * U b k = 1 := by
              have hU := congrFun (congrFun (UnitaryGroup.star_mul_self hH.eigenvectorUnitary) k) k
              simpa [Matrix.mul_apply, conjTranspose_apply, U] using hU
            have hsq : star (Real.sqrt (e k) : ℂ) * (Real.sqrt (e k) : ℂ) = (e k : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (he_nonneg k)]
            calc ∑ b : κ, star (Real.sqrt (e k) : ℂ) * star (U b k) *
                    ((Real.sqrt (e k) : ℂ) * U b k)
                = (star (Real.sqrt (e k) : ℂ) * (Real.sqrt (e k) : ℂ)) *
                    ∑ b : κ, star (U b k) * U b k := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
              _ = (e k : ℂ) := by rw [hsq, hcol, mul_one]
          · simp [hij]
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        have htr : ∑ k : κ, (e k : ℂ) = σ.mat.trace := by
          simpa [e] using hH.trace_eq_sum_eigenvalues.symm
        rw [htr, σ.trace_eq_one]
      · simp [hij]
    · intro ρ
      ext p q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, kroneckerMap_apply, hspec, Matrix.sum_apply,
        Matrix.smul_apply, pureState_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single p.1]
        · simp only [ite_true]
          have hsq : (Real.sqrt (e k) : ℂ) * star (Real.sqrt (e k) : ℂ) = (e k : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (he_nonneg k)]
          calc ρ p.1 q.1 * ((e k : ℂ) * (U p.2 k * star (U q.2 k)))
              = ρ p.1 q.1 * ((Real.sqrt (e k) : ℂ) * star (Real.sqrt (e k) : ℂ) *
                  (U p.2 k * star (U q.2 k))) := by rw [hsq]
            _ = (Real.sqrt (e k) : ℂ) * U p.2 k * ρ p.1 q.1 *
                  star ((Real.sqrt (e k) : ℂ) * U q.2 k) := by rw [star_mul']; ring
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem appendAncilla_applyState (σ : DensityState κ) (ρ : DensityState ι) :
    (appendAncilla σ).applyState ρ = tensorState ρ σ :=
  DensityState.ext rfl

theorem appendAncilla_toLinearMap (σ : DensityState κ) (M : Matrix ι ι ℂ) :
    (appendAncilla σ).toLinearMap M = M ⊗ₖ σ.mat := by
  rfl

/-- Discard the input state and prepare a fixed output state `σ`. -/
noncomputable def discardAndPrepare (σ : DensityState κ) : CPTPChannel ι κ :=
  partialTraceLeft.comp (appendAncilla σ)

@[simp]
theorem discardAndPrepare_applyState (σ : DensityState κ) (ρ : DensityState ι) :
    (discardAndPrepare σ).applyState ρ = σ := by
  apply DensityState.ext
  rw [discardAndPrepare, comp_applyState, appendAncilla_applyState,
    partialTraceLeft_applyState_mat, tensorState_mat, partialTraceLeft_kronecker,
    ρ.trace_eq_one, one_smul]

/-- Entrywise formula for `discardAndPrepare`. -/
theorem discardAndPrepare_toLinearMap_apply (σ : DensityState κ)
    (M : Matrix ι ι ℂ) (k₁ k₂ : κ) :
    (discardAndPrepare σ).toLinearMap M k₁ k₂ = M.trace * σ.mat k₁ k₂ := by
  simp only [discardAndPrepare, partialTraceLeft, comp_toLinearMap, LinearMap.comp_apply,
    partialTraceRight, LinearMap.coe_mk, AddHom.coe_mk, partialTraceRight_apply,
    reindex_toLinearMap_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    appendAncilla, kroneckerMap_apply]
  rw [Matrix.trace, ← Finset.sum_mul]
  rfl

/-- Classical measurement of `f : ι → α` followed by applying a branch channel `Ψ a`. -/
noncomputable def measureAndApply {α : Type*} [Fintype α] [DecidableEq α]
    (f : ι → α) (Ψ : α → CPTPChannel ι κ) : CPTPChannel ι κ where
  toLinearMap := ∑ a : α, (Ψ a).toLinearMap.comp (classicalDensityBranch f a)
  hasKraus := by
    classical
    choose k K hKsum hK using fun a => (Ψ a).hasKraus
    refine hasKraus_of_fintype (α := Σ a : α, Fin (k a))
      (fun s => K s.1 s.2 * outcomeProjection f s.1) ?_ ?_
    · rw [Fintype.sum_sigma]
      have hterm : ∀ a : α, ∑ b : Fin (k a),
          (K a b * outcomeProjection f a)ᴴ * (K a b * outcomeProjection f a) =
          outcomeProjection f a := by
        intro a
        have hstep : ∀ b : Fin (k a),
            (K a b * outcomeProjection f a)ᴴ * (K a b * outcomeProjection f a) =
            outcomeProjection f a * ((K a b)ᴴ * K a b) * outcomeProjection f a := fun b => by
          rw [conjTranspose_mul, outcomeProjection_conjTranspose,
            Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, hKsum a, Matrix.mul_one,
          outcomeProjection_mul_self]
      simp_rw [hterm]
      exact sum_outcomeProjection f
    · intro ρ
      have hbranch : ∀ a : α,
          classicalDensityBranch f a ρ = outcomeProjection f a * ρ * outcomeProjection f a := by
        intro a
        ext i j
        rw [classicalDensityBranch_apply, outcomeProjection_eq_diagonal,
          Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases hi : f i = a <;> by_cases hj : f j = a <;> simp [hi, hj]
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, hK, hbranch, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [conjTranspose_mul, outcomeProjection_conjTranspose]
      simp only [Matrix.mul_assoc]

/-- Entrywise formula for `measureAndApply`. -/
theorem measureAndApply_toLinearMap_apply {α : Type*} [Fintype α] [DecidableEq α]
    (f : ι → α) (Ψ : α → CPTPChannel ι κ) (M : Matrix ι ι ℂ) (k₁ k₂ : κ) :
    (measureAndApply f Ψ).toLinearMap M k₁ k₂ =
      ∑ a : α, (Ψ a).toLinearMap (classicalDensityBranch f a M) k₁ k₂ := by
  simp [measureAndApply]

/-- Two CPTP channels are `ε`-close in diamond distance if applying them alongside any finite
reference system yields states within trace distance `ε`. -/
def ChannelClose (Φ Ψ : CPTPChannel ι κ) (ε : ℝ) : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (ρ : DensityState (ι × γ)),
    ((Φ.onLeft γ).applyState ρ).dist ((Ψ.onLeft γ).applyState ρ) ≤ ε

/-- `ChannelClose` is reflexive for nonnegative `ε`. -/
theorem channelClose_refl (Φ : CPTPChannel ι κ) {ε : ℝ} (hε : 0 ≤ ε) :
    ChannelClose Φ Φ ε := by
  intro γ _ _ ρ
  simpa using hε

/-- `ChannelClose` implies closeness without a reference system. -/
theorem ChannelClose.dist_le {Φ Ψ : CPTPChannel ι κ} {ε : ℝ}
    (h : ChannelClose Φ Ψ ε) (ρ : DensityState ι) :
    (Φ.applyState ρ).dist (Ψ.applyState ρ) ≤ ε := by
  have h1 := h Unit (tensorState ρ (basisState ()))
  rw [onLeft_tensorState, onLeft_tensorState] at h1
  have htr := partialTraceRight.traceDistance_le
    (tensorState (Φ.applyState ρ) (basisState ()))
    (tensorState (Ψ.applyState ρ) (basisState ()))
  have hl : (partialTraceRight.applyState
      (tensorState (Φ.applyState ρ) (basisState ()))) = Φ.applyState ρ := by
    apply DensityState.ext
    rw [partialTraceRight_applyState_mat, tensorState_mat, partialTraceRight_kronecker,
      (basisState ()).trace_eq_one, one_smul]
  have hr : (partialTraceRight.applyState
      (tensorState (Ψ.applyState ρ) (basisState ()))) = Ψ.applyState ρ := by
    apply DensityState.ext
    rw [partialTraceRight_applyState_mat, tensorState_mat, partialTraceRight_kronecker,
      (basisState ()).trace_eq_one, one_smul]
  rw [hl, hr] at htr
  exact htr.trans h1

end CPTPChannel

/-! ### Classical Measurement and Game Advantage -/

/-- Computational-basis measurement of a density state. -/
noncomputable def measureBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityState ι) : PMF ι :=
  POVM.basis.measureDensity ρ.mat ρ.isDensity

/-- Pointwise probability of basis outcome `x` under `measureBasis ρ`. -/
theorem measureBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityState ι) (x : ι) :
    measureBasis ρ x = ENNReal.ofReal (ρ.mat x x).re := by
  simp [measureBasis, POVM.measureDensity_apply, POVM.densityProb_basis]

/-- Mapped computational-basis measurement `f` of a density state. -/
noncomputable def measureMap {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → α) (ρ : DensityState ι) : PMF α :=
  (measureBasis ρ).map f

/-- Pointwise probability of outcome `a` under `measureMap f ρ`. -/
theorem measureMap_apply {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (f : ι → α) (ρ : DensityState ι) (a : α) :
    measureMap f ρ a = ∑ i : ι, if a = f i then ENNReal.ofReal (ρ.mat i i).re else 0 := by
  simp only [measureMap, measureBasis, PMF.map_apply, POVM.measureDensity_apply,
    POVM.densityProb_basis, tsum_fintype (L := SummationFilter.unconditional ι)]

/-- Measure the first qubit of a nonempty qubit register, producing a `Cslib.Crypto.Game`. -/
noncomputable def measureFirstBit {n : ℕ} (hn : 0 < n) (ρ : QubitState n) : Game :=
  measureMap (fun x => x ⟨0, hn⟩) ρ

/-- Unfolding `measureFirstBit` in terms of `measureMap`. -/
theorem measureFirstBit_eq {n : ℕ} (hn : 0 < n) (ρ : QubitState n) :
    measureFirstBit hn ρ = measureMap (fun x => x ⟨0, hn⟩) ρ := by
  rfl

/-- Basis measurement of a computational basis state is deterministic. -/
@[simp]
theorem measureBasis_basisState {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    measureBasis (basisState x) = PMF.pure x := by
  ext y
  simp only [measureBasis, POVM.measureDensity_apply, POVM.densityProb_basis,
    basisState_mat_apply, PMF.pure_apply]
  by_cases h : y = x <;> simp [h]

/-- Mapped basis measurement of a computational basis state is deterministic. -/
@[simp]
theorem measureMap_basisState {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → α) (x : ι) :
    measureMap f (basisState x) = PMF.pure (f x) := by
  simp [measureMap]

/-- Mapped basis measurement commutes with convex mixtures of density states. -/
theorem measureMap_mixState {α β ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : PMF α) (g : α → DensityState ι) (f : ι → β) :
    measureMap f (mixState p g) = p.bind (fun a => measureMap f (g a)) := by
  have hbasis : measureBasis (mixState p g) = p.bind (fun a => measureBasis (g a)) := by
    ext i
    simp only [measureBasis, POVM.measureDensity_apply, POVM.densityProb_basis, mixState_mat,
      Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, PMF.bind_apply,
      tsum_fintype (L := SummationFilter.unconditional α)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg
      (by simpa [POVM.densityProb_basis] using
        POVM.basis.densityProb_nonneg (g a).posSemidef i))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (p.apply_ne_top a)]
  simp only [measureMap, hbasis, PMF.map_bind]

/-- Operational distinguishing bound: the Boolean-game advantage of measuring two states is at
most their trace distance. -/
theorem game_advantage_measureMap_le_traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool) (ρ σ : DensityState ι) :
    (Game.advantage (measureMap f ρ) (measureMap f σ) : ℝ) ≤ ρ.dist σ := by
  have hpovm := POVM.half_sum_abs_densityProb_sub_le_traceDistance
    POVM.basis ρ.mat σ.mat
  have hsucc : ∀ τ : DensityState ι,
      (Game.succProbability (measureMap f τ) : ℝ) =
        ∑ i : ι, if f i = true then POVM.basis.densityProb τ.mat i else 0 := by
    intro τ
    rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, measureMap, PMF.map_apply,
      tsum_fintype (L := SummationFilter.unconditional ι), ENNReal.toReal_sum (fun i _ => by
        split_ifs <;> simp [measureBasis, POVM.measureDensity_apply])]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : f i = true
    · simp only [h, ite_true, measureBasis, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal (POVM.basis.densityProb_nonneg τ.posSemidef i)]
    · simp [h]
  have hfail : ∀ τ : DensityState ι,
      (Game.failProbability (measureMap f τ) : ℝ) =
        ∑ i : ι, if f i = true then 0 else POVM.basis.densityProb τ.mat i := by
    intro τ
    have hsum1 : (Game.succProbability (measureMap f τ) : ℝ) +
        Game.failProbability (measureMap f τ) = 1 := by
      exact_mod_cast Game.succProbability_add_failProbability (measureMap f τ)
    have htot : ∑ i : ι, POVM.basis.densityProb τ.mat i = 1 := by
      rw [POVM.sum_densityProb, τ.trace_eq_one, Complex.one_re]
    have hsplit : ∑ i : ι, POVM.basis.densityProb τ.mat i =
        (∑ i : ι, if f i = true then POVM.basis.densityProb τ.mat i else 0) +
        (∑ i : ι, if f i = true then 0 else POVM.basis.densityProb τ.mat i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    linarith [hsucc τ]
  have hdiff_eq : |(Game.succProbability (measureMap f ρ) : ℝ) -
      Game.succProbability (measureMap f σ)| =
      |(Game.failProbability (measureMap f ρ) : ℝ) -
        Game.failProbability (measureMap f σ)| := by
    have h1 : (Game.succProbability (measureMap f ρ) : ℝ) +
        Game.failProbability (measureMap f ρ) = 1 := by
      exact_mod_cast Game.succProbability_add_failProbability _
    have h2 : (Game.succProbability (measureMap f σ) : ℝ) +
        Game.failProbability (measureMap f σ) = 1 := by
      exact_mod_cast Game.succProbability_add_failProbability _
    rw [show (Game.failProbability (measureMap f ρ) : ℝ) -
        Game.failProbability (measureMap f σ) =
        -((Game.succProbability (measureMap f ρ) : ℝ) -
          Game.succProbability (measureMap f σ)) by linarith, abs_neg]
  have hbd1 : |(Game.succProbability (measureMap f ρ) : ℝ) -
      Game.succProbability (measureMap f σ)| ≤
      ∑ i : ι, if f i = true then
        |POVM.basis.densityProb ρ.mat i - POVM.basis.densityProb σ.mat i| else 0 := by
    rw [hsucc ρ, hsucc σ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs <;> simp
  have hbd2 : |(Game.failProbability (measureMap f ρ) : ℝ) -
      Game.failProbability (measureMap f σ)| ≤
      ∑ i : ι, if f i = true then 0 else
        |POVM.basis.densityProb ρ.mat i - POVM.basis.densityProb σ.mat i| := by
    rw [hfail ρ, hfail σ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs <;> simp
  have hsum_abs : (∑ i : ι, if f i = true then
      |POVM.basis.densityProb ρ.mat i - POVM.basis.densityProb σ.mat i| else 0) +
      (∑ i : ι, if f i = true then 0 else
        |POVM.basis.densityProb ρ.mat i - POVM.basis.densityProb σ.mat i|) =
      ∑ i : ι, |POVM.basis.densityProb ρ.mat i - POVM.basis.densityProb σ.mat i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [Game.coe_advantage]
  change |(Game.succProbability (measureMap f ρ) : ℝ) -
    Game.succProbability (measureMap f σ)| ≤ traceDistance ρ.mat σ.mat
  linarith

/-! ### Universal Gate-Set Circuits (`PhaseGateCode`) and Quantum Circuits -/

/-- Invert a single `PhaseGateCode`: Hadamard and classical reversible gates are self-inverse,
while controlled phase gates flip their inverse flag. -/
def invertPhaseGateCode : PhaseGateCode → PhaseGateCode
  | (false, g) => (false, g)
  | (true, (inv, t, cs)) => (true, (!inv, t, cs))

/-- A well-formed circuit over `Cslib.Quantum.PhaseGateCode` acting on `width` qubits. -/
@[ext]
structure PhaseCircuit (width : ℕ) where
  /-- Sequence of gate codes executed first to last. -/
  gates : List PhaseGateCode
  /-- Every gate acts on valid wires `< width`. -/
  wellFormed : ∀ g ∈ gates, g.WellFormed width

namespace PhaseCircuit

/-- Number of elementary gates in the circuit. -/
def size {width : ℕ} (C : PhaseCircuit width) : ℕ := C.gates.length

/-- The unitary matrix denoted by a `PhaseCircuit`. -/
noncomputable def matrix {width : ℕ} (C : PhaseCircuit width) :
    unitaryGroup (Fin width → Bool) ℂ :=
  (Circuit.ofPhaseCodes width C.gates).matrix

/-- The empty identity circuit on `width` qubits. -/
def id (width : ℕ) : PhaseCircuit width where
  gates := []
  wellFormed := fun _ h => absurd h List.not_mem_nil

@[simp]
theorem matrix_id (width : ℕ) : (PhaseCircuit.id width).matrix = 1 := by
  simp [matrix, id, Circuit.ofPhaseCodes]

/-- Sequential composition of two circuits on the same register (execute `C₁` then `C₂`). -/
def append {width : ℕ} (C₁ C₂ : PhaseCircuit width) : PhaseCircuit width where
  gates := C₁.gates ++ C₂.gates
  wellFormed := fun g hg => by
    rcases List.mem_append.mp hg with h | h
    · exact C₁.wellFormed g h
    · exact C₂.wellFormed g h

@[simp]
theorem size_append {width : ℕ} (C₁ C₂ : PhaseCircuit width) :
    (C₁.append C₂).size = C₁.size + C₂.size :=
  List.length_append

@[simp]
theorem matrix_append {width : ℕ} (C₁ C₂ : PhaseCircuit width) :
    (C₁.append C₂).matrix = C₂.matrix * C₁.matrix := by
  simp [matrix, append, Circuit.ofPhaseCodes, List.filterMap_append]

/-- Shift every wire index in a `PhaseGateCode` by an offset `o`. -/
def shiftCode (o : ℕ) : PhaseGateCode → PhaseGateCode
  | (false, g) => (false, g.shift o)
  | (true, (inv, t, cs)) => (true, (inv, t + o, cs.map (· + o)))

/-- Shifted well-formed gate codes remain well-formed on a wider register. -/
theorem wellFormed_shiftCode {w N : ℕ} (o : ℕ) (ho : o + w ≤ N)
    {g : PhaseGateCode} (hg : g.WellFormed w) :
    (shiftCode o g).WellFormed N := by
  rcases g with ⟨flag, body⟩
  cases flag
  · rcases body with ⟨h, t, cs⟩
    exact GateCode.WellFormed.shift ho hg
  · rcases body with ⟨inv, t, cs⟩
    rcases hg with ⟨hcs_len, hnodup, hlt⟩
    refine ⟨by simpa using hcs_len, ?_, ?_⟩
    · have hmap : (t + o) :: cs.map (· + o) = (t :: cs).map (· + o) := rfl
      rw [hmap]
      exact hnodup.map (fun a b h => by omega)
    · intro i hi
      have hmap : (t + o) :: cs.map (· + o) = (t :: cs).map (· + o) := rfl
      rw [hmap] at hi
      rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
      have := hlt j hj
      omega

/-- Embed a `PhaseCircuit w` onto the contiguous block `[o, o + w)` of an `N`-qubit register. -/
def shift {w N : ℕ} (o : ℕ) (ho : o + w ≤ N) (C : PhaseCircuit w) : PhaseCircuit N where
  gates := C.gates.map (shiftCode o)
  wellFormed := fun g hg => by
    rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
    exact wellFormed_shiftCode o ho (C.wellFormed g' hg')

@[simp]
theorem size_shift {w N : ℕ} (o : ℕ) (ho : o + w ≤ N) (C : PhaseCircuit w) :
    (C.shift o ho).size = C.size :=
  List.length_map _

/-- A single NOT gate on wire `w`. -/
def notGate {width : ℕ} (w : ℕ) (hw : w < width) : PhaseCircuit width where
  gates := [(false, (false, w, []))]
  wellFormed := fun g hg => by
    rw [List.mem_singleton.mp hg]
    simp [PhaseGateCode.WellFormed, GateCode.WellFormed, hw]

/-- A CNOT gate with control `c` and target `t` (`c ≠ t`). -/
def cnotGate {width : ℕ} (c t : ℕ) (hc : c < width) (ht : t < width) (hne : c ≠ t) :
    PhaseCircuit width where
  gates := [(false, (false, t, [c]))]
  wellFormed := fun g hg => by
    rw [List.mem_singleton.mp hg]
    simp [PhaseGateCode.WellFormed, GateCode.WellFormed, hc, ht, Ne.symm hne]

/-- Exact padding by `2 * k` idle NOT gates on wire `0` (preserving the unitary matrix). -/
def padIdle {width : ℕ} (hw : 0 < width) (k : ℕ) (C : PhaseCircuit width) :
    PhaseCircuit width where
  gates := C.gates ++ List.replicate (2 * k) ((false, (false, 0, [])) : PhaseGateCode)
  wellFormed := fun g hg => by
    rcases List.mem_append.mp hg with h | h
    · exact C.wellFormed g h
    · rw [List.eq_of_mem_replicate h]
      simp [PhaseGateCode.WellFormed, GateCode.WellFormed, hw]

@[simp]
theorem size_padIdle {width : ℕ} (hw : 0 < width) (k : ℕ) (C : PhaseCircuit width) :
    (C.padIdle hw k).size = C.size + 2 * k := by
  simp [size, padIdle]

theorem matrix_padIdle {width : ℕ} (hw : 0 < width) (k : ℕ) (C : PhaseCircuit width) :
    (C.padIdle hw k).matrix = C.matrix := by
  let g0 : PhaseGateCode := (false, (false, 0, []))
  have hrep : (Circuit.ofPhaseCodes width (List.replicate (2 * k) g0)).matrix = 1 := by
    induction k with
    | zero => simp [Circuit.ofPhaseCodes]
    | succ m ih =>
      have h2 : List.replicate (2 * (m + 1)) g0 =
          [g0, g0] ++ List.replicate (2 * m) g0 := by
        rw [Nat.mul_succ, add_comm, List.replicate_add]
        rfl
      rw [h2, Circuit.ofPhaseCodes, List.filterMap_append, Circuit.matrix_append]
      change (Circuit.ofPhaseCodes width _).matrix * _ = 1
      rw [ih, one_mul]
      let emb0 : Fin 1 ↪ Fin width := ⟨![⟨0, hw⟩], fun i j _ => Subsingleton.elim i j⟩
      let p0 : PlacedGate width := ⟨1, Gate.not, emb0⟩
      have hnot : PhaseGateCode.toPlacedGate? width g0 = some p0 := by
        simp [g0, p0, emb0, PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, hw]
      simp only [List.filterMap_cons, List.filterMap_nil, hnot, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul]
      have hnot_sq : Gate.not * Gate.not = 1 := by
        apply Subtype.ext
        ext y x
        simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
          Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hinv : (fun _ : Fin 1 => !(!x 0)) = x := by
          ext i; rw [Subsingleton.elim i 0]; simp
        change (if y = (fun _ : Fin 1 => !(!x 0)) then (1 : ℂ) else 0) = if y = x then 1 else 0
        rw [hinv]
      simp only [p0, PlacedGate.matrix, ← MonoidHom.map_mul, hnot_sq, map_one]
  simp only [matrix, padIdle, Circuit.ofPhaseCodes, List.filterMap_append, Circuit.matrix_append]
  change (Circuit.ofPhaseCodes width (List.replicate (2 * k) g0)).matrix * C.matrix = C.matrix
  rw [hrep, one_mul]

/-- Exact unitary inverse of a `PhaseCircuit`, obtained by reversing and inverting each gate. -/
def adjoint {width : ℕ} (C : PhaseCircuit width) : PhaseCircuit width where
  gates := C.gates.reverse.map invertPhaseGateCode
  wellFormed := fun g hg => by
    rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
    have hwf := C.wellFormed g' (List.mem_reverse.mp hg')
    rcases g' with ⟨flag, body⟩
    cases flag
    · exact hwf
    · rcases body with ⟨inv, t, cs⟩
      exact hwf

@[simp]
theorem size_adjoint {width : ℕ} (C : PhaseCircuit width) : C.adjoint.size = C.size := by
  simp [size, adjoint]

end PhaseCircuit

/-- A general quantum circuit taking `inQubits` input qubits, `inBits` classical input bits,
`ancillaQubits` zero-initialized ancilla qubits, and outputting the first `outQubits` qubits. -/
structure QuantumCircuit where
  /-- Number of quantum input qubits `ℓ_q`. -/
  inQubits : ℕ
  /-- Number of classical input bits `ℓ_c`. -/
  inBits : ℕ
  /-- Number of output qubits. -/
  outQubits : ℕ
  /-- Number of zero-initialized ancilla qubits. -/
  ancillaQubits : ℕ
  /-- Elementary gate sequence on `inQubits + inBits + ancillaQubits` qubits. -/
  circuit : PhaseCircuit (inQubits + inBits + ancillaQubits)
  /-- Output qubits fit within the active register. -/
  out_le : outQubits ≤ inQubits + inBits + ancillaQubits

namespace QuantumCircuit

/-- Total active qubit width of the circuit. -/
def width (C : QuantumCircuit) : ℕ := C.inQubits + C.inBits + C.ancillaQubits

/-- Gate-count size `|C|` of the circuit. -/
def size (C : QuantumCircuit) : ℕ := C.circuit.size

/-- Equivalence splitting `Fin (a + b) → Bool` into `(Fin a → Bool) × (Fin b → Bool)`. -/
def splitBitsEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun x := (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
  invFun p k := if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
  left_inv x := funext fun k => by
    by_cases h : k.val < a
    · simp [h, Fin.castAdd]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp only [Fin.natAdd, Fin.val_mk]
      omega
  right_inv p := by
    ext i
    · simp [Fin.castAdd]
    · simp [Fin.natAdd]

@[simp]
theorem splitBitsEquiv_fst (a b : ℕ) (x : Fin (a + b) → Bool) (i : Fin a) :
    (splitBitsEquiv a b x).1 i = x (Fin.castAdd b i) := by
  rfl

@[simp]
theorem splitBitsEquiv_snd (a b : ℕ) (x : Fin (a + b) → Bool) (j : Fin b) :
    (splitBitsEquiv a b x).2 j = x (Fin.natAdd a j) := by
  rfl

/-- Equivalence splitting the total register into `(inQubits, (inBits, ancillaQubits))`. -/
def inputEquiv (C : QuantumCircuit) :
    (Fin C.width → Bool) ≃
      (Fin C.inQubits → Bool) × ((Fin C.inBits → Bool) × (Fin C.ancillaQubits → Bool)) :=
  (splitBitsEquiv (C.inQubits + C.inBits) C.ancillaQubits).trans
    ((Equiv.prodCongr (splitBitsEquiv C.inQubits C.inBits) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))

/-- Equivalence splitting the total register into `(outQubits, rest)`. -/
def outputEquiv (C : QuantumCircuit) :
    (Fin C.width → Bool) ≃
      (Fin C.outQubits → Bool) × (Fin (C.width - C.outQubits) → Bool) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le C.out_le).symm) (Equiv.refl Bool)).trans
    (splitBitsEquiv C.outQubits (C.width - C.outQubits))

/-- CPTP channel semantics of `C` on fixed classical input `x : Fin C.inBits → Bool`.
Acts naturally on entangled states `(ρ_{I, E})` via `(C.eval x).onLeft E`. -/
noncomputable def eval (C : QuantumCircuit) (x : Fin C.inBits → Bool) :
    CPTPChannel (Fin C.inQubits → Bool) (Fin C.outQubits → Bool) :=
  let initAnc : DensityState ((Fin C.inBits → Bool) × (Fin C.ancillaQubits → Bool)) :=
    tensorState (basisState x) (zeroState C.ancillaQubits)
  let prepare := (CPTPChannel.reindex C.inputEquiv.symm).comp (CPTPChannel.appendAncilla initAnc)
  let evolve := CPTPChannel.ofUnitary C.circuit.matrix
  let readout := CPTPChannel.partialTraceRight.comp (CPTPChannel.reindex C.outputEquiv)
  readout.comp (evolve.comp prepare)

end QuantumCircuit

end Papers.arxiv_2605_27647
