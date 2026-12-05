module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Matrix.Normed
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum States, Frobenius Distance, and Pauli Measurements

Formalizes the quantum state carriers, Frobenius distance `d_F`, Hermitian Pauli observables
`{I, X, Y, Z}^{⊗ n}`, single-qubit Pauli product basis measurements `{X, Y, Z}^{⊗ n}`, the Pauli
Parseval identity (`‖ρ - σ‖_F² = 4 d E_P[v_P²]`), and the exact distributional reductions between
Pauli product basis measurements, Pauli observable measurements, and Rademacher distributions.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Quantum
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.Frobenius

/-- The `n`-qubit pure state Hilbert space `(ℂ²)^{⊗ n}` indexed by `n`-bit strings. -/
abbrev QubitState (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- The `n`-qubit operator space `M_{2^n}(ℂ)`. -/
abbrev QubitMatrix (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-- Clamp a real value to `[-1, 1]`. -/
def clampUnit (μ : ℝ) : ℝ := max (-1) (min 1 μ)

theorem clampUnit_mem_Icc (μ : ℝ) : clampUnit μ ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampUnit_eq_self {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) : clampUnit μ = μ := by
  unfold clampUnit
  rw [min_eq_right hμ.2, max_eq_right hμ.1]

/-- Rademacher `PMF` on `Bool` where `false` encodes `+1` (probability `(1 + μ) / 2`) and `true`
encodes `-1` (probability `(1 - μ) / 2`), matching `Cslib.BitString.signVal` and
`Cslib.Quantum.POVM.ofObservable`. For `μ ∉ [-1, 1]`, `μ` is clamped to `[-1, 1]`. -/
noncomputable def rademacherPMF (μ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦
    ENNReal.ofReal (if b then (1 - clampUnit μ) / 2 else (1 + clampUnit μ) / 2)) (by
    have hmem := clampUnit_mem_Icc μ
    have h1 : 0 ≤ (1 - clampUnit μ) / 2 := by linarith [hmem.2]
    have h2 : 0 ≤ (1 + clampUnit μ) / 2 := by linarith [hmem.1]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h1 h2]
    have hsum : (1 - clampUnit μ) / 2 + (1 + clampUnit μ) / 2 = 1 := by ring
    rw [hsum, ENNReal.ofReal_one])

/-- Probability of outcome `false` (`+1`) under `rademacherPMF μ` for `μ ∈ [-1, 1]`. -/
theorem rademacherPMF_apply_false_toReal {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    (rademacherPMF μ false).toReal = (1 + μ) / 2 := by
  unfold rademacherPMF
  simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, clampUnit_eq_self hμ]
  exact ENNReal.toReal_ofReal (by linarith [hμ.1])

/-- Probability of outcome `true` (`-1`) under `rademacherPMF μ` for `μ ∈ [-1, 1]`. -/
theorem rademacherPMF_apply_true_toReal {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    (rademacherPMF μ true).toReal = (1 - μ) / 2 := by
  unfold rademacherPMF
  simp only [PMF.ofFintype_apply, ↓reduceIte, clampUnit_eq_self hμ]
  exact ENNReal.toReal_ofReal (by linarith [hμ.2])

/-- Real-valued sign `±1` associated with a `Bool` outcome (`false ↦ +1`, `true ↦ -1`). -/
def signReal (b : Bool) : ℝ := (Cslib.BitString.signVal b : ℝ)

@[simp] theorem signReal_false : signReal false = 1 := by
  simp [signReal, Cslib.BitString.signVal]

@[simp] theorem signReal_true : signReal true = -1 := by
  simp [signReal, Cslib.BitString.signVal]

theorem signReal_mem_Icc (b : Bool) : signReal b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> simp

theorem abs_signReal (b : Bool) : |signReal b| = 1 := by
  cases b <;> simp

/-- The expectation of `signReal` under `rademacherPMF μ` equals `μ` for `μ ∈ [-1, 1]`. -/
theorem rademacherPMF_expect_signReal {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ b : Bool, (rademacherPMF μ b).toReal * signReal b = μ := by
  rw [Fintype.sum_bool, rademacherPMF_apply_true_toReal hμ, rademacherPMF_apply_false_toReal hμ]
  simp only [signReal_true, signReal_false]
  ring

section FrobeniusDistance

/-- Squared Frobenius norm of a finite complex matrix equals the sum of squared entry norms. -/
theorem frobenius_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by positivity))
  have h2 : ((∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  rw [h2]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  exact Real.rpow_two ‖A i j‖

/-- Squared Frobenius norm equals the real part of `Tr(Aᴴ * A)`. -/
theorem frobenius_norm_sq_eq_trace_re {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [frobenius_norm_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  have h : (star (A j i) * A j i).re = ‖A j i‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  exact h.symm

/-- Trace of the product of two pure-state projectors equals `|⟪ψ, φ⟫|²`. -/
theorem trace_pureState_mul_pureState {ι : Type*} [Fintype ι]
    (ψ φ : EuclideanSpace ℂ ι) :
    (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
  have h_inner_prod :
      (∑ i : ι, star (φ.ofLp i) * ψ.ofLp i) * (∑ j : ι, star (ψ.ofLp j) * φ.ofLp j) =
        ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∑ j : ι, star (ψ.ofLp j) * φ.ofLp j = inner ℂ ψ φ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have h2 : ∑ i : ι, star (φ.ofLp i) * ψ.ofLp i = star (inner ℂ ψ φ) := by
      rw [← h1, star_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp [mul_comm]
    rw [h1, h2, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [← h_inner_prod]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  ring

/-- The Frobenius distance `d_F(|ψ⟩, |φ⟩) = ‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖_F` between pure states
(Section 3.1 of `arXiv:2601.04444`). -/
noncomputable def pureFrobDist {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) : ℝ :=
  ‖pureState ψ - pureState φ‖

theorem pureFrobDist_nonneg {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    0 ≤ pureFrobDist ψ φ :=
  norm_nonneg _

theorem pureFrobDist_self {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    pureFrobDist ψ ψ = 0 := by
  simp [pureFrobDist]

theorem norm_pureState_sub_pureState {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    ‖pureState ψ - pureState φ‖ = pureFrobDist ψ φ := by
  rfl

theorem pureFrobDist_smul_right {ι : Type*} [Fintype ι] {c : ℂ} (hc : ‖c‖ = 1)
    (ψ φ : EuclideanSpace ℂ ι) : pureFrobDist ψ (c • φ) = pureFrobDist ψ φ := by
  unfold pureFrobDist
  rw [pureState_smul_of_norm_eq_one c hc]

theorem pureFrobDist_symm {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureFrobDist ψ φ = pureFrobDist φ ψ :=
  norm_sub_rev _ _

theorem pureFrobDist_triangle {ι : Type*} [Fintype ι] (ψ χ φ : EuclideanSpace ℂ ι) :
    pureFrobDist ψ φ ≤ pureFrobDist ψ χ + pureFrobDist χ φ := by
  unfold pureFrobDist
  calc ‖pureState ψ - pureState φ‖
      = ‖(pureState ψ - pureState χ) + (pureState χ - pureState φ)‖ := by congr 1; abel
    _ ≤ ‖pureState ψ - pureState χ‖ + ‖pureState χ - pureState φ‖ := norm_add_le _ _

/-- Exact relation `d_F(|ψ⟩, |φ⟩)² = 2 (1 - |⟪ψ, φ⟫|²)` for normalized pure states. -/
theorem pureFrobDist_sq {ι : Type*} [Fintype ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    pureFrobDist ψ φ ^ 2 = 2 * (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  unfold pureFrobDist
  rw [frobenius_norm_sq_eq_trace_re]
  have hP_herm : (pureState ψ).IsHermitian := (posSemidef_pureState ψ).isHermitian
  have hQ_herm : (pureState φ).IsHermitian := (posSemidef_pureState φ).isHermitian
  have hsub_herm : (pureState ψ - pureState φ)ᴴ = pureState ψ - pureState φ := by
    rw [Matrix.conjTranspose_sub, hP_herm.eq, hQ_herm.eq]
  rw [hsub_herm]
  have h_mul :
      (pureState ψ - pureState φ) * (pureState ψ - pureState φ) =
        pureState ψ - pureState ψ * pureState φ - pureState φ * pureState ψ + pureState φ := by
    rw [sub_mul, mul_sub, mul_sub,
      pureState_mul_self_of_norm_eq_one ψ hψ, pureState_mul_self_of_norm_eq_one φ hφ]
    abel
  rw [h_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    trace_pureState ψ, trace_pureState φ, hψ, hφ,
    trace_pureState_mul_pureState ψ φ, trace_pureState_mul_pureState φ ψ]
  have hsymm : ‖inner ℂ φ ψ‖ = ‖inner ℂ ψ φ‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [hsymm]
  simp [-Complex.ofReal_pow]
  ring

/-- Any two unit pure states satisfy `d_F(|ψ⟩, |φ⟩) ≤ √2`. -/
theorem pureFrobDist_le_sqrt_two {ι : Type*} [Fintype ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    pureFrobDist ψ φ ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq (pureFrobDist_nonneg ψ φ), pureFrobDist_sq hψ hφ]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖inner ℂ ψ φ‖])

/-- For unit pure states, `d_F(|ψ⟩, |φ⟩) ≤ √2 * ‖ψ - φ‖`. -/
theorem pureFrobDist_le_sqrt_two_mul_norm_sub {ι : Type*} [Fintype ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    pureFrobDist ψ φ ≤ Real.sqrt 2 * ‖ψ - φ‖ := by
  have h_sq_le : pureFrobDist ψ φ ^ 2 ≤ (Real.sqrt 2 * ‖ψ - φ‖) ^ 2 := by
    rw [pureFrobDist_sq hψ hφ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hnorm_sub : ‖ψ - φ‖ ^ 2 = 2 - 2 * RCLike.re (inner ℂ ψ φ) := by
      rw [norm_sub_sq (𝕜 := ℂ), hψ, hφ]
      ring
    have hre_le : RCLike.re (inner ℂ ψ φ) ≤ ‖inner ℂ ψ φ‖ := Complex.re_le_norm _
    have hnorm_le : ‖inner ℂ ψ φ‖ ≤ 1 := by
      calc ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
        _ = 1 := by rw [hψ, hφ, mul_one]
    rw [hnorm_sub]
    nlinarith [sq_nonneg (1 - ‖inner ℂ ψ φ‖)]
  have h_rhs_nn : 0 ≤ Real.sqrt 2 * ‖ψ - φ‖ := by positivity
  nlinarith [pureFrobDist_nonneg ψ φ, sq_nonneg (pureFrobDist ψ φ - Real.sqrt 2 * ‖ψ - φ‖)]

/-- Fidelity lower bound from Frobenius distance: if `d_F(|ψ⟩, |φ⟩) ≤ d`, then
`|⟪ψ, φ⟫|² ≥ 1 - d² / 2`. -/
theorem fidelity_ge_of_pureFrobDist_le {ι : Type*} [Fintype ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {d : ℝ} (hd : pureFrobDist ψ φ ≤ d) :
    1 - d ^ 2 / 2 ≤ ‖inner ℂ ψ φ‖ ^ 2 := by
  have hsq : pureFrobDist ψ φ ^ 2 ≤ d ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (pureFrobDist_nonneg ψ φ)]; exact hd.trans (le_abs_self d))
  rw [pureFrobDist_sq hψ hφ] at hsq
  linarith

end FrobeniusDistance

section PauliObservables

/-- Single-qubit Pauli labels `{I, X, Y, Z}`. -/
inductive SinglePauli : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq

/-- Single-qubit Pauli measurement axes `{X, Y, Z}`. -/
inductive PauliAxis : Type
  | X
  | Y
  | Z
  deriving DecidableEq

/-- Embed a Pauli axis `{X, Y, Z}` into `{I, X, Y, Z}`. -/
def PauliAxis.toSinglePauli : PauliAxis → SinglePauli
  | .X => .X
  | .Y => .Y
  | .Z => .Z

/-- Complete a single-qubit Pauli observable into a Pauli measurement axis (`I ↦ Z`). -/
def SinglePauli.toPauliAxis : SinglePauli → PauliAxis
  | .I => .Z
  | .X => .X
  | .Y => .Y
  | .Z => .Z

/-- Explicit equivalence between `SinglePauli` and `Fin 4`. -/
def singlePauliEquivFin4 : SinglePauli ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeSinglePauli : Fintype SinglePauli :=
  Fintype.ofEquiv (Fin 4) singlePauliEquivFin4.symm

theorem card_singlePauli : Fintype.card SinglePauli = 4 := by
  rw [Fintype.card_congr singlePauliEquivFin4, Fintype.card_fin]

/-- Explicit equivalence between `PauliAxis` and `Fin 3`. -/
def pauliAxisEquivFin3 : PauliAxis ≃ Fin 3 where
  toFun
    | .X => 0
    | .Y => 1
    | .Z => 2
  invFun
    | ⟨0, _⟩ => .X
    | ⟨1, _⟩ => .Y
    | ⟨2, _⟩ => .Z
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypePauliAxis : Fintype PauliAxis :=
  Fintype.ofEquiv (Fin 3) pauliAxisEquivFin3.symm

theorem card_pauliAxis : Fintype.card PauliAxis = 3 := by
  rw [Fintype.card_congr pauliAxisEquivFin3, Fintype.card_fin]

/-- An `n`-qubit Pauli observable label `P ∈ {I, X, Y, Z}^{⊗ n}`. -/
abbrev PauliObs (n : ℕ) := Fin n → SinglePauli

/-- An `n`-qubit Pauli product basis label `B ∈ {X, Y, Z}^{⊗ n}`. -/
abbrev PauliBasis (n : ℕ) := Fin n → PauliAxis

theorem card_pauliObs (n : ℕ) : Fintype.card (PauliObs n) = 4 ^ n := by
  rw [Fintype.card_fun, card_singlePauli, Fintype.card_fin]

/-- Explicit `2 × 2` Hermitian matrix for a single-qubit Pauli observable (`I, X, Y, Z`),
matching `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`. -/
noncomputable def singlePauliMat : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => Matrix.of fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0
  | .Z => Cslib.Quantum.pauliZ

theorem singlePauliMat_isHermitian (p : SinglePauli) : (singlePauliMat p).IsHermitian := by
  cases p with
  | I => exact Matrix.isHermitian_one
  | X => exact Cslib.Quantum.pauliX_isHermitian
  | Z => exact Cslib.Quantum.pauliZ_isHermitian
  | Y =>
    ext b c
    cases b <;> cases c <;> simp [singlePauliMat]

theorem singlePauliMat_mul_self (p : SinglePauli) : singlePauliMat p * singlePauliMat p = 1 := by
  cases p with
  | I => simp [singlePauliMat]
  | X => exact Cslib.Quantum.pauliX_mul_self
  | Z => exact Cslib.Quantum.pauliZ_mul_self
  | Y =>
    ext b c
    cases b <;> cases c <;> simp [singlePauliMat, Matrix.mul_apply]

/-- Single-qubit Pauli completeness identity:
`∑_{p ∈ {I,X,Y,Z}} M_p(a, b) * conj(M_p(c, d)) = 2 * δ_{a, c} * δ_{b, d}`. -/
theorem sum_singlePauliMat_completeness (a b c d : Bool) :
    ∑ p : SinglePauli, singlePauliMat p a b * star (singlePauliMat p c d) =
      if a = c ∧ b = d then (2 : ℂ) else 0 := by
  have hsum :
      (∑ p : SinglePauli, singlePauliMat p a b * star (singlePauliMat p c d)) =
        singlePauliMat .I a b * star (singlePauliMat .I c d) +
        singlePauliMat .X a b * star (singlePauliMat .X c d) +
        singlePauliMat .Y a b * star (singlePauliMat .Y c d) +
        singlePauliMat .Z a b * star (singlePauliMat .Z c d) := by
    rw [Fintype.sum_equiv singlePauliEquivFin4 _ (fun i ↦
      singlePauliMat (singlePauliEquivFin4.symm i) a b *
        star (singlePauliMat (singlePauliEquivFin4.symm i) c d))
      (fun p ↦ by simp)]
    simp [Fin.sum_univ_four, singlePauliEquivFin4]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [singlePauliMat, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply] <;>
    norm_num

/-- The `n`-qubit Hermitian Pauli observable matrix `P ∈ {I, X, Y, Z}^{⊗ n}` on `Fin n → Bool`. -/
noncomputable def pauliObsMat {n : ℕ} (P : PauliObs n) : QubitMatrix n :=
  Matrix.of fun x y ↦ ∏ i : Fin n, singlePauliMat (P i) (x i) (y i)

theorem pauliObsMat_apply {n : ℕ} (P : PauliObs n) (x y : Fin n → Bool) :
    pauliObsMat P x y = ∏ i : Fin n, singlePauliMat (P i) (x i) (y i) := by
  simp [pauliObsMat]

theorem pauliObsMat_isHermitian {n : ℕ} (P : PauliObs n) : (pauliObsMat P).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliObsMat_apply, star_prod]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  exact congrFun (congrFun (singlePauliMat_isHermitian (P i)).eq (x i)) (y i)

theorem pauliObsMat_mul_self {n : ℕ} (P : PauliObs n) : pauliObsMat P * pauliObsMat P = 1 := by
  ext x z
  simp only [Matrix.mul_apply, pauliObsMat_apply]
  have hprod :
      ∑ y : Fin n → Bool,
        (∏ i : Fin n, singlePauliMat (P i) (x i) (y i)) *
          (∏ i : Fin n, singlePauliMat (P i) (y i) (z i)) =
      ∏ i : Fin n, ∑ b : Bool, singlePauliMat (P i) (x i) b * singlePauliMat (P i) b (z i) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i b ↦
      singlePauliMat (P i) (x i) b * singlePauliMat (P i) b (z i))).symm
  rw [hprod]
  have h1 : ∀ i : Fin n,
      ∑ b : Bool, singlePauliMat (P i) (x i) b * singlePauliMat (P i) b (z i) =
        if x i = z i then (1 : ℂ) else 0 := by
    intro i
    have h := congrFun (congrFun (singlePauliMat_mul_self (P i)) (x i)) (z i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [h1]
  by_cases hxz : x = z
  · subst hxz
    simp
  · rw [Matrix.one_apply_ne hxz]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ z i := Function.ne_iff.mp hxz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The 2-outcome projective Pauli observable measurement `{(I + P)/2, (I - P)/2}` as a
`Cslib.Quantum.POVM Bool (Fin n → Bool)`. -/
noncomputable def pauliObsPOVM {n : ℕ} (P : PauliObs n) : POVM Bool (Fin n → Bool) :=
  POVM.ofObservable (pauliObsMat P) (pauliObsMat_isHermitian P) (pauliObsMat_mul_self P)

/-- Trace of the product of a Hermitian matrix and a Pauli observable is real. -/
theorem trace_mul_pauliObsMat_im_eq_zero {n : ℕ} {A : QubitMatrix n}
    (hA : A.IsHermitian) (P : PauliObs n) :
    ((A * pauliObsMat P).trace).im = 0 := by
  have hconj : star (A * pauliObsMat P).trace = (A * pauliObsMat P).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (pauliObsMat_isHermitian P).eq, hA.eq, Matrix.trace_mul_comm]
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
  exact hconj

private lemma pauliObsPOVM_densityProb_false {n : ℕ} {ρ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (P : PauliObs n) :
    (pauliObsPOVM P).densityProb ρ false = (1 + ((ρ * pauliObsMat P).trace).re) / 2 := by
  unfold pauliObsPOVM POVM.densityProb
  rw [POVM.ofObservable_effect, Bool.cond_false]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
    hρ.trace_eq_one, Matrix.trace_mul_comm (pauliObsMat P) ρ, smul_eq_mul]
  have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  rw [h2, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
  ring

private lemma pauliObsPOVM_densityProb_true {n : ℕ} {ρ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (P : PauliObs n) :
    (pauliObsPOVM P).densityProb ρ true = (1 - ((ρ * pauliObsMat P).trace).re) / 2 := by
  unfold pauliObsPOVM POVM.densityProb
  rw [POVM.ofObservable_effect, Bool.cond_true]
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
    hρ.trace_eq_one, Matrix.trace_mul_comm (pauliObsMat P) ρ, smul_eq_mul]
  have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  rw [h2, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
  ring

/-- For any `n`-qubit density matrix `ρ` and Pauli observable `P`, `Re Tr(ρ P) ∈ [-1, 1]`. -/
theorem re_trace_mul_pauliObsMat_mem_Icc {n : ℕ} {ρ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (P : PauliObs n) :
    ((ρ * pauliObsMat P).trace).re ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos_f := (pauliObsPOVM P).densityProb_nonneg hρ.posSemidef false
  have hpos_t := (pauliObsPOVM P).densityProb_nonneg hρ.posSemidef true
  rw [pauliObsPOVM_densityProb_false hρ P] at hpos_f
  rw [pauliObsPOVM_densityProb_true hρ P] at hpos_t
  constructor <;> linarith

/-- Measuring `pauliObsPOVM P` on a density matrix `ρ` produces the exact Rademacher distribution
with mean `Re Tr(ρ P)`. -/
theorem pauliObsPOVM_measureDensity_eq_rademacher {n : ℕ} {ρ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (P : PauliObs n) :
    (pauliObsPOVM P).measureDensity ρ hρ = rademacherPMF ((ρ * pauliObsMat P).trace).re := by
  have hmem := re_trace_mul_pauliObsMat_mem_Icc hρ P
  ext b
  rw [POVM.measureDensity_apply]
  cases b with
  | false =>
    rw [pauliObsPOVM_densityProb_false hρ P]
    unfold rademacherPMF
    simp [clampUnit_eq_self hmem]
  | true =>
    rw [pauliObsPOVM_densityProb_true hρ P]
    unfold rademacherPMF
    simp [clampUnit_eq_self hmem]

/-- Pauli Parseval identity for arbitrary `n`-qubit matrices:
`∑_{P ∈ {I,X,Y,Z}^n} |Tr(A P)|² = 2^n * ‖A‖_F²`. -/
theorem sum_norm_trace_mul_pauliObsMat_sq {n : ℕ} (A : QubitMatrix n) :
    ∑ P : PauliObs n, ‖(A * pauliObsMat P).trace‖ ^ 2 = (2 ^ n : ℝ) * ‖A‖ ^ 2 := by
  have h_complex :
      (∑ P : PauliObs n, (A * pauliObsMat P).trace * star (A * pauliObsMat P).trace) =
        ((2 ^ n : ℂ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, A x y * star (A x y)) := by
    have h_expand : ∀ P : PauliObs n,
        (A * pauliObsMat P).trace * star (A * pauliObsMat P).trace =
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ x' : Fin n → Bool, ∑ y' : Fin n → Bool,
            A x y * star (A x' y') * (pauliObsMat P y x * star (pauliObsMat P y' x')) := by
      intro P
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul']
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      have h_inner_x :
          ∑ x' : Fin n → Bool,
            (∑ y : Fin n → Bool, A x y * pauliObsMat P y x) *
              (∑ y' : Fin n → Bool, star (A x' y') * star (pauliObsMat P y' x')) =
          ∑ x' : Fin n → Bool, ∑ y : Fin n → Bool, ∑ y' : Fin n → Bool,
            A x y * star (A x' y') * (pauliObsMat P y x * star (pauliObsMat P y' x')) := by
        refine Finset.sum_congr rfl (fun x' _ ↦ ?_)
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ by ring))
      rw [h_inner_x, Finset.sum_comm]
    simp_rw [h_expand]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PauliObs n)))]
    have h_inner : ∀ x y x' y' : Fin n → Bool,
        ∑ P : PauliObs n,
          A x y * star (A x' y') * (pauliObsMat P y x * star (pauliObsMat P y' x')) =
        if y = y' ∧ x = x' then (2 ^ n : ℂ) * (A x y * star (A x' y')) else 0 := by
      intro x y x' y'
      rw [← Finset.mul_sum]
      have hP : ∑ P : PauliObs n, pauliObsMat P y x * star (pauliObsMat P y' x') =
          if y = y' ∧ x = x' then (2 ^ n : ℂ) else 0 := by
        simp_rw [pauliObsMat_apply, star_prod, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun i p ↦
          singlePauliMat p (y i) (x i) * star (singlePauliMat p (y' i) (x' i)))]
        simp_rw [sum_singlePauliMat_completeness]
        by_cases h : y = y' ∧ x = x'
        · rcases h with ⟨rfl, rfl⟩
          simp
        · rw [ite_eq_right_iff.mpr (fun hh ↦ False.elim (h hh))]
          have hex : ∃ i : Fin n, ¬ (y i = y' i ∧ x i = x' i) := by
            by_contra hall
            push Not at hall
            apply h
            exact ⟨funext (fun i ↦ (hall i).1), funext (fun i ↦ (hall i).2)⟩
          rcases hex with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hP]
      split_ifs <;> ring
    simp_rw [h_inner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    have h1 : ∀ x' : Fin n → Bool,
        (∑ y' : Fin n → Bool,
          if y = y' ∧ x = x' then (2 ^ n : ℂ) * (A x y * star (A x' y')) else 0) =
        if x = x' then (2 ^ n : ℂ) * (A x y * star (A x' y)) else 0 := by
      intro x'
      by_cases hxx : x = x'
      · simp [hxx]
      · simp [hxx]
    simp_rw [h1]
    simp
  have h_re := congrArg Complex.re h_complex
  have h_lhs : (∑ P : PauliObs n, (A * pauliObsMat P).trace * star (A * pauliObsMat P).trace).re =
      ∑ P : PauliObs n, ‖(A * pauliObsMat P).trace‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun P _ ↦ ?_)
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  have h_rhs :
      ((2 ^ n : ℂ) * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, A x y * star (A x y)).re =
        (2 ^ n : ℝ) * ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq]
    have hcast : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  rw [h_lhs, h_rhs] at h_re
  exact h_re

/-- Frobenius-to-Pauli reduction identity (Section 5 of `arXiv:2601.04444`):
For density matrices `ρ` and `σ` on `n` qubits (`d = 2^n`), with
`v_P = (1 / 2) Re Tr((ρ - σ) P) ∈ [-1, 1]`,
`‖ρ - σ‖_F = 2 √(2^n) √((1 / 4^n) ∑_P v_P²)`. -/
theorem frobenius_eq_two_sqrt_dim_mul_sqrt_avg_pauli {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ‖ρ - σ‖ = 2 * Real.sqrt (2 ^ n : ℝ) *
      Real.sqrt ((1 / (4 ^ n : ℝ)) *
        ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re / 2) ^ 2) := by
  have hHerm : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have h_sq : ‖ρ - σ‖ ^ 2 =
      4 * (2 ^ n : ℝ) * ((1 / (4 ^ n : ℝ)) *
        ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re / 2) ^ 2) := by
    have hparseval := sum_norm_trace_mul_pauliObsMat_sq (ρ - σ)
    have h_each : ∀ P : PauliObs n,
        ‖((ρ - σ) * pauliObsMat P).trace‖ ^ 2 =
          (((ρ - σ) * pauliObsMat P).trace.re) ^ 2 := by
      intro P
      have him := trace_mul_pauliObsMat_im_eq_zero hHerm P
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
      ring
    simp_rw [h_each] at hparseval
    have h4 : (4 ^ n : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    have hsum :
        ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re / 2) ^ 2 =
          (1 / 4 : ℝ) * ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P _ ↦ by ring)
    rw [hsum, hparseval, h4]
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    field_simp [h2pos.ne']
  have havg_nn : 0 ≤ (1 / (4 ^ n : ℝ)) *
      ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re / 2) ^ 2 := by
    positivity
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (2 ^ n : ℝ) *
      Real.sqrt ((1 / (4 ^ n : ℝ)) *
        ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re / 2) ^ 2) := by
    positivity
  have hsq_eq : ‖ρ - σ‖ ^ 2 =
      (2 * Real.sqrt (2 ^ n : ℝ) *
        Real.sqrt ((1 / (4 ^ n : ℝ)) *
          ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re / 2) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt havg_nn]
    linarith
  nlinarith [norm_nonneg (ρ - σ), sq_nonneg (‖ρ - σ‖ - 2 * Real.sqrt (2 ^ n : ℝ) *
    Real.sqrt ((1 / (4 ^ n : ℝ)) *
      ∑ P : PauliObs n, (((ρ - σ) * pauliObsMat P).trace.re / 2) ^ 2))]

end PauliObservables

section PauliProductBases

/-- Single-qubit Clifford unitary `U_A` rotating Pauli axis `A ∈ {X, Y, Z}` to the computational
`Z` basis (`U_A A U_Aᴴ = Z`): `U_Z = I`, `U_X = H`, `U_Y = H Sᴴ`. -/
noncomputable def singleBasisUnitary : PauliAxis → Matrix Bool Bool ℂ
  | .Z => 1
  | .X => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of fun b c ↦ if b && c then -1 else 1
  | .Y => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      Matrix.of fun b c ↦ if c then (if b then Complex.I else -Complex.I) else 1

theorem singleBasisUnitary_Z : singleBasisUnitary .Z = 1 := by
  rfl

private lemma sqrt_two_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem singleBasisUnitary_mul_conjTranspose (a : PauliAxis) :
    singleBasisUnitary a * (singleBasisUnitary a)ᴴ = 1 := by
  cases a with
  | Z => simp [singleBasisUnitary]
  | X =>
    ext b c
    cases b <;> cases c <;>
      simp [singleBasisUnitary, Matrix.mul_apply] <;>
      ring_nf <;> simp [sqrt_two_sq_complex]
  | Y =>
    ext b c
    cases b <;> cases c <;>
      simp [singleBasisUnitary, Matrix.mul_apply] <;>
      ring_nf <;> simp [sqrt_two_sq_complex] <;> norm_num

theorem conjTranspose_mul_singleBasisUnitary (a : PauliAxis) :
    (singleBasisUnitary a)ᴴ * singleBasisUnitary a = 1 := by
  cases a with
  | Z => simp [singleBasisUnitary]
  | X =>
    ext b c
    cases b <;> cases c <;>
      simp [singleBasisUnitary, Matrix.mul_apply] <;>
      ring_nf <;> simp [sqrt_two_sq_complex]
  | Y =>
    ext b c
    cases b <;> cases c <;>
      simp [singleBasisUnitary, Matrix.mul_apply] <;>
      ring_nf <;> simp [sqrt_two_sq_complex]

/-- Conjugating `Z` (or `I`) by `singleBasisUnitary p.toPauliAxis` recovers `singlePauliMat p`. -/
theorem singleBasisUnitary_diag_pauli (p : SinglePauli) :
    (singleBasisUnitary p.toPauliAxis)ᴴ *
      (if p = .I then (1 : Matrix Bool Bool ℂ) else Cslib.Quantum.pauliZ) *
      singleBasisUnitary p.toPauliAxis = singlePauliMat p := by
  cases p with
  | I => simp [SinglePauli.toPauliAxis, singleBasisUnitary, singlePauliMat]
  | Z => simp [SinglePauli.toPauliAxis, singleBasisUnitary, singlePauliMat]
  | X =>
    ext b c
    cases b <;> cases c <;>
      simp [SinglePauli.toPauliAxis, singleBasisUnitary, singlePauliMat,
        Cslib.Quantum.pauliX_apply, Matrix.mul_apply] <;>
      ring_nf <;> simp [sqrt_two_sq_complex]
  | Y =>
    ext b c
    cases b <;> cases c <;>
      simp [SinglePauli.toPauliAxis, singleBasisUnitary, singlePauliMat,
        Matrix.mul_apply] <;>
      ring_nf <;> simp [sqrt_two_sq_complex] <;> ring

/-- Tensor-product single-qubit Clifford unitary rotating Pauli product basis `B ∈ {X, Y, Z}^n`
to the computational basis. -/
noncomputable def pauliBasisUnitary {n : ℕ} (B : PauliBasis n) : QubitMatrix n :=
  Matrix.of fun x y ↦ ∏ i : Fin n, singleBasisUnitary (B i) (x i) (y i)

theorem pauliBasisUnitary_apply {n : ℕ} (B : PauliBasis n) (x y : Fin n → Bool) :
    pauliBasisUnitary B x y = ∏ i : Fin n, singleBasisUnitary (B i) (x i) (y i) := by
  simp [pauliBasisUnitary]

theorem pauliBasisUnitary_mem_unitaryGroup {n : ℕ} (B : PauliBasis n) :
    pauliBasisUnitary B ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x z
  change ((pauliBasisUnitary B)ᴴ * pauliBasisUnitary B) x z = (1 : QubitMatrix n) x z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliBasisUnitary_apply, star_prod]
  have hprod :
      ∑ y : Fin n → Bool,
        (∏ i : Fin n, star (singleBasisUnitary (B i) (y i) (x i))) *
          (∏ i : Fin n, singleBasisUnitary (B i) (y i) (z i)) =
      ∏ i : Fin n, ∑ b : Bool,
        star (singleBasisUnitary (B i) b (x i)) * singleBasisUnitary (B i) b (z i) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i b ↦
      star (singleBasisUnitary (B i) b (x i)) * singleBasisUnitary (B i) b (z i))).symm
  rw [hprod]
  have h1 : ∀ i : Fin n,
      ∑ b : Bool, star (singleBasisUnitary (B i) b (x i)) * singleBasisUnitary (B i) b (z i) =
        if x i = z i then (1 : ℂ) else 0 := by
    intro i
    have h := congrFun (congrFun (conjTranspose_mul_singleBasisUnitary (B i)) (x i)) (z i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [h1]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [Matrix.one_apply_ne hxz]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ z i := Function.ne_iff.mp hxz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The `2^n`-outcome projective Pauli product basis measurement `B ∈ {X, Y, Z}^{⊗ n}` as a
`Cslib.Quantum.POVM (Fin n → Bool) (Fin n → Bool)`. -/
noncomputable def pauliBasisPOVM {n : ℕ} (B : PauliBasis n) :
    POVM (Fin n → Bool) (Fin n → Bool) :=
  POVM.basis.comap (pauliBasisUnitary B) (pauliBasisUnitary_mem_unitaryGroup B)

theorem pauliBasisPOVM_densityProb_eq {n : ℕ} (B : PauliBasis n) (ρ : QubitMatrix n)
    (s : Fin n → Bool) :
    (pauliBasisPOVM B).densityProb ρ s =
      ((pauliBasisUnitary B * ρ * (pauliBasisUnitary B)ᴴ) s s).re := by
  unfold pauliBasisPOVM
  rw [POVM.densityProb_comap, POVM.densityProb_basis, densityConj_apply]

/-- Parity readout `Bool` (`false = +1`, `true = -1`) extracting the eigenvalue of Pauli observable
`P ∈ {I, X, Y, Z}^n` from an `n`-bit product-basis measurement outcome `s : Fin n → Bool`. -/
def pauliParity {n : ℕ} (P : PauliObs n) (s : Fin n → Bool) : Bool :=
  (Finset.univ.filter (fun i : Fin n ↦ P i ≠ .I ∧ s i = true)).card % 2 == 1

theorem signVal_pauliParity {n : ℕ} (P : PauliObs n) (s : Fin n → Bool) :
    (Cslib.BitString.signVal (pauliParity P s) : ℂ) =
      ∏ i : Fin n, if P i = .I then (1 : ℂ) else (Cslib.BitString.signVal (s i) : ℂ) := by
  have h_prod :
      (∏ i : Fin n, if P i = .I then (1 : ℂ) else (Cslib.BitString.signVal (s i) : ℂ)) =
        (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin n ↦ P i ≠ .I ∧ s i = true)).card := by
    rw [← Finset.prod_const]
    have hsplit :
        (∏ i : Fin n, if P i = .I then (1 : ℂ) else (Cslib.BitString.signVal (s i) : ℂ)) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ P i ≠ .I ∧ s i = true), (-1 : ℂ) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl (fun i _ ↦ ?_)
      by_cases hP : P i = .I
      · simp [hP]
      · cases hs : s i <;> simp [hP, Cslib.BitString.signVal]
    exact hsplit
  rw [h_prod]
  unfold pauliParity
  rcases Nat.mod_two_eq_zero_or_one
      (Finset.univ.filter (fun i : Fin n ↦ P i ≠ .I ∧ s i = true)).card with h0 | h1
  · simp only [h0, beq_iff_eq, zero_ne_one, ↓reduceIte, Cslib.BitString.signVal]
    have heven : Even (Finset.univ.filter (fun i : Fin n ↦ P i ≠ .I ∧ s i = true)).card :=
      Nat.even_iff.mpr h0
    simpa using (heven.neg_one_pow (α := ℂ)).symm
  · simp only [h1, beq_self_eq_true, ↓reduceIte, Cslib.BitString.signVal]
    have hodd : Odd (Finset.univ.filter (fun i : Fin n ↦ P i ≠ .I ∧ s i = true)).card :=
      Nat.odd_iff.mpr h1
    simpa using (hodd.neg_one_pow (α := ℂ)).symm

/-- Exact distributional reduction: measuring an `n`-qubit state `ρ` in the Pauli product basis
`B_i = P_i.toPauliAxis` and post-processing by `pauliParity P` gives the exact same distribution
as measuring the 2-outcome Pauli observable `pauliObsPOVM P`. -/
theorem pauliBasisPOVM_map_parity {n : ℕ} {ρ : QubitMatrix n} (hρ : IsDensityMatrix ρ)
    (P : PauliObs n) :
    ((pauliBasisPOVM (fun i ↦ (P i).toPauliAxis)).measureDensity ρ hρ).map (pauliParity P) =
      (pauliObsPOVM P).measureDensity ρ hρ := by
  set B : PauliBasis n := fun i ↦ (P i).toPauliAxis
  set U : QubitMatrix n := pauliBasisUnitary B
  set D : QubitMatrix n :=
    Matrix.diagonal fun s : Fin n → Bool ↦ (Cslib.BitString.signVal (pauliParity P s) : ℂ)
  have h_diag : Uᴴ * D * U = pauliObsMat P := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [U]
    simp_rw [pauliBasisUnitary_apply, star_prod, signVal_pauliParity]
    have h_factor :
        ∑ s : Fin n → Bool,
          (∏ i : Fin n, star (singleBasisUnitary (B i) (s i) (x i))) *
            (∏ i : Fin n, if P i = .I then (1 : ℂ) else (Cslib.BitString.signVal (s i) : ℂ)) *
            (∏ i : Fin n, singleBasisUnitary (B i) (s i) (z i)) =
        ∏ i : Fin n, ∑ b : Bool,
          star (singleBasisUnitary (B i) b (x i)) *
            (if P i = .I then (1 : ℂ) else (Cslib.BitString.signVal b : ℂ)) *
            singleBasisUnitary (B i) b (z i) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun i b ↦
        star (singleBasisUnitary (B i) b (x i)) *
          (if P i = .I then (1 : ℂ) else (Cslib.BitString.signVal b : ℂ)) *
          singleBasisUnitary (B i) b (z i))).symm
    rw [h_factor, pauliObsMat_apply]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    have h_single := congrFun (congrFun (singleBasisUnitary_diag_pauli (P i)) (x i)) (z i)
    have h_eq_entry :
        ∑ b : Bool, star (singleBasisUnitary (B i) b (x i)) *
          (if P i = .I then (1 : ℂ) else (Cslib.BitString.signVal b : ℂ)) *
          singleBasisUnitary (B i) b (z i) =
        ((singleBasisUnitary (P i).toPauliAxis)ᴴ *
          (if P i = .I then (1 : Matrix Bool Bool ℂ) else Cslib.Quantum.pauliZ) *
          singleBasisUnitary (P i).toPauliAxis) (x i) (z i) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B]
      refine Finset.sum_congr rfl (fun b _ ↦ ?_)
      by_cases hP : P i = .I
      · simp [hP, Matrix.one_apply]
      · simp only [hP, ↓reduceIte]
        rw [Fintype.sum_bool]
        cases b <;>
          simp [Cslib.Quantum.pauliZ_apply, Cslib.BitString.signVal]
    rw [h_eq_entry, h_single]
  have h_expect :
      ∑ s : Fin n → Bool,
        ((pauliBasisPOVM B).densityProb ρ s) * signReal (pauliParity P s) =
        ((ρ * pauliObsMat P).trace).re := by
    have h_prob : ∀ s : Fin n → Bool,
        (pauliBasisPOVM B).densityProb ρ s = ((U * ρ * Uᴴ) s s).re := by
      intro s
      unfold pauliBasisPOVM
      rw [POVM.densityProb_comap, POVM.densityProb_basis, densityConj_apply]
    have h_tr_eq : (U * ρ * Uᴴ * D).trace = (ρ * pauliObsMat P).trace := by
      calc (U * ρ * Uᴴ * D).trace
          = (D * (U * ρ * Uᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((D * U) * (ρ * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((ρ * Uᴴ) * (D * U)).trace := Matrix.trace_mul_comm _ _
        _ = (ρ * (Uᴴ * D * U)).trace := by simp only [Matrix.mul_assoc]
        _ = (ρ * pauliObsMat P).trace := by rw [h_diag]
    have h_lhs_tr : (U * ρ * Uᴴ * D).trace =
        ∑ s : Fin n → Bool,
          (U * ρ * Uᴴ) s s * (Cslib.BitString.signVal (pauliParity P s) : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply]
    have h_re := congrArg Complex.re (h_lhs_tr.symm.trans h_tr_eq)
    rw [Complex.re_sum] at h_re
    rw [← h_re]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    rw [h_prob s]
    have hsign : (Cslib.BitString.signVal (pauliParity P s) : ℂ) =
        (signReal (pauliParity P s) : ℂ) := rfl
    rw [hsign, Complex.re_mul_ofReal]
  have h_sum_probs : ∑ s : Fin n → Bool, (pauliBasisPOVM B).densityProb ρ s = 1 := by
    rw [POVM.sum_densityProb, hρ.trace_eq_one, Complex.one_re]
  have h_map_apply : ∀ b : Bool,
      (((pauliBasisPOVM B).measureDensity ρ hρ).map (pauliParity P) b).toReal =
        ∑ s : Fin n → Bool,
          if pauliParity P s = b then (pauliBasisPOVM B).densityProb ρ s else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      by_cases h : pauliParity P s = b
      · simp only [h, ↓reduceIte, POVM.measureDensity_apply]
        exact ENNReal.toReal_ofReal ((pauliBasisPOVM B).densityProb_nonneg hρ.posSemidef s)
      · have h' : b ≠ pauliParity P s := Ne.symm h
        simp [h, h']
    · intro s _
      split_ifs
      · rw [POVM.measureDensity_apply]; exact ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top
  have h_add :
      (((pauliBasisPOVM B).measureDensity ρ hρ).map (pauliParity P) false).toReal +
      (((pauliBasisPOVM B).measureDensity ρ hρ).map (pauliParity P) true).toReal = 1 := by
    rw [h_map_apply false, h_map_apply true, ← Finset.sum_add_distrib]
    rw [← h_sum_probs]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    cases pauliParity P s <;> simp
  have h_sub :
      (((pauliBasisPOVM B).measureDensity ρ hρ).map (pauliParity P) false).toReal -
      (((pauliBasisPOVM B).measureDensity ρ hρ).map (pauliParity P) true).toReal =
        ((ρ * pauliObsMat P).trace).re := by
    rw [h_map_apply false, h_map_apply true, ← Finset.sum_sub_distrib, ← h_expect]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    cases pauliParity P s <;> simp
  have hmem := re_trace_mul_pauliObsMat_mem_Icc hρ P
  rw [pauliObsPOVM_measureDensity_eq_rademacher hρ P]
  ext b
  have h_ne1 : (((pauliBasisPOVM B).measureDensity ρ hρ).map (pauliParity P) b) ≠ ⊤ :=
    PMF.apply_ne_top _ b
  have h_ne2 : rademacherPMF ((ρ * pauliObsMat P).trace).re b ≠ ⊤ := PMF.apply_ne_top _ b
  rw [← ENNReal.toReal_eq_toReal_iff' h_ne1 h_ne2]
  cases b with
  | false =>
    rw [rademacherPMF_apply_false_toReal hmem]
    linarith
  | true =>
    rw [rademacherPMF_apply_true_toReal hmem]
    linarith

end PauliProductBases

end Papers.arxiv_2601_04444
