module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2602_15079.DeterministicExamples
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Deterministic Quantum Product-State and Multi-Observable Trade-Off Examples

Complete formalization under standard Lean axioms of the deterministic local product-state and
multi-observable quantum feature accuracy-versus-robustness trade-off constructions in
`arXiv:2602.15079v1` (`main.tex` Section 3.1.1, lines 411--435, and Appendix C, lines 1176--1217).

## Source correspondence

1. **Local product-state quantum models** (`main.tex` Example 3, L411--422, L1176--1183):
   `quantumLocalAvgScore`, `quantumLastLocalScore`, `quantumInterpolatedScore`,
   `trace_localHamiltonian_kronecker`, `re_trace_localHamiltonian_kronecker`, `pauliZMatrix`,
   `re_trace_pauliZMatrix_mul_mem_Icc`, `pauliXMatrix`, `qubitBlochZ`, `pauliXFlipFirst`,
   `qubitProductTuple`, `qubitIIDSamplePMF`, `qubitIIDProductMeasure`,
   `qubitIIDProductMeasure_eq_map_pmf`, `qubitIIDProduct_accuracy_last`,
   `qubitIIDProduct_pcRobustness_last`, `qubitIIDProduct_ciRobustAccuracy_last`,
   `qubitIIDProduct_error_avg_le`, `qubitIIDProduct_ciRobustAccuracy_avg_le`,
   `qubitIIDProduct_pcRobustness_avg_le`, `tendsto_qubitIIDProduct_accuracy_avg`,
   `tendsto_qubitIIDProduct_ciRobustAccuracy_avg`, `isDensityMatrix_qubitIIDProduct_support`,
   `qubitIIDProduct_hasAccuracyRobustnessTradeoff`, `exists_dim_qubitIIDProduct_tradeoff`,
   `counterexample_example3_gaussian_exceeds_unit_bound`.
2. **Multi-observable quantum feature models** (`main.tex` Example 4, L424--435, L1184--1217):
   `observableFeature`, `weightedObservableScore`, `multiObservable_accuracy_baseline`,
   `multiObservable_ciRobustAccuracy_baseline`, `multiObservable_accuracy_weighted`,
   `multiObservable_ciRobustAccuracy_weighted`, `multiObservable_tradeoff_of_gt`,
   `multiObservable_tradeoff_of_injective`, `twoQubitObservables`, `twoQubitSecondFlip`,
   `twoQubitBasisState`, `twoQubitObservableMeasure`, `twoQubitObservable_tradeoff_zero_one`,
   `twoQubitObservable_tradeoff_one_one`.

## Formalization Notes

1. **Trade-off direction typo (`main.tex` L390)**: noted in `DeterministicExamples`.
2. **Gaussian tail `Erf` formula and unit-interval realizability in Example 3 (`main.tex` L417,
   L1177)**: L417 requires $-1 \le \mathrm{Tr}(h \sigma_i) \le 1$ on local quantum states
   (satisfied by Pauli-$Z$ expectations on all single-qubit density matrices via
   `re_trace_pauliZMatrix_mul_mem_Icc`), whereas Appendix C L1177 proposes substituting Example 1's
   Gaussian distributions $\mathcal{N}(\pm \eta, 1)$ (together with the literal
   $1 - \mathrm{Erf}(\eta\sqrt{d})$ expression from L1154). For every $\eta \in \mathbb{R}$,
   $\mathcal{N}(\eta, 1)((1, \infty)) > 0$ (`counterexample_example3_gaussian_exceeds_unit_bound`),
   so unbounded Gaussian expectations cannot be realized by Pauli-$Z$ measurements on density
   matrices. Example 3 is realized faithfully by conditional-i.i.d. bounded single-qubit product
   states with polarizations $\pm \eta \in [-1, 1]$ (`qubitIIDProductMeasure`) and Chebyshev
   ensemble concentration (`exists_dim_qubitIIDProduct_tradeoff`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix Topology

namespace Papers.arxiv_2602_15079

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (t : Set α) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. Local Product-State Quantum Models -/

section QuantumLocalProductExample

/-- Local average expectation
$H_1(\sigma) = \frac{1}{d}\sum_{i=1}^d \mathrm{Re}\,\mathrm{Tr}(h \sigma_i)$
over the first $d$ subsystems of a $(d + 1)$-subsystem product state. -/
noncomputable def quantumLocalAvgScore {m : Type*} [Fintype m] (d : ℕ) (hOp : Matrix m m ℂ)
    (σ : Fin (d + 1) → Matrix m m ℂ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, RCLike.re (hOp * σ (Fin.castSucc i)).trace

@[simp, grind =] lemma quantumLocalAvgScore_apply {m : Type*} [Fintype m] (d : ℕ)
    (hOp : Matrix m m ℂ) (σ : Fin (d + 1) → Matrix m m ℂ) :
    quantumLocalAvgScore d hOp σ =
      (d : ℝ)⁻¹ * ∑ i : Fin d, RCLike.re (hOp * σ (Fin.castSucc i)).trace := by rfl

/-- Last-subsystem local expectation $H_2(\sigma) = \mathrm{Re}\,\mathrm{Tr}(h \sigma_{d+1})$. -/
noncomputable def quantumLastLocalScore {m : Type*} [Fintype m] (d : ℕ) (hOp : Matrix m m ℂ)
    (σ : Fin (d + 1) → Matrix m m ℂ) : ℝ :=
  RCLike.re (hOp * σ (Fin.last d)).trace

@[simp, grind =] lemma quantumLastLocalScore_apply {m : Type*} [Fintype m] (d : ℕ)
    (hOp : Matrix m m ℂ) (σ : Fin (d + 1) → Matrix m m ℂ) :
    quantumLastLocalScore d hOp σ = RCLike.re (hOp * σ (Fin.last d)).trace := by rfl

/-- Linearly interpolated local quantum score $\alpha_1 H_1(\sigma) + \alpha_2 H_2(\sigma)$. -/
noncomputable def quantumInterpolatedScore {m : Type*} [Fintype m] (d : ℕ) (α₁ α₂ : ℝ)
    (hOp : Matrix m m ℂ) (σ : Fin (d + 1) → Matrix m m ℂ) : ℝ :=
  α₁ * quantumLocalAvgScore d hOp σ + α₂ * quantumLastLocalScore d hOp σ

@[simp, grind =] lemma quantumInterpolatedScore_apply {m : Type*} [Fintype m] (d : ℕ)
    (α₁ α₂ : ℝ) (hOp : Matrix m m ℂ) (σ : Fin (d + 1) → Matrix m m ℂ) :
    quantumInterpolatedScore d α₁ α₂ hOp σ =
      α₁ * quantumLocalAvgScore d hOp σ + α₂ * quantumLastLocalScore d hOp σ := by rfl

lemma quantumInterpolatedScore_zero_one {m : Type*} [Fintype m] (d : ℕ) (hOp : Matrix m m ℂ)
    (σ : Fin (d + 1) → Matrix m m ℂ) :
    quantumInterpolatedScore d 0 1 hOp σ = quantumLastLocalScore d hOp σ := by
  simp [quantumInterpolatedScore_apply]

lemma quantumInterpolatedScore_one_zero {m : Type*} [Fintype m] (d : ℕ) (hOp : Matrix m m ℂ)
    (σ : Fin (d + 1) → Matrix m m ℂ) :
    quantumInterpolatedScore d 1 0 hOp σ = quantumLocalAvgScore d hOp σ := by
  simp [quantumInterpolatedScore_apply]

lemma quantumInterpolatedScore_dim_one {m : Type*} [Fintype m] {d : ℕ} (hd : 1 ≤ d)
    (hOp : Matrix m m ℂ) (σ : Fin (d + 1) → Matrix m m ℂ) :
    quantumInterpolatedScore d (d : ℝ) 1 hOp σ =
      ∑ i : Fin (d + 1), RCLike.re (hOp * σ i).trace := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quantumInterpolatedScore_apply, quantumLocalAvgScore_apply, quantumLastLocalScore_apply,
    Fin.sum_univ_castSucc, mul_inv_cancel_left₀ hd_ne, one_mul]

/-- Two-subsystem local Hamiltonian Kronecker trace identity
$\mathrm{Tr}((h \otimes I + I \otimes h)(\sigma_1 \otimes \sigma_2)) =
\mathrm{Tr}(h \sigma_1) + \mathrm{Tr}(h \sigma_2)$. -/
theorem trace_localHamiltonian_kronecker {m : Type*} [Fintype m] [DecidableEq m]
    (hOp σ₁ σ₂ : Matrix m m ℂ) (hσ₁ : σ₁.IsDensityMatrix) (hσ₂ : σ₂.IsDensityMatrix) :
    ((hOp ⊗ₖ (1 : Matrix m m ℂ) + (1 : Matrix m m ℂ) ⊗ₖ hOp) * (σ₁ ⊗ₖ σ₂)).trace =
      (hOp * σ₁).trace + (hOp * σ₂).trace := by
  rw [add_mul, Matrix.trace_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, one_mul, Matrix.trace_kronecker, Matrix.trace_kronecker, hσ₁.trace, hσ₂.trace,
    mul_one, one_mul]

/-- Real-part expectation identity for a two-subsystem local Hamiltonian on a product state. -/
theorem re_trace_localHamiltonian_kronecker {m : Type*} [Fintype m] [DecidableEq m]
    (hOp σ₁ σ₂ : Matrix m m ℂ) (hσ₁ : σ₁.IsDensityMatrix) (hσ₂ : σ₂.IsDensityMatrix) :
    RCLike.re ((hOp ⊗ₖ (1 : Matrix m m ℂ) + (1 : Matrix m m ℂ) ⊗ₖ hOp) * (σ₁ ⊗ₖ σ₂)).trace =
      RCLike.re (hOp * σ₁).trace + RCLike.re (hOp * σ₂).trace := by
  rw [trace_localHamiltonian_kronecker hOp σ₁ σ₂ hσ₁ hσ₂, map_add]

/-- Single-qubit Pauli-$Z$ Hermitian observable $\mathrm{diag}(1, -1)$. -/
noncomputable def pauliZMatrix : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

lemma pauliZMatrix_def : pauliZMatrix = TauCeti.pauli ![0, 0, 1] := by rfl
lemma isHermitian_pauliZMatrix : pauliZMatrix.IsHermitian := TauCeti.isHermitian_pauli ![0, 0, 1]

/-- For every single-qubit density matrix $\rho$, the Pauli-$Z$ expectation lies in $[-1, 1]$. -/
theorem re_trace_pauliZMatrix_mul_mem_Icc {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) : RCLike.re (pauliZMatrix * ρ).trace ∈ Set.Icc (-1) 1 := by
  set P₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity ![1, 0]
  have hproj : IsStarProjection P₀ :=
    ⟨Matrix.pureVecDensity_mul_self_of_norm_eq_one (by simp [Fin.sum_univ_two]),
      Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.pureVecDensity_isHermitian _)⟩
  have hbds := (Matrix.IsEffect.of_isStarProjection hproj).re_trace_mul_mem_Icc hρ
  have hZ : pauliZMatrix = (2 : ℝ) • P₀ - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZMatrix_def, TauCeti.pauli_apply, P₀, Matrix.pureVecDensity_apply]
    norm_num
  have htr : RCLike.re (pauliZMatrix * ρ).trace = 2 * RCLike.re (P₀ * ρ).trace - 1 := by
    rw [hZ, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul,
      map_sub, RCLike.smul_re, hρ.re_trace]
  rw [htr]; exact ⟨by linarith [hbds.1], by linarith [hbds.2]⟩

/-- Single-qubit Pauli-$X$ bit-flip unitary $\sigma_x$. -/
noncomputable def pauliXMatrix : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

lemma pauliXMatrix_def : pauliXMatrix = TauCeti.pauli ![1, 0, 0] := by rfl
lemma isHermitian_pauliXMatrix : pauliXMatrix.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]

lemma pauliXMatrix_conjTranspose_mul_self : pauliXMatrixᴴ * pauliXMatrix = 1 := by
  rw [isHermitian_pauliXMatrix.eq, pauliXMatrix_def, TauCeti.pauli_mul_self,
    show (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 by simp [dotProduct, Fin.sum_univ_three],
    Complex.ofReal_one, one_smul]

/-- Single-qubit diagonal Bloch-$Z$ state
$\frac{1 + z}{2}|0\rangle\langle 0| + \frac{1 - z}{2}|1\rangle\langle 1|$. -/
noncomputable def qubitBlochZ (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + z) / 2 : ℝ) • Matrix.pureVecDensity ![1, 0] +
    ((1 - z) / 2 : ℝ) • Matrix.pureVecDensity ![0, 1]

lemma qubitBlochZ_def (z : ℝ) : qubitBlochZ z =
    ((1 + z) / 2 : ℝ) • Matrix.pureVecDensity ![1, 0] +
      ((1 - z) / 2 : ℝ) • Matrix.pureVecDensity ![0, 1] := by rfl

lemma isDensityMatrix_qubitBlochZ {z : ℝ} (hz : z ∈ Set.Icc (-1) 1) :
    (qubitBlochZ z).IsDensityMatrix :=
  Matrix.convex_setOf_isDensityMatrix
    (Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct
      (by simp [dotProduct, Fin.sum_univ_two]))
    (Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct
      (by simp [dotProduct, Fin.sum_univ_two]))
    (by linarith [hz.1]) (by linarith [hz.2]) (by ring)

@[simp] lemma trace_pauliZMatrix_mul_qubitBlochZ (z : ℝ) :
    (pauliZMatrix * qubitBlochZ z).trace = (z : ℂ) := by
  rw [qubitBlochZ_def, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_pureVecDensity,
    Matrix.trace_mul_pureVecDensity, pauliZMatrix_def, TauCeti.pauli_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul]; ring

lemma re_trace_pauliZMatrix_mul_qubitBlochZ (z : ℝ) :
    RCLike.re (pauliZMatrix * qubitBlochZ z).trace = z := by
  rw [trace_pauliZMatrix_mul_qubitBlochZ]; exact Complex.ofReal_re z

lemma pauliXMatrix_conj_qubitBlochZ (z : ℝ) :
    pauliXMatrix * qubitBlochZ z * pauliXMatrixᴴ = qubitBlochZ (-z) := by
  ext i j; rw [qubitBlochZ_def, qubitBlochZ_def, isHermitian_pauliXMatrix.eq, pauliXMatrix_def,
    TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail,
      Matrix.pureVecDensity_apply, Fin.sum_univ_two, Complex.real_smul]; ring

/-- Unitary bit-flip channel acting by Pauli-$X$ conjugation on the first $d$ qubits while leaving
the $(d + 1)$-th qubit untouched. -/
noncomputable def pauliXFlipFirst (d : ℕ)
    (σ : Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ) : Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.snoc (fun i : Fin d ↦ pauliXMatrix * σ (Fin.castSucc i) * pauliXMatrixᴴ) (σ (Fin.last d))

@[simp, grind =] lemma pauliXFlipFirst_apply (d : ℕ)
    (σ : Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliXFlipFirst d σ =
      Fin.snoc (fun i : Fin d ↦ pauliXMatrix * σ (Fin.castSucc i) * pauliXMatrixᴴ)
        (σ (Fin.last d)) := by rfl

lemma isDensityMatrix_pauliXFlipFirst {d : ℕ} {σ : Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : ∀ i, (σ i).IsDensityMatrix) (i : Fin (d + 1)) :
    (pauliXFlipFirst d σ i).IsDensityMatrix := by
  rw [pauliXFlipFirst_apply]; refine Fin.lastCases (by simp [hσ (Fin.last d)]) (fun j ↦ ?_) i
  simp only [Fin.snoc_castSucc]
  exact (hσ (Fin.castSucc j)).conj_of_conjTranspose_mul_self pauliXMatrix_conjTranspose_mul_self

lemma quantumLastLocalScore_pauliXFlipFirst (d : ℕ) (hOp : Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    quantumLastLocalScore d hOp (pauliXFlipFirst d σ) = quantumLastLocalScore d hOp σ := by
  simp [quantumLastLocalScore_apply, pauliXFlipFirst_apply]

/-- Product-qubit tuple with Bloch-$Z$ parameters `z : Fin d → ℝ` on the first $d$ qubits and
`zLast` on the $(d + 1)$-th qubit. -/
noncomputable def qubitProductTuple (d : ℕ) (z : Fin d → ℝ) (zLast : ℝ) :
    Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.snoc (fun i : Fin d ↦ qubitBlochZ (z i)) (qubitBlochZ zLast)

@[simp, grind =] lemma qubitProductTuple_apply (d : ℕ) (z : Fin d → ℝ) (zLast : ℝ) :
    qubitProductTuple d z zLast =
      Fin.snoc (fun i : Fin d ↦ qubitBlochZ (z i)) (qubitBlochZ zLast) := by rfl

lemma isDensityMatrix_qubitProductTuple {d : ℕ} {z : Fin d → ℝ} {zLast : ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1) 1) (hLast : zLast ∈ Set.Icc (-1) 1) (i : Fin (d + 1)) :
    (qubitProductTuple d z zLast i).IsDensityMatrix := by
  rw [qubitProductTuple_apply]
  exact Fin.lastCases (by simp [isDensityMatrix_qubitBlochZ hLast])
    (fun j ↦ by simp [isDensityMatrix_qubitBlochZ (hz j)]) i

lemma pauliXFlipFirst_qubitProductTuple (d : ℕ) (z : Fin d → ℝ) (zLast : ℝ) :
    pauliXFlipFirst d (qubitProductTuple d z zLast) =
      qubitProductTuple d (fun i ↦ -z i) zLast := by
  ext i; rw [pauliXFlipFirst_apply, qubitProductTuple_apply, qubitProductTuple_apply]
  exact Fin.lastCases (by simp) (fun j ↦ by simp [pauliXMatrix_conj_qubitBlochZ]) i

lemma quantumLocalAvgScore_qubitProductTuple (d : ℕ) (z : Fin d → ℝ) (zLast : ℝ) :
    quantumLocalAvgScore d pauliZMatrix (qubitProductTuple d z zLast) =
      (d : ℝ)⁻¹ * ∑ i : Fin d, z i := by
  simp [quantumLocalAvgScore_apply, qubitProductTuple_apply]

lemma quantumLastLocalScore_qubitProductTuple (d : ℕ) (z : Fin d → ℝ) (zLast : ℝ) :
    quantumLastLocalScore d pauliZMatrix (qubitProductTuple d z zLast) = zLast := by
  simp [quantumLastLocalScore_apply, qubitProductTuple_apply]

private noncomputable def qubitIIDWeight (d : ℕ) (p q : ℝ)
    (ω : Bool × Bool × (Fin d → Bool)) : ℝ :=
  (1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) *
    ∏ i : Fin d, (if ω.2.2 i == ω.1 then q else 1 - q)

private lemma qubitIIDWeight_nonneg {d : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (ω : Bool × Bool × (Fin d → Bool)) :
    0 ≤ qubitIIDWeight d p q ω := by
  have hp' : 0 ≤ if ω.2.1 == ω.1 then p else 1 - p := by split_ifs <;> linarith [hp.1, hp.2]
  have hq' : ∀ i : Fin d, 0 ≤ if ω.2.2 i == ω.1 then q else 1 - q := fun i ↦ by
    split_ifs <;> linarith [hq.1, hq.2]
  exact mul_nonneg (mul_nonneg (by positivity) hp') (Finset.prod_nonneg fun i _ ↦ hq' i)

private lemma sum_prod_cond_bool (c : Bool) (q : ℝ) (d : ℕ) :
    ∑ b : Fin d → Bool, (∏ i : Fin d, (if b i == c then q else 1 - q)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin d) (bi : Bool) ↦ if bi == c then q else 1 - q)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  cases c <;> simp

private lemma sum_qubitIIDWeight (d : ℕ) (p q : ℝ) :
    ∑ ω : Bool × Bool × (Fin d → Bool), qubitIIDWeight d p q ω = 1 := by
  simp only [qubitIIDWeight, Fintype.sum_prod_type]
  have hinner (c bLast : Bool) :
      ∑ b : Fin d → Bool, (1 / 2) * (if bLast == c then p else 1 - p) *
          ∏ i : Fin d, (if b i == c then q else 1 - q) =
        (1 / 2) * (if bLast == c then p else 1 - p) := by
    rw [← Finset.mul_sum, sum_prod_cond_bool, mul_one]
  simp_rw [hinner]
  simp
  ring

/-- Conditional-i.i.d. discrete probability mass function on `Bool × Bool × (Fin d → Bool)` with
uniform binary label `c`, last-qubit alignment probability `p`, and $d$ conditionally independent
coordinates each matching `c` with probability `q`. -/
noncomputable def qubitIIDSamplePMF (d : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) : PMF (Bool × Bool × (Fin d → Bool)) :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal ((1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) *
      ∏ i : Fin d, (if ω.2.2 i == ω.1 then q else 1 - q)))
    (by
      change ∑ ω : Bool × Bool × (Fin d → Bool), ENNReal.ofReal (qubitIIDWeight d p q ω) = 1
      rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ qubitIIDWeight_nonneg hp hq ω,
        sum_qubitIIDWeight, ENNReal.ofReal_one])

@[simp] lemma qubitIIDSamplePMF_apply (d : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (ω : Bool × Bool × (Fin d → Bool)) :
    qubitIIDSamplePMF d hp hq ω =
      ENNReal.ofReal ((1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) *
        ∏ i : Fin d, (if ω.2.2 i == ω.1 then q else 1 - q)) :=
  PMF.ofFintype_apply _ _

/-- Conditional-i.i.d. $(d + 1)$-qubit product-state distribution on
`Bool × (Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ)`: `c` is uniform binary, the last qubit aligns
with `c` with probability `p`, and the first $d$ qubits are conditionally i.i.d. Bloch-$Z$ states
with polarizations `signReal (b i) * η` matching `c` with probability `q`. -/
noncomputable def qubitIIDProductMeasure (d : ℕ) (p q η : ℝ) :
    Measure (Bool × (Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ)) :=
  ∑ ω : Bool × Bool × (Fin d → Bool),
    ENNReal.ofReal ((1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) *
        ∏ i : Fin d, (if ω.2.2 i == ω.1 then q else 1 - q)) •
      Measure.dirac (ω.1,
        qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η) (signReal ω.2.1))

lemma qubitIIDProductMeasure_def (d : ℕ) (p q η : ℝ) :
    qubitIIDProductMeasure d p q η =
      ∑ ω : Bool × Bool × (Fin d → Bool),
        ENNReal.ofReal ((1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) *
            ∏ i : Fin d, (if ω.2.2 i == ω.1 then q else 1 - q)) •
          Measure.dirac (ω.1,
            qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η) (signReal ω.2.1)) := by rfl

/-- `qubitIIDProductMeasure` coincides with the pushforward of `qubitIIDSamplePMF.toMeasure` under
the product-state embedding. -/
theorem qubitIIDProductMeasure_eq_map_pmf (d : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (η : ℝ) :
    qubitIIDProductMeasure d p q η =
      (qubitIIDSamplePMF d hp hq).toMeasure.map (fun ω : Bool × Bool × (Fin d → Bool) ↦
        (ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η) (signReal ω.2.1))) := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  rw [qubitIIDProductMeasure_def, finset_sum_measure_apply,
    Measure.map_apply Measurable.of_discrete hs,
    PMF.toMeasure_apply (qubitIIDSamplePMF d hp hq) MeasurableSet.of_discrete, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Set.indicator_apply,
    Pi.one_apply, qubitIIDSamplePMF_apply]
  simp

lemma isProbabilityMeasure_qubitIIDProductMeasure (d : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (η : ℝ) :
    IsProbabilityMeasure (qubitIIDProductMeasure d p q η) := by
  refine ⟨?_⟩
  rw [qubitIIDProductMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  change ∑ ω : Bool × Bool × (Fin d → Bool), ENNReal.ofReal (qubitIIDWeight d p q ω) = 1
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ qubitIIDWeight_nonneg hp hq ω,
    sum_qubitIIDWeight, ENNReal.ofReal_one]

private lemma qubitIIDProductMeasure_real_apply (d : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (η : ℝ)
    (s : Set (Bool × (Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ)))
    [∀ ω : Bool × Bool × (Fin d → Bool),
      Decidable ((ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η)
        (signReal ω.2.1)) ∈ s)] :
    (qubitIIDProductMeasure d p q η).real s =
      ∑ ω : Bool × Bool × (Fin d → Bool), qubitIIDWeight d p q ω *
        (if (ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η)
          (signReal ω.2.1)) ∈ s then 1 else 0) := by
  have hfin (ω : Bool × Bool × (Fin d → Bool)) :
      (ENNReal.ofReal (qubitIIDWeight d p q ω) •
        Measure.dirac (ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η)
          (signReal ω.2.1))) s ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_def, qubitIIDProductMeasure_def, finset_sum_measure_apply]
  change (∑ ω : Bool × Bool × (Fin d → Bool),
    (ENNReal.ofReal (qubitIIDWeight d p q ω) •
      Measure.dirac (ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η)
        (signReal ω.2.1))) s).toReal = _
  rw [ENNReal.toReal_sum fun ω _ ↦ hfin ω]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Pi.one_apply,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (qubitIIDWeight_nonneg hp hq ω)]
  split_ifs <;> simp

private lemma qubitIIDProductMeasure_one_sub_real (d : ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (η : ℝ)
    (s : Set (Bool × (Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ))) :
    1 - (qubitIIDProductMeasure d p q η).real s = (qubitIIDProductMeasure d p q η).real sᶜ := by
  classical
  rw [qubitIIDProductMeasure_real_apply d hp hq η s,
    qubitIIDProductMeasure_real_apply d hp hq η sᶜ]
  conv_lhs => lhs; rw [← sum_qubitIIDWeight d p q]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Set.mem_compl_iff]
  split_ifs <;> ring

/-- Clean accuracy $A_2 = p$ of the last-qubit Pauli-$Z$ classifier on `qubitIIDProductMeasure`. -/
theorem qubitIIDProduct_accuracy_last (d : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (η : ℝ) :
    accuracy (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix ω.2)) Prod.fst = p := by
  classical
  rw [accuracy_def, qubitIIDProductMeasure_real_apply d hp hq η]
  simp only [Set.mem_ofPred_eq, quantumLastLocalScore_qubitProductTuple, signLabel_signReal,
    qubitIIDWeight, Fintype.sum_prod_type]
  have hinner (c bLast : Bool) :
      ∑ b : Fin d → Bool, (1 / 2) * (if bLast == c then p else 1 - p) *
          (∏ i : Fin d, (if b i == c then q else 1 - q)) * (if bLast = c then 1 else 0) =
        (1 / 2) * (if bLast == c then p else 1 - p) * (if bLast = c then 1 else 0) := by
    have hrew (b : Fin d → Bool) :
        (1 / 2) * (if bLast == c then p else 1 - p) *
            (∏ i : Fin d, (if b i == c then q else 1 - q)) * (if bLast = c then 1 else 0) =
          ((1 / 2) * (if bLast == c then p else 1 - p) * (if bLast = c then 1 else 0)) *
            (∏ i : Fin d, (if b i == c then q else 1 - q)) := by ring
    simp_rw [hrew, ← Finset.mul_sum, sum_prod_cond_bool, mul_one]
  simp only [hinner, Fintype.sum_bool, Bool.true_beq, Bool.false_beq, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  ring

/-- Prediction-change robustness $A^*_2 = 1$ of the last-qubit classifier under `pauliXFlipFirst`.
-/
theorem qubitIIDProduct_pcRobustness_last (d : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (η : ℝ) :
    pcRobustness (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
      (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix ω.2)) = 1 := by
  have _ := isProbabilityMeasure_qubitIIDProductMeasure d hp hq η
  rw [pcRobustness_def]; simp [measureReal_def]

/-- Corrupted-instance robustness accuracy $\tilde{A}_2 = p$ of the last-qubit classifier under
`pauliXFlipFirst`. -/
theorem qubitIIDProduct_ciRobustAccuracy_last (d : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (η : ℝ) :
    ciRobustAccuracy (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
      Prod.fst = p := by
  simp only [ciRobustAccuracy_def, quantumLastLocalScore_pauliXFlipFirst, ← accuracy_def]
  exact qubitIIDProduct_accuracy_last d hp hq η

private def qubitIIDCentered (q : ℝ) (c bi : Bool) : ℝ :=
  signReal bi - signReal c * (2 * q - 1)

private lemma sum_bool_qubitIIDCentered_eq_zero (c : Bool) (q : ℝ) :
    ∑ bi : Bool, (if bi == c then q else 1 - q) * qubitIIDCentered q c bi = 0 := by
  cases c <;> simp [qubitIIDCentered] <;> ring

private lemma sum_bool_qubitIIDCentered_sq (c : Bool) (q : ℝ) :
    ∑ bi : Bool, (if bi == c then q else 1 - q) * (qubitIIDCentered q c bi) ^ 2 =
      4 * q * (1 - q) := by
  cases c <;> simp [qubitIIDCentered] <;> ring

private lemma sum_prod_cond_bool_mul_sq {d : ℕ} (c : Bool) (q : ℝ) (i : Fin d) :
    ∑ b : Fin d → Bool, (∏ k : Fin d, (if b k == c then q else 1 - q)) *
        (qubitIIDCentered q c (b i)) ^ 2 = 4 * q * (1 - q) := by
  have hrew (b : Fin d → Bool) :
      (∏ k : Fin d, (if b k == c then q else 1 - q)) * (qubitIIDCentered q c (b i)) ^ 2 =
        ∏ k : Fin d, ((if b k == c then q else 1 - q) *
          (if k = i then (qubitIIDCentered q c (b k)) ^ 2 else 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [Finset.mem_univ]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun k bk ↦ (if bk == c then q else 1 - q) *
    (if k = i then (qubitIIDCentered q c bk) ^ 2 else 1))]
  have hterm (k : Fin d) :
      ∑ bk : Bool, (if bk == c then q else 1 - q) *
          (if k = i then (qubitIIDCentered q c bk) ^ 2 else 1) =
        if k = i then 4 * q * (1 - q) else 1 := by
    by_cases hk : k = i
    · simp only [hk, ↓reduceIte]
      exact sum_bool_qubitIIDCentered_sq c q
    · simp only [hk, ↓reduceIte, mul_one]
      cases c <;> simp
  simp_rw [hterm]
  simp

private lemma sum_prod_cond_bool_mul_offDiag {d : ℕ} (c : Bool) (q : ℝ) {i j : Fin d}
    (hij : i ≠ j) :
    ∑ b : Fin d → Bool, (∏ k : Fin d, (if b k == c then q else 1 - q)) *
        (qubitIIDCentered q c (b i) * qubitIIDCentered q c (b j)) = 0 := by
  have hrew (b : Fin d → Bool) :
      (∏ k : Fin d, (if b k == c then q else 1 - q)) *
          (qubitIIDCentered q c (b i) * qubitIIDCentered q c (b j)) =
        ∏ k : Fin d, ((if b k == c then q else 1 - q) *
          (if k = i then qubitIIDCentered q c (b k)
           else if k = j then qubitIIDCentered q c (b k) else 1)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [hij.symm, ↓reduceIte]
    have h1 : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then qubitIIDCentered q c (b k)
         else if k = j then qubitIIDCentered q c (b k) else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      simp [hk.2, hk.1]
    rw [h1, mul_one]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun k bk ↦ (if bk == c then q else 1 - q) *
    (if k = i then qubitIIDCentered q c bk
     else if k = j then qubitIIDCentered q c bk else 1))]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]
  exact sum_bool_qubitIIDCentered_eq_zero c q

private lemma sum_qubitIIDWeight_mul_centered_sq (d : ℕ) (p q : ℝ) :
    ∑ ω : Bool × Bool × (Fin d → Bool),
      qubitIIDWeight d p q ω * (∑ i : Fin d, qubitIIDCentered q ω.1 (ω.2.2 i)) ^ 2 =
        (d : ℝ) * (4 * q * (1 - q)) := by
  have hexp : ∀ ω : Bool × Bool × (Fin d → Bool),
      qubitIIDWeight d p q ω * (∑ i : Fin d, qubitIIDCentered q ω.1 (ω.2.2 i)) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          qubitIIDWeight d p q ω *
            (qubitIIDCentered q ω.1 (ω.2.2 i) * qubitIIDCentered q ω.1 (ω.2.2 j)) := by
    intro ω
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin d,
      (∑ ω : Bool × Bool × (Fin d → Bool), ∑ j : Fin d,
          qubitIIDWeight d p q ω *
            (qubitIIDCentered q ω.1 (ω.2.2 i) * qubitIIDCentered q ω.1 (ω.2.2 j))) =
        ∑ j : Fin d, ∑ ω : Bool × Bool × (Fin d → Bool),
          qubitIIDWeight d p q ω *
            (qubitIIDCentered q ω.1 (ω.2.2 i) * qubitIIDCentered q ω.1 (ω.2.2 j)) :=
    fun i ↦ Finset.sum_comm
  simp_rw [hswap]
  have hcov (i j : Fin d) :
      (∑ ω : Bool × Bool × (Fin d → Bool),
          qubitIIDWeight d p q ω *
            (qubitIIDCentered q ω.1 (ω.2.2 i) * qubitIIDCentered q ω.1 (ω.2.2 j))) =
        if i = j then 4 * q * (1 - q) else 0 := by
    simp only [qubitIIDWeight, Fintype.sum_prod_type]
    have hfac (c bLast : Bool) :
        ∑ b : Fin d → Bool,
            ((1 / 2) * (if bLast == c then p else 1 - p) *
              ∏ k : Fin d, (if b k == c then q else 1 - q)) *
              (qubitIIDCentered q c (b i) * qubitIIDCentered q c (b j)) =
          ((1 / 2) * (if bLast == c then p else 1 - p)) *
            ∑ b : Fin d → Bool, (∏ k : Fin d, (if b k == c then q else 1 - q)) *
              (qubitIIDCentered q c (b i) * qubitIIDCentered q c (b j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hfac]
    by_cases hij : i = j
    · subst hij
      have hdiag (c : Bool) :
          ∑ b : Fin d → Bool, (∏ k : Fin d, (if b k == c then q else 1 - q)) *
              (qubitIIDCentered q c (b i) * qubitIIDCentered q c (b i)) =
            4 * q * (1 - q) := by
        simp_rw [← sq]
        exact sum_prod_cond_bool_mul_sq c q i
      simp_rw [hdiag]
      simp
      ring
    · have hoff (c : Bool) :
          ∑ b : Fin d → Bool, (∏ k : Fin d, (if b k == c then q else 1 - q)) *
              (qubitIIDCentered q c (b i) * qubitIIDCentered q c (b j)) = 0 :=
        sum_prod_cond_bool_mul_offDiag c q hij
      simp_rw [hoff]
      simp [hij]
  simp_rw [hcov]
  simp

private lemma qubitIIDProduct_prob_le_of_centered_bound {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo (1 / 2) 1) (η : ℝ)
    (E : Set (Bool × (Fin (d + 1) → Matrix (Fin 2) (Fin 2) ℂ)))
    (hbound : ∀ ω : Bool × Bool × (Fin d → Bool),
      (ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η) (signReal ω.2.1)) ∈ E →
        ((d : ℝ) * (2 * q - 1)) ^ 2 ≤ (∑ i : Fin d, qubitIIDCentered q ω.1 (ω.2.2 i)) ^ 2) :
    (qubitIIDProductMeasure d p q η).real E ≤ (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2) := by
  classical
  have hqIcc : q ∈ Set.Icc 0 1 := ⟨by linarith [hq.1], hq.2.le⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < 2 * q - 1 := by linarith [hq.1]
  have hc0_pos : 0 < ((d : ℝ) * (2 * q - 1)) ^ 2 := sq_pos_of_pos (mul_pos hd_pos hq_pos)
  have hle : ((d : ℝ) * (2 * q - 1)) ^ 2 * (qubitIIDProductMeasure d p q η).real E ≤
      (d : ℝ) * (4 * q * (1 - q)) := by
    rw [qubitIIDProductMeasure_real_apply d hp hqIcc η E, Finset.mul_sum,
      ← sum_qubitIIDWeight_mul_centered_sq d p q]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hw : 0 ≤ qubitIIDWeight d p q ω := qubitIIDWeight_nonneg hp hqIcc ω
    have hmul : ((d : ℝ) * (2 * q - 1)) ^ 2 * (qubitIIDWeight d p q ω *
        (if (ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η) (signReal ω.2.1)) ∈ E
          then (1 : ℝ) else 0)) =
        qubitIIDWeight d p q ω *
          (if (ω.1, qubitProductTuple d (fun i ↦ signReal (ω.2.2 i) * η) (signReal ω.2.1)) ∈ E
            then ((d : ℝ) * (2 * q - 1)) ^ 2 else 0) := by
      split_ifs <;> ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ hw
    split_ifs with hmem
    · exact hbound ω hmem
    · exact sq_nonneg _
  have hdiv : (qubitIIDProductMeasure d p q η).real E ≤
      ((d : ℝ) * (4 * q * (1 - q))) / ((d : ℝ) * (2 * q - 1)) ^ 2 := by
    rw [le_div_iff₀ hc0_pos, mul_comm]; exact hle
  exact hdiv.trans_eq (by have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp [hd_ne])

private lemma sum_qubitIIDCentered_eq (d : ℕ) (q : ℝ) (c : Bool) (b : Fin d → Bool) :
    ∑ i : Fin d, qubitIIDCentered q c (b i) =
      (∑ i : Fin d, signReal (b i)) - (d : ℝ) * (signReal c * (2 * q - 1)) := by
  simp [qubitIIDCentered, Finset.sum_sub_distrib]

/-- Chebyshev concentration bound on the misclassification probability $1 - A_1$ of the $d$-qubit
local average Pauli-$Z$ classifier under `qubitIIDProductMeasure`. -/
theorem qubitIIDProduct_error_avg_le {d : ℕ} (hd : 1 ≤ d) {p q η : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo (1 / 2) 1) (hη : 0 < η) :
    1 - accuracy (qubitIIDProductMeasure d p q η)
        (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix ω.2)) Prod.fst ≤
      (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2) := by
  have hqIcc : q ∈ Set.Icc 0 1 := ⟨by linarith [hq.1], hq.2.le⟩
  rw [accuracy_def, qubitIIDProductMeasure_one_sub_real d hp hqIcc η]
  refine qubitIIDProduct_prob_le_of_centered_bound hd hp hq η _ fun ω hmem ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, quantumLocalAvgScore_qubitProductTuple,
    ← Finset.sum_mul, sum_qubitIIDCentered_eq] at hmem ⊢
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hq_pos : 0 < 2 * q - 1 := by linarith [hq.1]
  have hdq_pos : 0 < (d : ℝ) * (2 * q - 1) := mul_pos hd_pos hq_pos
  cases hc : ω.1
  · rw [hc] at hmem
    have hpos : 0 < (d : ℝ)⁻¹ * ((∑ i : Fin d, signReal (ω.2.2 i)) * η) := by
      simpa [signLabel_eq_true_iff] using hmem
    have hsum : 0 < ∑ i : Fin d, signReal (ω.2.2 i) := by
      by_contra hle; rw [not_lt] at hle
      have := mul_nonpos_of_nonneg_of_nonpos hdinv_pos.le (mul_nonpos_of_nonpos_of_nonneg hle hη.le)
      linarith
    simp only [signReal_false]; nlinarith
  · rw [hc] at hmem
    have hle : (d : ℝ)⁻¹ * ((∑ i : Fin d, signReal (ω.2.2 i)) * η) ≤ 0 := by
      simpa [signLabel_eq_false_iff] using hmem
    have hsum : ∑ i : Fin d, signReal (ω.2.2 i) ≤ 0 := by
      by_contra hlt; rw [not_le] at hlt
      have := mul_pos hdinv_pos (mul_pos hlt hη)
      linarith
    simp only [signReal_true, one_mul]; nlinarith

/-- Chebyshev concentration bound on the corrupted-instance robust accuracy $\tilde{A}_1$ of the
$d$-qubit local average Pauli-$Z$ classifier under `pauliXFlipFirst`. -/
theorem qubitIIDProduct_ciRobustAccuracy_avg_le {d : ℕ} (hd : 1 ≤ d) {p q η : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo (1 / 2) 1) (hη : 0 < η) :
    ciRobustAccuracy (qubitIIDProductMeasure d p q η)
        (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
        Prod.fst ≤
      (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2) := by
  rw [ciRobustAccuracy_def]
  refine qubitIIDProduct_prob_le_of_centered_bound hd hp hq η _ fun ω hmem ↦ ?_
  simp only [Set.mem_ofPred_eq, pauliXFlipFirst_qubitProductTuple,
    quantumLocalAvgScore_qubitProductTuple, Finset.sum_neg_distrib, ← Finset.sum_mul,
    sum_qubitIIDCentered_eq] at hmem ⊢
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hq_pos : 0 < 2 * q - 1 := by linarith [hq.1]
  have hdq_pos : 0 < (d : ℝ) * (2 * q - 1) := mul_pos hd_pos hq_pos
  cases hc : ω.1
  · rw [hc] at hmem
    have hle : (d : ℝ)⁻¹ * -((∑ i : Fin d, signReal (ω.2.2 i)) * η) ≤ 0 :=
      signLabel_eq_false_iff.mp hmem
    have hsum : 0 ≤ ∑ i : Fin d, signReal (ω.2.2 i) := by
      by_contra hlt; rw [not_le] at hlt
      have := mul_pos hdinv_pos (neg_pos.mpr (mul_neg_of_neg_of_pos hlt hη))
      linarith
    simp only [signReal_false]; nlinarith
  · rw [hc] at hmem
    have hpos : 0 < (d : ℝ)⁻¹ * -((∑ i : Fin d, signReal (ω.2.2 i)) * η) :=
      signLabel_eq_true_iff.mp hmem
    have hsum : ∑ i : Fin d, signReal (ω.2.2 i) < 0 := by
      by_contra hle; rw [not_lt] at hle
      have := mul_nonpos_of_nonneg_of_nonpos hdinv_pos.le (neg_nonpos.mpr (mul_nonneg hle hη.le))
      linarith
    simp only [signReal_true, one_mul]; nlinarith

/-- Chebyshev concentration bound on the prediction-change robustness $A^*_1$ of the $d$-qubit
local average Pauli-$Z$ classifier under `pauliXFlipFirst`. -/
theorem qubitIIDProduct_pcRobustness_avg_le {d : ℕ} (hd : 1 ≤ d) {p q η : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo (1 / 2) 1) (hη : 0 < η) :
    pcRobustness (qubitIIDProductMeasure d p q η)
        (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
        (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix ω.2)) ≤
      (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2) := by
  rw [pcRobustness_def]
  refine qubitIIDProduct_prob_le_of_centered_bound hd hp hq η _ fun ω hmem ↦ ?_
  simp only [Set.mem_ofPred_eq, pauliXFlipFirst_qubitProductTuple,
    quantumLocalAvgScore_qubitProductTuple, Finset.sum_neg_distrib, ← Finset.sum_mul, mul_neg,
    sum_qubitIIDCentered_eq] at hmem ⊢
  set s : ℝ := (d : ℝ)⁻¹ * ((∑ i : Fin d, signReal (ω.2.2 i)) * η)
  have hs0 : s = 0 := by
    rcases lt_trichotomy s 0 with hlt | heq | hgt
    · have h1 : signLabel (-s) = true := signLabel_eq_true_iff.mpr (neg_pos.mpr hlt)
      have h2 : signLabel s = false := signLabel_eq_false_iff.mpr hlt.le
      rw [h1, h2] at hmem; exact absurd hmem (by decide)
    · exact heq
    · have h1 : signLabel (-s) = false := signLabel_eq_false_iff.mpr (by linarith)
      have h2 : signLabel s = true := signLabel_eq_true_iff.mpr hgt
      rw [h1, h2] at hmem; exact absurd hmem (by decide)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ i : Fin d, signReal (ω.2.2 i) = 0 := by
    have hmul : (d : ℝ)⁻¹ * ((∑ i : Fin d, signReal (ω.2.2 i)) * η) = 0 := hs0
    rcases mul_eq_zero.mp hmul with hinv | hprod
    · exact absurd hinv (inv_ne_zero hd_pos.ne')
    · exact (mul_eq_zero.mp hprod).resolve_right hη.ne'
  rw [hsum, zero_sub]
  refine le_of_eq ?_
  cases ω.1
  · simp; ring
  · simp

private lemma tendsto_qubitIIDProduct_chebyshev_bound_zero (q : ℝ) :
    Tendsto (fun d : ℕ ↦ (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ ↦ ((4 * q * (1 - q)) / (2 * q - 1) ^ 2) * (d : ℝ)⁻¹)
      atTop (𝓝 (((4 * q * (1 - q)) / (2 * q - 1) ^ 2) * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hlim
  exact hlim.congr fun d ↦ by simp only [div_eq_mul_inv, mul_inv]; ring

/-- As $d \to \infty$, the clean accuracy $A_1$ of the $d$-qubit local average Pauli-$Z$ classifier
under `qubitIIDProductMeasure` converges to $1$. -/
theorem tendsto_qubitIIDProduct_accuracy_avg {p q η : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo (1 / 2) 1) (hη : 0 < η) :
    Tendsto (fun d : ℕ ↦ accuracy (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix ω.2)) Prod.fst) atTop (𝓝 1) := by
  have hqIcc : q ∈ Set.Icc 0 1 := ⟨by linarith [hq.1], hq.2.le⟩
  have hlo : Tendsto (fun d : ℕ ↦ 1 - (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_qubitIIDProduct_chebyshev_bound_zero q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    linarith [qubitIIDProduct_error_avg_le hd hp hq hη]
  · refine Filter.Eventually.of_forall fun d ↦ ?_
    have _ := isProbabilityMeasure_qubitIIDProductMeasure d hp hqIcc η
    exact (accuracy_mem_Icc _ _ _).2

/-- As $d \to \infty$, the corrupted-instance robust accuracy $\tilde{A}_1$ of the $d$-qubit local
average Pauli-$Z$ classifier under `pauliXFlipFirst` converges to $0$. -/
theorem tendsto_qubitIIDProduct_ciRobustAccuracy_avg {p q η : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo (1 / 2) 1) (hη : 0 < η) :
    Tendsto (fun d : ℕ ↦ ciRobustAccuracy (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix (pauliXFlipFirst d ω.2))) Prod.fst)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_qubitIIDProduct_chebyshev_bound_zero q) ?_ ?_
  · refine Filter.Eventually.of_forall fun d ↦ ?_
    rw [ciRobustAccuracy_def]
    exact measureReal_nonneg
  · exact Filter.eventually_atTop.mpr
      ⟨1, fun d hd ↦ qubitIIDProduct_ciRobustAccuracy_avg_le hd hp hq hη⟩

/-- Every product state in the support of `qubitIIDProductMeasure` for $\eta \in (0, 1]$ consists
of valid single-qubit density matrices with Pauli-$Z$ expectations in $[-1, 1]$. -/
theorem isDensityMatrix_qubitIIDProduct_support (d : ℕ) {η : ℝ} (hη : η ∈ Set.Ioc 0 1)
    (bLast : Bool) (b : Fin d → Bool) (i : Fin (d + 1)) :
    (qubitProductTuple d (fun j ↦ signReal (b j) * η) (signReal bLast) i).IsDensityMatrix ∧
      RCLike.re (pauliZMatrix *
        qubitProductTuple d (fun j ↦ signReal (b j) * η) (signReal bLast) i).trace ∈
          Set.Icc (-1) 1 := by
  have hz : ∀ j : Fin d, signReal (b j) * η ∈ Set.Icc (-1) 1 := fun j ↦ by
    cases b j <;> simp only [signReal_true, signReal_false, one_mul, neg_one_mul, Set.mem_Icc] <;>
      exact ⟨by linarith [hη.1, hη.2], by linarith [hη.1, hη.2]⟩
  have hLast : signReal bLast ∈ Set.Icc (-1) 1 := by cases bLast <;> simp
  have hdm := isDensityMatrix_qubitProductTuple hz hLast i
  exact ⟨hdm, re_trace_pauliZMatrix_mul_mem_Icc hdm⟩

/-- Explicit non-asymptotic trade-off threshold for `qubitIIDProductMeasure`: whenever
$\frac{4 q (1 - q)}{d (2 q - 1)^2} < \min(1 - p, p)$, all support states are valid qubit density
matrices with expectations in $[-1, 1]$ and $A_1 > p = A_2$ while $\tilde{A}_1 < p = \tilde{A}_2$.
-/
theorem qubitIIDProduct_hasAccuracyRobustnessTradeoff {d : ℕ} (hd : 1 ≤ d) {p q η : ℝ}
    (hp : p ∈ Set.Ioo (1 / 2) 1) (hq : q ∈ Set.Ioo (1 / 2) 1) (hη : η ∈ Set.Ioc 0 1)
    (hbound : (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2) < min (1 - p) p) :
    (∀ bLast : Bool, ∀ b : Fin d → Bool, ∀ i : Fin (d + 1),
      (qubitProductTuple d (fun j ↦ signReal (b j) * η) (signReal bLast) i).IsDensityMatrix ∧
        RCLike.re (pauliZMatrix *
          qubitProductTuple d (fun j ↦ signReal (b j) * η) (signReal bLast) i).trace ∈
            Set.Icc (-1) 1) ∧
    HasAccuracyRobustnessTradeoff (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix ω.2))
      (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
      (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix ω.2))
      (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
      Prod.fst := by
  have hpIcc : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], le_of_lt hp.2⟩
  have hqIcc : q ∈ Set.Icc 0 1 := ⟨by linarith [hq.1], le_of_lt hq.2⟩
  refine ⟨fun bLast b i ↦ isDensityMatrix_qubitIIDProduct_support d hη bLast b i, ?_⟩
  have herr := qubitIIDProduct_error_avg_le hd hpIcc hq hη.1
  have hci := qubitIIDProduct_ciRobustAccuracy_avg_le hd hpIcc hq hη.1
  have hlt1 : (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2) < 1 - p :=
    lt_of_lt_of_le hbound (min_le_left _ _)
  have hlt2 : (4 * q * (1 - q)) / ((d : ℝ) * (2 * q - 1) ^ 2) < p :=
    lt_of_lt_of_le hbound (min_le_right _ _)
  rw [hasAccuracyRobustnessTradeoff_iff,
    qubitIIDProduct_accuracy_last d hpIcc hqIcc η,
    qubitIIDProduct_ciRobustAccuracy_last d hpIcc hqIcc η]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic and dimension-threshold realization of Example 3 (`main.tex` L411--422): for all
$p, q \in (1/2, 1)$ (including weak single-qubit features $q \le p$) and $\eta \in (0, 1]$, every
state in the support of `qubitIIDProductMeasure d p q η` is a valid density matrix with Pauli-$Z$
expectation in $[-1, 1]$, $A_1 \to 1$ and $\tilde{A}_1 \to 0$ as $d \to \infty$, and there exists
$d_0 \ge 1$ such that `HasAccuracyRobustnessTradeoff` holds for all $d \ge d_0$. -/
theorem exists_dim_qubitIIDProduct_tradeoff {p q η : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1)
    (hq : q ∈ Set.Ioo (1 / 2) 1) (hη : η ∈ Set.Ioc 0 1) :
    (∀ d : ℕ, ∀ bLast : Bool, ∀ b : Fin d → Bool, ∀ i : Fin (d + 1),
      (qubitProductTuple d (fun j ↦ signReal (b j) * η) (signReal bLast) i).IsDensityMatrix ∧
        RCLike.re (pauliZMatrix *
          qubitProductTuple d (fun j ↦ signReal (b j) * η) (signReal bLast) i).trace ∈
            Set.Icc (-1) 1) ∧
    Tendsto (fun d : ℕ ↦ accuracy (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix ω.2)) Prod.fst) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ ↦ ciRobustAccuracy (qubitIIDProductMeasure d p q η)
      (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix (pauliXFlipFirst d ω.2))) Prod.fst)
      atTop (𝓝 0) ∧
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      HasAccuracyRobustnessTradeoff (qubitIIDProductMeasure d p q η)
        (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix ω.2))
        (fun ω ↦ signLabel (quantumLastLocalScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
        (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix ω.2))
        (fun ω ↦ signLabel (quantumLocalAvgScore d pauliZMatrix (pauliXFlipFirst d ω.2)))
        Prod.fst := by
  have hpIcc : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], le_of_lt hp.2⟩
  have hmin_pos : 0 < min (1 - p) p := lt_min (by linarith [hp.2]) (by linarith [hp.1])
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_qubitIIDProduct_chebyshev_bound_zero q)).2 (min (1 - p) p)
      hmin_pos)
  refine ⟨fun d bLast b i ↦ isDensityMatrix_qubitIIDProduct_support d hη bLast b i,
    tendsto_qubitIIDProduct_accuracy_avg hpIcc hq hη.1,
    tendsto_qubitIIDProduct_ciRobustAccuracy_avg hpIcc hq hη.1,
    max 1 N, le_max_left 1 N, fun d hd ↦ ?_⟩
  exact (qubitIIDProduct_hasAccuracyRobustnessTradeoff ((le_max_left 1 N).trans hd) hp hq hη
    (hN d ((le_max_right 1 N).trans hd))).2

/-- Discrepancy between `main.tex` L417 and L1177: every single-qubit density matrix $\rho$
satisfies $\mathrm{Re}\,\mathrm{Tr}(\sigma_z \rho) \in [-1, 1]$, whereas for every
$\eta \in \mathbb{R}$ the Gaussian distribution $\mathcal{N}(\eta, 1)$ proposed in Appendix C
(L1177) assigns strictly positive mass to $(1, \infty)$. -/
theorem counterexample_example3_gaussian_exceeds_unit_bound :
    (∀ η : ℝ, 0 < (ProbabilityTheory.gaussianReal η 1).real (Set.Ioi 1)) ∧
      (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
        ρ.IsDensityMatrix → RCLike.re (pauliZMatrix * ρ).trace ∈ Set.Icc (-1) 1) := by
  refine ⟨fun η ↦ ?_, fun _ hρ ↦ re_trace_pauliZMatrix_mul_mem_Icc hρ⟩
  have hpre : (fun x : ℝ ↦ x - 1) ⁻¹' Set.Ioi 0 = Set.Ioi 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  have hm : (ProbabilityTheory.gaussianReal η 1).real (Set.Ioi 1) =
      (ProbabilityTheory.gaussianReal (η - 1) 1).real (Set.Ioi 0) := by
    rw [measureReal_def, measureReal_def, ← hpre,
      ← Measure.map_apply (by fun_prop) measurableSet_Ioi,
      ProbabilityTheory.gaussianReal_map_sub_const]
  rw [hm, gaussianReal_real_Ioi_zero (η - 1) one_ne_zero]
  simp only [NNReal.coe_one, mul_one]
  linarith [TauCeti.Real.neg_one_lt_erf ((η - 1) / Real.sqrt 2)]

end QuantumLocalProductExample

/-! ### 2. General Multi-Observable Quantum Feature Models -/

section MultiObservableExample

/-- Quantum observable feature $f_O(\sigma) = \mathrm{Re}\,\mathrm{Tr}(O \sigma)$. -/
noncomputable def observableFeature {m : Type*} [Fintype m] (O σ : Matrix m m ℂ) : ℝ :=
  RCLike.re (O * σ).trace

@[simp, grind =] lemma observableFeature_apply {m : Type*} [Fintype m] (O σ : Matrix m m ℂ) :
    observableFeature O σ = RCLike.re (O * σ).trace := by rfl

/-- Linearly weighted multi-observable quantum score
$H(\sigma) = \sum_{i=0}^d \alpha_i \, \mathrm{Re}\,\mathrm{Tr}(\mathcal{O}_i \sigma)$. -/
noncomputable def weightedObservableScore {m : Type*} [Fintype m] {d : ℕ}
    (O : Fin (d + 1) → Matrix m m ℂ) (α : Fin (d + 1) → ℝ) (σ : Matrix m m ℂ) : ℝ :=
  ∑ i : Fin (d + 1), α i * observableFeature (O i) σ

@[simp, grind =] lemma weightedObservableScore_apply {m : Type*} [Fintype m] {d : ℕ}
    (O : Fin (d + 1) → Matrix m m ℂ) (α : Fin (d + 1) → ℝ) (σ : Matrix m m ℂ) :
    weightedObservableScore O α σ = ∑ i : Fin (d + 1), α i * observableFeature (O i) σ := by rfl

lemma weightedObservableScore_single_zero {m : Type*} [Fintype m] {d : ℕ}
    (O : Fin (d + 1) → Matrix m m ℂ) (σ : Matrix m m ℂ) :
    weightedObservableScore O (Pi.single 0 1) σ = observableFeature (O 0) σ := by
  rw [weightedObservableScore_apply, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ 0) h

section GeneralMultiObservable

variable {X₁ X₂ m : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [Fintype m]
  (μ₁Pos μ₁Neg : Measure X₁) (DPos DNeg : Measure X₂)
  [IsProbabilityMeasure μ₁Pos] [IsProbabilityMeasure μ₁Neg]
  [IsProbabilityMeasure DPos] [IsProbabilityMeasure DNeg]

/-- Baseline accuracy $A_1 = p$ when $H_1(\sigma) = f_1(\sigma)$ depends only on $x_1$. -/
theorem multiObservable_accuracy_baseline {d : ℕ} (O : Fin (d + 1) → Matrix m m ℂ)
    (stateOf : X₁ × X₂ → Matrix m m ℂ) {f₁ : X₁ → ℝ} (hf₁ : Measurable f₁)
    (hinv : ∀ x₁ y, observableFeature (O 0) (stateOf (x₁, y)) = f₁ x₁) {p : ℝ}
    (hpPos : μ₁Pos.real {x₁ | signLabel (f₁ x₁) = true} = p)
    (hpNeg : μ₁Neg.real {x₁ | signLabel (f₁ x₁) = false} = p) :
    accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω)))) Prod.fst = p := by
  rw [show (fun ω : Bool × X₁ × X₂ × X₂ ↦
      signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω)))) =
      fun ω ↦ signLabel (f₁ (cleanSwapState ω).1) by ext ω; rw [cleanSwapState_apply, hinv]]
  exact featureSwap_accuracy_invariant μ₁Pos μ₁Neg DPos DNeg (measurable_signLabel.comp hf₁)
    hpPos hpNeg

/-- Baseline robustness accuracy $\tilde{A}_1 = p$ under $D_+ \leftrightarrow D_-$ swap. -/
theorem multiObservable_ciRobustAccuracy_baseline {d : ℕ} (O : Fin (d + 1) → Matrix m m ℂ)
    (stateOf : X₁ × X₂ → Matrix m m ℂ) {f₁ : X₁ → ℝ} (hf₁ : Measurable f₁)
    (hinv : ∀ x₁ y, observableFeature (O 0) (stateOf (x₁, y)) = f₁ x₁) {p : ℝ}
    (hpPos : μ₁Pos.real {x₁ | signLabel (f₁ x₁) = true} = p)
    (hpNeg : μ₁Neg.real {x₁ | signLabel (f₁ x₁) = false} = p) :
    ciRobustAccuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (pertSwapState ω)))) Prod.fst = p := by
  rw [show (fun ω : Bool × X₁ × X₂ × X₂ ↦
      signLabel (observableFeature (O 0) (stateOf (pertSwapState ω)))) =
      fun ω ↦ signLabel (f₁ (pertSwapState ω).1) by ext ω; rw [pertSwapState_apply, hinv]]
  exact featureSwap_ciRobustAccuracy_invariant μ₁Pos μ₁Neg DPos DNeg
    (measurable_signLabel.comp hf₁) hpPos hpNeg

/-- Clean accuracy $A_2 = 1 - \frac{1}{2} p a_2 - \frac{1}{2}(1 - p) b_2$ of
$H_2(\sigma) = \sum_i \alpha_i f_i(\sigma)$ in terms of conditional probabilities
`featureCondProb`. -/
theorem multiObservable_accuracy_weighted {d : ℕ} (O : Fin (d + 1) → Matrix m m ℂ)
    (α : Fin (d + 1) → ℝ) (stateOf : X₁ × X₂ → Matrix m m ℂ)
    (hmeas : Measurable (fun xy : X₁ × X₂ ↦ signLabel (weightedObservableScore O α (stateOf xy))))
    {f₁ : X₁ → ℝ} (hf₁ : Measurable f₁) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpPos : μ₁Pos.real {x₁ | signLabel (f₁ x₁) = true} = p)
    (hpNeg : μ₁Neg.real {x₁ | signLabel (f₁ x₁) = false} = p)
    (hcondNeg : ∀ b,
      featureCondProb μ₁Pos DNeg
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b =
      featureCondProb μ₁Neg DNeg
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b) :
    let fJoint := fun xy : X₁ × X₂ ↦ signLabel (weightedObservableScore O α (stateOf xy))
    let gBase := fun x₁ : X₁ ↦ signLabel (f₁ x₁)
    let p₂_pp := featureCondProb μ₁Pos DPos fJoint gBase true
    let p₂_mp := featureCondProb μ₁Pos DPos fJoint gBase false
    let p₂_pm := featureCondProb μ₁Pos DNeg fJoint gBase true
    let p₂_mm := featureCondProb μ₁Pos DNeg fJoint gBase false
    accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (cleanSwapState ω)))) Prod.fst =
      1 - (1 / 2) * p * (1 - p₂_pp + p₂_mm) - (1 / 2) * (1 - p) * (1 - p₂_mp + p₂_pm) :=
  featureSwap_accuracy_joint μ₁Pos μ₁Neg DPos DNeg hmeas (measurable_signLabel.comp hf₁)
    hp hpPos hpNeg hcondNeg

/-- Robustness accuracy $\tilde{A}_2 = \frac{1}{2}(1 - p) a_2 + \frac{1}{2} p b_2$ of
$H_2(\sigma) = \sum_i \alpha_i f_i(\sigma)$ under $D_+ \leftrightarrow D_-$ in terms of
`featureCondProb`. -/
theorem multiObservable_ciRobustAccuracy_weighted {d : ℕ} (O : Fin (d + 1) → Matrix m m ℂ)
    (α : Fin (d + 1) → ℝ) (stateOf : X₁ × X₂ → Matrix m m ℂ)
    (hmeas : Measurable (fun xy : X₁ × X₂ ↦ signLabel (weightedObservableScore O α (stateOf xy))))
    {f₁ : X₁ → ℝ} (hf₁ : Measurable f₁) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpPos : μ₁Pos.real {x₁ | signLabel (f₁ x₁) = true} = p)
    (hpNeg : μ₁Neg.real {x₁ | signLabel (f₁ x₁) = false} = p)
    (hcondPos : ∀ b,
      featureCondProb μ₁Pos DPos
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b =
      featureCondProb μ₁Neg DPos
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b) :
    let fJoint := fun xy : X₁ × X₂ ↦ signLabel (weightedObservableScore O α (stateOf xy))
    let gBase := fun x₁ : X₁ ↦ signLabel (f₁ x₁)
    let p₂_pp := featureCondProb μ₁Pos DPos fJoint gBase true
    let p₂_mp := featureCondProb μ₁Pos DPos fJoint gBase false
    let p₂_pm := featureCondProb μ₁Pos DNeg fJoint gBase true
    let p₂_mm := featureCondProb μ₁Pos DNeg fJoint gBase false
    ciRobustAccuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (pertSwapState ω)))) Prod.fst =
      (1 / 2) * (1 - p) * (1 - p₂_pp + p₂_mm) + (1 / 2) * p * (1 - p₂_mp + p₂_pm) :=
  featureSwap_ciRobustAccuracy_joint μ₁Pos μ₁Neg DPos DNeg hmeas (measurable_signLabel.comp hf₁)
    hp hpPos hpNeg hcondPos

/-- Multi-observable trade-off: whenever $p > 1/2$, conditional acceptance probabilities given
$\mathrm{sign}(f_1(x_1))$ agree across $\mu_{1,+}$ and $\mu_{1,-}$, and $A_2 > A_1 = p$,
necessarily $\tilde{A}_2 < \tilde{A}_1 = p$. -/
theorem multiObservable_tradeoff_of_gt {d : ℕ} (O : Fin (d + 1) → Matrix m m ℂ)
    (α : Fin (d + 1) → ℝ) (stateOf : X₁ × X₂ → Matrix m m ℂ)
    (hmeas : Measurable (fun xy : X₁ × X₂ ↦ signLabel (weightedObservableScore O α (stateOf xy))))
    {f₁ : X₁ → ℝ} (hf₁ : Measurable f₁)
    (hinv : ∀ x₁ y, observableFeature (O 0) (stateOf (x₁, y)) = f₁ x₁)
    {p : ℝ} (hp : 1 / 2 < p)
    (hpPos : μ₁Pos.real {x₁ | signLabel (f₁ x₁) = true} = p)
    (hpNeg : μ₁Neg.real {x₁ | signLabel (f₁ x₁) = false} = p)
    (hcondPos : ∀ b,
      featureCondProb μ₁Pos DPos
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b =
      featureCondProb μ₁Neg DPos
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b)
    (hcondNeg : ∀ b,
      featureCondProb μ₁Pos DNeg
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b =
      featureCondProb μ₁Neg DNeg
        (fun xy ↦ signLabel (weightedObservableScore O α (stateOf xy)))
        (fun x₁ ↦ signLabel (f₁ x₁)) b)
    (hgt : accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω)))) Prod.fst <
      accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (cleanSwapState ω)))) Prod.fst) :
    HasAccuracyRobustnessTradeoff (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω))))
      (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (pertSwapState ω))))
      (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (cleanSwapState ω))))
      (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (pertSwapState ω)))) Prod.fst := by
  have hc : (fun ω : Bool × X₁ × X₂ × X₂ ↦
      signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω)))) =
      fun ω ↦ signLabel (f₁ (cleanSwapState ω).1) := by ext ω; rw [cleanSwapState_apply, hinv]
  have hp_pert : (fun ω : Bool × X₁ × X₂ × X₂ ↦
      signLabel (observableFeature (O 0) (stateOf (pertSwapState ω)))) =
      fun ω ↦ signLabel (f₁ (pertSwapState ω).1) := by ext ω; rw [pertSwapState_apply, hinv]
  rw [hc, hp_pert]; rw [hc] at hgt
  exact featureSwap_tradeoff_of_gt μ₁Pos μ₁Neg DPos DNeg hmeas (measurable_signLabel.comp hf₁) hp
    hpPos hpNeg hcondPos hcondNeg hgt

/-- Binder-free specialization of `multiObservable_tradeoff_of_gt` when $\mathrm{sign} \circ f_1$
is injective (e.g. binary first feature $f_1(\sigma) \in \{\pm 1\}$ indexed by $X_1 =
\mathrm{Bool}$). -/
theorem multiObservable_tradeoff_of_injective {d : ℕ} (O : Fin (d + 1) → Matrix m m ℂ)
    (α : Fin (d + 1) → ℝ) (stateOf : X₁ × X₂ → Matrix m m ℂ)
    (hmeas : Measurable (fun xy : X₁ × X₂ ↦ signLabel (weightedObservableScore O α (stateOf xy))))
    {f₁ : X₁ → ℝ} (hf₁ : Measurable f₁) (hinj : Function.Injective (fun x₁ ↦ signLabel (f₁ x₁)))
    (hinv : ∀ x₁ y, observableFeature (O 0) (stateOf (x₁, y)) = f₁ x₁)
    {p : ℝ} (hp : 1 / 2 < p)
    (hpPos : μ₁Pos.real {x₁ | signLabel (f₁ x₁) = true} = p)
    (hpNeg : μ₁Neg.real {x₁ | signLabel (f₁ x₁) = false} = p)
    (hgt : accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω)))) Prod.fst <
      accuracy (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
        (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (cleanSwapState ω)))) Prod.fst) :
    HasAccuracyRobustnessTradeoff (featureSwapMeasure μ₁Pos μ₁Neg DPos DNeg)
      (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω))))
      (fun ω ↦ signLabel (observableFeature (O 0) (stateOf (pertSwapState ω))))
      (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (cleanSwapState ω))))
      (fun ω ↦ signLabel (weightedObservableScore O α (stateOf (pertSwapState ω)))) Prod.fst := by
  have hc : (fun ω : Bool × X₁ × X₂ × X₂ ↦
      signLabel (observableFeature (O 0) (stateOf (cleanSwapState ω)))) =
      fun ω ↦ signLabel (f₁ (cleanSwapState ω).1) := by ext ω; rw [cleanSwapState_apply, hinv]
  have hp_pert : (fun ω : Bool × X₁ × X₂ × X₂ ↦
      signLabel (observableFeature (O 0) (stateOf (pertSwapState ω)))) =
      fun ω ↦ signLabel (f₁ (pertSwapState ω).1) := by ext ω; rw [pertSwapState_apply, hinv]
  rw [hc, hp_pert]; rw [hc] at hgt
  exact featureSwap_tradeoff_of_injective μ₁Pos μ₁Neg DPos DNeg hmeas
    (measurable_signLabel.comp hf₁) hinj hp hpPos hpNeg hgt

end GeneralMultiObservable

/-- Two-qubit Hermitian observable pair $\mathcal{O}_0 = Z \otimes I$ and
$\mathcal{O}_1 = 2 (I \otimes Z)$ on `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`. -/
noncomputable def twoQubitObservables : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![pauliZMatrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ),
    (2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZMatrix)]

lemma twoQubitObservables_zero :
    twoQubitObservables 0 = pauliZMatrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

lemma twoQubitObservables_one :
    twoQubitObservables 1 = (2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZMatrix) := by rfl

lemma isHermitian_twoQubitObservables (i : Fin 2) : (twoQubitObservables i).IsHermitian := by
  fin_cases i
  · change (pauliZMatrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, isHermitian_pauliZMatrix.eq,
      Matrix.conjTranspose_one]
  · change ((2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZMatrix)).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, isHermitian_pauliZMatrix.eq]

/-- Unitary second-qubit bit-flip $\sigma \mapsto (I \otimes X)\,\sigma\,(I \otimes X)^\dagger$. -/
noncomputable def twoQubitSecondFlip
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXMatrix) * σ *
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXMatrix)ᴴ

@[simp, grind =] lemma twoQubitSecondFlip_apply
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitSecondFlip σ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXMatrix) * σ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXMatrix)ᴴ := by rfl

lemma isDensityMatrix_twoQubitSecondFlip {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hσ : σ.IsDensityMatrix) : (twoQubitSecondFlip σ).IsDensityMatrix := by
  refine hσ.conj_of_conjTranspose_mul_self ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    one_mul, pauliXMatrix_conjTranspose_mul_self, Matrix.one_kronecker_one]

/-- Every two-qubit state $\sigma$ has invariant first feature $f_0$ under `twoQubitSecondFlip`. -/
theorem observableFeature_twoQubitObservables_zero_flip
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    observableFeature (twoQubitObservables 0) (twoQubitSecondFlip σ) =
      observableFeature (twoQubitObservables 0) σ := by
  rw [observableFeature_apply, observableFeature_apply, twoQubitObservables_zero,
    twoQubitSecondFlip_apply, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc]
  rw [show ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXMatrix)ᴴ *
      (pauliZMatrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXMatrix) =
      pauliZMatrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one, mul_one, pauliXMatrix_conjTranspose_mul_self]]

/-- Computational-basis product density matrix $|b_1\rangle\langle b_1| \otimes
|b_2\rangle\langle b_2|$ on two qubits. -/
noncomputable def twoQubitBasisState (b₁ b₂ : Bool) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  qubitBlochZ (signReal b₁) ⊗ₖ qubitBlochZ (signReal b₂)

@[simp, grind =] lemma twoQubitBasisState_apply (b₁ b₂ : Bool) :
    twoQubitBasisState b₁ b₂ = qubitBlochZ (signReal b₁) ⊗ₖ qubitBlochZ (signReal b₂) := by rfl

private lemma qubitBlochZ_signReal_eq_pureVecDensity (b : Bool) :
    qubitBlochZ (signReal b) = Matrix.pureVecDensity (if b then ![1, 0] else ![0, 1]) := by
  cases b <;> simp [qubitBlochZ_def]

lemma isDensityMatrix_twoQubitBasisState (b₁ b₂ : Bool) :
    (twoQubitBasisState b₁ b₂).IsDensityMatrix := by
  rw [twoQubitBasisState_apply, qubitBlochZ_signReal_eq_pureVecDensity,
    qubitBlochZ_signReal_eq_pureVecDensity]
  set ψ : Fin 2 → ℂ := if b₁ then ![1, 0] else ![0, 1]
  set φ : Fin 2 → ℂ := if b₂ then ![1, 0] else ![0, 1]
  rw [← Matrix.pureVecDensity_prod]
  refine Matrix.isDensityMatrix_pureVecDensity ?_
  cases b₁ <;> cases b₂ <;> simp [ψ, φ, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma twoQubitSecondFlip_twoQubitBasisState (b₁ b₂ : Bool) :
    twoQubitSecondFlip (twoQubitBasisState b₁ b₂) = twoQubitBasisState b₁ (!b₂) := by
  rw [twoQubitSecondFlip_apply, twoQubitBasisState_apply, twoQubitBasisState_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one, pauliXMatrix_conj_qubitBlochZ, signReal_not]

lemma observableFeature_twoQubit_zero (b₁ b₂ : Bool) :
    observableFeature (twoQubitObservables 0) (twoQubitBasisState b₁ b₂) = signReal b₁ := by
  have hdm₂ : (qubitBlochZ (signReal b₂)).IsDensityMatrix :=
    isDensityMatrix_qubitBlochZ (by cases b₂ <;> simp)
  rw [observableFeature_apply, twoQubitObservables_zero, twoQubitBasisState_apply,
    ← Matrix.mul_kronecker_mul, one_mul, Matrix.trace_kronecker, hdm₂.trace, mul_one,
    re_trace_pauliZMatrix_mul_qubitBlochZ]

lemma observableFeature_twoQubit_one (b₁ b₂ : Bool) :
    observableFeature (twoQubitObservables 1) (twoQubitBasisState b₁ b₂) = 2 * signReal b₂ := by
  have hdm₁ : (qubitBlochZ (signReal b₁)).IsDensityMatrix :=
    isDensityMatrix_qubitBlochZ (by cases b₁ <;> simp)
  rw [observableFeature_apply, twoQubitObservables_one, twoQubitBasisState_apply, smul_mul_assoc,
    Matrix.trace_smul, RCLike.smul_re, ← Matrix.mul_kronecker_mul, one_mul,
    Matrix.trace_kronecker, hdm₁.trace, one_mul, re_trace_pauliZMatrix_mul_qubitBlochZ]

private noncomputable def eightBranchWeight (p r : ℝ) (ω : Bool × Bool × Bool) : ℝ :=
  (1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) * (if ω.2.2 == ω.1 then r else 1 - r)

private lemma eightBranchWeight_nonneg {p r : ℝ} (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (ω : Bool × Bool × Bool) : 0 ≤ eightBranchWeight p r ω := by
  have hp' : 0 ≤ if ω.2.1 == ω.1 then p else 1 - p := by split_ifs <;> linarith [hp.1, hp.2]
  have hr' : 0 ≤ if ω.2.2 == ω.1 then r else 1 - r := by split_ifs <;> linarith [hr.1, hr.2]
  exact mul_nonneg (mul_nonneg (by positivity) hp') hr'

private noncomputable def eightBranchMeasure {S : Type*} [MeasurableSpace S]
    (mkState : Bool → Bool → S) (p r : ℝ) : Measure (Bool × S) :=
  ∑ ω : Bool × Bool × Bool,
    ENNReal.ofReal (eightBranchWeight p r ω) • Measure.dirac (ω.1, mkState ω.2.1 ω.2.2)

private lemma eightBranchMeasure_real_apply {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (mkState : Bool → Bool → S) {p r : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (s : Set (Bool × S))
    [∀ ω : Bool × Bool × Bool, Decidable ((ω.1, mkState ω.2.1 ω.2.2) ∈ s)] :
    (eightBranchMeasure mkState p r).real s = ∑ ω : Bool × Bool × Bool,
      eightBranchWeight p r ω * (if (ω.1, mkState ω.2.1 ω.2.2) ∈ s then 1 else 0) := by
  have hfin (ω : Bool × Bool × Bool) : (ENNReal.ofReal (eightBranchWeight p r ω) •
      Measure.dirac (ω.1, mkState ω.2.1 ω.2.2)) s ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_def, eightBranchMeasure, finset_sum_measure_apply,
    ENNReal.toReal_sum fun ω _ ↦ hfin ω]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Pi.one_apply,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (eightBranchWeight_nonneg hp hr ω)]
  split_ifs <;> simp

private lemma isProbabilityMeasure_eightBranchMeasure {S : Type*} [MeasurableSpace S]
    (mkState : Bool → Bool → S) {p r : ℝ} (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (eightBranchMeasure mkState p r) := by
  refine ⟨?_⟩; rw [eightBranchMeasure, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ eightBranchWeight_nonneg hp hr ω,
    show (∑ ω : Bool × Bool × Bool, eightBranchWeight p r ω) = 1 by
      simp [eightBranchWeight, Fintype.sum_prod_type]; ring, ENNReal.ofReal_one]

private lemma eightBranch_real_fst {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (mkState : Bool → Bool → S) {p r : ℝ} (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (h : S → Bool) (hh : ∀ b₁ b₂, h (mkState b₁ b₂) = b₁) :
    (eightBranchMeasure mkState p r).real {ω | h ω.2 = ω.1} = p := by
  classical
  rw [eightBranchMeasure_real_apply _ hp hr]
  simp [eightBranchWeight, hh, Fintype.sum_prod_type]; ring

private lemma eightBranch_real_snd {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (mkState : Bool → Bool → S) {p r : ℝ} (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (h : S → Bool) (hh : ∀ b₁ b₂, h (mkState b₁ b₂) = b₂) :
    (eightBranchMeasure mkState p r).real {ω | h ω.2 = ω.1} = r := by
  classical
  rw [eightBranchMeasure_real_apply _ hp hr]
  simp [eightBranchWeight, hh, Fintype.sum_prod_type]; ring

private lemma eightBranch_real_not_snd {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (mkState : Bool → Bool → S) {p r : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (h : S → Bool) (hh : ∀ b₁ b₂, h (mkState b₁ b₂) = !b₂) :
    (eightBranchMeasure mkState p r).real {ω | h ω.2 = ω.1} = 1 - r := by
  classical
  rw [eightBranchMeasure_real_apply _ hp hr]
  simp [eightBranchWeight, hh, Fintype.sum_prod_type]; ring

/-- Two-qubit distribution on `Bool × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` where `c` is
uniform binary, $\mathcal{O}_0$ aligns with `c` with probability `p`, and $\mathcal{O}_1$ aligns
with `c` with probability `r`. -/
noncomputable def twoQubitObservableMeasure (p r : ℝ) :
    Measure (Bool × Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  ∑ ω : Bool × Bool × Bool, ENNReal.ofReal ((1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) *
      (if ω.2.2 == ω.1 then r else 1 - r)) • Measure.dirac (ω.1, twoQubitBasisState ω.2.1 ω.2.2)

lemma twoQubitObservableMeasure_def (p r : ℝ) :
    twoQubitObservableMeasure p r = ∑ ω : Bool × Bool × Bool,
      ENNReal.ofReal ((1 / 2) * (if ω.2.1 == ω.1 then p else 1 - p) *
        (if ω.2.2 == ω.1 then r else 1 - r)) •
        Measure.dirac (ω.1, twoQubitBasisState ω.2.1 ω.2.2) := by rfl

private lemma twoQubitObservableMeasure_eq_eightBranch (p r : ℝ) :
    twoQubitObservableMeasure p r = eightBranchMeasure twoQubitBasisState p r := rfl

lemma isProbabilityMeasure_twoQubitObservableMeasure {p r : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) : IsProbabilityMeasure (twoQubitObservableMeasure p r) :=
  twoQubitObservableMeasure_eq_eightBranch p r ▸
    isProbabilityMeasure_eightBranchMeasure twoQubitBasisState hp hr

private lemma twoQubitObservable_tradeoff_of_weights {α : Fin 2 → ℝ} (hα : |α 0| < 2 * α 1)
    {p r : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1) (hr : r ∈ Set.Ioc p 1) :
    accuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 0] ω.2)) Prod.fst = p ∧
    accuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables α ω.2)) Prod.fst = r ∧
    ciRobustAccuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables α (twoQubitSecondFlip ω.2)))
      Prod.fst = 1 - r ∧
    HasAccuracyRobustnessTradeoff (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 0] ω.2))
      (fun ω ↦ signLabel
        (weightedObservableScore twoQubitObservables ![1, 0] (twoQubitSecondFlip ω.2)))
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables α ω.2))
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables α (twoQubitSecondFlip ω.2)))
      Prod.fst := by
  have hpIcc : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], le_of_lt hp.2⟩
  have hrIcc : r ∈ Set.Icc 0 1 := ⟨by linarith [hp.1, hr.1], hr.2⟩
  have h10 (b₁ b₂ : Bool) : signLabel (weightedObservableScore twoQubitObservables ![1, 0]
      (twoQubitBasisState b₁ b₂)) = b₁ := by
    rw [weightedObservableScore_apply, Fin.sum_univ_two, observableFeature_twoQubit_zero,
      observableFeature_twoQubit_one]
    cases b₁ <;> simp [signLabel_def]
  have hα_dec (b₁ b₂ : Bool) : signLabel (weightedObservableScore twoQubitObservables α
      (twoQubitBasisState b₁ b₂)) = b₂ := by
    rw [weightedObservableScore_apply, Fin.sum_univ_two, observableFeature_twoQubit_zero,
      observableFeature_twoQubit_one]
    have habs := abs_lt.mp hα
    cases b₁ <;> cases b₂ <;> simp only [signReal_true, signReal_false, signLabel_eq_true_iff,
      signLabel_eq_false_iff] <;> linarith
  have hA1 : accuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 0] ω.2)) Prod.fst =
      p := by
    rw [accuracy_def, twoQubitObservableMeasure_eq_eightBranch]
    exact eightBranch_real_fst twoQubitBasisState hpIcc hrIcc
      (fun σ ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 0] σ)) h10
  have hR1 : ciRobustAccuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel
        (weightedObservableScore twoQubitObservables ![1, 0] (twoQubitSecondFlip ω.2)))
      Prod.fst = p := by
    rw [ciRobustAccuracy_def, twoQubitObservableMeasure_eq_eightBranch]
    exact eightBranch_real_fst twoQubitBasisState hpIcc hrIcc
      (fun σ ↦ signLabel
        (weightedObservableScore twoQubitObservables ![1, 0] (twoQubitSecondFlip σ)))
      fun b₁ b₂ ↦ by rw [twoQubitSecondFlip_twoQubitBasisState, h10]
  have hA2 : accuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables α ω.2)) Prod.fst = r := by
    rw [accuracy_def, twoQubitObservableMeasure_eq_eightBranch]
    exact eightBranch_real_snd twoQubitBasisState hpIcc hrIcc
      (fun σ ↦ signLabel (weightedObservableScore twoQubitObservables α σ)) hα_dec
  have hR2 : ciRobustAccuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables α (twoQubitSecondFlip ω.2)))
      Prod.fst = 1 - r := by
    rw [ciRobustAccuracy_def, twoQubitObservableMeasure_eq_eightBranch]
    exact eightBranch_real_not_snd twoQubitBasisState hpIcc hrIcc
      (fun σ ↦ signLabel (weightedObservableScore twoQubitObservables α (twoQubitSecondFlip σ)))
      fun b₁ b₂ ↦ by rw [twoQubitSecondFlip_twoQubitBasisState, hα_dec]
  refine ⟨hA1, hA2, hR2, ?_⟩
  rw [hasAccuracyRobustnessTradeoff_iff, hA1, hA2, hR1, hR2]
  exact ⟨hr.1, by linarith [hp.1, hr.1]⟩

/-- Concrete two-qubit multi-observable trade-off between $\alpha = (1, 0)$ and $\alpha = (0, 1)$:
for $p \in (1/2, 1)$ and $r \in (p, 1]$, $A_1 = \tilde{A}_1 = p$, $A_2 = r > A_1$, and
$\tilde{A}_2 = 1 - r < \tilde{A}_1$. -/
theorem twoQubitObservable_tradeoff_zero_one {p r : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1)
    (hr : r ∈ Set.Ioc p 1) :
    (∀ i, (twoQubitObservables i).IsHermitian) ∧
    (∀ b₁ b₂, (twoQubitBasisState b₁ b₂).IsDensityMatrix ∧
      |observableFeature (twoQubitObservables 0) (twoQubitBasisState b₁ b₂)| = 1) ∧
    accuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 0] ω.2)) Prod.fst = p ∧
    accuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![0, 1] ω.2)) Prod.fst = r ∧
    ciRobustAccuracy (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel
        (weightedObservableScore twoQubitObservables ![0, 1] (twoQubitSecondFlip ω.2)))
      Prod.fst = 1 - r ∧
    HasAccuracyRobustnessTradeoff (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 0] ω.2))
      (fun ω ↦ signLabel
        (weightedObservableScore twoQubitObservables ![1, 0] (twoQubitSecondFlip ω.2)))
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![0, 1] ω.2))
      (fun ω ↦ signLabel
        (weightedObservableScore twoQubitObservables ![0, 1] (twoQubitSecondFlip ω.2)))
      Prod.fst := by
  exact ⟨isHermitian_twoQubitObservables,
    fun b₁ b₂ ↦ ⟨isDensityMatrix_twoQubitBasisState b₁ b₂,
      by rw [observableFeature_twoQubit_zero]; cases b₁ <;> simp⟩,
    twoQubitObservable_tradeoff_of_weights (by simp) hp hr⟩

/-- Concrete two-qubit multi-observable trade-off with binary weights $\alpha_i \in \{0, 1\}$
comparing $\alpha = (1, 0)$ against $\alpha = (1, 1)$. -/
theorem twoQubitObservable_tradeoff_one_one {p r : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1)
    (hr : r ∈ Set.Ioc p 1) :
    HasAccuracyRobustnessTradeoff (twoQubitObservableMeasure p r)
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 0] ω.2))
      (fun ω ↦ signLabel
        (weightedObservableScore twoQubitObservables ![1, 0] (twoQubitSecondFlip ω.2)))
      (fun ω ↦ signLabel (weightedObservableScore twoQubitObservables ![1, 1] ω.2))
      (fun ω ↦ signLabel
        (weightedObservableScore twoQubitObservables ![1, 1] (twoQubitSecondFlip ω.2)))
      Prod.fst := by
  exact (twoQubitObservable_tradeoff_of_weights (by norm_num) hp hr).2.2.2

end MultiObservableExample

end Papers.arxiv_2602_15079
