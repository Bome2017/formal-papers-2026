module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Hashemian, "Quantum Sketches,
   Hashing, and Approximate Nearest Neighbors", arXiv:2602.19259,
   https://arxiv.org/abs/2602.19259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.MetricSpace.Infsep
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Sketches, QRACs, and Approximate Nearest Neighbors

This module formalizes Section 2 (Preliminaries) of Sajjad Hashemian,
*Quantum Sketches, Hashing, and Approximate Nearest Neighbors* (`arXiv:2602.19259`).

## Main definitions

* `Papers.arxiv_2602_19259.QubitSpace`: the computational basis `Fin m → Bool` of an `m`-qubit
  Hilbert space of dimension `2 ^ m`.
* `Papers.arxiv_2602_19259.binaryEntropy`: binary entropy in bits,
  `h(p) = -p log₂ p - (1 - p) log₂ (1 - p) = Real.binEntropy p / Real.log 2`.
* `Papers.arxiv_2602_19259.minDist` and `Papers.arxiv_2602_19259.IsApproxNearestNeighbor`:
  Definition 1 (`main.tex:138-146`), `c`-approximate nearest neighbor in a metric space.
* `Papers.arxiv_2602_19259.QuantumSketch`, `Papers.arxiv_2602_19259.IndexQuantumSketch`,
  and `Papers.arxiv_2602_19259.DecisionQuantumSketch`: Definition 2 (`main.tex:151-156`) and
  Section 4 (`main.tex:375-381`) quantum sketches on `m`-qubit density matrices.
* `Papers.arxiv_2602_19259.AncillaRandomizedDecoder`: a general measurement using an arbitrary
  ancilla state and randomized classical postprocessing, with `AncillaRandomizedDecoder.toPOVM`
  and `AncillaRandomizedDecoder.measureDensity_toPOVM` showing equivalence to a single POVM on
  the `m`-qubit register.
* `Papers.arxiv_2602_19259.QRAC`: Definition 3 (`main.tex:168-170`), `(n, m, p)`-quantum
  random access code.
-/

public section

namespace Papers.arxiv_2602_19259

open Matrix Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder

/-! ### Qubit register basis and binary entropy in bits -/

/-- Computational basis `Fin m → Bool` for an `m`-qubit quantum system of dimension `2 ^ m`. -/
abbrev QubitSpace (m : ℕ) : Type := Fin m → Bool

/-- The computational basis of an `m`-qubit register has cardinality `2 ^ m`. -/
theorem card_qubitSpace (m : ℕ) : Fintype.card (QubitSpace m) = 2 ^ m := by
  change Fintype.card (Fin m → Bool) = 2 ^ m
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- On `0` qubits, the `1 × 1` identity matrix is a valid density matrix. -/
theorem isDensityMatrix_one_qubitSpace_zero :
    IsDensityMatrix (1 : Matrix (QubitSpace 0) (QubitSpace 0) ℂ) := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  rw [Matrix.trace_one, card_qubitSpace, pow_zero, Nat.cast_one]

/-- On `0` qubits, measuring the `1 × 1` identity matrix with `POVM.const a` returns `a` with
probability `1`. -/
theorem densityProb_const_one_qubitSpace_zero {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    (POVM.const a : POVM A (QubitSpace 0)).densityProb 1 a = 1 := by
  simp only [POVM.densityProb, POVM.const, ite_true, Matrix.one_mul, Matrix.trace_one,
    card_qubitSpace, pow_zero, Nat.cast_one, Complex.one_re]

/-- Binary entropy in bits: `h(p) = Real.binEntropy p / Real.log 2`, equal to
`-p log₂ p - (1 - p) log₂ (1 - p)` on `[0, 1]` with `0 log₂ 0 = 0`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Conversion between binary entropy in bits and Mathlib's natural-logarithm `Real.binEntropy`. -/
theorem binaryEntropy_eq_div_log_two (p : ℝ) :
    binaryEntropy p = Real.binEntropy p / Real.log 2 := by
  rw [binaryEntropy]

/-- Binary entropy on `p ∈ [0, 1]` equals `-p log₂ p - (1 - p) log₂ (1 - p)`. -/
theorem binaryEntropy_eq_neg_mul_logb (p : ℝ) :
    binaryEntropy p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog, Real.logb, Real.logb]
  ring

/-- `h(0) = 0`. -/
@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-- `h(1) = 0`. -/
@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

/-- `h(2⁻¹) = 1`. -/
@[simp] theorem binaryEntropy_two_inv : binaryEntropy 2⁻¹ = 1 := by
  rw [binaryEntropy, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

/-- `h(1 / 2) = 1`. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  rw [one_div, binaryEntropy_two_inv]

/-- Symmetry of binary entropy: `h(1 - p) = h(p)`. -/
theorem binaryEntropy_one_sub (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  rw [binaryEntropy, binaryEntropy, Real.binEntropy_one_sub]

/-- Binary entropy is at most `1` everywhere. -/
theorem binaryEntropy_le_one (p : ℝ) : binaryEntropy p ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

/-- Binary entropy is nonnegative on `[0, 1]`. -/
theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binaryEntropy p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

/-- Binary entropy is strictly less than `1` for any `p ≠ 1 / 2`. -/
theorem binaryEntropy_lt_one_of_ne_half {p : ℝ} (hp : p ≠ 1 / 2) : binaryEntropy p < 1 := by
  rw [binaryEntropy, div_lt_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_lt_log_two.mpr (by rwa [← one_div])

/-- For any `p > 1 / 2`, the capacity factor `1 - h(p)` is strictly positive. -/
theorem one_sub_binaryEntropy_pos {p : ℝ} (hp : 1 / 2 < p) : 0 < 1 - binaryEntropy p :=
  sub_pos.mpr (binaryEntropy_lt_one_of_ne_half hp.ne')

/-- Binary entropy is monotone on `[0, 1 / 2]`. -/
theorem binaryEntropy_mono_on_Icc_zero_half {x y : ℝ} (hx0 : 0 ≤ x) (hy : y ≤ 1 / 2) (hxy : x ≤ y) :
    binaryEntropy x ≤ binaryEntropy y := by
  rw [binaryEntropy, binaryEntropy]
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictMonoOn.monotoneOn ⟨hx0, by linarith⟩ ⟨by linarith, by linarith⟩ hxy)
    (Real.log_pos one_lt_two).le

/-- Binary entropy is antitone on `[1 / 2, 1]`. -/
theorem binaryEntropy_anti_on_Icc_half_one {x y : ℝ} (hx : 1 / 2 ≤ x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    binaryEntropy y ≤ binaryEntropy x := by
  rw [← binaryEntropy_one_sub x, ← binaryEntropy_one_sub y]
  exact binaryEntropy_mono_on_Icc_zero_half (by linarith) (by linarith) (by linarith)

/-! ### Definition 1: `c`-Approximate Nearest Neighbor -/

section ApproxNN

variable {X : Type*} [PseudoMetricSpace X]

/-- Minimum distance `dist(q, P) = min_{p ∈ P} dist(q, p)` from a query `q` to a nonempty finite
dataset `P` (Definition 1, `main.tex:140`). -/
noncomputable def minDist (q : X) (P : Finset X) (hP : P.Nonempty) : ℝ :=
  (P.image (dist q)).min' (hP.image (dist q))

/-- `minDist q P hP` is attained at some point of `P`. -/
theorem exists_mem_dist_eq_minDist (q : X) (P : Finset X) (hP : P.Nonempty) :
    ∃ p ∈ P, dist q p = minDist q P hP := by
  obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem (P.image (dist q)) (hP.image _))
  exact ⟨p, hp, hEq⟩

/-- Every point of `P` lies at distance at least `minDist q P hP` from `q`. -/
theorem minDist_le_dist (q : X) {P : Finset X} (hP : P.Nonempty) {p : X} (hp : p ∈ P) :
    minDist q P hP ≤ dist q p :=
  Finset.min'_le (P.image (dist q)) (dist q p) (Finset.mem_image_of_mem (dist q) hp)

/-- `minDist q P hP` is at most `r` iff some point of `P` has distance at most `r` from `q`. -/
theorem minDist_le_iff (q : X) (P : Finset X) (hP : P.Nonempty) (r : ℝ) :
    minDist q P hP ≤ r ↔ ∃ p ∈ P, dist q p ≤ r := by
  constructor
  · intro h
    obtain ⟨p, hp, hEq⟩ := exists_mem_dist_eq_minDist q P hP
    exact ⟨p, hp, hEq.le.trans h⟩
  · rintro ⟨p, hp, hle⟩
    exact (minDist_le_dist q hP hp).trans hle

/-- `minDist q P hP` is nonnegative. -/
theorem minDist_nonneg (q : X) (P : Finset X) (hP : P.Nonempty) : 0 ≤ minDist q P hP := by
  obtain ⟨p, _, hEq⟩ := exists_mem_dist_eq_minDist q P hP
  exact hEq ▸ dist_nonneg

/-- On a nonempty finite dataset `P`, `minDist q P hP` coincides with Mathlib's `Metric.infDist`. -/
theorem minDist_eq_infDist (q : X) (P : Finset X) (hP : P.Nonempty) :
    minDist q P hP = Metric.infDist q (P : Set X) := by
  apply le_antisymm
  · rw [Metric.le_infDist (Finset.coe_nonempty.mpr hP)]
    intro p hp
    exact minDist_le_dist q hP (Finset.mem_coe.mp hp)
  · obtain ⟨p, hp, hEq⟩ := exists_mem_dist_eq_minDist q P hP
    rw [← hEq]
    exact Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hp)

/-- A point `p` is a valid `c`-approximate nearest neighbor (`c`-ANN) to query `q` in a finite
dataset `P` if `p ∈ P` and `dist q p ≤ c * dist q p'` for all `p' ∈ P`
(Definition 1, `main.tex:138-146`). -/
def IsApproxNearestNeighbor (c : ℝ) (P : Finset X) (q p : X) : Prop :=
  p ∈ P ∧ ∀ p' ∈ P, dist q p ≤ c * dist q p'

/-- Characterization of `IsApproxNearestNeighbor c P q p`. -/
theorem isApproxNearestNeighbor_iff (c : ℝ) (P : Finset X) (q p : X) :
    IsApproxNearestNeighbor c P q p ↔ p ∈ P ∧ ∀ p' ∈ P, dist q p ≤ c * dist q p' :=
  Iff.rfl

/-- For a nonempty finite dataset `P` and `c ≥ 0`, `IsApproxNearestNeighbor c P q p` holds iff
`p ∈ P` and `dist q p ≤ c * minDist q P hP`. -/
theorem isApproxNearestNeighbor_iff_le_mul_minDist {c : ℝ} (hc : 0 ≤ c)
    {P : Finset X} (hP : P.Nonempty) (q p : X) :
    IsApproxNearestNeighbor c P q p ↔ p ∈ P ∧ dist q p ≤ c * minDist q P hP := by
  constructor
  · rintro ⟨hp, hall⟩
    obtain ⟨p', hp', hEq⟩ := exists_mem_dist_eq_minDist q P hP
    exact ⟨hp, hEq ▸ hall p' hp'⟩
  · rintro ⟨hp, hle⟩
    refine ⟨hp, fun p' hp' ↦ hle.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (minDist_le_dist q hP hp') hc

/-- For a nonempty finite dataset `P` and `c ≥ 0`, `IsApproxNearestNeighbor c P q p` holds iff
`p ∈ P` and `dist q p ≤ c * Metric.infDist q (P : Set X)`. -/
theorem isApproxNearestNeighbor_iff_le_mul_infDist {c : ℝ} (hc : 0 ≤ c)
    {P : Finset X} (hP : P.Nonempty) (q p : X) :
    IsApproxNearestNeighbor c P q p ↔ p ∈ P ∧ dist q p ≤ c * Metric.infDist q (P : Set X) := by
  rw [isApproxNearestNeighbor_iff_le_mul_minDist hc hP, minDist_eq_infDist]

/-- An index `idx : Fin n` is a valid `c`-ANN index for an indexed dataset `P : Fin n → X` and
query `q` if `dist q (P idx) ≤ c * dist q (P j)` for all `j : Fin n`. -/
def IsApproxNearestNeighborIdx {n : ℕ} (c : ℝ) (P : Fin n → X) (q : X) (idx : Fin n) : Prop :=
  ∀ j : Fin n, dist q (P idx) ≤ c * dist q (P j)

/-- Characterization of `IsApproxNearestNeighborIdx c P q idx`. -/
theorem isApproxNearestNeighborIdx_iff {n : ℕ} (c : ℝ) (P : Fin n → X) (q : X) (idx : Fin n) :
    IsApproxNearestNeighborIdx c P q idx ↔ ∀ j : Fin n, dist q (P idx) ≤ c * dist q (P j) :=
  Iff.rfl

/-- An index `idx : Fin n` satisfies `IsApproxNearestNeighborIdx c P q idx` iff `P idx` is a
valid `c`-ANN point in the dataset image `Finset.univ.image P`. -/
theorem isApproxNearestNeighborIdx_iff_point [DecidableEq X] {n : ℕ} (c : ℝ) (P : Fin n → X)
    (q : X) (idx : Fin n) :
    IsApproxNearestNeighborIdx c P q idx ↔
      IsApproxNearestNeighbor c (Finset.univ.image P) q (P idx) := by
  constructor
  · intro h
    refine ⟨Finset.mem_image_of_mem P (Finset.mem_univ idx), ?_⟩
    intro p' hp'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp'
    exact h j
  · rintro ⟨_, hall⟩ j
    exact hall (P j) (Finset.mem_image_of_mem P (Finset.mem_univ j))

end ApproxNN

/-! ### Equivalence of ancilla + randomized postprocessing decoders with POVMs -/

section AncillaReduction

/-- A general quantum measurement on `ℂ^ι` using a finite ancilla register `ℂ^κ` initialized in a
density matrix `ancilla`, a joint POVM `jointPOVM` on `ℂ^{ι × κ}` with outcomes `B`, and
randomized classical postprocessing `post : B → PMF A` (Definition 2, `main.tex:154-155`). -/
structure AncillaRandomizedDecoder (A B ι κ : Type*) [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  /-- Fixed ancilla state `σ`. -/
  ancilla : Matrix κ κ ℂ
  /-- Proof that `σ` is a valid density matrix. -/
  isDensityMatrix_ancilla : IsDensityMatrix ancilla
  /-- Joint POVM performed on `ρ ⊗ σ`. -/
  jointPOVM : POVM B (ι × κ)
  /-- Randomized classical postprocessing producing the final outcome in `A`. -/
  post : B → PMF A

variable {A B ι κ : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) := by
  refine ⟨hρ.posSemidef.kronecker hσ.posSemidef, ?_⟩
  rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

/-- Outcome distribution obtained by adjoining the ancilla state `D.ancilla`, measuring with
`D.jointPOVM`, and applying randomized classical postprocessing `D.post`. -/
noncomputable def AncillaRandomizedDecoder.measureDensity
    (D : AncillaRandomizedDecoder A B ι κ) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) : PMF A :=
  (D.jointPOVM.measureDensity (ρ ⊗ₖ D.ancilla)
    (isDensityMatrix_kronecker hρ D.isDensityMatrix_ancilla)).bind D.post

/-- Effective reduced POVM effect for an intermediate outcome `b` after tracing out the ancilla
state `σ`: `Tr_κ((1 ⊗ √σ) E_b (1 ⊗ √σ))`. -/
private noncomputable def reducedEffect (σ : Matrix κ κ ℂ) (E : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix ι ι ℂ :=
  partialTraceRight
    (((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ) * E * ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ))

private theorem posSemidef_reducedEffect {σ : Matrix κ κ ℂ} {E : Matrix (ι × κ) (ι × κ) ℂ}
    (hE : E.PosSemidef) : (reducedEffect σ E).PosSemidef := by
  have hS : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have h1S : ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ)ᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ := by
    rw [conjTranspose_kronecker, conjTranspose_one, hS]
  refine posSemidef_partialTraceRight ?_
  have hconj := hE.mul_mul_conjTranspose_same ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ)
  simpa only [h1S] using hconj

private theorem trace_reducedEffect_mul {σ : Matrix κ κ ℂ} (hσ : IsDensityMatrix σ)
    (E : Matrix (ι × κ) (ι × κ) ℂ) (ρ : Matrix ι ι ℂ) :
    (reducedEffect σ E * ρ).trace = (E * (ρ ⊗ₖ σ)).trace := by
  have hsq : CFC.sqrt σ * CFC.sqrt σ = σ :=
    CFC.sqrt_mul_sqrt_self _ hσ.posSemidef.nonneg
  rw [trace_mul_comm (reducedEffect σ E) ρ, reducedEffect, ← trace_kronecker_one_mul]
  calc
    ((ρ ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ) * E * ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ))).trace
      = (((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ) *
          ((ρ ⊗ₖ (1 : Matrix κ κ ℂ)) * (((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ) * E))).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
          trace_mul_comm _ ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ)]
    _ = ((ρ ⊗ₖ σ) * E).trace := by
        have hmul :
            ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ) * (ρ ⊗ₖ (1 : Matrix κ κ ℂ)) *
              ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.sqrt σ) = ρ ⊗ₖ σ := by
          rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← mul_kronecker_mul,
            Matrix.mul_one, hsq]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul]
    _ = (E * (ρ ⊗ₖ σ)).trace := trace_mul_comm _ _

/-- Collapse an ancilla-assisted, internally randomized quantum decoder to an equivalent single
POVM on `ℂ^ι` (justifying the POVM formulation of Definition 2, `main.tex:151-156`). -/
noncomputable def AncillaRandomizedDecoder.toPOVM
    (D : AncillaRandomizedDecoder A B ι κ) : POVM A ι where
  effect a :=
    ∑ b : B, ((D.post b a).toReal : ℂ) • reducedEffect D.ancilla (D.jointPOVM.effect b)
  posSemidef a := by
    refine posSemidef_sum _ fun b _ ↦ ?_
    have hnn : (0 : ℝ) ≤ (D.post b a).toReal := ENNReal.toReal_nonneg
    have hps := posSemidef_reducedEffect (σ := D.ancilla) (D.jointPOVM.posSemidef b)
    have hsmul : ((D.post b a).toReal : ℂ) • reducedEffect D.ancilla (D.jointPOVM.effect b) =
        ((Real.sqrt (D.post b a).toReal : ℂ) • (1 : Matrix ι ι ℂ)) *
          reducedEffect D.ancilla (D.jointPOVM.effect b) *
          ((Real.sqrt (D.post b a).toReal : ℂ) • (1 : Matrix ι ι ℂ))ᴴ := by
      rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    rw [hsmul]
    exact hps.mul_mul_conjTranspose_same _
  sum_effect := by
    rw [Finset.sum_comm]
    have hinner (b : B) :
        ∑ a : A, ((D.post b a).toReal : ℂ) • reducedEffect D.ancilla (D.jointPOVM.effect b) =
          reducedEffect D.ancilla (D.jointPOVM.effect b) := by
      rw [← Finset.sum_smul]
      have hsum : (∑ a : A, ((D.post b a).toReal : ℂ)) = 1 := by
        exact_mod_cast Cslib.Probability.PMF.sum_toReal (D.post b)
      rw [hsum, one_smul]
    simp_rw [hinner, reducedEffect]
    rw [← partialTraceRight_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      D.jointPOVM.sum_effect, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self _ D.isDensityMatrix_ancilla.posSemidef.nonneg,
      partialTraceRight_kronecker, D.isDensityMatrix_ancilla.trace_eq_one, one_smul]

/-- The collapsed POVM `D.toPOVM` produces the exact same outcome distribution on every input
density matrix `ρ` as the ancilla-assisted randomized decoder `D`. -/
theorem AncillaRandomizedDecoder.measureDensity_toPOVM
    (D : AncillaRandomizedDecoder A B ι κ) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) :
    D.toPOVM.measureDensity ρ hρ = D.measureDensity ρ hρ := by
  ext a
  rw [POVM.measureDensity_apply, AncillaRandomizedDecoder.measureDensity, PMF.bind_apply,
    tsum_fintype]
  have hprob : D.toPOVM.densityProb ρ a =
      ∑ b : B, (D.post b a).toReal * D.jointPOVM.densityProb (ρ ⊗ₖ D.ancilla) b := by
    simp only [POVM.densityProb, AncillaRandomizedDecoder.toPOVM, Finset.sum_mul, trace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, trace_reducedEffect_mul D.isDensityMatrix_ancilla]
  have hρσ := isDensityMatrix_kronecker hρ D.isDensityMatrix_ancilla
  rw [hprob, ENNReal.ofReal_sum_of_nonneg fun b _ ↦
    mul_nonneg ENNReal.toReal_nonneg (D.jointPOVM.densityProb_nonneg hρσ.posSemidef b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [POVM.measureDensity_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((D.post b).apply_ne_top a), mul_comm]

end AncillaReduction

/-! ### Definition 2: Quantum Sketches (Point-Outputting, Index-Outputting, Decision) -/

/-- A point-outputting `m`-qubit quantum sketch for a family of datasets `P : DatasetIdx → Finset X`
in a finite metric space `X` (combining Definition 1, `main.tex:138-146`, and Definition 2,
`main.tex:151-156`, where each query `q` is answered by a POVM on a fresh copy of `ρ_P`
returning a point in `X`). -/
structure QuantumSketch (DatasetIdx X : Type*) [Fintype X] (m : ℕ) where
  /-- Encoder mapping each dataset index `i` to an `m`-qubit density matrix `ρ_i`. -/
  encode : DatasetIdx → Matrix (QubitSpace m) (QubitSpace m) ℂ
  /-- Every encoded state is a valid density matrix. -/
  isDensityMatrix_encode : ∀ i, IsDensityMatrix (encode i)
  /-- Query-dependent POVM returning a point in `X`. -/
  decode : X → POVM X (QubitSpace m)

/-- Probability that a point-outputting `m`-qubit quantum sketch returns a valid `c`-ANN answer
in dataset `dataset i` on query `q`. -/
noncomputable def QuantumSketch.annSuccessProb {DatasetIdx X : Type*} [Fintype X]
    [PseudoMetricSpace X] {m : ℕ}
    (S : QuantumSketch DatasetIdx X m) (c : ℝ) (dataset : DatasetIdx → Finset X)
    (i : DatasetIdx) (q : X) : ℝ :=
  (((S.decode q).measureDensity (S.encode i) (S.isDensityMatrix_encode i)).toOuterMeasure
    {p : X | IsApproxNearestNeighbor c (dataset i) q p}).toReal

/-- When `p₀` is the unique valid `c`-ANN point in `dataset i` for query `q`, the success
probability of `S` equals the single-outcome probability `(S.decode q).densityProb (S.encode i) p₀`.
-/
theorem QuantumSketch.annSuccessProb_eq_of_unique {DatasetIdx X : Type*} [Fintype X]
    [PseudoMetricSpace X] {m : ℕ}
    (S : QuantumSketch DatasetIdx X m) {c : ℝ} {dataset : DatasetIdx → Finset X}
    {i : DatasetIdx} {q p₀ : X}
    (huniq : ∀ p : X, IsApproxNearestNeighbor c (dataset i) q p ↔ p = p₀) :
    S.annSuccessProb c dataset i q = (S.decode q).densityProb (S.encode i) p₀ := by
  have hset : {p : X | IsApproxNearestNeighbor c (dataset i) q p} = {p₀} := by
    ext p
    exact huniq p
  rw [QuantumSketch.annSuccessProb, hset, PMF.toOuterMeasure_apply_singleton,
    POVM.measureDensity_apply,
    ENNReal.toReal_ofReal
      ((S.decode q).densityProb_nonneg (S.isDensityMatrix_encode i).posSemidef p₀)]

/-- A literal index-outputting `m`-qubit quantum sketch for `n`-point indexed datasets
(matching the literal wording of Definition 2, `main.tex:151-156`: the decoder outputs an index
in `Fin n` interpreted as the returned dataset point). -/
structure IndexQuantumSketch (DatasetIdx X : Type*) (n m : ℕ) where
  /-- Encoder mapping each dataset index `i` to an `m`-qubit density matrix `ρ_i`. -/
  encode : DatasetIdx → Matrix (QubitSpace m) (QubitSpace m) ℂ
  /-- Every encoded state is a valid density matrix. -/
  isDensityMatrix_encode : ∀ i, IsDensityMatrix (encode i)
  /-- Query-dependent POVM returning an index in `Fin n`. -/
  decode : X → POVM (Fin n) (QubitSpace m)

/-- Probability that an index-outputting `m`-qubit quantum sketch returns a valid `c`-ANN index
in dataset `dataset i : Fin n → X` on query `q`. -/
noncomputable def IndexQuantumSketch.annSuccessProb {DatasetIdx X : Type*}
    [PseudoMetricSpace X] {n m : ℕ}
    (S : IndexQuantumSketch DatasetIdx X n m) (c : ℝ) (dataset : DatasetIdx → Fin n → X)
    (i : DatasetIdx) (q : X) : ℝ :=
  (((S.decode q).measureDensity (S.encode i) (S.isDensityMatrix_encode i)).toOuterMeasure
    {idx : Fin n | IsApproxNearestNeighborIdx c (dataset i) q idx}).toReal

/-- When `idx₀` is the unique valid `c`-ANN index in `dataset i` for query `q`, the success
probability of `S` equals `(S.decode q).densityProb (S.encode i) idx₀`. -/
theorem IndexQuantumSketch.annSuccessProb_eq_of_unique {DatasetIdx X : Type*}
    [PseudoMetricSpace X] {n m : ℕ}
    (S : IndexQuantumSketch DatasetIdx X n m) {c : ℝ} {dataset : DatasetIdx → Fin n → X}
    {i : DatasetIdx} {q : X} {idx₀ : Fin n}
    (huniq : ∀ idx : Fin n, IsApproxNearestNeighborIdx c (dataset i) q idx ↔ idx = idx₀) :
    S.annSuccessProb c dataset i q = (S.decode q).densityProb (S.encode i) idx₀ := by
  have hset : {idx : Fin n | IsApproxNearestNeighborIdx c (dataset i) q idx} = {idx₀} := by
    ext idx
    exact huniq idx
  rw [IndexQuantumSketch.annSuccessProb, hset, PMF.toOuterMeasure_apply_singleton,
    POVM.measureDensity_apply,
    ENNReal.toReal_ofReal
      ((S.decode q).densityProb_nonneg (S.isDensityMatrix_encode i).posSemidef idx₀)]

/-- A Boolean-outputting `m`-qubit quantum sketch for decision queries on a query domain `Q`
(Section 4, Proposition 1, `main.tex:375-381`). -/
structure DecisionQuantumSketch (DatasetIdx Q : Type*) (m : ℕ) where
  /-- Encoder mapping each dataset index `i` to an `m`-qubit density matrix `ρ_i`. -/
  encode : DatasetIdx → Matrix (QubitSpace m) (QubitSpace m) ℂ
  /-- Every encoded state is a valid density matrix. -/
  isDensityMatrix_encode : ∀ i, IsDensityMatrix (encode i)
  /-- Query-dependent two-outcome POVM returning a decision bit. -/
  decode : Q → POVM Bool (QubitSpace m)

/-! ### Definition 3: Quantum Random Access Codes -/

/-- A generalized `(n, ι, p)`-quantum random access code encoding `n`-bit strings into density
matrices on `ℂ^ι` so that every coordinate `i : Fin n` can be recovered with probability at
least `p` (Definition 3, `main.tex:168-170`, generalized to arbitrary finite Hilbert space
basis `ι`). -/
structure GenQRAC (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℝ) where
  /-- Encoder mapping each `n`-bit string `x` to a density matrix `ρ_x` on `ℂ^ι`. -/
  encode : (Fin n → Bool) → Matrix ι ι ℂ
  /-- Every encoded state `ρ_x` is a valid density matrix. -/
  isDensityMatrix_encode : ∀ x, IsDensityMatrix (encode x)
  /-- Decoding POVM `M_i` for coordinate `i : Fin n`. -/
  decode : Fin n → POVM Bool ι
  /-- Worst-case recovery guarantee: for every `x` and `i`, measuring `ρ_x` with `M_i` returns
  `x i` with probability at least `p`. -/
  success_prob : ∀ (x : Fin n → Bool) (i : Fin n), p ≤ (decode i).densityProb (encode x) (x i)

/-- An `(n, m, p)`-quantum random access code (`(n, m, p)`-QRAC) encoding `n`-bit strings into
`m`-qubit density matrices (Definition 3, `main.tex:168-170`). -/
abbrev QRAC (n m : ℕ) (p : ℝ) : Type :=
  GenQRAC n (QubitSpace m) p

end Papers.arxiv_2602_19259
