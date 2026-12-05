module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00406.AxiomConsequences
public import Papers.arxiv_2603_00406.Comparison
public import Papers.arxiv_2603_00406.Concentration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Axiom Separations, Local-Unitary Covariance, and Concrete Quantum Distance Examples

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsection 4.2 Remark on axiomatic perspective, Subsection 4.7 concrete
examples on Bell states, two-qubit reference states, and high-dimensional Haar-random states,
Section 5 framework relationships and axiom separations, and Section 6(iii) pure-entropy
pseudometrics) under standard Lean axioms:

1. **Measurement `ℓ²` bridge and local-unitary covariance of `entanglementDist`**: identification
   `povmL2Dist E p q = measurementDistL2 E p q`, local tensor-product unitary action
   `localBipartiteUnitary m n UA UB` on `TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)`,
   local-unitary invariance of `entanglementEntropy` and `entanglementDist`, failure of global
   `U(4)` invariance `not_isUnitaryInvariantDist_entanglementDist`, superposition sensitivity
   `isSuperpositionSensitive_entanglementDist`, and summary
   `entanglementDist_axiomatic_perspective`.
2. **Axiom-separation witnesses and pure-entropy pseudometric**: failure of superposition
   sensitivity and unitary invariance for `measurementDistL2 (computationalBasisPOVM 1)`, the
   pure-entropy pseudometric `entropyOnlyDist m n p q = |E(p) - E(q)|` (satisfying `IsNonnegDist`,
   `IsSymmDist`, `IsTriangleDist`, and local-unitary invariance, while failing
   `IsNonDegenerateDist`, `IsSuperpositionSensitive`, and `IsUnitaryInvariantDist` on two qubits),
   and unified classification summary `axiom_classification_and_separations`.
3. **Concrete examples**:
   - Two-qubit Bell states `[Φ⁺]` and `[Φ⁻]` (`bell_states_entanglement_example`): identical
     maximally mixed reduced density matrices `(1 / 2) I₂`, `d_FS = π / 2`, `E = log 2`, vanishing
     entropy difference, and `d_E = π / 2`.
   - Separable two-qubit state `[01]` against `[Φ⁺]` (`two_qubit_reference_state_example`):
     `IsSeparableRay 1 1 twoQubitZeroOneRay`, `d_FS = π / 2`, `E([01]) = 0`, entropy gap `log 2`,
     and normalized entanglement-geometric combination `(π / 2) ^ 2 + 1 > 0`.
   - Haar-random pure states in `ℂ^{1000}` (`high_dimensional_random_states_1000`): non-asymptotic
     Gamma/Beta sandwich bounds on `expectedHaarOverlap 1000`, tight numerical enclosure
     `0.028 < expectedHaarOverlap 1000 < 0.029`, `arccos` proximity to `π / 2`, and sub-Gaussian
     tail bound `2 exp (-(2000 / π ^ 2) ε ^ 2)`.

## Main declarations

* `Papers.«arxiv-2603.00406».povmL2Dist_eq_measurementDistL2`
* `Papers.«arxiv-2603.00406».localBipartiteUnitary`,
  `entanglementEntropy_localBipartiteUnitary`, `entanglementDist_localBipartiteUnitary`,
  `not_isUnitaryInvariantDist_entanglementDist`, `isSuperpositionSensitive_entanglementDist`,
  `entanglementDist_axiomatic_perspective`
* `Papers.«arxiv-2603.00406».not_isSuperpositionSensitive_measurementDistL2_computationalBasis`,
  `not_isUnitaryInvariantDist_measurementDistL2_computationalBasis`,
  `entropyOnlyDist`, `entropyOnlyDist_pseudometric_and_not_metric`,
  `not_isNonDegenerateDist_entropyOnlyDist`, `not_isSuperpositionSensitive_entropyOnlyDist`,
  `axiom_classification_and_separations`
* `Papers.«arxiv-2603.00406».bell_states_entanglement_example`,
  `twoQubitZeroOne`, `twoQubitZeroOneRay`, `two_qubit_reference_state_example`,
  `arccos_expectedHaarOverlap_1000_window`, `high_dimensional_random_states_1000`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 4.2
Remark (`lines 1756–1765`), Subsection 4.7 Examples 1, 3, and 4 (`lines 2111–2131`, `2152–2191`),
Section 5 (`\label{sec:rel}`, `lines 2215–2243`), and Section 6(iii) (`lines 2256–2260`).

## Formalization notes

In Subsection 4.7 (`main.tex`, `arXiv:2603.00406v1`, lines 2180–2191), evaluating the Subsection
4.6 overlap formula at `d = 1000` with constant `π / 4` yields `π / (4 √1000) ≈ 0.025` and
`arccos 0.025 ≈ 1.545`. As established in `Papers.«arxiv-2603.00406».Concentration`
(`expectedHaarOverlap_succ`, `expectedHaarOverlap_sub_bounds`), the exact `Beta(1, 999)` law gives
`expectedHaarOverlap 1000 = √π / (2 √1000) + O(1000^{-3/2}) ∈ (0.028, 0.029)`, for which
`arccos (expectedHaarOverlap 1000) ∈ (1.54, π / 2)` and
`|arccos (expectedHaarOverlap 1000) - π / 2| < 0.03` (`high_dimensional_random_states_1000`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Metric Set
open scoped ComplexOrder InnerProductSpace Kronecker

namespace Papers.arxiv_2603_00406

/-! ### 1. Measurement Bridge and Local-Unitary Covariance of `entanglementDist` -/

section LocalUnitaryAndAxiomaticPerspective

/-- Identification of the `ℓ²` POVM distinguishability distance `povmL2Dist` with the contextual
measurement pseudometric `measurementDistL2`. -/
@[simp, grind =]
theorem povmL2Dist_eq_measurementDistL2 {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p q : TauCeti.ComplexProjectiveSpace n) :
    povmL2Dist E p q = measurementDistL2 E p q := by
  rw [povmL2Dist_def, measurementDistL2_def]

/-- Local tensor-product unitary `U_A ⊗ U_B` transported along `bipartiteIndexEquiv m n` into
`Matrix.unitaryGroup (Fin ((m + 1) * (n + 1) - 1 + 1)) ℂ`, acting on bipartite projective space
`ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)`. -/
def localBipartiteUnitary (m n : ℕ)
    (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    Matrix.unitaryGroup (Fin ((m + 1) * (n + 1) - 1 + 1)) ℂ :=
  ⟨((kronUnitary UA UB : Matrix (Fin (m + 1) × Fin (n + 1))
      (Fin (m + 1) × Fin (n + 1)) ℂ)).submatrix
        (bipartiteIndexEquiv m n).symm (bipartiteIndexEquiv m n).symm, by
    let e := bipartiteIndexEquiv m n
    let K : Matrix (Fin (m + 1) × Fin (n + 1)) (Fin (m + 1) × Fin (n + 1)) ℂ := kronUnitary UA UB
    have hKK : K * Kᴴ = 1 := by
      simpa only [K, Matrix.star_eq_conjTranspose] using
        Unitary.mul_star_self_of_mem (kronUnitary UA UB).2
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change K.submatrix e.symm e.symm * (K.submatrix e.symm e.symm)ᴴ = 1
    have hconj : (K.submatrix e.symm e.symm)ᴴ = Kᴴ.submatrix e.symm e.symm := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, Matrix.submatrix_mul_equiv, hKK]
    ext i j
    simp [Matrix.one_apply]⟩

theorem localBipartiteUnitary_def (m n : ℕ)
    (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    (localBipartiteUnitary m n UA UB :
      Matrix (Fin ((m + 1) * (n + 1) - 1 + 1)) (Fin ((m + 1) * (n + 1) - 1 + 1)) ℂ) =
      ((kronUnitary UA UB : Matrix (Fin (m + 1) × Fin (n + 1))
        (Fin (m + 1) × Fin (n + 1)) ℂ)).submatrix
          (bipartiteIndexEquiv m n).symm (bipartiteIndexEquiv m n).symm := by
  unfold localBipartiteUnitary; rfl

private lemma toLinearIsometryEquiv_localBipartiteUnitary_bipartiteVecEquiv (m n : ℕ)
    (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (localBipartiteUnitary m n UA UB)
        (bipartiteVecEquiv m n ψ) =
      bipartiteVecEquiv m n
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (kronUnitary UA UB) ψ) := by
  let e := bipartiteIndexEquiv m n
  ext i; rw [bipartiteVecEquiv_def]
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Matrix.mulVec, dotProduct, localBipartiteUnitary_def,
    Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm
    (fun pq ↦ (kronUnitary UA UB : Matrix _ _ ℂ) (e.symm i) pq * ψ.ofLp pq)

private lemma localBipartiteUnitary_smul_bipartiteRay {m n : ℕ}
    (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (ψ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) 1) :
    localBipartiteUnitary m n UA UB • bipartiteRay ψ =
      bipartiteRay (Matrix.UnitaryGroup.toLinearIsometryEquiv (kronUnitary UA UB) • ψ) := by
  rw [bipartiteRay_def, bipartiteRay_def, TauCeti.ComplexProjectiveSpace.smul_mk]
  refine congrArg (TauCeti.ComplexProjectiveSpace.mk ((m + 1) * (n + 1) - 1)) (Subtype.ext ?_)
  rw [LinearIsometryEquiv.coe_smul_unitSphere]; dsimp only
  rw [LinearIsometryEquiv.coe_smul_unitSphere]
  exact toLinearIsometryEquiv_localBipartiteUnitary_bipartiteVecEquiv m n UA UB ψ.1

/-- Local unitary transformations `U_A ⊗ U_B` preserve the bipartite entanglement entropy
`entanglementEntropy m n`. -/
@[simp, grind =]
theorem entanglementEntropy_localBipartiteUnitary (m n : ℕ)
    (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementEntropy m n (localBipartiteUnitary m n UA UB • p) = entanglementEntropy m n p := by
  obtain ⟨ψ, rfl⟩ := bipartiteRay_surjective m n p
  rw [localBipartiteUnitary_smul_bipartiteRay, entanglementEntropy_bipartiteRay,
    entanglementEntropy_bipartiteRay, LinearIsometryEquiv.coe_smul_unitSphere,
    entanglementEntropyVec_local_unitary]

/-- Covariance (invariance) of the entanglement-sensitive distance `entanglementDist m n` under
local tensor-product unitaries `U_A ⊗ U_B`. -/
@[simp, grind =]
theorem entanglementDist_localBipartiteUnitary (m n : ℕ)
    (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entanglementDist m n
        (localBipartiteUnitary m n UA UB • p) (localBipartiteUnitary m n UA UB • q) =
      entanglementDist m n p q := by
  rw [entanglementDist_def, entanglementDist_def,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul,
    entanglementEntropy_localBipartiteUnitary, entanglementEntropy_localBipartiteUnitary]

/-- The entanglement-sensitive distance `entanglementDist m n` satisfies superposition sensitivity
on `ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)`. -/
theorem isSuperpositionSensitive_entanglementDist (m n : ℕ) :
    IsSuperpositionSensitive (entanglementDist m n) := by
  obtain ⟨h0, _, hnd, _⟩ := (isProjectiveMetric_iff _).mp (isProjectiveMetric_entanglementDist m n)
  exact isSuperpositionSensitive_of_isNonnegDist_isNonDegenerateDist _ h0 hnd

/-- Fubini–Study distance between the orthogonal two-qubit Bell rays `[Φ⁺]` and `[Φ⁻]` equals
`π / 2`. -/
@[simp]
theorem fubiniStudyDist_bellPlusRay_bellMinusRay :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist bellPlusRay bellMinusRay = Real.pi / 2 :=
  TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_pi_div_two_iff.mpr
    isOrthogonal_bellPlusRay_bellMinusRay

/-- Entanglement-sensitive distance between the two-qubit Bell rays `[Φ⁺]` and `[Φ⁻]` equals
`π / 2`. -/
@[simp]
theorem entanglementDist_bellPlusRay_bellMinusRay :
    entanglementDist 1 1 bellPlusRay bellMinusRay = Real.pi / 2 := by
  rw [entanglementDist_def, fubiniStudyDist_bellPlusRay_bellMinusRay,
    entanglementEntropy_bellPlusRay, entanglementEntropy_bellMinusRay, sub_self, abs_zero,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos Real.pi_pos).le]

/-- On two qubits (`m = n = 1`, projective space `ℂP³`), `entanglementDist 1 1` is not invariant
under the full global unitary group `U(4)`, because orthogonal pairs with equal entanglement
entropy have `d_E = π / 2` whereas orthogonal pairs with entanglement gap `log 2` have
`d_E = √((π / 2) ^ 2 + (log 2) ^ 2) > π / 2`. -/
theorem not_isUnitaryInvariantDist_entanglementDist :
    ¬ IsUnitaryInvariantDist (entanglementDist 1 1) := by
  intro hunit
  obtain ⟨f, _, hf⟩ := overlap_dependence hunit
  obtain ⟨p, q, hprob, _, _, hgt⟩ := exists_orthogonal_rays_entanglementDist_gt_pi_div_two
  have hpq_in : TauCeti.ComplexProjectiveSpace.innerNorm p q = 0 := by
    rwa [projectiveTransitionProb_def, sq_eq_zero_iff] at hprob
  have hbell_in : TauCeti.ComplexProjectiveSpace.innerNorm bellPlusRay bellMinusRay = 0 :=
    TauCeti.ComplexProjectiveSpace.isOrthogonal_iff.mp isOrthogonal_bellPlusRay_bellMinusRay
  have h1 : entanglementDist 1 1 bellPlusRay bellMinusRay = f 0 := by
    rw [hf bellPlusRay bellMinusRay, hbell_in]
  have h2 : entanglementDist 1 1 p q = f 0 := by rw [hf p q, hpq_in]
  rw [entanglementDist_bellPlusRay_bellMinusRay] at h1; linarith

/-- Axiomatic summary for the entanglement-sensitive distance `entanglementDist m n` (`1 ≤ m`,
`1 ≤ n`): (i) projective metric structure and local-unitary `U_A ⊗ U_B` covariance, (ii)
superposition sensitivity and entanglement awareness, and (iii) Lipschitz continuity with respect
to `fubiniStudyDist`. -/
theorem entanglementDist_axiomatic_perspective {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsProjectiveMetric (entanglementDist m n) ∧
    (∀ (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
      (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)),
        entanglementDist m n
            (localBipartiteUnitary m n UA UB • p)
            (localBipartiteUnitary m n UA UB • q) =
          entanglementDist m n p q) ∧
    IsSuperpositionSensitive (entanglementDist m n) ∧
    IsEntanglementAwareDist m n (entanglementDist m n) ∧
    (∀ p q r : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
      |entanglementDist m n p r - entanglementDist m n q r| ≤
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q +
          19 * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q *
            Real.log (min (m + 1) (n + 1))) :=
  ⟨isProjectiveMetric_entanglementDist m n,
    entanglementDist_localBipartiteUnitary m n,
    isSuperpositionSensitive_entanglementDist m n,
    entanglementDist_isEntanglementAware hm hn,
    entanglementDist_continuity m n⟩

end LocalUnitaryAndAxiomaticPerspective

/-! ### 2. Axiom-Separation Witnesses and Pure-Entropy Pseudometric -/

section AxiomSeparations

/-- The computational-basis `ℓ²` measurement pseudometric on a single qubit fails superposition
sensitivity, because the orthogonal coherent superpositions `[+]` and `[-]` induce identical
computational-basis Born probabilities `(1 / 2, 1 / 2)` and hence zero measurement distance. -/
theorem not_isSuperpositionSensitive_measurementDistL2_computationalBasis :
    ¬ IsSuperpositionSensitive (measurementDistL2 (computationalBasisPOVM 1)) := by
  intro hsup
  obtain ⟨heq, hpos⟩ := superpositionSensitive_dist_rayPlus_rayMinus_pos hsup
  have hzero : measurementDistL2 (computationalBasisPOVM 1) rayPlus rayMinus = 0 :=
    (measurementDistL2_eq_zero_iff (computationalBasisPOVM 1) rayPlus rayMinus).mpr heq
  linarith

/-- The computational-basis `ℓ²` measurement pseudometric on a single qubit fails unitary
invariance, since the orthogonal computational-basis rays `[0]` and `[1]` have positive
measurement distance whereas their Hadamard-rotated orthogonal images `[+]` and `[-]` have zero
measurement distance. -/
theorem not_isUnitaryInvariantDist_measurementDistL2_computationalBasis :
    ¬ IsUnitaryInvariantDist (measurementDistL2 (computationalBasisPOVM 1)) := by
  intro hunit
  obtain ⟨f, _, hf⟩ := overlap_dependence hunit
  let p₀ : TauCeti.ComplexProjectiveSpace 1 :=
    TauCeti.ComplexProjectiveSpace.mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩
  let p₁ : TauCeti.ComplexProjectiveSpace 1 :=
    TauCeti.ComplexProjectiveSpace.mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩
  have horth01 : TauCeti.ComplexProjectiveSpace.IsOrthogonal p₀ p₁ := by
    rw [TauCeti.ComplexProjectiveSpace.isOrthogonal_mk_iff]
    simp [EuclideanSpace.inner_single_right]
  have hf0_zero : f 0 = 0 := by
    have hpm : measurementDistL2 (computationalBasisPOVM 1) rayPlus rayMinus = 0 :=
      (measurementDistL2_eq_zero_iff (computationalBasisPOVM 1) rayPlus rayMinus).mpr fun m ↦ by
        rw [bornProbPure_computationalBasisPOVM_rayPlus,
          bornProbPure_computationalBasisPOVM_rayMinus]
    rwa [hf rayPlus rayMinus,
      TauCeti.ComplexProjectiveSpace.isOrthogonal_iff.mp isOrthogonal_rayPlus_rayMinus] at hpm
  have hprob0 : bornProbPure (computationalBasisPOVM 1) p₀ 0 = 1 := by
    rw [bornProbPure_computationalBasisPOVM]; simp [EuclideanSpace.single]
  have hprob1 : bornProbPure (computationalBasisPOVM 1) p₁ 0 = 0 := by
    rw [bornProbPure_computationalBasisPOVM]; simp [EuclideanSpace.single]
  have hne0 : measurementDistL2 (computationalBasisPOVM 1) p₀ p₁ ≠ 0 := fun h0 ↦ by
    linarith [(measurementDistL2_eq_zero_iff (computationalBasisPOVM 1) p₀ p₁).mp h0 0]
  have hval : measurementDistL2 (computationalBasisPOVM 1) p₀ p₁ = 0 := by
    rw [hf p₀ p₁, TauCeti.ComplexProjectiveSpace.isOrthogonal_iff.mp horth01, hf0_zero]
  exact hne0 hval

/-- Pure-entropy pseudometric `|E(p) - E(q)|` measuring only the difference of subsystem von
Neumann entropies without a geometric Fubini–Study term. -/
def entropyOnlyDist (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) : ℝ :=
  |entanglementEntropy m n p - entanglementEntropy m n q|

theorem entropyOnlyDist_def (m n : ℕ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entropyOnlyDist m n p q = |entanglementEntropy m n p - entanglementEntropy m n q| := by
  unfold entropyOnlyDist; rfl

/-- Non-negativity of `entropyOnlyDist m n`. -/
theorem isNonnegDist_entropyOnlyDist (m n : ℕ) : IsNonnegDist (entropyOnlyDist m n) :=
  (isNonnegDist_def _).mpr fun p q ↦ by rw [entropyOnlyDist_def]; exact abs_nonneg _

/-- Symmetry of `entropyOnlyDist m n`. -/
theorem isSymmDist_entropyOnlyDist (m n : ℕ) : IsSymmDist (entropyOnlyDist m n) :=
  (isSymmDist_def _).mpr fun p q ↦ by rw [entropyOnlyDist_def, entropyOnlyDist_def, abs_sub_comm]

/-- Triangle inequality for `entropyOnlyDist m n`. -/
theorem isTriangleDist_entropyOnlyDist (m n : ℕ) : IsTriangleDist (entropyOnlyDist m n) :=
  (isTriangleDist_def _).mpr fun p q r ↦ by
    rw [entropyOnlyDist_def, entropyOnlyDist_def, entropyOnlyDist_def]; exact abs_sub_le _ _ _

/-- Invariance of `entropyOnlyDist m n` under local tensor-product unitaries `U_A ⊗ U_B`. -/
@[simp, grind =]
theorem entropyOnlyDist_localBipartiteUnitary (m n : ℕ)
    (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    entropyOnlyDist m n
        (localBipartiteUnitary m n UA UB • p) (localBipartiteUnitary m n UA UB • q) =
      entropyOnlyDist m n p q := by
  rw [entropyOnlyDist_def, entropyOnlyDist_def,
    entanglementEntropy_localBipartiteUnitary, entanglementEntropy_localBipartiteUnitary]

/-- The pure-entropy pseudometric vanishes between the distinct Bell rays `[Φ⁺]` and `[Φ⁻]`. -/
@[simp]
theorem entropyOnlyDist_bellPlusRay_bellMinusRay :
    entropyOnlyDist 1 1 bellPlusRay bellMinusRay = 0 := by
  rw [entropyOnlyDist_def, entanglementEntropy_bellPlusRay, entanglementEntropy_bellMinusRay,
    sub_self, abs_zero]

/-- On two qubits (`m = n = 1`), `entropyOnlyDist 1 1` fails non-degeneracy because
`bellPlusRay ≠ bellMinusRay` while `entropyOnlyDist 1 1 bellPlusRay bellMinusRay = 0`. -/
theorem not_isNonDegenerateDist_entropyOnlyDist :
    ¬ IsNonDegenerateDist (entropyOnlyDist 1 1) := fun hnd ↦
  bellPlusRay_ne_bellMinusRay
    (((isNonDegenerateDist_def _).mp hnd bellPlusRay bellMinusRay).mp
      entropyOnlyDist_bellPlusRay_bellMinusRay)

/-- On two qubits (`m = n = 1`), `entropyOnlyDist 1 1` is not a projective metric. -/
theorem not_isProjectiveMetric_entropyOnlyDist :
    ¬ IsProjectiveMetric (entropyOnlyDist 1 1) := fun hm ↦
  not_isNonDegenerateDist_entropyOnlyDist ((isProjectiveMetric_iff _).mp hm).2.2.1

/-- On two qubits (`m = n = 1`), `entropyOnlyDist 1 1` fails superposition sensitivity: `[Φ⁺]` and
`[Φ⁻]` are distinct coherent superpositions `(|00⟩ ± |11⟩) / √2` of the orthogonal product vectors
`|00⟩` and `|11⟩`, yet `entropyOnlyDist 1 1 bellPlusRay bellMinusRay = 0`. -/
theorem not_isSuperpositionSensitive_entropyOnlyDist :
    ¬ IsSuperpositionSensitive (entropyOnlyDist 1 1) := by
  intro hsup
  let u₀₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    ketProd (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  let u₁₁ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    ketProd (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  let v₁ : EuclideanSpace ℂ (Fin 4) := bipartiteVecEquiv 1 1 u₀₀
  let v₂ : EuclideanSpace ℂ (Fin 4) := bipartiteVecEquiv 1 1 u₁₁
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁, u₀₀, norm_ketProd]
  have hv₂ : ‖v₂‖ = 1 := by simp [v₂, u₁₁, norm_ketProd]
  have horth : ⟪v₁, v₂⟫_ℂ = 0 := by
    dsimp [v₁, v₂]; rw [LinearIsometryEquiv.inner_map_map]
    simp [u₀₀, u₁₁, inner_ketProd, EuclideanSpace.inner_single_right]
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hc_norm : ‖c‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    dsimp [c]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hc_neg_norm : ‖c‖ ^ 2 + ‖-c‖ ^ 2 = 1 := by rw [norm_neg]; exact hc_norm
  have hvec_plus : c • v₁ + c • v₂ = bipartiteVecEquiv 1 1 bellPlus := by
    dsimp [v₁, v₂, c]
    rw [bellPlus_def, bellState_def, one_smul, smul_add, map_add, map_smul, map_smul]
  have hvec_minus : c • v₁ + (-c) • v₂ = bipartiteVecEquiv 1 1 bellMinus := by
    dsimp [v₁, v₂, c]
    rw [bellMinus_def, bellState_def, neg_one_smul, smul_add, smul_neg, ← neg_smul,
      map_add, map_smul, map_smul]
  have hray_plus :
      TauCeti.ComplexProjectiveSpace.ofNeZero (c • v₁ + c • v₂)
          (superposition_ne_zero hv₁ hv₂ horth hc_norm) = bellPlusRay := by
    have hs : bellPlusRay = TauCeti.ComplexProjectiveSpace.ofNeZero
        (bipartiteVecEquiv 1 1 bellPlus) (by
          rw [← hvec_plus]; exact superposition_ne_zero hv₁ hv₂ horth hc_norm) := by
      rw [bellPlusRay_def, bipartiteRay_def]
      exact (TauCeti.ComplexProjectiveSpace.ofNeZero_coe_sphere
        ⟨bipartiteVecEquiv 1 1 bellPlus, by simp [norm_bellPlus]⟩).symm
    rw [hs]; congr 1
  have hray_minus :
      TauCeti.ComplexProjectiveSpace.ofNeZero (c • v₁ + (-c) • v₂)
          (superposition_ne_zero hv₁ hv₂ horth hc_neg_norm) = bellMinusRay := by
    have hs : bellMinusRay = TauCeti.ComplexProjectiveSpace.ofNeZero
        (bipartiteVecEquiv 1 1 bellMinus) (by
          rw [← hvec_minus]; exact superposition_ne_zero hv₁ hv₂ horth hc_neg_norm) := by
      rw [bellMinusRay_def, bipartiteRay_def]
      exact (TauCeti.ComplexProjectiveSpace.ofNeZero_coe_sphere
        ⟨bipartiteVecEquiv 1 1 bellMinus, by simp [norm_bellMinus]⟩).symm
    rw [hs]; congr 1
  have hpos := (isSuperpositionSensitive_def (entropyOnlyDist 1 1)).mp hsup hv₁ hv₂ horth
    hc_norm hc_neg_norm (by rw [hray_plus, hray_minus]; exact bellPlusRay_ne_bellMinusRay)
  rw [hray_plus, hray_minus, entropyOnlyDist_bellPlusRay_bellMinusRay] at hpos; linarith

/-- On two qubits (`m = n = 1`), `entropyOnlyDist 1 1` is neither globally unitarily invariant nor
entanglement-aware (since states with identical reduced density matrices automatically have equal
von Neumann entropies). -/
theorem not_isUnitaryInvariant_and_not_entanglementAware_entropyOnlyDist :
    ¬ IsUnitaryInvariantDist (entropyOnlyDist 1 1) ∧
    ∀ m n : ℕ, ¬ IsEntanglementAwareDist m n (entropyOnlyDist m n) := by
  refine ⟨fun hunit ↦ ?_, fun m n hent ↦ ?_⟩
  · obtain ⟨f, _, hf⟩ := overlap_dependence hunit
    obtain ⟨p, q, hprob, hfs, hent_d, _⟩ := exists_orthogonal_rays_entanglementDist_gt_pi_div_two
    have hpq_in : TauCeti.ComplexProjectiveSpace.innerNorm p q = 0 := by
      rwa [projectiveTransitionProb_def, sq_eq_zero_iff] at hprob
    have hf0_zero : f 0 = 0 := by
      have h := hf bellPlusRay bellMinusRay
      rwa [entropyOnlyDist_bellPlusRay_bellMinusRay,
        TauCeti.ComplexProjectiveSpace.isOrthogonal_iff.mp isOrthogonal_bellPlusRay_bellMinusRay,
        eq_comm] at h
    have hpq_zero : entropyOnlyDist 1 1 p q = 0 := by rw [hf p q, hpq_in, hf0_zero]
    rw [entanglementDist_def, hfs, ← entropyOnlyDist_def, hpq_zero, zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq (half_pos Real.pi_pos).le] at hent_d
    have hlt : Real.pi / 2 < Real.sqrt ((Real.pi / 2) ^ 2 + Real.log 2 ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (half_pos Real.pi_pos).le]
      exact Real.sqrt_lt_sqrt (by positivity)
        (lt_add_of_pos_right _ (sq_pos_of_pos (Real.log_pos one_lt_two)))
    linarith
  · obtain ⟨p, q, hL, _, hpos⟩ := (isEntanglementAwareDist_def m n _).mp hent
    rw [entropyOnlyDist_def, entanglementEntropy_def, entanglementEntropy_def, hL, sub_self,
      abs_zero] at hpos; linarith

/-- Complete pseudometric vs. metric characterization of `entropyOnlyDist`: for every `m, n`, it is
a local-unitary-invariant pseudometric (`IsNonnegDist`, `IsSymmDist`, `IsTriangleDist`), whereas on
two qubits (`m = n = 1`) it fails both `IsNonDegenerateDist` and `IsSuperpositionSensitive`. -/
theorem entropyOnlyDist_pseudometric_and_not_metric :
    (∀ m n : ℕ,
      IsNonnegDist (entropyOnlyDist m n) ∧ IsSymmDist (entropyOnlyDist m n) ∧
      IsTriangleDist (entropyOnlyDist m n) ∧
      ∀ (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
        (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)),
          entropyOnlyDist m n
              (localBipartiteUnitary m n UA UB • p) (localBipartiteUnitary m n UA UB • q) =
            entropyOnlyDist m n p q) ∧
    ¬ IsNonDegenerateDist (entropyOnlyDist 1 1) ∧
    ¬ IsSuperpositionSensitive (entropyOnlyDist 1 1) :=
  ⟨fun m n ↦ ⟨isNonnegDist_entropyOnlyDist m n, isSymmDist_entropyOnlyDist m n,
    isTriangleDist_entropyOnlyDist m n, entropyOnlyDist_localBipartiteUnitary m n⟩,
    not_isNonDegenerateDist_entropyOnlyDist, not_isSuperpositionSensitive_entropyOnlyDist⟩

/-- Unified axiom-compliance and axiom-separation classification across the five pure-state
distance families (`fubiniStudyDist`, `buresDistPure`, `measurementDistL2`, `entanglementDist`, and
`entropyOnlyDist`). -/
theorem axiom_classification_and_separations :
    (∀ n : ℕ,
      IsQuantumInspiredMetric (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      IsTwoLevelGeodesicAdditive (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n))) ∧
    ((∀ n : ℕ, IsQuantumInspiredMetric (buresDistPure (n := n))) ∧
      ¬ IsTwoLevelGeodesicAdditive (buresDistPure (n := 1))) ∧
    ((∀ (n : ℕ) {α : Type} [Fintype α] (E : POVM (Fin (n + 1)) α),
        IsNonnegDist (measurementDistL2 E) ∧ IsSymmDist (measurementDistL2 E) ∧
          IsTriangleDist (measurementDistL2 E) ∧
          IsMeasurementContextualDist E (measurementDistL2 E)) ∧
      ¬ IsSuperpositionSensitive (measurementDistL2 (computationalBasisPOVM 1)) ∧
      ¬ IsUnitaryInvariantDist (measurementDistL2 (computationalBasisPOVM 1))) ∧
    ((∀ m n : ℕ, IsProjectiveMetric (entanglementDist m n) ∧
        IsSuperpositionSensitive (entanglementDist m n)) ∧
      IsEntanglementAwareDist 1 1 (entanglementDist 1 1) ∧
      ¬ IsUnitaryInvariantDist (entanglementDist 1 1)) ∧
    (IsNonnegDist (entropyOnlyDist 1 1) ∧ IsSymmDist (entropyOnlyDist 1 1) ∧
      IsTriangleDist (entropyOnlyDist 1 1) ∧
      ¬ IsNonDegenerateDist (entropyOnlyDist 1 1) ∧
      ¬ IsSuperpositionSensitive (entropyOnlyDist 1 1)) := by
  refine ⟨fun n ↦ (canonical_examples_admissible n).1.2.2.2,
    ⟨fun n ↦ (canonical_examples_admissible n).2.2.2.2,
      buresDistPure_profile_and_not_geodesicAdditive.2.2.2.2.2⟩,
    ⟨fun n α _ E ↦ ⟨(measurementDistL2_pseudometric_and_contextual E).1,
        (measurementDistL2_pseudometric_and_contextual E).2.1,
        (measurementDistL2_pseudometric_and_contextual E).2.2.1,
        (measurementDistL2_pseudometric_and_contextual E).2.2.2.1⟩,
      not_isSuperpositionSensitive_measurementDistL2_computationalBasis,
      not_isUnitaryInvariantDist_measurementDistL2_computationalBasis⟩,
    ⟨fun m n ↦ ⟨isProjectiveMetric_entanglementDist m n,
        isSuperpositionSensitive_entanglementDist m n⟩,
      entanglementDist_isEntanglementAware le_rfl le_rfl,
      not_isUnitaryInvariantDist_entanglementDist⟩,
    ⟨isNonnegDist_entropyOnlyDist 1 1, isSymmDist_entropyOnlyDist 1 1,
      isTriangleDist_entropyOnlyDist 1 1, not_isNonDegenerateDist_entropyOnlyDist,
      not_isSuperpositionSensitive_entropyOnlyDist⟩⟩

end AxiomSeparations

/-! ### 3. Concrete Examples: Bell States, Two-Qubit Reference State, and `ℂ^{1000}` -/

section ConcreteExamples

/-- Two-qubit Bell states `[Φ⁺]` and `[Φ⁻]` have identical maximally mixed reduced density matrices
`(1 / 2) I₂` on both subsystems and equal entanglement entropy `log 2` (so their entropy gap
vanishes), while their Fubini–Study and entanglement-sensitive distances both equal `π / 2`. -/
theorem bell_states_entanglement_example :
    (reducedDensityLeft 1 1 bellPlusRay = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      reducedDensityLeft 1 1 bellMinusRay = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (reducedDensityRight 1 1 bellPlusRay = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      reducedDensityRight 1 1 bellMinusRay = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist bellPlusRay bellMinusRay = Real.pi / 2 ∧
    (entanglementEntropy 1 1 bellPlusRay = Real.log 2 ∧
      entanglementEntropy 1 1 bellMinusRay = Real.log 2) ∧
    |entanglementEntropy 1 1 bellPlusRay - entanglementEntropy 1 1 bellMinusRay| = 0 ∧
    entanglementDist 1 1 bellPlusRay bellMinusRay = Real.pi / 2 := by
  have hsmul : (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; simp [Complex.real_smul]
  refine ⟨⟨reducedDensityLeft_bellPlusRay.trans hsmul,
      reducedDensityLeft_bellMinusRay.trans hsmul⟩,
    ⟨reducedDensityRight_bellPlusRay.trans hsmul,
      reducedDensityRight_bellMinusRay.trans hsmul⟩,
    fubiniStudyDist_bellPlusRay_bellMinusRay,
    ⟨entanglementEntropy_bellPlusRay, entanglementEntropy_bellMinusRay⟩,
    by simp,
    entanglementDist_bellPlusRay_bellMinusRay⟩

/-- Two-qubit computational basis vector `|01⟩ = |0⟩ ⊗ |1⟩` in
`EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
def twoQubitZeroOne : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  ketProd (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1)

theorem twoQubitZeroOne_def :
    twoQubitZeroOne =
      ketProd (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1) := by
  unfold twoQubitZeroOne; rfl

/-- Unit norm `‖|01⟩‖ = 1` of the two-qubit computational basis state `twoQubitZeroOne`. -/
theorem norm_twoQubitZeroOne : ‖twoQubitZeroOne‖ = 1 := by
  rw [twoQubitZeroOne_def, norm_ketProd]; simp

/-- Projective ray `[01]` of the separable two-qubit product state `|01⟩ = |0⟩ ⊗ |1⟩` in
`ComplexProjectiveSpace 3`. -/
def twoQubitZeroOneRay : TauCeti.ComplexProjectiveSpace 3 :=
  bipartiteRay (m := 1) (n := 1)
    ⟨twoQubitZeroOne, mem_sphere_zero_iff_norm.mpr norm_twoQubitZeroOne⟩

theorem twoQubitZeroOneRay_def :
    twoQubitZeroOneRay =
      bipartiteRay (m := 1) (n := 1)
        ⟨twoQubitZeroOne, mem_sphere_zero_iff_norm.mpr norm_twoQubitZeroOne⟩ := by
  unfold twoQubitZeroOneRay; rfl

/-- Separability of the two-qubit product ray `twoQubitZeroOneRay`. -/
theorem isSeparableRay_twoQubitZeroOneRay : IsSeparableRay 1 1 twoQubitZeroOneRay := by
  rw [isSeparableRay_def]
  refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩, ?_⟩
  rw [twoQubitZeroOneRay_def]; congr 1

/-- Orthogonality of `[01]` and the Bell state `[Φ⁺] = [(|00⟩ + |11⟩) / √2]`. -/
theorem isOrthogonal_twoQubitZeroOneRay_bellPlusRay :
    TauCeti.ComplexProjectiveSpace.IsOrthogonal twoQubitZeroOneRay bellPlusRay := by
  rw [twoQubitZeroOneRay_def, bellPlusRay_def, bipartiteRay_def, bipartiteRay_def,
    TauCeti.ComplexProjectiveSpace.isOrthogonal_mk_iff, LinearIsometryEquiv.inner_map_map]
  simp [twoQubitZeroOne_def, bellPlus_def, bellState_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply]

/-- Fubini–Study distance between `[01]` and `[Φ⁺]` equals `π / 2`. -/
@[simp]
theorem fubiniStudyDist_twoQubitZeroOneRay_bellPlusRay :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist twoQubitZeroOneRay bellPlusRay = Real.pi / 2 :=
  TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_pi_div_two_iff.mpr
    isOrthogonal_twoQubitZeroOneRay_bellPlusRay

/-- Vanishing entanglement entropy of the separable product ray `[01]`. -/
@[simp]
theorem entanglementEntropy_twoQubitZeroOneRay :
    entanglementEntropy 1 1 twoQubitZeroOneRay = 0 :=
  isSeparableRay_twoQubitZeroOneRay.entanglementEntropy_eq_zero

/-- Entanglement-sensitive distance between `[01]` and `[Φ⁺]` equals
`√((π / 2) ^ 2 + (log 2) ^ 2)`. -/
@[simp]
theorem entanglementDist_twoQubitZeroOneRay_bellPlusRay :
    entanglementDist 1 1 twoQubitZeroOneRay bellPlusRay =
      Real.sqrt ((Real.pi / 2) ^ 2 + Real.log 2 ^ 2) := by
  rw [entanglementDist_def, fubiniStudyDist_twoQubitZeroOneRay_bellPlusRay,
    entanglementEntropy_twoQubitZeroOneRay, entanglementEntropy_bellPlusRay,
    zero_sub, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]

/-- Two-qubit reference-state example comparing the separable ray `[01]` against the maximally
entangled Bell reference ray `[Φ⁺]`: `[01]` is separable with entropy `0`, has Fubini–Study
distance `π / 2` and entropy gap `log 2` from `[Φ⁺]`, and achieves normalized
entanglement-geometric combination `(π / 2) ^ 2 + 1 > 0`. -/
theorem two_qubit_reference_state_example :
    IsSeparableRay 1 1 twoQubitZeroOneRay ∧
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist twoQubitZeroOneRay bellPlusRay = Real.pi / 2 ∧
    entanglementEntropy 1 1 twoQubitZeroOneRay = 0 ∧
    |entanglementEntropy 1 1 twoQubitZeroOneRay - entanglementEntropy 1 1 bellPlusRay| =
      Real.log 2 ∧
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist twoQubitZeroOneRay bellPlusRay ^ 2 +
      (|entanglementEntropy 1 1 twoQubitZeroOneRay - entanglementEntropy 1 1 bellPlusRay| /
        Real.log 2) ^ 2 = (Real.pi / 2) ^ 2 + 1 ∧
    0 < (Real.pi / 2) ^ 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgap : |entanglementEntropy 1 1 twoQubitZeroOneRay -
      entanglementEntropy 1 1 bellPlusRay| = Real.log 2 := by
    rw [entanglementEntropy_twoQubitZeroOneRay, entanglementEntropy_bellPlusRay, zero_sub,
      abs_neg, abs_of_pos hlog2]
  refine ⟨isSeparableRay_twoQubitZeroOneRay, fubiniStudyDist_twoQubitZeroOneRay_bellPlusRay,
    entanglementEntropy_twoQubitZeroOneRay, hgap, ?_, by positivity⟩
  rw [fubiniStudyDist_twoQubitZeroOneRay_bellPlusRay, hgap, div_self hlog2.ne', one_pow]

private lemma expectedHaarOverlap_1000_sandwich :
    Real.sqrt Real.pi / (2 * Real.sqrt 1000) ≤ expectedHaarOverlap 1000 ∧
      expectedHaarOverlap 1000 ≤
        Real.sqrt Real.pi / (2 * Real.sqrt 1000) +
          Real.sqrt Real.pi / (8 * (1000 : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨h0, h1⟩ := expectedHaarOverlap_sub_bounds 999; norm_num at h0 h1
  have hrpow : Real.sqrt Real.pi / 8 * (1000 : ℝ) ^ (-(3 / 2 : ℝ)) =
      Real.sqrt Real.pi / (8 * (1000 : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1000), ← div_eq_mul_inv, div_div]
  exact ⟨by linarith, by linarith⟩

private lemma expectedHaarOverlap_1000_numerical_window :
    0.028 < expectedHaarOverlap 1000 ∧ expectedHaarOverlap 1000 < 0.029 := by
  obtain ⟨hlow, hhigh⟩ := expectedHaarOverlap_1000_sandwich
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hs1000 : 0 < Real.sqrt 1000 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · have hlt_sqrt : 0.028 * (2 * Real.sqrt 1000) < Real.sqrt Real.pi :=
      (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]; linarith)
    exact ((lt_div_iff₀ (by positivity)).mpr hlt_sqrt).trans_le hlow
  · have hrpow : (1000 : ℝ) ^ (3 / 2 : ℝ) = 1000 * Real.sqrt 1000 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1000), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hcomb : Real.sqrt Real.pi / (2 * Real.sqrt 1000) +
        Real.sqrt Real.pi / (8 * (1000 : ℝ) ^ (3 / 2 : ℝ)) =
        (4001 / 8000 : ℝ) * Real.sqrt Real.pi / Real.sqrt 1000 := by
      rw [hrpow]; field_simp [hs1000.ne']; ring
    have hgt_sqrt : (4001 / 8000 : ℝ) * Real.sqrt Real.pi < 0.029 * Real.sqrt 1000 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num)]; linarith)
    exact hhigh.trans_lt (hcomb ▸ (div_lt_iff₀ hs1000).mpr hgt_sqrt)

/-- Fubini–Study angle window `1.54 < arccos (expectedHaarOverlap 1000) < π / 2` and proximity
`|arccos (expectedHaarOverlap 1000) - π / 2| < 0.03` for Haar-random pure states in `ℂ^{1000}`. -/
theorem arccos_expectedHaarOverlap_1000_window :
    (1.54 < Real.arccos 0.029 ∧ Real.arccos 0.028 < Real.pi / 2) ∧
    (1.54 < Real.arccos (expectedHaarOverlap 1000) ∧
      Real.arccos (expectedHaarOverlap 1000) < Real.pi / 2) ∧
    |Real.arccos (expectedHaarOverlap 1000) - Real.pi / 2| < 0.03 := by
  obtain ⟨hr_gt, hr_lt⟩ := expectedHaarOverlap_1000_numerical_window
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsin03 : (0.029 : ℝ) < Real.sin 0.03 := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.03)]
  have harcsin029 : Real.arcsin 0.029 < 0.03 :=
    (Real.arcsin_lt_arcsin (by norm_num) hsin03 (Real.sin_le_one 0.03)).trans_eq
      (Real.arcsin_sin (by linarith) (by linarith))
  have harcsin_r : Real.arcsin (expectedHaarOverlap 1000) < 0.03 :=
    (Real.arcsin_lt_arcsin (by linarith) hr_lt (by norm_num)).trans harcsin029
  have harcsin_r_pos : 0 < Real.arcsin (expectedHaarOverlap 1000) :=
    Real.arcsin_pos.mpr (by linarith)
  have harcsin028_pos : 0 < Real.arcsin 0.028 := Real.arcsin_pos.mpr (by norm_num)
  refine ⟨⟨by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith,
      by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith⟩,
    ⟨by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith,
      by rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith⟩, ?_⟩
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, sub_sub_cancel_left, abs_neg, abs_of_pos harcsin_r_pos]
  exact harcsin_r

/-- High-dimensional Haar-random pure states in `ℂ^{1000}` (`ComplexProjectiveSpace 999`):
two-sided Gamma/Beta bounds and numerical window `0.028 < expectedHaarOverlap 1000 < 0.029`,
proximity of `arccos (expectedHaarOverlap 1000)` to `π / 2` within `0.03` (`> 1.54`), and
sub-Gaussian concentration of `fubiniStudyDist` around `π / 2` with rate `2000 / π ^ 2`. -/
theorem high_dimensional_random_states_1000 :
    Real.sqrt Real.pi / (2 * Real.sqrt 1000) ≤ expectedHaarOverlap 1000 ∧
    expectedHaarOverlap 1000 ≤ Real.sqrt Real.pi / (2 * Real.sqrt 1000) +
      Real.sqrt Real.pi / (8 * (1000 : ℝ) ^ (3 / 2 : ℝ)) ∧
    (0.028 < expectedHaarOverlap 1000 ∧ expectedHaarOverlap 1000 < 0.029) ∧
    (1.54 < Real.arccos 0.029 ∧ Real.arccos 0.028 < Real.pi / 2) ∧
    |Real.arccos (expectedHaarOverlap 1000) - Real.pi / 2| < 0.03 ∧
    ∀ {ε : ℝ}, 0 ≤ ε →
      (haarProjPairMeasure 999).real
          {pq | ε < |TauCeti.ComplexProjectiveSpace.fubiniStudyDist pq.1 pq.2 - Real.pi / 2|} ≤
        2 * Real.exp (-(2000 / Real.pi ^ 2) * ε ^ 2) := by
  obtain ⟨hs1, hs2⟩ := expectedHaarOverlap_1000_sandwich
  obtain ⟨harc_endpoints, _, harc_abs⟩ := arccos_expectedHaarOverlap_1000_window
  refine ⟨hs1, hs2, expectedHaarOverlap_1000_numerical_window, harc_endpoints, harc_abs,
    fun {ε} hε ↦ ?_⟩
  have hexp : -(2 / Real.pi ^ 2) * ((999 : ℕ) + 1 : ℝ) * ε ^ 2 = -(2000 / Real.pi ^ 2) * ε ^ 2 := by
    push_cast; ring
  simpa only [hexp] using haarProjPairMeasure_abs_fubiniStudyDist_sub_gt 999 hε

end ConcreteExamples

end Papers.arxiv_2603_00406
