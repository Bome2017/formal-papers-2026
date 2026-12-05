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

public import Papers.arxiv_2603_00406.Examples
public import Papers.arxiv_2603_00406.Operational
public import Papers.arxiv_2603_00406.RiemannianRigidity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Summary Characterization and Joint Non-Vacuity

This module establishes the unified four-part summary characterization of quantum-inspired
distances on complex projective state spaces, records the counterexample showing that two-level
geodesic additivity (or smooth Riemannian structure) cannot be omitted from Fubini–Study metric
uniqueness, and verifies joint non-vacuity of the main theorems across concrete non-degenerate
quantum systems under standard Lean axioms.

## Main declarations

* `not_unique_unitarily_invariant_metric_without_geodesicAdditivity`: for `1 ≤ n`, `buresDistPure`
  on `ℂPⁿ` is a quantum-inspired metric depending solely on overlaps that is not a constant scalar
  multiple of `fubiniStudyDist`.
* `summary_fubiniStudy`, `summary_bures`, `summary_entanglementDist`, `summary_measurementDist`:
  individual parts of the summary characterization for `fubiniStudyDist`, `buresDist` /
  `buresDistPure`, `entanglementDist`, and `measurementDistL2`.
* `summary_characterization`: unified four-part characterization of Fubini–Study, Bures,
  entanglement-sensitive, and measurement-induced quantum distances.
* `joint_nonvacuity_geometric_and_riemannian`, `joint_nonvacuity_entanglement_and_operational`:
  joint satisfiability of the main geometric, Riemannian, entanglement, and operational theorem
  hypotheses on concrete non-degenerate quantum systems.

## Source correspondence

* Summary Characterization (`main.tex`, `\label{thm:summary}`), `arXiv:2603.00406v1`.

## Formalization notes

* In item `(i)` of `\label{thm:summary}` (`main.tex:2087`), the prose summary abbreviates the
  characterization of `d_FS` as *"the unique (up to scale) unitarily invariant metric on `𝒫(ℋ)`,
  depending only on overlaps"*, referring in its proof (`main.tex:2098`) back to the geodesic
  classification results. Without Two-Level Geodesic Additivity (or smooth Riemannian structure),
  `buresDistPure` on `ℂPⁿ` (`1 ≤ n`) is itself a unitarily invariant metric depending only on
  overlaps that is not a scalar multiple of `d_FS`
  (`not_unique_unitarily_invariant_metric_without_geodesicAdditivity`); `summary_fubiniStudy` and
  `summary_characterization` state the exact uniqueness characterizations under both geodesic
  additivity and smooth Riemannian unitary invariance.
* In item `(iv)` (`main.tex:2092`, referencing `main.tex:787–809` and `1085–1113`), the source
  equates non-degeneracy of `measurementDistL2 E` on pure projective rays with density-matrix
  informational completeness (`IsInfoCompletePOVM E`). While equivalent for dimension `≤ 2`
  (`isInfoCompletePOVM_iff_isPureInfoCompletePOVM_of_le_one`), for dimension `≥ 3` an 8-outcome
  qutrit POVM fails `IsInfoCompletePOVM` yet satisfies `IsPureInfoCompletePOVM`
  (`exists_not_isInfoCompletePOVM_and_isPureInfoCompletePOVM`,
  `not_literal_nonInfoComplete_implies_degenerate`); `summary_measurementDist` states the sharp
  equivalence `IsNonDegenerateDist (measurementDistL2 E) ↔ IsPureInfoCompletePOVM E`.
-/

public section

open Bundle Complex Filter Matrix Set Topology
open scoped Asymptotics ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace Papers.arxiv_2603_00406

/-! ### 1. Necessity of Geodesic Additivity for Fubini–Study Metric Uniqueness -/

section GeodesicAdditivityNecessity

/-- Counterexample showing that unitarily invariant overlap-dependent projective metrics on `ℂPⁿ`
(`1 ≤ n`) are not unique up to scale without Two-Level Geodesic Additivity: `buresDistPure` is a
quantum-inspired metric depending solely on `innerNorm` via `buresProfile`, yet is not equal to
`c * fubiniStudyDist` for any constant `c : ℝ`. -/
theorem not_unique_unitarily_invariant_metric_without_geodesicAdditivity {n : ℕ} (hn : 1 ≤ n) :
    IsProjectiveMetric (buresDistPure (n := n)) ∧
      IsUnitaryInvariantDist (buresDistPure (n := n)) ∧
      IsQuantumInspiredMetric (buresDistPure (n := n)) ∧
      (∀ p q : TauCeti.ComplexProjectiveSpace n,
        buresDistPure p q = buresProfile (TauCeti.ComplexProjectiveSpace.innerNorm p q)) ∧
      ¬ ∃ c : ℝ, ∀ p q : TauCeti.ComplexProjectiveSpace n,
        buresDistPure p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  have hB := (canonical_examples_admissible n).2
  refine ⟨hB.1, hB.2.1, hB.2.2.2, fun p q ↦ by rw [buresDistPure_def, buresProfile_def], ?_⟩
  rintro ⟨c, hc⟩
  let v₁ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let v₂ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single ⟨1, Nat.succ_lt_succ hn⟩ 1
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁]
  have hv₂ : ‖v₂‖ = 1 := by simp [v₂]
  have horth : ⟪v₁, v₂⟫_ℂ = 0 := by simp [v₁, v₂, EuclideanSpace.inner_single_right]
  let γ := twoLevelGeodesicRay hv₁ hv₂ horth
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfs_third : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ 0) (γ (Real.pi / 3)) =
      Real.pi / 3 := by
    simpa [γ] using fubiniStudyDist_twoLevelGeodesicRay hv₁ hv₂ horth
      (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith)
  have hfs_half : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ 0) (γ (Real.pi / 2)) =
      Real.pi / 2 := by
    simpa [γ] using fubiniStudyDist_twoLevelGeodesicRay hv₁ hv₂ horth
      (by positivity : (0 : ℝ) ≤ Real.pi / 2) (by linarith)
  have hb_third : (1 : ℝ) = c * (Real.pi / 3) := by
    have h := hc (γ 0) (γ (Real.pi / 3))
    rw [buresDistPure_eq_two_mul_sin_half, hfs_third,
      show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
    linarith
  have hb_half : Real.sqrt 2 = c * (Real.pi / 2) := by
    have h := hc (γ 0) (γ (Real.pi / 2))
    rw [buresDistPure_eq_two_mul_sin_half, hfs_half,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    linarith
  have hrt : Real.sqrt 2 = 3 / 2 := by linarith
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hrt
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end GeodesicAdditivityNecessity

/-! ### 2. Four-Part Summary Characterization -/

section SummaryTheorem

/-- Summary characterization of the Fubini–Study distance (`1 ≤ n`): `fubiniStudyDist` is a
two-level geodesic-additive quantum-inspired metric given explicitly by `arccos ∘ innerNorm`, and
is uniquely characterized up to a positive constant both among unitarily invariant geodesic-additive
projective metrics and among smooth unitarily invariant Riemannian metrics on `ℂPⁿ`. -/
theorem summary_fubiniStudy {n : ℕ} (hn : 1 ≤ n) :
    IsQuantumInspiredMetric (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      IsTwoLevelGeodesicAdditive (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      (∀ p q : TauCeti.ComplexProjectiveSpace n,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q =
          Real.arccos (TauCeti.ComplexProjectiveSpace.innerNorm p q)) ∧
      (∀ d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ,
        (IsProjectiveMetric d ∧ IsUnitaryInvariantDist d ∧ IsTwoLevelGeodesicAdditive d) ↔
          ∃ c : ℝ, 0 < c ∧ ∀ p q : TauCeti.ComplexProjectiveSpace n,
            d p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) ∧
      (∀ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
          (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
        IsUnitaryInvariantRiemannianMetric g ↔
          ∃ c : ℝ, 0 < c ∧
            ∀ (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
              g.inner p u v = c * (fubiniStudyRiemannianMetric n).inner p u v) :=
  ⟨(canonical_examples_admissible n).1.2.2.2.1,
    (canonical_examples_admissible n).1.2.2.2.2,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def,
    (fubiniStudy_uniqueness hn).1,
    (fubiniStudy_uniqueness hn).2⟩

/-- Summary characterization of the Bures distance: `buresDist` is a CPTP-contractive monotone
metric on density matrices; its pure-state restriction `buresDistPure` is a quantum-inspired metric
equal to the strictly increasing radial profile `2 sin(d_FS / 2)` (preserving minimizing curves);
and along any `C³` unit-norm curve `ψ`, `d_B²` expands infinitesimally as `(1 / 4) F_Q(θ) h² +
O(h³)`. -/
theorem summary_bures (n : ℕ) :
    IsMonotoneQuantumMetric (buresDist (ι := Fin (n + 1))) ∧
      IsQuantumInspiredMetric (buresDistPure (n := n)) ∧
      StrictMonoOn buresRadialProfile (Icc 0 (Real.pi / 2)) ∧
      (∀ p q : TauCeti.ComplexProjectiveSpace n,
        buresDistPure p q =
          buresRadialProfile (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) ∧
      (∀ (p q : TauCeti.ComplexProjectiveSpace n) (a b : ℝ)
          (γ : ℝ → TauCeti.ComplexProjectiveSpace n),
        IsMinimizingBuresCurve p q a b γ ↔ IsMinimizingFSCurve p q a b γ) ∧
      (∀ {ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1))} (_hdiff : ContDiff ℝ 3 ψ)
          (hunit : ∀ τ, ‖ψ τ‖ = 1) (θ : ℝ),
        (fun h : ℝ ↦
          buresDistPure (unitCurveRay ψ hunit θ) (unitCurveRay ψ hunit (θ + h)) ^ 2 -
            (1 / 4 : ℝ) * quantumFisherInfo ψ θ * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3)) :=
  ⟨isMonotoneQuantumMetric_buresDist,
    (canonical_examples_admissible n).2.2.2.2,
    strictMonoOn_buresRadialProfile,
    buresDistPure_eq_buresRadialProfile,
    isMinimizingBuresCurve_iff_isMinimizingFSCurve,
    fun hdiff hunit θ ↦ quantum_metrology_unitCurveRay hdiff hunit θ⟩

/-- Summary characterization of the entanglement-sensitive distance `entanglementDist m n`
(`1 ≤ m`, `1 ≤ n`): `d_E² = d_FS² + |E(p) - E(q)|²` defines a local-unitary-invariant,
superposition-sensitive projective metric satisfying Entanglement Awareness and the separable
entanglement–geometry complementarity lower bound. -/
theorem summary_entanglementDist {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
      entanglementDist m n p q ^ 2 =
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
          |entanglementEntropy m n p - entanglementEntropy m n q| ^ 2) ∧
      IsProjectiveMetric (entanglementDist m n) ∧
      IsSuperpositionSensitive (entanglementDist m n) ∧
      IsEntanglementAwareDist m n (entanglementDist m n) ∧
      (∀ (UA : Matrix.unitaryGroup (Fin (m + 1)) ℂ)
          (UB : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
          (p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)),
        entanglementDist m n
            (localBipartiteUnitary m n UA UB • p) (localBipartiteUnitary m n UA UB • q) =
          entanglementDist m n p q) ∧
      (∀ {p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)},
        IsSeparableRay m n p → 0 < entanglementEntropy m n q →
          (entanglementEntropy m n q / Real.log (min (m + 1) (n + 1))) ^ 2 ≤
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
              (|entanglementEntropy m n p - entanglementEntropy m n q| /
                Real.log (min (m + 1) (n + 1))) ^ 2 ∧
          0 < (entanglementEntropy m n q / Real.log (min (m + 1) (n + 1))) ^ 2) := by
  refine ⟨fun p q ↦ ?_, isProjectiveMetric_entanglementDist m n,
    isSuperpositionSensitive_entanglementDist m n,
    entanglementDist_isEntanglementAware hm hn,
    entanglementDist_localBipartiteUnitary m n,
    fun hp hq ↦ entanglement_complementarity_ge_of_isSeparableRay hm hn hp hq⟩
  rw [entanglementDist_def, Real.sq_sqrt (by positivity)]

/-- Summary characterization of the measurement-induced `ℓ²` distance `measurementDistL2 E`: for
every POVM `E`, `measurementDistL2 E` is a measurement-contextual pseudometric bounded above by
`√2 sin d_FS` that is non-degenerate precisely when `E` is pure-state informationally complete, and
can vanish on distinct rays for non-informationally-complete POVMs. -/
theorem summary_measurementDist (n : ℕ) :
    (∀ {α : Type} [Fintype α] (E : POVM (Fin (n + 1)) α),
      IsNonnegDist (measurementDistL2 E) ∧
        IsSymmDist (measurementDistL2 E) ∧
        IsTriangleDist (measurementDistL2 E) ∧
        IsMeasurementContextualDist E (measurementDistL2 E) ∧
        (IsNonDegenerateDist (measurementDistL2 E) ↔ IsPureInfoCompletePOVM E) ∧
        (∀ p q : TauCeti.ComplexProjectiveSpace n,
          measurementDistL2 E p q ≤
            Real.sqrt 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q))) ∧
      (∃ p q : TauCeti.ComplexProjectiveSpace 1,
        p ≠ q ∧ measurementDistL2 (computationalBasisPOVM 1) p q = 0) := by
  refine ⟨fun {α} _ E ↦ ?_, exists_ne_measurementDistL2_eq_zero_computationalBasis.2.2⟩
  have hpsd := measurementDistL2_pseudometric_and_contextual E
  refine ⟨hpsd.1, hpsd.2.1, hpsd.2.2.1, hpsd.2.2.2.1, ?_, fun p q ↦ ?_⟩
  · refine ⟨fun hnd ↦ ?_, fun hpure ↦ ?_⟩
    · rw [isPureInfoCompletePOVM_def]
      intro p q hpq
      exact ((isNonDegenerateDist_def _).mp hnd p q).mp
        ((measurementDistL2_eq_zero_iff E p q).mpr hpq)
    · rw [isNonDegenerateDist_def]
      intro p q
      refine ⟨fun h0 ↦ (isPureInfoCompletePOVM_def E).mp hpure p q
          ((measurementDistL2_eq_zero_iff E p q).mp h0),
        fun hpq ↦ by subst hpq; exact measurementDistL2_self E p⟩
  · rw [← povmL2Dist_eq_measurementDistL2]
    calc povmL2Dist E p q
        ≤ Real.sqrt 2 * Real.sqrt (1 - projectiveTransitionProb p q) :=
          povmL2Dist_le_sqrt_two_mul_sqrt_one_sub_transitionProb E p q
      _ = Real.sqrt 2 * Real.sin (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
          rw [projectiveTransitionProb_def, ← TauCeti.ComplexProjectiveSpace.chordalDist_def,
            TauCeti.ComplexProjectiveSpace.sin_fubiniStudyDist]

/-- Unified four-part summary characterization of Fubini–Study, Bures, entanglement-sensitive, and
measurement-induced quantum-inspired distance metrics (`1 ≤ m`, `1 ≤ n`). -/
theorem summary_characterization {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (IsQuantumInspiredMetric (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      IsTwoLevelGeodesicAdditive (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (n := n)) ∧
      (∀ d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ,
        (IsProjectiveMetric d ∧ IsUnitaryInvariantDist d ∧ IsTwoLevelGeodesicAdditive d) ↔
          ∃ c : ℝ, 0 < c ∧ ∀ p q : TauCeti.ComplexProjectiveSpace n,
            d p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) ∧
      (∀ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
          (fun p : TauCeti.ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
        IsUnitaryInvariantRiemannianMetric g ↔
          ∃ c : ℝ, 0 < c ∧
            ∀ (p : TauCeti.ComplexProjectiveSpace n) (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
              g.inner p u v = c * (fubiniStudyRiemannianMetric n).inner p u v)) ∧
    (IsMonotoneQuantumMetric (buresDist (ι := Fin (n + 1))) ∧
      IsQuantumInspiredMetric (buresDistPure (n := n)) ∧
      StrictMonoOn buresRadialProfile (Icc 0 (Real.pi / 2)) ∧
      (∀ p q : TauCeti.ComplexProjectiveSpace n,
        buresDistPure p q =
          buresRadialProfile (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) ∧
      (∀ {ψ : ℝ → EuclideanSpace ℂ (Fin (n + 1))} (_hdiff : ContDiff ℝ 3 ψ)
          (hunit : ∀ τ, ‖ψ τ‖ = 1) (θ : ℝ),
        (fun h : ℝ ↦
          buresDistPure (unitCurveRay ψ hunit θ) (unitCurveRay ψ hunit (θ + h)) ^ 2 -
            (1 / 4 : ℝ) * quantumFisherInfo ψ θ * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3))) ∧
    ((∀ p q : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1),
        entanglementDist m n p q ^ 2 =
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ^ 2 +
            |entanglementEntropy m n p - entanglementEntropy m n q| ^ 2) ∧
      IsProjectiveMetric (entanglementDist m n) ∧
      IsEntanglementAwareDist m n (entanglementDist m n)) ∧
    ((∀ {α : Type} [Fintype α] (E : POVM (Fin (n + 1)) α),
        IsNonnegDist (measurementDistL2 E) ∧
          IsSymmDist (measurementDistL2 E) ∧
          IsTriangleDist (measurementDistL2 E) ∧
          IsMeasurementContextualDist E (measurementDistL2 E)) ∧
      ∃ p q : TauCeti.ComplexProjectiveSpace 1,
        p ≠ q ∧ measurementDistL2 (computationalBasisPOVM 1) p q = 0) := by
  have hFS := summary_fubiniStudy hn
  have hB := summary_bures n
  have hE := summary_entanglementDist hm hn
  have hM := summary_measurementDist n
  exact ⟨⟨hFS.1, hFS.2.1, hFS.2.2.2.1, hFS.2.2.2.2⟩,
    ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.2⟩,
    ⟨hE.1, hE.2.1, hE.2.2.2.1⟩,
    ⟨fun {α} _ E ↦ ⟨(hM.1 E).1, (hM.1 E).2.1, (hM.1 E).2.2.1, (hM.1 E).2.2.2.1⟩, hM.2⟩⟩

end SummaryTheorem

/-! ### 3. Joint Non-Vacuity Witnesses on Concrete Quantum Systems -/

section JointNonVacuity

private def idKrausChannel (ι : Type*) [Fintype ι] [DecidableEq ι] : KrausChannel ι ι Unit where
  kraus _ := 1
  sum_conjTranspose_mul_eq_one := by simp

private def dephasingKrausChannel (ι : Type*) [Fintype ι] [DecidableEq ι] : KrausChannel ι ι ι where
  kraus i := Matrix.single i i 1
  sum_conjTranspose_mul_eq_one := by
    have hsq (i : ι) :
        (Matrix.single i i (1 : ℂ))ᴴ * Matrix.single i i 1 = Matrix.single i i 1 := by
      rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    simp_rw [hsq]
    ext a b
    by_cases hab : a = b <;> simp [Matrix.sum_apply, Matrix.single, Matrix.one_apply, hab]

/-- Joint non-vacuity of the geometric, additivity-rigidity, and Riemannian-rigidity hypothesis
bundles on a qutrit projective state space (`n = 2`, `ℂP²`). -/
theorem joint_nonvacuity_geometric_and_riemannian :
    ∃ (d : TauCeti.ComplexProjectiveSpace 2 → TauCeti.ComplexProjectiveSpace 2 → ℝ)
      (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin 2 → ℂ) ∞ (Fin 2 → ℂ)
        (fun p : TauCeti.ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p)),
      IsProjectiveMetric d ∧ IsUnitaryInvariantDist d ∧ IsSuperpositionSensitive d ∧
        IsQuantumInspiredMetric d ∧ IsTwoLevelGeodesicAdditive d ∧
        IsUnitaryInvariantRiemannianMetric g ∧
        (∃! c : ℝ,
          0 < c ∧ ∀ p q, d p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) ∧
        (∃! c : ℝ, ∃ hc : 0 < c,
          g = (fubiniStudyRiemannianMetric 2).rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc) ∧
          ∀ p u v, g.inner p u v = c * (fubiniStudyRiemannianMetric 2).inner p u v) := by
  have hn : 1 ≤ 2 := by decide
  have hFS := (canonical_examples_admissible 2).1
  have hg := isUnitaryInvariantRiemannianMetric_fubiniStudy 2
  exact ⟨TauCeti.ComplexProjectiveSpace.fubiniStudyDist, fubiniStudyRiemannianMetric 2,
    hFS.1, hFS.2.1, hFS.2.2.1, hFS.2.2.2.1, hFS.2.2.2.2, hg,
    additivity_rigidity hn hFS.1 hFS.2.1 hFS.2.2.2.2,
    riemannian_rigidity hn hg⟩

/-- Joint non-vacuity of entanglement complementarity, state discrimination, quantum metrology,
and CPTP channel discrimination on concrete two-qubit (`ℂ² ⊗ ℂ²`) and qubit (`ℂ²`) systems. -/
theorem joint_nonvacuity_entanglement_and_operational :
    (IsSeparableRay 1 1 twoQubitZeroOneRay ∧ 0 < entanglementEntropy 1 1 bellPlusRay ∧
      1 ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist twoQubitZeroOneRay bellPlusRay ^ 2 +
        (|entanglementEntropy 1 1 twoQubitZeroOneRay - entanglementEntropy 1 1 bellPlusRay| /
          Real.log 2) ^ 2) ∧
    (optDiscrimSuccessProb qubitZeroRay (qubitAngleRay (Real.pi / 6)) = 3 / 4) ∧
    (ContDiff ℝ 3 qubitMetrologyVec ∧ (∀ τ, ‖qubitMetrologyVec τ‖ = 1) ∧
      quantumFisherInfo qubitMetrologyVec 0 = 1 ∧
      ((fun h : ℝ ↦
        buresDistPure (qubitMetrologyRay 0) (qubitMetrologyRay (0 + h)) ^ 2 -
          (1 / 4 : ℝ) * quantumFisherInfo qubitMetrologyVec 0 * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3))) ∧
    (∃ ℰ ℱ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ℰ ≠ ℱ ∧ IsCPTP ℰ ∧ IsCPTP ℱ ∧
        (1 - (1 / 2 : ℝ) * buresDist (choiState ℰ) (choiState ℱ) ^ 2) ^ 2 ≤
          ⨆ p : TauCeti.ComplexProjectiveSpace 1,
            fidelity (ℰ (pureDensityMatrix p)) (ℱ (pureDensityMatrix p))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbell : entanglementEntropy 1 1 bellPlusRay = Real.log 2 :=
    bell_states_entanglement_example.2.2.2.1.1
  have hcomp := (entanglement_complementarity_ge_of_isSeparableRay le_rfl le_rfl
    isSeparableRay_twoQubitZeroOneRay (hbell ▸ hlog2)).1
  have hmin : Real.log (min ((1 : ℕ) + 1) ((1 : ℕ) + 1)) = Real.log 2 := by norm_num
  have hcomp1 : 1 ≤
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist twoQubitZeroOneRay bellPlusRay ^ 2 +
        (|entanglementEntropy 1 1 twoQubitZeroOneRay - entanglementEntropy 1 1 bellPlusRay| /
          Real.log 2) ^ 2 := by
    rw [hbell]
    rw [hbell, hmin, div_self hlog2.ne', one_pow] at hcomp
    exact hcomp
  have hdiff3 : ContDiff ℝ 3 qubitMetrologyVec := contDiff_qubitMetrologyVec.of_le (by simp)
  have hmet : (fun h : ℝ ↦
      buresDistPure (qubitMetrologyRay 0) (qubitMetrologyRay (0 + h)) ^ 2 -
        (1 / 4 : ℝ) * quantumFisherInfo qubitMetrologyVec 0 * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    rw [quantumFisherInfo_qubitMetrologyVec, mul_one]
    exact buresDistPure_sq_qubitMetrologyRay_isBigO 0
  let ℰ := (idKrausChannel (Fin 2)).toLinearMap
  let ℱ := (dephasingKrausChannel (Fin 2)).toLinearMap
  have hℰ : IsCPTP ℰ := (idKrausChannel (Fin 2)).isCPTP
  have hℱ : IsCPTP ℱ := (dephasingKrausChannel (Fin 2)).isCPTP
  have hne : ℰ ≠ ℱ := by
    intro heq
    have hmat := LinearMap.congr_fun heq (Matrix.single 0 1 1)
    dsimp only [ℰ, ℱ] at hmat
    rw [KrausChannel.toLinearMap_apply, KrausChannel.toLinearMap_apply,
      KrausChannel.apply_def, KrausChannel.apply_def] at hmat
    have h01 := congrFun (congrFun hmat 0) 1
    simp [idKrausChannel, dephasingKrausChannel, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.single] at h01
  exact ⟨⟨isSeparableRay_twoQubitZeroOneRay, hbell ▸ hlog2, hcomp1⟩,
    optDiscrimSuccessProb_qubitZeroRay_pi_div_six,
    ⟨hdiff3, norm_qubitMetrologyVec, quantumFisherInfo_qubitMetrologyVec 0, hmet⟩,
    ⟨ℰ, ℱ, hne, hℰ, hℱ, (channel_discrimination_fidelity_proj hℰ hℱ).2⟩⟩

end JointNonVacuity

end Papers.arxiv_2603_00406
