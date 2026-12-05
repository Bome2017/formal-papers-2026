module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22055.CaseStudiesSynthetic
public import Papers.arxiv_2604_22055.ErrataRelaxationGram
public import Papers.arxiv_2604_22055.ReplicaExchangeMarkov

/-!
# End-to-End Case Study Synthesis and Gram Limit Bridge (`arXiv:2604.22055v1`)

Connects the Case Study C1 four-ellipse disconnected manifold (`CaseStudiesSynthetic`), the
Counterexample 2c Gram-weighted circle (`ErrataRelaxationGram`), and the repaired replica-exchange
ergodicity and Gram-bias theorems (`TubularConvergence`, `ReplicaExchangeMarkov`):

1. **`c1ManifoldComponents` and `c1_joint_replica_exchange_end_to_end`**: Jointly instantiates
   Proposition 4.1 (`exists_admissible_tube_radius`, `uniform_global_tubular_domain_of_isCompact`),
   repaired Theorem 4.2(i)–(ii) (`tubular_convergence_second_moment`, `tubular_convergence_weak`),
   repaired Theorem 4.3(ii) (`gram_approximation_expected_error`), repaired Theorem 4.4
   (`isDoeblinMinorized_replicaExchangeKernel_sq`, `replicaExchangeKernel_tvDist_tendsto`,
   `isIrreducible_replicaExchangeKernel`, `replicaExchangeKernel_invariant`,
   `symmetrizedReplicaExchangeKernel_isReversible`), and repaired Theorem 4.5
   (`gramReplicaExchange_tvDist_bias_le`) on the concrete four-ellipse manifold
   paired with the component-trapped cold kernel `componentResetKernel` and hot kernel
   `resetMixtureKernel`.
2. **`ce2c_relaxedLimitMeasure_ne_targetMeasure` and
   `ce2c_relaxedMeasure_tendsto_relaxedLimitMeasure`**: Proves directly that the tubular relaxation
   `relaxedMeasure ce2cPotential ce2cConstraint ε` converges weakly as `ε → 0⁺` to
   `relaxedLimitMeasure ce2cPotential ce2cConstraint ≠ targetMeasure ce2cPotential ce2cConstraint`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), and `\label{C1}`.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Real

section FourEllipsesJointInstantiation

/-- The four ellipse connected components lifted to the subtype manifold
`↥(implicitManifold c1Constraint)`. -/
def c1ManifoldComponents (k : Fin 4) : Set ↥(implicitManifold c1Constraint) :=
  Subtype.val ⁻¹' c1EllipseComponent k

lemma c1ManifoldComponents_def (k : Fin 4) :
    c1ManifoldComponents k = Subtype.val ⁻¹' c1EllipseComponent k := by
  rfl

@[simp]
lemma mem_c1ManifoldComponents_iff {k : Fin 4} {q : ↥(implicitManifold c1Constraint)} :
    q ∈ c1ManifoldComponents k ↔ (q : EuclideanSpace ℝ (Fin 2)) ∈ c1EllipseComponent k := by
  rfl

theorem c1ManifoldComponents_measurable (k : Fin 4) :
    MeasurableSet (c1ManifoldComponents k) :=
  (c1_ellipseComponent_isClosed k).measurableSet.preimage measurable_subtype_coe

theorem c1ManifoldComponents_disjoint :
    Pairwise (Disjoint on c1ManifoldComponents) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun q hqi hqj ↦
    Set.disjoint_left.mp (c1_pairwise_disjoint_components hij) hqi hqj

theorem c1ManifoldComponents_cover :
    (⋃ k : Fin 4, c1ManifoldComponents k) = univ := by
  ext q
  simp only [mem_iUnion, mem_c1ManifoldComponents_iff, mem_univ, iff_true]
  exact mem_iUnion.mp (c1_implicitManifold_eq_iUnion.subset q.2)

theorem c1ManifoldComponents_pos (k : Fin 4) :
    0 < manifoldTargetMeasure c1Potential c1Constraint (c1ManifoldComponents k) := by
  rw [manifoldTargetMeasure_apply c1_constraintAssumptions.smooth.continuous]
  have himg : (Subtype.val : ↥(implicitManifold c1Constraint) → EuclideanSpace ℝ (Fin 2)) ''
      c1ManifoldComponents k = c1EllipseComponent k := by
    rw [c1ManifoldComponents_def, Subtype.image_preimage_coe, inter_eq_right.mpr]
    intro q hq
    rw [c1_implicitManifold_eq_iUnion]
    exact mem_iUnion.mpr ⟨k, hq⟩
  rw [himg]
  exact c1_targetMeasure_component_pos k

/-- `ExteriorCoercive c1Constraint` packaged in the `TubularConvergence` predicate. -/
theorem c1_exteriorCoercive : ExteriorCoercive c1Constraint :=
  (exteriorCoercive_def c1Constraint).mpr c1_exterior_coercive

/-- Concrete component-trapped cold kernel on the four-ellipse manifold. -/
noncomputable def c1ColdKernel :
    Kernel ↥(implicitManifold c1Constraint) ↥(implicitManifold c1Constraint) :=
  componentResetKernel (manifoldTargetMeasure c1Potential c1Constraint) c1ManifoldComponents
    c1ManifoldComponents_measurable

lemma c1ColdKernel_def :
    c1ColdKernel =
      componentResetKernel (manifoldTargetMeasure c1Potential c1Constraint) c1ManifoldComponents
        c1ManifoldComponents_measurable := by
  rfl

/-- Concrete ambient hot kernel targeting `relaxedMeasure c1Potential c1Constraint ε`. -/
noncomputable def c1HotKernel (ε : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  resetMixtureKernel (1 / 2) (relaxedMeasure c1Potential c1Constraint ε)

lemma c1HotKernel_def (ε : ℝ) :
    c1HotKernel ε = resetMixtureKernel (1 / 2) (relaxedMeasure c1Potential c1Constraint ε) := by
  rfl

/-- **Joint end-to-end non-vacuous instantiation on Case Study C1**:
for every exchange period `K ≥ 1`, the concrete four-ellipse constraint `c1Constraint`, coercive
zero-on-`M` potential `c1Potential`, component-trapped cold kernel `c1ColdKernel`, and ambient hot
kernel `c1HotKernel` simultaneously satisfy Proposition 4.1 (`uniform_global_tubular_domain`),
repaired Theorems 4.2(i)–(ii), 4.3(ii), 4.4 (2-step uniform Doeblin ergodicity, irreducibility,
`Π`-invariance, symmetrized `Π`-reversibility), and 4.5 (`O(√ε)` Gram bias). -/
theorem c1_joint_replica_exchange_end_to_end {K : ℕ} (hK : 1 ≤ K) :
    ∃ τ ε₀ C_mom C_err C_bias : ℝ,
      0 < τ ∧ 0 < ε₀ ∧ 0 < C_mom ∧ 0 < C_err ∧ 0 < C_bias ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold c1Constraint) ∧
      (∀ (k : ℕ) (i : Fin 4) (q : ↥(implicitManifold c1Constraint)),
        q ∈ c1ManifoldComponents i →
        (c1ColdKernel ^ k) q (c1ManifoldComponents i)ᶜ = 0) ∧
      (∀ φ : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ,
        Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure c1Potential c1Constraint ε))
          (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure c1Potential c1Constraint)))) ∧
      ∀ ε ∈ Ioc 0 ε₀,
        let P := replicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
          (c1HotKernel ε) K
        let P_sym := symmetrizedReplicaExchangeKernel c1Potential c1Constraint τ ε
          c1ColdKernel (c1HotKernel ε) K
        let P_hat := gramReplicaExchangeKernel c1Potential c1Constraint τ ε c1ColdKernel
          (c1HotKernel ε) K
        let πJoint := jointTargetMeasure c1Potential c1Constraint ε
        (∫ x in tubularDomain (implicitManifold c1Constraint) τ,
          ‖tubularNormalCoord c1Constraint x‖ ^ 2
          ∂(relaxedMeasure c1Potential c1Constraint ε)) ≤ C_mom * ε ∧
        (relaxedMeasure c1Potential c1Constraint ε).real
          (tubularDomain (implicitManifold c1Constraint) τ)ᶜ ≤ C_mom * ε ∧
        (∫ z in involutiveTube c1Constraint τ,
          |gramExchangeJac c1Constraint z - exactExchangeJac c1Constraint z|
          ∂((targetMeasure c1Potential c1Constraint).prod
            (relaxedMeasure c1Potential c1Constraint ε))) ≤ C_err * Real.sqrt ε ∧
        SamplerAssumptions c1Potential c1Constraint ε c1ColdKernel (c1HotKernel ε) K
          c1ManifoldComponents (1 / 2) (1 / 2) ∧
        P.Invariant πJoint ∧
        P_sym.IsReversible πJoint ∧
        Kernel.IsIrreducible πJoint P ∧
        (∃ δ_star : ℝ, 0 < δ_star ∧ IsDoeblinMinorized (P ^ 2) δ_star πJoint) ∧
        (∀ z : StateSpace c1Constraint,
          Tendsto (fun N : ℕ ↦ tvDist ((P ^ N) ∘ₘ Measure.dirac z) πJoint) atTop (𝓝 0)) ∧
        (∃ π_hat : Measure (StateSpace c1Constraint),
          IsProbabilityMeasure π_hat ∧
          P_hat.Invariant π_hat ∧
          (∀ z : StateSpace c1Constraint,
            Tendsto (fun N : ℕ ↦ tvDist ((P_hat ^ N) ∘ₘ Measure.dirac z) π_hat) atTop (𝓝 0)) ∧
          tvDist π_hat πJoint ≤ C_bias * Real.sqrt ε) := by
  have : IsProbabilityMeasure (manifoldTargetMeasure c1Potential c1Constraint) :=
    isProbabilityMeasure_manifoldTargetMeasure c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold
      c1_potentialAssumptions.smooth.continuous
  obtain ⟨τ, hτ, hreach, hadm⟩ := exists_admissible_tube_radius c1_constraintAssumptions
    c1_ambientHessianAssumptions c1_nonempty_implicitManifold
  have hE_bd : ∀ q ∈ implicitManifold c1Constraint, ∀ v : EuclideanSpace ℝ (Fin 1),
      ‖normalGrad c1Constraint q v‖ < τ → ‖tangentHessianOp c1Constraint q v‖ ≤ 1 / 2 :=
    fun q hq v hv ↦ (hadm q hq v hv).1
  have hjac : ∀ q ∈ implicitManifold c1Constraint, ∀ v : EuclideanSpace ℝ (Fin 1),
      ‖normalGrad c1Constraint q v‖ < τ → 0 < tubularJac c1Constraint q v :=
    fun q hq v hv ↦ (hadm q hq v hv).2
  obtain ⟨ε₁, C_mom, hε₁, hC_mom, hmom⟩ := tubular_convergence_second_moment
    c1_constraintAssumptions c1_nonempty_implicitManifold c1_isCompact_implicitManifold
    c1_potentialAssumptions c1_exteriorCoercive hτ hreach
  obtain ⟨ε₂, C_err, hε₂, hC_err, herr⟩ := gram_approximation_expected_error
    c1_constraintAssumptions c1_nonempty_implicitManifold c1_isCompact_implicitManifold
    c1_potentialAssumptions c1_exteriorCoercive hτ hreach hE_bd
  have hcold : ColdSamplerAssumptions c1Potential c1Constraint c1ColdKernel K
      c1ManifoldComponents (1 / 2) :=
    coldSamplerAssumptions_componentResetKernel c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions hK
      c1ManifoldComponents c1ManifoldComponents_measurable c1ManifoldComponents_disjoint
      c1ManifoldComponents_cover c1ManifoldComponents_pos
  have hhot : ∀ ε ∈ Ioc 0 (1 : ℝ),
      HotSamplerAssumptions c1Potential c1Constraint ε (c1HotKernel ε) K (1 / 2) :=
    fun ε hε ↦ hotSamplerAssumptions_resetMixtureKernel c1_constraintAssumptions
      c1_potentialAssumptions hε.1 hK
  obtain ⟨ε₃, C_bias, hε₃, hC_bias, hbias⟩ := gramReplicaExchange_tvDist_bias_le
    c1_constraintAssumptions c1_nonempty_implicitManifold c1_isCompact_implicitManifold
    c1_potentialAssumptions c1_exteriorCoercive hτ hreach hE_bd hcold zero_lt_one hhot
  let ε₀ : ℝ := min (min ε₁ ε₂) (min ε₃ 1)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ zero_lt_one)
  refine ⟨τ, ε₀, C_mom, C_err, C_bias, hτ, hε₀, hC_mom, hC_err, hC_bias, hreach, ?_, ?_, ?_⟩
  · intro k i q hq
    exact componentResetKernel_pow_compl_eq_zero _ c1ManifoldComponents
      c1ManifoldComponents_measurable c1ManifoldComponents_disjoint c1ManifoldComponents_cover
      c1ManifoldComponents_pos hq k
  · intro φ
    exact tubular_convergence_weak c1_constraintAssumptions c1_nonempty_implicitManifold
      c1_isCompact_implicitManifold c1_potentialAssumptions c1_exteriorCoercive φ
  · intro ε hε
    have hε_1 : ε ∈ Ioc 0 ε₁ := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hε_2 : ε ∈ Ioc 0 ε₂ := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hε_3 : ε ∈ Ioc 0 ε₃ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hε_hot : ε ∈ Ioc 0 (1 : ℝ) :=
      ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hsamp : SamplerAssumptions c1Potential c1Constraint ε c1ColdKernel (c1HotKernel ε) K
        c1ManifoldComponents (1 / 2) (1 / 2) := ⟨hcold, hhot ε hε_hot⟩
    have := hcold.cold_isMarkov
    have := (hhot ε hε_hot).hot_isMarkov
    obtain ⟨hmom_in, hmom_out⟩ := hmom ε hε_1
    obtain ⟨π_hat, hπ_hat_prob, hπ_hat_inv, _, hπ_hat_conv, hπ_hat_tv⟩ := hbias ε hε_3
    exact ⟨hmom_in, hmom_out, herr ε hε_2, hsamp,
      replicaExchangeKernel_invariant c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ hreach hjac K
        hcold.cold_reversible.invariant (hhot ε hε_hot).hot_reversible.invariant,
      symmetrizedReplicaExchangeKernel_isReversible c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ
        hreach hjac K hcold.cold_reversible (hhot ε hε_hot).hot_reversible,
      isIrreducible_replicaExchangeKernel c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ hreach hjac hsamp,
      isDoeblinMinorized_replicaExchangeKernel_sq c1_constraintAssumptions
        c1_nonempty_implicitManifold c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ
        hreach hjac hsamp,
      replicaExchangeKernel_tvDist_tendsto c1_constraintAssumptions c1_nonempty_implicitManifold
        c1_isCompact_implicitManifold c1_potentialAssumptions hε.1 hτ hreach hjac hsamp,
      ⟨π_hat, hπ_hat_prob, hπ_hat_inv, hπ_hat_conv, hπ_hat_tv⟩⟩

end FourEllipsesJointInstantiation

section GramLimitBridge

/-- Compactness of `implicitManifold ce2cConstraint = sphere 0 1`. -/
theorem ce2c_isCompact_implicitManifold : IsCompact (implicitManifold ce2cConstraint) := by
  rw [ce2c_implicitManifold_eq]
  exact isCompact_sphere 0 1

/-- Nonemptiness of `implicitManifold ce2cConstraint = sphere 0 1`. -/
theorem ce2c_nonempty_implicitManifold : (implicitManifold ce2cConstraint).Nonempty := by
  rw [ce2c_implicitManifold_eq]
  exact NormedSpace.sphere_nonempty.mpr zero_le_one

/-- `ExteriorCoercive ce2cConstraint` packaged in the `TubularConvergence` predicate. -/
theorem ce2c_exteriorCoercive : ExteriorCoercive ce2cConstraint :=
  (exteriorCoercive_def ce2cConstraint).mpr fun _ hr ↦ ce2c_exterior_coercive hr

/-- The Gram-weighted weak limit `relaxedLimitMeasure ce2cPotential ce2cConstraint` differs
strictly from `targetMeasure ce2cPotential ce2cConstraint`. -/
theorem ce2c_relaxedLimitMeasure_ne_targetMeasure :
    relaxedLimitMeasure ce2cPotential ce2cConstraint ≠
      targetMeasure ce2cPotential ce2cConstraint := by
  rw [relaxedLimitMeasure_def]
  have hwt : relaxedLimitWeight ce2cPotential ce2cConstraint =
      fun q ↦ ENNReal.ofReal (Real.exp (-ce2cPotential q) /
        Real.sqrt (gramMatrix ce2cConstraint q).det) :=
    funext (relaxedLimitWeight_def ce2cPotential ce2cConstraint)
  rw [hwt]
  exact ce2c_gramWeighted_ne_targetMeasure

/-- Weak convergence of `relaxedMeasure ce2cPotential ce2cConstraint ε` as `ε → 0⁺` to
`relaxedLimitMeasure ce2cPotential ce2cConstraint` (which differs strictly from
`targetMeasure ce2cPotential ce2cConstraint`). -/
theorem ce2c_relaxedMeasure_tendsto_relaxedLimitMeasure
    (φ : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, φ x ∂(relaxedMeasure ce2cPotential ce2cConstraint ε))
      (𝓝[>] 0) (𝓝 (∫ q, φ q ∂(relaxedLimitMeasure ce2cPotential ce2cConstraint))) :=
  tubular_convergence_weak ce2c_constraintAssumptions ce2c_nonempty_implicitManifold
    ce2c_isCompact_implicitManifold ce2c_potentialAssumptions ce2c_exteriorCoercive φ

end GramLimitBridge

end Papers.arxiv_2604_22055
