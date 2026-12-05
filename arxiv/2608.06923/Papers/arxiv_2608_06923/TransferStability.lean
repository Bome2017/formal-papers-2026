module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_06923/README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2608_06923.Defs
public import Papers.arxiv_2608_06923.MovingSetExample
public import Papers.arxiv_2608_06923.WellPosedness
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4: Path-Law Transfer Stability and 1/2-Hölder VI Estimate
Formalizes Section 4.1–4.3 (`sec:transfer_VI`, excluding Example 1 in `MovingSetExample.lean`) of
Chen, Guo, Guo, and Wang (`arXiv:2608.06923`) under standard Lean axioms (`PathSpaceAndLaw`,
`NormalConeAndHolder`, `TransferStability`).
## Formalization Notes
Unbounded $\mathcal{X},\Xi$ allow infinite $M_\Psi(t)$ and non-integrable $\ell_\Phi\sqrt{M_\Psi}$;
main theorems take explicit $M_\Psi$ and $L^1([0,T])$ hypotheses; `*_of_isCompact` infer both. -/

public section
open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology
namespace Papers.arxiv_2608_06923

variable {ℓ n m : ℕ} {T : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {Ξ : Set (EuclideanSpace ℝ
  (Fin ℓ))} {YBar : Set (EuclideanSpace ℝ (Fin m))} {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set
  (EuclideanSpace ℝ (Fin m))} {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) →
  EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {ℓR ℓF ℓΦ : ℝ → ℝ} {bΦ : ℝ → EuclideanSpace ℝ (Fin ℓ) → ℝ} {mF LY : ℝ}

/-! ### Path Space and Path-Law Expected and Projected Drifts -/
section PathSpaceAndLaw

/-- Continuous $\Xi$-valued path space $\Lambda := \{\gamma \in C([0, T]; \mathbb{R}^\ell) :
\gamma(t) \in \Xi,\ \forall t \in [0, T]\}$ with uniform metric and Borel $\sigma$-algebra. -/
@[expose] def PathSpace {ℓ : ℕ} (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ))) : Type :=
  {γ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin ℓ)) // ∀ t : Icc (0 : ℝ) T, γ t ∈ Ξ}
/-- Uniform metric space instance on `PathSpace T Ξ`. -/
noncomputable instance instMetricSpacePathSpace : MetricSpace (PathSpace T Ξ) :=
  Subtype.metricSpace
/-- Second-countable topology instance on `PathSpace T Ξ`. -/
instance instSecondCountableTopologyPathSpace : SecondCountableTopology (PathSpace T Ξ) :=
  inferInstanceAs (SecondCountableTopology {γ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin ℓ)) //
    ∀ t : Icc (0 : ℝ) T, γ t ∈ Ξ})
/-- Borel measurable space instance on `PathSpace T Ξ`. -/
instance instMeasurableSpacePathSpace : MeasurableSpace (PathSpace T Ξ) :=
  Subtype.instMeasurableSpace
/-- Borel space instance on `PathSpace T Ξ`. -/
instance instBorelSpacePathSpace : BorelSpace (PathSpace T Ξ) := inferInstanceAs (BorelSpace
  {γ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin ℓ)) // ∀ t : Icc (0 : ℝ) T, γ t ∈ Ξ})
@[ext] lemma PathSpace.ext {γ₁ γ₂ : PathSpace T Ξ} (h : ∀ t, γ₁.1 t = γ₂.1 t) : γ₁ = γ₂ :=
  Subtype.ext (ContinuousMap.ext h)
lemma PathSpace.dist_eq (γ₁ γ₂ : PathSpace T Ξ) : dist γ₁ γ₂ = dist γ₁.1 γ₂.1 := by rfl
/-- Pointwise evaluation of `γ : PathSpace T Ξ` at `t ∈ [0, T]`. -/
def pathApply (γ : PathSpace T Ξ) (t : Icc (0 : ℝ) T) : EuclideanSpace ℝ (Fin ℓ) := γ.1 t
lemma pathApply_def (γ : PathSpace T Ξ) (t : Icc (0 : ℝ) T) : pathApply γ t = γ.1 t := by rfl
lemma pathApply_mem (γ : PathSpace T Ξ) (t : Icc (0 : ℝ) T) : pathApply γ t ∈ Ξ := γ.2 t
/-- Canonical continuous extension of `γ : PathSpace T Ξ` to `ℝ` via `Set.projIcc 0 T hT`. -/
noncomputable def extendPath (hT : 0 ≤ T) (γ : PathSpace T Ξ) (s : ℝ) :
    EuclideanSpace ℝ (Fin ℓ) := γ.1 (projIcc 0 T hT s)
lemma extendPath_def (hT : 0 ≤ T) (γ : PathSpace T Ξ) (s : ℝ) :
    extendPath hT γ s = γ.1 (projIcc 0 T hT s) := by rfl
lemma continuous_extendPath (hT : 0 ≤ T) (γ : PathSpace T Ξ) : Continuous (extendPath hT γ) :=
  γ.1.continuous.comp continuous_projIcc
lemma measurable_extendPath (hT : 0 ≤ T) (γ : PathSpace T Ξ) : Measurable (extendPath hT γ) :=
  (continuous_extendPath hT γ).measurable
lemma extendPath_mem (hT : 0 ≤ T) (γ : PathSpace T Ξ) (s : ℝ) : extendPath hT γ s ∈ Ξ :=
  γ.2 (projIcc 0 T hT s)
@[simp, grind =] lemma extendPath_apply_of_mem (hT : 0 ≤ T) (γ : PathSpace T Ξ) {s : ℝ}
    (hs : s ∈ Icc 0 T) : extendPath hT γ s = γ.1 ⟨s, hs⟩ := by rw [extendPath_def, projIcc_of_mem]
lemma norm_extendPath_sub_le (hT : 0 ≤ T) (γ₁ γ₂ : PathSpace T Ξ) (s : ℝ) :
    ‖extendPath hT γ₁ s - extendPath hT γ₂ s‖ ≤ dist γ₁ γ₂ :=
  (dist_eq_norm _ _).symm.trans_le (PathSpace.dist_eq γ₁ γ₂ ▸ ContinuousMap.dist_apply_le_dist _)
lemma continuous_extendPath_eval (hT : 0 ≤ T) (s : ℝ) : Continuous (fun γ : PathSpace T Ξ ↦
    extendPath hT γ s) := (LipschitzWith.of_dist_le_mul (K := 1) fun γ₁ γ₂ ↦ by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_extendPath_sub_le hT γ₁ γ₂ s
  ).continuous
/-- Second-stage VI solution `y(t, γ_{·∧t}, x)` evaluated on a path `γ : PathSpace T Ξ`. -/
noncomputable def pathSpaceSol (hT : 0 ≤ T) (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (Y : ℝ →
    EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))) (t : ℝ) (γ : PathSpace T Ξ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  secondStageSol R F Y t (extendPath hT γ) x
lemma pathSpaceSol_def {hT : 0 ≤ T} {t : ℝ} {γ : PathSpace T Ξ} {x} :
    pathSpaceSol hT R F Y t γ x = secondStageSol R F Y t (extendPath hT γ) x := by rfl
lemma isSecondStageVISol_pathSpaceSol {t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hY :
    IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (γ : PathSpace T Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    IsSecondStageVISol R F Y t (extendPath hT γ) x (pathSpaceSol hT R F Y t γ x) :=
  isSecondStageVISol_secondStageSol ht (measurable_extendPath hT γ) (fun _ _ ↦ extendPath_mem hT γ
    _) hY hA1 hA2 x
lemma pathSpaceSol_mem {t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hY : IsAdmissibleResponseSet T Ξ Y
    YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (γ :
    PathSpace T Ξ) (x : EuclideanSpace ℝ (Fin n)) : pathSpaceSol hT R F Y t γ x ∈ Y t (extendPath
    hT γ t) := secondStageSol_mem ht (measurable_extendPath hT γ) (fun _ _ ↦ extendPath_mem hT γ _)
  hY hA1 hA2 x
lemma pathSpaceSol_mem_YBar {t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hY : IsAdmissibleResponseSet T
    Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (γ :
    PathSpace T Ξ) (x : EuclideanSpace ℝ (Fin n)) : pathSpaceSol hT R F Y t γ x ∈ YBar :=
  secondStageSol_mem_YBar ht (measurable_extendPath hT γ) (fun _ _ ↦ extendPath_mem hT γ _) hY hA1
    hA2 x
/-- Expected feedback drift $\bar{\Phi}^\mu(t, \mathbf{x})$ with respect to path law $\mu$. -/
noncomputable def pathSpaceExpectedDrift (hT : 0 ≤ T) (μ : Measure (PathSpace T Ξ)) (R F : ℝ →
    EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin m)) (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) →
    Set (EuclideanSpace ℝ (Fin m))) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ
    (Fin n) := ∫ γ : PathSpace T Ξ, Φ t (extendPath hT γ t) x (pathSpaceSol hT R F Y t γ x) ∂μ
lemma pathSpaceExpectedDrift_def {hT : 0 ≤ T} {μ : Measure (PathSpace T Ξ)} {t : ℝ} {x} :
    pathSpaceExpectedDrift hT μ R F Φ Y t x = ∫ γ : PathSpace T Ξ, Φ t (extendPath hT γ t) x
      (pathSpaceSol hT R F Y t γ x) ∂μ := by rfl
/-- Projected ODE field $H^\mu(t, \mathbf{x}) :=
\Pi_{\mathcal{X}}(\mathbf{x} - \bar{\Phi}^\mu(t, \mathbf{x})) - \mathbf{x}$. -/
noncomputable def pathSpaceProjectedDrift (hT : 0 ≤ T) (μ : Measure (PathSpace T Ξ)) (X : Set
    (EuclideanSpace ℝ (Fin n))) (hX : IsAdmissibleStateSet X) (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (Φ : ℝ →
    EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
    (x - pathSpaceExpectedDrift hT μ R F Φ Y t x) - x
lemma pathSpaceProjectedDrift_def {hT : 0 ≤ T} {μ : Measure (PathSpace T Ξ)} {hX :
    IsAdmissibleStateSet X} {t : ℝ} {x} : pathSpaceProjectedDrift hT μ X hX R F Φ Y t x =
    GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex (x -
      pathSpaceExpectedDrift hT μ R F Φ Y t x) - x := by rfl
/-- Carathéodory solution predicate for $\dot{x}(t) = H^\mu(t, x(t))$, $x(0) = \mathbf{x}_0$. -/
def IsPathSpaceProjectedODESol (hT : 0 ≤ T) (μ : Measure (PathSpace T Ξ)) (X : Set
    (EuclideanSpace ℝ (Fin n))) (hX : IsAdmissibleStateSet X) (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (Φ : ℝ →
    EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (x0 : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧ (∀ t ∈ Icc 0 T, x t ∈ X) ∧ x 0 = x0 ∧ IntegrableOn (fun s
    ↦ pathSpaceProjectedDrift hT μ X hX R F Φ Y s (x s)) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t = x0 +
    ∫ s in (0 : ℝ)..t, pathSpaceProjectedDrift hT μ X hX R F Φ Y s (x s)
lemma isPathSpaceProjectedODESol_def {hT : 0 ≤ T} {μ : Measure (PathSpace T Ξ)} {hX :
    IsAdmissibleStateSet X} {x0 x} : IsPathSpaceProjectedODESol hT μ X hX R F Φ Y x0 x =
    (AbsolutelyContinuousOnInterval x 0 T ∧ (∀ t ∈ Icc 0 T, x t ∈ X) ∧ x 0 = x0 ∧ IntegrableOn
    (fun s ↦ pathSpaceProjectedDrift hT μ X hX R F Φ Y s (x s)) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t =
    x0 + ∫ s in (0 : ℝ)..t, pathSpaceProjectedDrift hT μ X hX R F Φ Y s (x s)) := by rfl
@[simp, grind =] lemma isPathSpaceProjectedODESol_iff {hT : 0 ≤ T} {μ : Measure (PathSpace T Ξ)}
    {hX : IsAdmissibleStateSet X} {x0 x} : IsPathSpaceProjectedODESol hT μ X hX R F Φ Y x0 x ↔
    AbsolutelyContinuousOnInterval x 0 T ∧ (∀ t ∈ Icc 0 T, x t ∈ X) ∧ x 0 = x0 ∧ IntegrableOn
    (fun s ↦ pathSpaceProjectedDrift hT μ X hX R F Φ Y s (x s)) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t =
    x0 + ∫ s in (0 : ℝ)..t, pathSpaceProjectedDrift hT μ X hX R F Φ Y s (x s) := by rfl
/-- Realized continuous sample-path map `Ω → PathSpace T Ξ` for a continuous `Ξ`-valued process. -/
def pathOfContinuous {Ω : Type*} (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)) (hξ_cont : ∀ ω,
    Continuous (fun t : Icc (0 : ℝ) T ↦ ξ t.1.toNNReal ω)) (hξ_mem : ∀ t ∈ Icc 0 T, ∀ ω,
    ξ t.toNNReal ω ∈ Ξ) (ω : Ω) : PathSpace T Ξ := ⟨⟨fun t ↦ ξ t.1.toNNReal ω, hξ_cont ω⟩,
  fun t ↦ hξ_mem t.1 t.2 ω⟩
lemma pathOfContinuous_def {Ω : Type*} {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} {hξ_cont : ∀ ω,
    Continuous (fun t : Icc (0 : ℝ) T ↦ ξ t.1.toNNReal ω)} {hξ_mem : ∀ t ∈ Icc 0 T, ∀ ω,
    ξ t.toNNReal ω ∈ Ξ} {ω : Ω} : pathOfContinuous ξ hξ_cont hξ_mem ω = ⟨⟨fun t ↦ ξ t.1.toNNReal
  ω, hξ_cont ω⟩, fun t ↦ hξ_mem t.1 t.2 ω⟩ := by rfl
@[simp, grind =] lemma pathOfContinuous_apply {Ω : Type*} {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}
    {hξ_cont : ∀ ω, Continuous (fun t : Icc (0 : ℝ) T ↦ ξ t.1.toNNReal ω)} {hξ_mem : ∀ t ∈ Icc 0 T,
    ∀ ω, ξ t.toNNReal ω ∈ Ξ} {ω : Ω} {t : Icc (0 : ℝ) T} : (pathOfContinuous ξ hξ_cont hξ_mem
  ω).1 t = ξ t.1.toNNReal ω := by rfl
lemma measurable_pathOfContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} (hξ : IsProgressive ℱ ξ) (hξ_cont : ∀ ω, Continuous
      (fun t : Icc (0 : ℝ) T ↦ ξ t.1.toNNReal ω)) (hξ_mem : ∀ t ∈ Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈
      Ξ) : Measurable (pathOfContinuous ξ hξ_cont hξ_mem) := Measurable.subtype_mk
  (ContinuousMap.measurable_iff_eval.mpr fun _ ↦ (measurable_historyPath_prod hξ T).comp
    (measurable_const.prodMk measurable_id))
end PathSpaceAndLaw

/-! ### Normal-Cone Equivalence and 1/2-Hölder Second-Stage Stability (Lemma 5) -/
section NormalConeAndHolder

/-- **Normal-cone reformulation (`eq:history_parametric_VI`)**: under `IsAdmissibleResponseSet`,
`y` solves the second-stage VI iff `y ∈ Y t (γ t)` and `-secondStageOp` lies in the normal cone. -/
theorem isSecondStageVISol_iff_neg_mem_frechetNormalCone {t : ℝ} (ht : t ∈ Icc 0 T)
    {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)} (hγ : γ t ∈ Ξ) (hY : IsAdmissibleResponseSet T Ξ Y YBar)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsSecondStageVISol R F Y t γ x y ↔ y ∈ Y t (γ t) ∧ InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin m)) (-secondStageOp R F t γ x y) ∈
      VariationalAnalysis.frechetNormalCone (Y t (γ t)) y := by
  have hconv := ((isAdmissibleResponseSet_iff.mp hY).2.2 t ht (γ t) hγ).2.2.1
  rw [isSecondStageVISol_iff]; refine and_congr_right fun hy ↦ ?_
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hy]
  simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left, neg_nonpos]
/-- Hausdorff-Lipschitz continuity of `ξ ↦ Y t ξ` uniformly in `t ∈ [0, T]` with `LY ≥ 0`. -/
def HasHausdorffLipschitz (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))) (LY : ℝ) : Prop :=
  0 ≤ LY ∧ ∀ t ∈ Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, hausdorffDist (Y t ξ₁) (Y t ξ₂) ≤ LY * ‖ξ₁ - ξ₂‖
lemma hasHausdorffLipschitz_def {LY : ℝ} : HasHausdorffLipschitz T Ξ Y LY = (0 ≤ LY ∧
    ∀ t ∈ Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, hausdorffDist (Y t ξ₁) (Y t ξ₂) ≤ LY * ‖ξ₁ - ξ₂‖) := by rfl
@[simp, grind =] lemma hasHausdorffLipschitz_iff {LY : ℝ} : HasHausdorffLipschitz T Ξ Y LY ↔
    0 ≤ LY ∧ ∀ t ∈ Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, hausdorffDist (Y t ξ₁) (Y t ξ₂) ≤
      LY * ‖ξ₁ - ξ₂‖ := by rfl
/-- Second-stage modulus $C_Y(t) := \max\{\kappa_Y(t), \sqrt{2 M_\Psi L_{\mathcal{Y}} / m_F}\}$. -/
noncomputable def holderConstY (ℓR ℓF : ℝ → ℝ) (mF MPsi LY t : ℝ) : ℝ :=
  max (kappaY ℓR ℓF mF t) (Real.sqrt (2 * MPsi * LY / mF))
lemma holderConstY_def (ℓR ℓF : ℝ → ℝ) (mF MPsi LY t : ℝ) : holderConstY ℓR ℓF mF MPsi LY t =
    max (kappaY ℓR ℓF mF t) (Real.sqrt (2 * MPsi * LY / mF)) := by rfl
lemma holderConstY_nonneg (ℓR ℓF : ℝ → ℝ) (mF MPsi LY t : ℝ) :
    0 ≤ holderConstY ℓR ℓF mF MPsi LY t := (Real.sqrt_nonneg _).trans (le_max_right _ _)
lemma kappaY_le_holderConstY (ℓR ℓF : ℝ → ℝ) (mF MPsi LY t : ℝ) :
    kappaY ℓR ℓF mF t ≤ holderConstY ℓR ℓF mF MPsi LY t := le_max_left _ _

private lemma norm_secondStageOp_sub_pathSpace_le {t : ℝ} (ht : t ∈ Icc 0 T) (hT : 0 ≤ T)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (γ₁ γ₂ : PathSpace T Ξ) (x : EuclideanSpace ℝ (Fin n)) (y :
    EuclideanSpace ℝ (Fin m)) : ‖secondStageOp R F t (extendPath hT γ₁) x y - secondStageOp R F t
      (extendPath hT γ₂) x y‖ ≤ (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s) * dist γ₁ γ₂ := by
  obtain ⟨_, _, _, hℓR_i, hℓR_nn, hR_l⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨_, _, hℓF_nn, _, hF_l, _⟩ := hasAssumptionA2_iff.mp hA2
  have hI (γ) := intervalIntegrable_R_of_hasAssumptionA1 ht (measurable_extendPath hT γ)
    (fun s _ ↦ extendPath_mem hT γ s) hY hA1 x y
  have hR : ‖∫ s in (0 : ℝ)..t, R s (extendPath hT γ₁ s) x y - R s (extendPath hT γ₂ s) x y‖ ≤
      (∫ s in (0 : ℝ)..t, ℓR s) * dist γ₁ γ₂ := by
    rw [← intervalIntegral.integral_mul_const]; refine intervalIntegral.norm_integral_le_of_norm_le
      ht.1 (Eventually.of_forall fun s hs ↦ ?_) (((intervalIntegrable_iff_integrableOn_Icc_of_le
      ht.1).mpr (hℓR_i.mono_set (Icc_subset_Icc_right ht.2))).mul_const _)
    have h := hR_l s ⟨hs.1.le, hs.2.trans ht.2⟩ _ (extendPath_mem hT γ₁ s) _ (extendPath_mem hT
      γ₂ s) x x y y; rw [sub_self, sub_self, norm_zero, norm_zero, add_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_extendPath_sub_le hT γ₁ γ₂ s) (hℓR_nn s
      ⟨hs.1.le, hs.2.trans ht.2⟩))
  have hF := hF_l t ht _ (extendPath_mem hT γ₁ t) _ (extendPath_mem hT γ₂ t) x x y y
  rw [sub_self, sub_self, norm_zero, norm_zero, add_zero, add_zero] at hF; rw [secondStageOp_def,
    secondStageOp_def, add_sub_add_comm, ← intervalIntegral.integral_sub (hI γ₁) (hI γ₂)]
  exact (norm_add_le _ _).trans ((add_le_add hR (hF.trans (mul_le_mul_of_nonneg_left
    (norm_extendPath_sub_le hT γ₁ γ₂ t) (hℓF_nn t ht)))).trans_eq (by ring))

private lemma norm_pathSpaceSol_sub_le_of_pair {MPsi t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (hLipY : HasHausdorffLipschitz T Ξ Y LY) (x : EuclideanSpace ℝ
    (Fin n)) (γ₁ γ₂ : PathSpace T Ξ) (hMPsi_nn : 0 ≤ MPsi) (hM₁ : ‖secondStageOp R F t
    (extendPath hT γ₁) x (pathSpaceSol hT R F Y t γ₁ x)‖ ≤ MPsi) (hM₂ : ‖secondStageOp R F t
    (extendPath hT γ₂) x (pathSpaceSol hT R F Y t γ₂ x)‖ ≤ MPsi) : ‖pathSpaceSol hT R F Y t γ₁ x -
      pathSpaceSol hT R F Y t γ₂ x‖ ≤ holderConstY ℓR ℓF mF MPsi LY t * (dist γ₁ γ₂ + Real.sqrt
      (dist γ₁ γ₂)) := by
  obtain ⟨hYBar_c, _, hY_a⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨_, _, _, _, hℓR_nn, _⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨_, _, hℓF_nn, hmF, _, _⟩ := hasAssumptionA2_iff.mp hA2
  obtain ⟨hLY_nn, hLY_le⟩ := hasHausdorffLipschitz_iff.mp hLipY
  let Ψ (γ : PathSpace T Ξ) (y) := secondStageOp R F t (extendPath hT γ) x y
  let sol (γ : PathSpace T Ξ) := pathSpaceSol hT R F Y t γ x
  have hK (γ) := hY_a t ht (extendPath hT γ t) (extendPath_mem hT γ t)
  have hvi (γ) := isSecondStageVISol_iff.mp (isSecondStageVISol_pathSpaceSol hT ht hY hA1 hA2 γ x)
  have hcross (γa γb : PathSpace T Ξ) (hMa : ‖Ψ γa (sol γa)‖ ≤ MPsi) :
      inner ℝ (Ψ γa (sol γa)) (sol γa - sol γb) ≤ MPsi * (LY * dist γa γb) := by
    obtain ⟨yb', hyb'K, hyb'_d⟩ := exists_mem_norm_sub_le_hausdorffDist (hK γb).1
      (hYBar_c.of_isClosed_subset (hK γb).2.1 (hK γb).2.2.2) (hK γa).1
      (hYBar_c.of_isClosed_subset (hK γa).2.1 (hK γa).2.2.2) (hvi γb).1
    have hyb'_n : ‖yb' - sol γb‖ ≤ LY * dist γa γb := norm_sub_rev (sol γb) yb' ▸ hyb'_d.trans
      ((hLY_le t ht _ (extendPath_mem hT γb t) _ (extendPath_mem hT γa t)).trans (dist_comm γb γa ▸
      mul_le_mul_of_nonneg_left (norm_extendPath_sub_le hT γb γa t) hLY_nn))
    have hcs : inner ℝ (Ψ γa (sol γa)) (yb' - sol γb) ≤ MPsi * (LY * dist γa γb) :=
      (real_inner_le_norm _ _).trans (mul_le_mul hMa hyb'_n (norm_nonneg _) hMPsi_nn)
    have hvi_ab : 0 ≤ inner ℝ (Ψ γa (sol γa)) (yb' - sol γa) := (hvi γa).2 yb' hyb'K
    rw [show sol γa - sol γb = (yb' - sol γb) - (yb' - sol γa) by abel, inner_sub_right]; linarith
  set d := dist γ₁ γ₂; set κ := kappaY ℓR ℓF mF t; set c := 2 * MPsi * LY / mF
  have hκ_nn := kappaY_nonneg ht.1 hmF (hℓF_nn t ht) fun s hs ↦ hℓR_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hdiv : ‖sol γ₁ - sol γ₂‖ ^ 2 ≤ c * d + κ * d * ‖sol γ₁ - sol γ₂‖ := by
    have h2 : inner ℝ (Ψ γ₂ (sol γ₂)) (sol γ₂ - sol γ₁) ≤ MPsi * (LY * d) := by
      simpa only [dist_comm] using hcross γ₂ γ₁ hM₂
    have hstrong := isStronglyMonotoneOperatorOn_secondStageOp ht (measurable_extendPath hT γ₁)
      (fun s _ ↦ extendPath_mem hT γ₁ s) hY hA1 hA2 x (sol γ₁) trivial (sol γ₂) trivial
    have hcs3 : -inner ℝ (Ψ γ₁ (sol γ₂) - Ψ γ₂ (sol γ₂)) (sol γ₁ - sol γ₂) ≤
        (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s) * d * ‖sol γ₁ - sol γ₂‖ := by
      rw [← inner_neg_left]; refine (real_inner_le_norm _ _).trans ?_; rw [norm_neg]
      exact mul_le_mul_of_nonneg_right (norm_secondStageOp_sub_pathSpace_le ht hT hY hA1 hA2 γ₁
        γ₂ x (sol γ₂)) (norm_nonneg _)
    rw [show Ψ γ₁ (sol γ₁) - Ψ γ₁ (sol γ₂) = Ψ γ₁ (sol γ₁) - Ψ γ₂ (sol γ₂) - (Ψ γ₁ (sol γ₂) -
      Ψ γ₂ (sol γ₂)) by abel, inner_sub_left, inner_sub_left, show inner ℝ (Ψ γ₂ (sol γ₂))
      (sol γ₁ - sol γ₂) = -inner ℝ (Ψ γ₂ (sol γ₂)) (sol γ₂ - sol γ₁) by
        rw [← inner_neg_right, neg_sub]] at hstrong
    refine le_of_mul_le_mul_left ?_ hmF; rw [show mF * (c * d + κ * d * ‖sol γ₁ - sol γ₂‖) =
      2 * MPsi * LY * d + (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s) * d * ‖sol γ₁ - sol γ₂‖ by
        dsimp only [c, κ]; rw [kappaY_def]; field_simp [hmF.ne']]; linarith [hcross γ₁ γ₂ hM₁]
  have hroot : ‖sol γ₁ - sol γ₂‖ ≤ κ * d + Real.sqrt (c * d) := by
    by_contra! hgt
    have hn : Real.sqrt (c * d) < ‖sol γ₁ - sol γ₂‖ := by
      nlinarith [mul_nonneg hκ_nn (dist_nonneg : 0 ≤ d)]
    have hp := mul_lt_mul' hn.le (by linarith : Real.sqrt (c * d) < ‖sol γ₁ - sol γ₂‖ - κ * d)
      (Real.sqrt_nonneg _) (lt_of_le_of_lt (Real.sqrt_nonneg _) hn)
    rw [Real.mul_self_sqrt (by positivity)] at hp; linarith
  rw [Real.sqrt_mul (by positivity) d] at hroot
  exact hroot.trans ((add_le_add (mul_le_mul_of_nonneg_right (kappaY_le_holderConstY ℓR ℓF mF MPsi
    LY t) dist_nonneg) (mul_le_mul_of_nonneg_right (le_max_right κ (Real.sqrt c))
    (Real.sqrt_nonneg d))).trans_eq (by rw [holderConstY_def]; ring))

/-- Under `HasAssumptionA1`–`HasAssumptionA2`, `HasHausdorffLipschitz`, and uniform bound
`MPsi ≥ 0`, `pathSpaceSol` is mixed Lipschitz and $1/2$-Hölder with `holderConstY`. -/
theorem norm_pathSpaceSol_sub_le {MPsi t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR)
    (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hLipY : HasHausdorffLipschitz T Ξ Y LY)
    (x : EuclideanSpace ℝ (Fin n)) (hMPsi_nn : 0 ≤ MPsi) (hMPsi : ∀ γ : PathSpace T Ξ, ∀ y ∈ YBar,
      ‖secondStageOp R F t (extendPath hT γ) x y‖ ≤ MPsi) (γ₁ γ₂ : PathSpace T Ξ) :
    ‖pathSpaceSol hT R F Y t γ₁ x - pathSpaceSol hT R F Y t γ₂ x‖ ≤
      holderConstY ℓR ℓF mF MPsi LY t * (dist γ₁ γ₂ + Real.sqrt (dist γ₁ γ₂)) :=
  norm_pathSpaceSol_sub_le_of_pair hT ht hY hA1 hA2 hLipY x γ₁ γ₂ hMPsi_nn
    (hMPsi γ₁ _ (pathSpaceSol_mem_YBar hT ht hY hA1 hA2 γ₁ x))
    (hMPsi γ₂ _ (pathSpaceSol_mem_YBar hT ht hY hA1 hA2 γ₂ x))

/-- Local continuity of `γ ↦ pathSpaceSol hT R F Y t γ x` on `PathSpace T Ξ` under (A1)–(A2)
and `HasHausdorffLipschitz`, requiring no global `MPsi` bound. -/
lemma continuous_pathSpaceSol {t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hY : IsAdmissibleResponseSet
    T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hLipY :
    HasHausdorffLipschitz T Ξ Y LY) (x : EuclideanSpace ℝ (Fin n)) : Continuous (fun γ :
    PathSpace T Ξ ↦ pathSpaceSol hT R F Y t γ x) := by
  rw [continuous_iff_continuousAt]; intro γ₀
  obtain ⟨M_Y, hMY⟩ := (isAdmissibleResponseSet_iff.mp hY).1.isBounded.exists_norm_le
  let Ψ (γ : PathSpace T Ξ) (y) := secondStageOp R F t (extendPath hT γ) x y
  set y₀ := pathSpaceSol hT R F Y t γ₀ x; set L_op := ℓF t + ∫ s in (0 : ℝ)..t, ℓR s
  have hy_n (γ) := (hMY _ (pathSpaceSol_mem_YBar hT ht hY hA1 hA2 γ x)).trans (le_max_left _ 0)
  have hL_nn : 0 ≤ L_op := add_nonneg ((hasAssumptionA2_iff.mp hA2).2.2.1 t ht)
    (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ (hasAssumptionA1_iff.mp hA1).2.2.2.2.1 s
      ⟨hs.1, hs.2.trans ht.2⟩)
  have hM₀_nn : 0 ≤ L_op * 1 + L_op * (2 * max M_Y 0) := by positivity
  set M₀ := L_op * 1 + L_op * (2 * max M_Y 0) + ‖Ψ γ₀ y₀‖
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa only [dist_self,
    add_zero, Real.sqrt_zero, mul_zero] using ((by fun_prop : Continuous fun γ : PathSpace T Ξ ↦
      holderConstY ℓR ℓF mF M₀ LY t * (dist γ γ₀ + Real.sqrt (dist γ γ₀))).tendsto γ₀))
  filter_upwards [Metric.ball_mem_nhds γ₀ one_pos] with γ hγ
  set y := pathSpaceSol hT R F Y t γ x
  refine norm_pathSpaceSol_sub_le_of_pair hT ht hY hA1 hA2 hLipY x γ γ₀ (by positivity) ?_
    (by dsimp only [M₀]; linarith)
  have h1 := (norm_secondStageOp_sub_pathSpace_le ht hT hY hA1 hA2 γ γ₀ x y).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hγ).le hL_nn)
  have h2 := norm_secondStageOp_sub_le ht (measurable_extendPath hT γ₀) (fun s _ ↦
    extendPath_mem hT γ₀ s) hY hA1 hA2 x x y y₀; rw [sub_self, norm_zero, zero_add] at h2
  have hy_sum : ‖y‖ + ‖y₀‖ ≤ 2 * max M_Y 0 := by linarith [hy_n γ, hy_n γ₀]
  replace h2 := h2.trans (mul_le_mul_of_nonneg_left ((norm_sub_le y y₀).trans hy_sum) hL_nn)
  have htri := (norm_add_le (Ψ γ y - Ψ γ₀ y₀) (Ψ γ₀ y₀)).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub (Ψ γ y) (Ψ γ₀ y) (Ψ γ₀ y₀)) le_rfl)
  rw [sub_add_cancel] at htri; dsimp only [L_op, M₀] at h1 h2 ⊢; linarith

private lemma continuous_pathSpace_feedback {t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hY :
    IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (hΦ_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) ×
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2) (Ici 0 ×ˢ
    Ξ ×ˢ univ ×ˢ univ)) (hLipY : HasHausdorffLipschitz T Ξ Y LY) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun γ : PathSpace T Ξ ↦ Φ t (extendPath hT γ t) x (pathSpaceSol hT R F Y t γ x)) :=
  (continuousOn_iff_continuous_domRestrict.mp hΦ_c).comp ((continuous_const.prodMk
    ((continuous_extendPath_eval hT t).prodMk (continuous_const.prodMk (continuous_pathSpaceSol hT
    ht hY hA1 hA2 hLipY x)))).subtype_mk fun γ ↦ ⟨ht.1, extendPath_mem hT γ t, trivial, trivial⟩)

private lemma pathSpaceSol_pathOfContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration
    ℝ≥0 mΩ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} (hξ :
    IsProgressive ℱ ξ) (hξ_mem : ∀ s ∈ Icc 0 T, ∀ ω, ξ s.toNNReal ω ∈ Ξ) (hξ_cont : ∀ ω,
    Continuous (fun s : Icc (0 : ℝ) T ↦ ξ s.1.toNNReal ω)) (hY : IsAdmissibleResponseSet T Ξ Y
    YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin n)) : pathSpaceSol hT R F Y t (pathOfContinuous ξ hξ_cont hξ_mem ω)
    x = secondStageSol R F Y t (historyPath ξ t ω) x := by
  let φ := pathOfContinuous ξ hξ_cont hξ_mem
  have hEq : EqOn (extendPath hT (φ ω)) (historyPath ξ t ω) (Icc 0 t) := fun s hs ↦ by
    rw [extendPath_apply_of_mem hT (φ ω) ⟨hs.1, hs.2.trans ht.2⟩, pathOfContinuous_apply,
      historyPath_apply_of_le ξ hs.2]
  have hop : secondStageOp R F t (historyPath ξ t ω) x (pathSpaceSol hT R F Y t (φ ω) x) =
      secondStageOp R F t (extendPath hT (φ ω)) x (pathSpaceSol hT R F Y t (φ ω) x) := by
    rw [secondStageOp_def, secondStageOp_def, hEq ⟨ht.1, le_rfl⟩]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht.1] at hs; rw [hEq hs]
  refine (isSecondStageVISol_iff_eq_secondStageSol ht (measurable_historyPath hξ t ω) (fun s hs ↦
    (historyPath_apply_of_le ξ hs.2 ω).symm ▸ hξ_mem s ⟨hs.1, hs.2.trans ht.2⟩ ω) hY hA1 hA2).mp ?_
  rw [isSecondStageVISol_iff, ← hEq ⟨ht.1, le_rfl⟩, hop]
  exact isSecondStageVISol_iff.mp (isSecondStageVISol_pathSpaceSol hT ht hY hA1 hA2 (φ ω) x)

/-- Agreement of `expectedDrift` and `pathSpaceExpectedDrift` under continuous sample paths. -/
lemma expectedDrift_eq_pathSpaceExpectedDrift {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    {ℱ : Filtration ℝ≥0 mΩ} (hT : 0 ≤ T) {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} (hξ :
    IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Icc 0 T, ∀ ω, ξ t.toNNReal ω ∈ Ξ) (hξ_cont : ∀ ω,
    Continuous (fun t : Icc (0 : ℝ) T ↦ ξ t.1.toNNReal ω)) (hY : IsAdmissibleResponseSet T Ξ Y YBar)
    (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hA3 :
    HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) (hLipY : HasHausdorffLipschitz T Ξ Y LY) {t : ℝ} (ht :
    t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) : expectedDrift P R F Φ Y ξ t x =
    pathSpaceExpectedDrift hT (P.map (pathOfContinuous ξ hξ_cont hξ_mem)) R F Φ Y t x := by
  have hG_c := continuous_pathSpace_feedback hT ht hY hA1 hA2 (hasAssumptionA3_iff.mp hA3).1 hLipY x
  rw [pathSpaceExpectedDrift_def, MeasureTheory.integral_map (measurable_pathOfContinuous hξ hξ_cont
    hξ_mem).aemeasurable hG_c.aestronglyMeasurable, expectedDrift_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [pathSpaceSol_pathOfContinuous hT ht hξ hξ_mem hξ_cont hY hA1 hA2 ω x,
    extendPath_apply_of_mem hT _ ht, pathOfContinuous_apply]

private lemma exists_bound_secondStageOp_of_isCompact {K : Set (EuclideanSpace ℝ (Fin n))}
    (hT : 0 ≤ T) (hK_comp : IsCompact K) (hΞ_comp : IsCompact Ξ) (hY : IsAdmissibleResponseSet T Ξ
    Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) : ∃ MPsi ≥
    0, ∀ t ∈ Icc 0 T, ∀ γ : PathSpace T Ξ, ∀ x ∈ K, ∀ y ∈ YBar,
      ‖secondStageOp R F t (extendPath hT γ) x y‖ ≤ MPsi := by
  obtain ⟨hYBar_c, _, _⟩ := isAdmissibleResponseSet_iff.mp hY
  obtain ⟨aR, haR_i, haR_nn, haR_l⟩ := (hasAssumptionA1_iff.mp hA1).2.2.1 K hK_comp
  obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod (hΞ_comp.prod (hK_comp.prod
    hYBar_c))).exists_bound_of_continuousOn ((hasAssumptionA2_iff.mp hA2).1.mono fun p hp ↦
      ⟨hp.1.1, hp.2.1, trivial, trivial⟩)
  refine ⟨(∫ s in (0 : ℝ)..T, aR s) + max MF 0, add_nonneg (intervalIntegral.integral_nonneg hT
    haR_nn) (le_max_right _ _), fun t ht γ x hx y hy ↦ ?_⟩
  rw [secondStageOp_def]; refine (norm_add_le _ _).trans (add_le_add ?_ ((hMF (t, extendPath hT γ t,
    x, y) ⟨ht, extendPath_mem hT γ t, hx, hy⟩).trans (le_max_left _ _)))
  exact (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs ↦ haR_l s
    ⟨hs.1.le, hs.2.trans ht.2⟩ (extendPath hT γ s) (extendPath_mem hT γ s) x hx y hy)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (haR_i.mono_set (Icc_subset_Icc_right
    ht.2)))).trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ haR_nn s (Ioc_subset_Icc_self hs))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr haR_i))

/-- Compact-domain second-stage $1/2$-Hölder bound: when `K` and `Ξ` are compact, a uniform
finite bound `MPsi ≥ 0` on `secondStageOp` follows from `HasAssumptionA1`–`HasAssumptionA2` and
`IsAdmissibleResponseSet`. -/
theorem norm_pathSpaceSol_sub_le_of_isCompact {K : Set (EuclideanSpace ℝ (Fin n))} (hT : 0 ≤ T)
    (hK_comp : IsCompact K) (hΞ_comp : IsCompact Ξ) (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 :
    HasAssumptionA1 T Ξ YBar R ℓR) (hA2 : HasAssumptionA2 T Ξ F ℓF mF) (hLipY :
    HasHausdorffLipschitz T Ξ Y LY) : ∃ MPsi ≥ 0, ∀ t ∈ Icc 0 T, ∀ x ∈ K, ∀ γ₁ γ₂ : PathSpace T Ξ,
    ‖pathSpaceSol hT R F Y t γ₁ x - pathSpaceSol hT R F Y t γ₂ x‖ ≤ holderConstY ℓR ℓF mF MPsi LY
      t * (dist γ₁ γ₂ + Real.sqrt (dist γ₁ γ₂)) := by
  obtain ⟨MPsi, hMPsi_nn, hMPsi⟩ := exists_bound_secondStageOp_of_isCompact hT hK_comp hΞ_comp hY
    hA1 hA2
  exact ⟨MPsi, hMPsi_nn, fun t ht x hx γ₁ γ₂ ↦ norm_pathSpaceSol_sub_le hT ht hY hA1 hA2 hLipY x
    hMPsi_nn (fun γ y hy ↦ hMPsi t ht γ x hx y hy) γ₁ γ₂⟩
end NormalConeAndHolder

/-! ### Transfer Stability of First-Stage Trajectories (Theorem 6) -/
section TransferStability

/-- Transfer drift modulus $D(t) := \ell_\Phi(t)(1 + C_Y(t))$ from `eq:D_t`. -/
noncomputable def transferDriftModulus (ℓR ℓF ℓΦ : ℝ → ℝ) (mF : ℝ) (MPsi : ℝ → ℝ) (LY t : ℝ) :
    ℝ := ℓΦ t * (1 + holderConstY ℓR ℓF mF (MPsi t) LY t)
lemma transferDriftModulus_def (ℓR ℓF ℓΦ : ℝ → ℝ) (mF : ℝ) (MPsi : ℝ → ℝ) (LY t : ℝ) :
    transferDriftModulus ℓR ℓF ℓΦ mF MPsi LY t =
      ℓΦ t * (1 + holderConstY ℓR ℓF mF (MPsi t) LY t) := by rfl
lemma transferDriftModulus_nonneg (ℓR ℓF : ℝ → ℝ) {ℓΦ : ℝ → ℝ} (mF : ℝ) (MPsi : ℝ → ℝ)
    {LY t : ℝ} (hℓΦ : 0 ≤ ℓΦ t) : 0 ≤ transferDriftModulus ℓR ℓF ℓΦ mF MPsi LY t :=
  mul_nonneg hℓΦ (by linarith [holderConstY_nonneg ℓR ℓF mF (MPsi t) LY t])
/-- Global transfer-stability constant
$C_T := \exp(\int_0^T (2 + \ell_\Phi(s)(1 + \kappa_Y(s)))\,ds) \cdot
\max\{1, \int_0^T D(s)\,ds\}$. -/
noncomputable def transferStabilityConst (T : ℝ) (ℓR ℓF ℓΦ : ℝ → ℝ) (mF : ℝ) (MPsi : ℝ → ℝ)
    (LY : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..T, (2 + ℓΦ s * (1 + kappaY ℓR ℓF mF s))) *
  max 1 (∫ s in (0 : ℝ)..T, transferDriftModulus ℓR ℓF ℓΦ mF MPsi LY s)
lemma transferStabilityConst_def (T : ℝ) (ℓR ℓF ℓΦ : ℝ → ℝ) (mF : ℝ) (MPsi : ℝ → ℝ) (LY : ℝ) :
    transferStabilityConst T ℓR ℓF ℓΦ mF MPsi LY = Real.exp (∫ s in (0 : ℝ)..T, (2 + ℓΦ s * (1 +
      kappaY ℓR ℓF mF s))) * max 1 (∫ s in (0 : ℝ)..T, transferDriftModulus ℓR ℓF ℓΦ mF MPsi LY s)
    := by rfl
lemma transferStabilityConst_pos (T : ℝ) (ℓR ℓF ℓΦ : ℝ → ℝ) (mF : ℝ) (MPsi : ℝ → ℝ) (LY : ℝ) :
    0 < transferStabilityConst T ℓR ℓF ℓΦ mF MPsi LY :=
  mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
lemma measurable_edist_pathSpace : Measurable (fun z : PathSpace T Ξ × PathSpace T Ξ ↦
    edist z.1 z.2) := continuous_edist.measurable

private lemma integrable_sqrt_of_nonneg {α : Type*} [MeasurableSpace α] {π : Measure α}
    [IsFiniteMeasure π] {f : α → ℝ} (hf_nn : ∀ᵐ z ∂π, 0 ≤ f z) (hf_int : Integrable f π) :
    Integrable (fun z ↦ Real.sqrt (f z)) π := by
  refine ((integrable_const (1 : ℝ)).add hf_int.norm).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
  filter_upwards [hf_nn] with z hz; rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg hz]; exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α] (π : Measure α)
    [IsProbabilityMeasure π] {f : α → ℝ} (hf_nn : ∀ᵐ z ∂π, 0 ≤ f z) (hf_int : Integrable f π) :
    ∫ z, Real.sqrt (f z) ∂π ≤ Real.sqrt (∫ z, f z ∂π) := by
  have hs := integrable_sqrt_of_nonneg hf_nn hf_int; set c := ∫ z, Real.sqrt (f z) ∂π
  have hq : 0 ≤ ∫ z, (f z - 2 * c * Real.sqrt (f z) + c ^ 2) ∂π := integral_nonneg_of_ae
    (hf_nn.mono fun z hz ↦ (sq_nonneg (Real.sqrt (f z) - c)).trans_eq (by
      rw [sub_sq, Real.sq_sqrt hz]; ring))
  have hl : ∫ z, (f z - 2 * c * Real.sqrt (f z) + c ^ 2) ∂π =
      (∫ z, f z ∂π) - 2 * c * c + c ^ 2 := by
    simpa [c, integral_const_mul, integral_const] using (integral_add
      (hf_int.sub (hs.const_mul (2 * c))) (integrable_const (c ^ 2))).trans (congrArg
      (· + ∫ _, c ^ 2 ∂π) (integral_sub hf_int (hs.const_mul (2 * c))))
  exact (Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith))

private lemma norm_pathSpaceExpectedDrift_sub_le {MPsi t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (hℓΦ_nn : 0 ≤ ℓΦ t) (hΦ_lip : ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
    ‖Φ t ξ₁ x₁ y₁ - Φ t ξ₂ x₂ y₂‖ ≤ ℓΦ t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) (hLipY :
    HasHausdorffLipschitz T Ξ Y LY) (μ_α μ_β : Measure (PathSpace T Ξ)) [IsProbabilityMeasure μ_α]
    (hw_fin : TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤) (x :
    EuclideanSpace ℝ (Fin n)) (hMPsi_nn : 0 ≤ MPsi) (hMPsi : ∀ γ : PathSpace T Ξ, ∀ y ∈ YBar,
    ‖secondStageOp R F t (extendPath hT γ) x y‖ ≤ MPsi) (hint_α : Integrable (fun γ ↦ Φ t
    (extendPath hT γ t) x (pathSpaceSol hT R F Y t γ x)) μ_α) (hint_β : Integrable (fun γ ↦ Φ t
    (extendPath hT γ t) x (pathSpaceSol hT R F Y t γ x)) μ_β) : ‖pathSpaceExpectedDrift hT μ_α R F Φ
    Y t x - pathSpaceExpectedDrift hT μ_β R F Φ Y t x‖ ≤ ℓΦ t * (1 + holderConstY ℓR ℓF mF MPsi
    LY t) * ((TauCeti.wassersteinEDist 1 μ_α μ_β).toReal + Real.sqrt (TauCeti.wassersteinEDist 1
    μ_α μ_β).toReal) := by
  set w := (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal
  set D := ℓΦ t * (1 + holderConstY ℓR ℓF mF MPsi LY t)
  have hε : ∀ ε > (0 : ℝ), ‖pathSpaceExpectedDrift hT μ_α R F Φ Y t x -
      pathSpaceExpectedDrift hT μ_β R F Φ Y t x‖ ≤ D * (w + ε + Real.sqrt (w + ε)) := fun ε hε ↦ by
    obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp (ENNReal.ofReal_toReal hw_fin ▸
      (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).mpr
        (lt_add_of_pos_right _ hε) : TauCeti.wassersteinEDist 1 μ_α μ_β < ENNReal.ofReal (w + ε))
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let sol (γ : PathSpace T Ξ) := pathSpaceSol hT R F Y t γ x
    let G (γ : PathSpace T Ξ) := Φ t (extendPath hT γ t) x (sol γ)
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist_pathSpace.aestronglyMeasurable] at hπ_lt
    simp only [eNorm_eq_self, edist_dist] at hπ_lt
    have hdist_int : Integrable (fun z : PathSpace T Ξ × PathSpace T Ξ ↦ dist z.1 z.2) π := by
      refine ⟨continuous_dist.aestronglyMeasurable, ?_⟩; simpa only [HasFiniteIntegral,
        Real.eNorm_eq_ofReal dist_nonneg] using hπ_lt.trans ENNReal.ofReal_lt_top
    have hdist_le : ∫ z, dist z.1 z.2 ∂π ≤ w + ε := by
      rw [← ofReal_integral_eq_lintegral_ofReal hdist_int (Eventually.of_forall fun _ ↦
        dist_nonneg)] at hπ_lt; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hπ_lt |>.le
    have hsqrt_int := integrable_sqrt_of_nonneg (Eventually.of_forall fun _ ↦ dist_nonneg) hdist_int
    have hsqrt_le := (integral_sqrt_le_sqrt_integral π (Eventually.of_forall fun _ ↦ dist_nonneg)
      hdist_int).trans (Real.sqrt_le_sqrt hdist_le)
    have hG₁ := hπ.integrable_comp_fst hint_α; have hG₂ := hπ.integrable_comp_snd hint_β
    have hpt (z : PathSpace T Ξ × PathSpace T Ξ) :
        ‖G z.1 - G z.2‖ ≤ D * (dist z.1 z.2 + Real.sqrt (dist z.1 z.2)) := by
      have hΦ := hΦ_lip (extendPath hT z.1 t) (extendPath_mem hT z.1 t) (extendPath hT z.2 t)
        (extendPath_mem hT z.2 t) x x (sol z.1) (sol z.2); rw [sub_self, norm_zero, add_zero] at hΦ
      have hsum : ‖extendPath hT z.1 t - extendPath hT z.2 t‖ + ‖sol z.1 - sol z.2‖ ≤ (1 +
          holderConstY ℓR ℓF mF MPsi LY t) * (dist z.1 z.2 + Real.sqrt (dist z.1 z.2)) := by
        have := norm_pathSpaceSol_sub_le hT ht hY hA1 hA2 hLipY x hMPsi_nn hMPsi z.1 z.2
        have := norm_extendPath_sub_le hT z.1 z.2 t; nlinarith [Real.sqrt_nonneg (dist z.1 z.2)]
      exact (hΦ.trans (mul_le_mul_of_nonneg_left hsum hℓΦ_nn)).trans_eq (by dsimp [D]; ring)
    rw [pathSpaceExpectedDrift_def, pathSpaceExpectedDrift_def, ← hπ.integral_comp_fst
      hint_α.aestronglyMeasurable, ← hπ.integral_comp_snd hint_β.aestronglyMeasurable,
      ← integral_sub hG₁ hG₂]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hG₁.sub hG₂).norm
      ((hdist_int.add hsqrt_int).const_mul D) hpt).trans ?_)
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((integral_add hdist_int
      hsqrt_int).trans_le (add_le_add hdist_le hsqrt_le)) (mul_nonneg hℓΦ_nn (add_nonneg
      zero_le_one (holderConstY_nonneg _ _ _ _ _ _)))
  have htend : Tendsto (fun ε : ℝ ↦ D * (w + ε + Real.sqrt (w + ε))) (𝓝[>] 0)
      (𝓝 (D * (w + Real.sqrt w))) := by
    simpa only [add_zero] using ((by fun_prop : Continuous fun ε : ℝ ↦
      D * (w + ε + Real.sqrt (w + ε))).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hε))

private lemma integrableOn_transferDriftModulus {MPsi : ℝ → ℝ} (hmF : 0 < mF) (hLY : 0 ≤ LY)
    (hℓΦ_int : IntegrableOn ℓΦ (Icc 0 T)) (hℓΦ_nn : ∀ t ∈ Icc 0 T, 0 ≤ ℓΦ t)
    (hD_int : IntegrableOn (fun s ↦ ℓΦ s * Real.sqrt (MPsi s)) (Icc 0 T))
    (hbeta : IntegrableOn (betaModulus ℓR ℓF ℓΦ mF) (Icc 0 T)) :
    IntegrableOn (transferDriftModulus ℓR ℓF ℓΦ mF MPsi LY) (Icc 0 T) := by
  refine (hℓΦ_int.add (hbeta.sup (hD_int.const_mul (Real.sqrt (2 * LY / mF))))).congr
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sup_apply]; rw [transferDriftModulus_def, mul_add, mul_one,
    holderConstY_def, mul_max_of_nonneg _ _ (hℓΦ_nn s hs), ← betaModulus_def]
  congr 2; rw [show 2 * MPsi s * LY / mF = (2 * LY / mF) * MPsi s by ring,
    Real.sqrt_mul (by positivity) (MPsi s)]; ring

/-- **Law-level transfer stability (`transfer_stability_laws`)**: path-law projected ODEs
satisfy `‖x_α t - x_β t‖ ≤ C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)` uniformly on `[0, T]`. -/
theorem transfer_stability_laws (hT : 0 ≤ T) (hX : IsAdmissibleStateSet X) {MPsi : ℝ → ℝ}
    (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (hℓΦ_int : IntegrableOn ℓΦ (Icc 0 T)) (hℓΦ_nn : ∀ t ∈ Icc 0 T,
    0 ≤ ℓΦ t) (hΦ_lip : ∀ t ∈ Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂, ‖Φ t ξ₁ x₁ y₁ -
    Φ t ξ₂ x₂ y₂‖ ≤ ℓΦ t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) (hLipY : HasHausdorffLipschitz
    T Ξ Y LY) (hMPsi_nn : ∀ t ∈ Icc 0 T, 0 ≤ MPsi t) (hMPsi : ∀ t ∈ Icc 0 T, ∀ γ : PathSpace T Ξ,
    ∀ x ∈ X, ∀ y ∈ YBar, ‖secondStageOp R F t (extendPath hT γ) x y‖ ≤ MPsi t) (hD_int :
    IntegrableOn (fun s ↦ ℓΦ s * Real.sqrt (MPsi s)) (Icc 0 T)) (hbeta : IntegrableOn (betaModulus
    ℓR ℓF ℓΦ mF) (Icc 0 T)) (μ_α μ_β : Measure (PathSpace T Ξ)) [IsProbabilityMeasure μ_α]
    (hw_fin : TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤) (hCara_α :
    ODE.IsCaratheodoryLipschitzOn (pathSpaceProjectedDrift hT μ_α X hX R F Φ Y) 0 T (fun s ↦ 2 +
    ℓΦ s * (1 + kappaY ℓR ℓF mF s))) (hint_α : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x ∈ X,
    Integrable (fun γ ↦ Φ s (extendPath hT γ s) x (pathSpaceSol hT R F Y s γ x)) μ_α) (hint_β :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x ∈ X, Integrable (fun γ ↦ Φ s (extendPath hT γ s) x
    (pathSpaceSol hT R F Y s γ x)) μ_β) {x0_α x0_β : EuclideanSpace ℝ (Fin n)} {x_α x_β : ℝ →
    EuclideanSpace ℝ (Fin n)} (hx_α : IsPathSpaceProjectedODESol hT μ_α X hX R F Φ Y x0_α x_α)
    (hx_β : IsPathSpaceProjectedODESol hT μ_β X hX R F Φ Y x0_β x_β) :
    let w := (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal
    let C_T := transferStabilityConst T ℓR ℓF ℓΦ mF MPsi LY
    (∀ t ∈ Icc 0 T, ‖x_α t - x_β t‖ ≤ C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)) ∧
      (⨆ t : Icc (0 : ℝ) T, ‖x_α t.1 - x_β t.1‖) ≤ C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w) := by
  intro w C_T; let H_α := pathSpaceProjectedDrift hT μ_α X hX R F Φ Y
  let H_β := pathSpaceProjectedDrift hT μ_β X hX R F Φ Y
  obtain ⟨hx_α_ac, _, hx0_α, _, hx_α_eq⟩ := isPathSpaceProjectedODESol_iff.mp hx_α
  obtain ⟨hx_β_ac, hx_β_mem, hx0_β, hx_β_int, hx_β_eq⟩ := isPathSpaceProjectedODESol_iff.mp hx_β
  have hD_int' := integrableOn_transferDriftModulus (hasAssumptionA2_iff.mp hA2).2.2.2.1
    (hasHausdorffLipschitz_iff.mp hLipY).1 hℓΦ_int hℓΦ_nn hD_int hbeta
  have hx_β_c : ContinuousOn x_β (Icc 0 T) := uIcc_of_le hT ▸ hx_β_ac.continuousOn
  have hgron := ODE.norm_sub_le_of_eq_add_intervalIntegral hCara_α (uIcc_of_le hT ▸
    hx_α_ac.continuousOn) hx_β_c hx_β_int (fun t ht ↦ hx0_α ▸ hx_α_eq t ht)
    (fun t ht ↦ hx0_β ▸ hx_β_eq t ht)
  have hae_drift : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖H_α s (x_β s) - H_β s (x_β s)‖ ≤
      transferDriftModulus ℓR ℓF ℓΦ mF MPsi LY s * (w + Real.sqrt w) := by
    filter_upwards [hint_α, hint_β, ae_restrict_mem measurableSet_Icc] with s hsα hsβ hs
    have hexp := norm_pathSpaceExpectedDrift_sub_le hT hs hY hA1 hA2 (hℓΦ_nn s hs) (hΦ_lip s hs)
      hLipY μ_α μ_β hw_fin (x_β s) (hMPsi_nn s hs) (fun γ y hy ↦ hMPsi s hs γ (x_β s)
      (hx_β_mem s hs) y hy) (hsα (x_β s) (hx_β_mem s hs)) (hsβ (x_β s) (hx_β_mem s hs))
    have hp := (GameTheory.lipschitzWith_one_hilbertProjection X hX.nonempty hX.isClosed.isComplete
      hX.convex).dist_le_mul (x_β s - pathSpaceExpectedDrift hT μ_α R F Φ Y s (x_β s))
      (x_β s - pathSpaceExpectedDrift hT μ_β R F Φ Y s (x_β s))
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_left] at hp
    rw [norm_sub_rev (pathSpaceExpectedDrift hT μ_β R F Φ Y s (x_β s))] at hp
    dsimp only [H_α, H_β]; rw [pathSpaceProjectedDrift_def, pathSpaceProjectedDrift_def,
      sub_sub_sub_cancel_right]
    exact hp.trans (by rwa [← transferDriftModulus_def] at hexp)
  have hdiff_int : IntegrableOn (fun s ↦ ‖H_α s (x_β s) - H_β s (x_β s)‖) (Icc 0 T) :=
    ((hCara_α.integrableOn_comp hx_β_c).sub hx_β_int).norm
  have hw_nn : 0 ≤ w + Real.sqrt w := add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hint_T := (intervalIntegral.integral_mono_ae_restrict hT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiff_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hD_int'.mul_const _)) hae_drift
    ).trans_eq (intervalIntegral.integral_mul_const _ _)
  have hpt : ∀ t ∈ Icc 0 T, ‖x_α t - x_β t‖ ≤ C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w) := by
    intro t ht; have hgr_t := hgron t ht; rw [hx0_α, hx0_β] at hgr_t
    have hint_le := (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiff_int)).trans hint_T
    have hexp_le := Real.exp_le_exp.mpr (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hCara_α.ae_nonneg)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hCara_α.integrableOn_bound))
    set M := max 1 (∫ s in (0 : ℝ)..T, transferDriftModulus ℓR ℓF ℓΦ mF MPsi LY s)
    have hM1 : ‖x0_α - x0_β‖ ≤ M * ‖x0_α - x0_β‖ :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left 1 _) (norm_nonneg _))
    have hsum : ‖x0_α - x0_β‖ + ∫ s in (0 : ℝ)..t, ‖H_α s (x_β s) - H_β s (x_β s)‖ ≤
        M * (‖x0_α - x0_β‖ + w + Real.sqrt w) := by
      linarith [hint_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hw_nn)]
    refine hgr_t.trans ((mul_le_mul hsum hexp_le (Real.exp_pos _).le (by positivity)).trans_eq ?_)
    dsimp only [C_T, M, H_α, H_β]; rw [transferStabilityConst_def]; ring
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, ⟨le_rfl, hT⟩⟩⟩; exact ⟨hpt, ciSup_le fun t ↦ hpt t.1 t.2⟩

private lemma pathSpace_env_properties {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} (hT : 0 ≤ T) (hX : IsAdmissibleStateSet X)
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} (hξ : IsProgressive ℱ ξ) (hξ_mem : ∀ t ∈ Icc 0 T,
    ∀ ω, ξ t.toNNReal ω ∈ Ξ) (hξ_cont : ∀ ω, Continuous (fun t : Icc (0 : ℝ) T ↦ ξ t.1.toNNReal
    ω)) (hY : IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (hA3 : HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ) (hGraph : MeasurableSet
    {p : (Icc (0 : ℝ) T × Ω) × EuclideanSpace ℝ (Fin m) | p.2 ∈ Y p.1.1.1 (ξ p.1.1.1.toNNReal
    p.1.2)}) (hbeta : IntegrableOn (betaModulus ℓR ℓF ℓΦ mF) (Icc 0 T)) (hLipY :
    HasHausdorffLipschitz T Ξ Y LY) : let μ := P.map (pathOfContinuous ξ hξ_cont hξ_mem)
    ODE.IsCaratheodoryLipschitzOn (pathSpaceProjectedDrift hT μ X hX R F Φ Y) 0 T (fun t ↦ 2 +
      ℓΦ t * (1 + kappaY ℓR ℓF mF t)) ∧ (∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x ∈ X, Integrable
      (fun γ ↦ Φ s (extendPath hT γ s) x (pathSpaceSol hT R F Y s γ x)) μ) ∧ ∀ {x0 x y},
      IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x y → IsPathSpaceProjectedODESol hT μ X hX R F Φ Y
      x0 x := by
  intro μ; let φ := pathOfContinuous ξ hξ_cont hξ_mem
  have hφ_m := measurable_pathOfContinuous hξ hξ_cont hξ_mem
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hφ_m.aemeasurable).mpr ‹_›
  refine ⟨?_, ?_, ?_⟩
  · have hC := isCaratheodoryLipschitzOn_projectedDrift P hT hX hGraph hξ hξ_mem hY hA1 hA2 hA3
      hbeta
    have heq (t) (ht : t ∈ Icc 0 T) (x) : projectedDrift P X hX R F Φ Y ξ t x =
        pathSpaceProjectedDrift hT μ X hX R F Φ Y t x := by
      rw [projectedDrift_def, pathSpaceProjectedDrift_def, expectedDrift_eq_pathSpaceExpectedDrift
        P hT hξ hξ_mem hξ_cont hY hA1 hA2 hA3 hLipY ht x]
    refine ⟨hC.le, hC.integrableOn_bound, hC.ae_nonneg, fun x ↦ (hC.aestronglyMeasurable x).congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ heq t ht x),
      hC.integrableOn_zero.congr (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ heq t ht
      0), ?_⟩
    filter_upwards [hC.ae_lipschitz, ae_restrict_mem measurableSet_Icc] with t hl ht x₁ x₂
    rw [← heq t ht x₁, ← heq t ht x₂]; exact hl x₁ x₂
  · obtain ⟨x₀, _⟩ := hX.nonempty; obtain ⟨hΦ_c, _, hℓΦ_nn, hΦ_l, _, _, _⟩ :=
      hasAssumptionA3_iff.mp hA3
    filter_upwards [ae_integrable_feedback P hGraph hξ hξ_mem hY hA1 hA2 hA3 x₀,
      ae_restrict_mem measurableSet_Icc] with s hs_int hs x _
    have hG₀ : Integrable (fun γ : PathSpace T Ξ ↦ Φ s (extendPath hT γ s) x₀
        (pathSpaceSol hT R F Y s γ x₀)) μ := by
      rw [integrable_map_measure (continuous_pathSpace_feedback hT hs hY hA1 hA2 hΦ_c hLipY
        x₀).aestronglyMeasurable hφ_m.aemeasurable]
      exact hs_int.congr (Eventually.of_forall fun ω ↦ by
        dsimp only [comp_def]; rw [pathSpaceSol_pathOfContinuous hT hs hξ hξ_mem hξ_cont hY hA1 hA2
          ω x₀, extendPath_apply_of_mem hT (φ ω) hs, pathOfContinuous_apply])
    refine (hG₀.norm.add (integrable_const (ℓΦ s * (1 + kappaY ℓR ℓF mF s) * ‖x - x₀‖))).mono'
      (continuous_pathSpace_feedback hT hs hY hA1 hA2 hΦ_c hLipY x).aestronglyMeasurable
      (Eventually.of_forall fun γ ↦ ?_)
    have hΦ_d := hΦ_l s hs _ (extendPath_mem hT γ s) _ (extendPath_mem hT γ s) x x₀
      (pathSpaceSol hT R F Y s γ x) (pathSpaceSol hT R F Y s γ x₀)
    rw [sub_self, norm_zero, zero_add] at hΦ_d
    refine (norm_add_le _ _).trans_eq' (by simp only [add_sub_cancel]) |>.trans (add_le_add_right
      ((hΦ_d.trans (mul_le_mul_of_nonneg_left (add_le_add_right (norm_secondStageSol_sub_le hs
        (measurable_extendPath hT γ) (fun u _ ↦ extendPath_mem hT γ u) hY hA1 hA2 x x₀) _)
        (hℓΦ_nn s hs))).trans_eq (by ring)) _)
  · intro x0 x y hsol
    obtain ⟨hx_ac, hx_mem, hx0, _, hrhs_int, hx_eq, hy_vi⟩ := isClosedLoopDSVISol_iff.mp hsol
    have heq (s) (hs : s ∈ Icc 0 T) : GameTheory.hilbertProjection X hX.nonempty
        hX.isClosed.isComplete hX.convex (x s - ∫ ω, Φ s (ξ s.toNNReal ω) (x s) (y s (historyPath
        ξ s ω)) ∂P) - x s = pathSpaceProjectedDrift hT μ X hX R F Φ Y s (x s) := by
      rw [pathSpaceProjectedDrift_def, ← expectedDrift_eq_pathSpaceExpectedDrift P hT hξ hξ_mem
        hξ_cont hY hA1 hA2 hA3 hLipY hs (x s), expectedDrift_def, integral_congr_ae
        ((hy_vi s hs).mono fun ω hω ↦ congrArg (Φ s (ξ s.toNNReal ω) (x s))
          ((isSecondStageVISol_iff_eq_secondStageSol hs (measurable_historyPath hξ s ω) (fun u hu ↦
            (historyPath_apply_of_le ξ hu.2 ω).symm ▸ hξ_mem u ⟨hu.1, hu.2.trans hs.2⟩ ω) hY hA1
            hA2).mp hω))]
    refine isPathSpaceProjectedODESol_iff.mpr ⟨hx_ac, hx_mem, hx0, hrhs_int.congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ heq s hs), fun t ht ↦ ?_⟩
    rw [hx_eq t ht]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦
      heq s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩

/-- Under closed-loop well-posedness hypotheses, `HasHausdorffLipschitz`, finite `W₁` path-law
distance, uniform bound `MPsi`, and $L^1([0, T])$ integrability of
$s \mapsto \ell_\Phi(s)\sqrt{M_\Psi(s)}$, both closed-loop DSVIs admit unique solutions with uniform
bound `C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)`. -/
theorem thm_transfer_stability_x {Ω_α Ω_β : Type*} [mΩ_α : MeasurableSpace Ω_α] [mΩ_β :
    MeasurableSpace Ω_β] (P_α : Measure Ω_α) (P_β : Measure Ω_β) [IsProbabilityMeasure P_α]
    [IsProbabilityMeasure P_β] {ℱ_α : Filtration ℝ≥0 mΩ_α} {ℱ_β : Filtration ℝ≥0 mΩ_β} (hT : 0 ≤ T)
    (hX : IsAdmissibleStateSet X) {ξ_α : ℝ≥0 → Ω_α → EuclideanSpace ℝ (Fin ℓ)} {ξ_β : ℝ≥0 → Ω_β →
    EuclideanSpace ℝ (Fin ℓ)} (hξ_α : IsProgressive ℱ_α ξ_α) (hξ_mem_α : ∀ t ∈ Icc 0 T, ∀ ω, ξ_α
    t.toNNReal ω ∈ Ξ) (hξ_cont_α : ∀ ω, Continuous (fun t : Icc (0 : ℝ) T ↦ ξ_α t.1.toNNReal ω))
    (hξ_β : IsProgressive ℱ_β ξ_β) (hξ_mem_β : ∀ t ∈ Icc 0 T, ∀ ω, ξ_β t.toNNReal ω ∈ Ξ)
    (hξ_cont_β : ∀ ω, Continuous (fun t : Icc (0 : ℝ) T ↦ ξ_β t.1.toNNReal ω)) (hY :
    IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (hA3_α : HasAssumptionA3 P_α T Ξ Φ ℓΦ bΦ ξ_α) (hA3_β :
    HasAssumptionA3 P_β T Ξ Φ ℓΦ bΦ ξ_β) (hGraph_α : MeasurableSet {p : (Icc (0 : ℝ) T × Ω_α) ×
    EuclideanSpace ℝ (Fin m) | p.2 ∈ Y p.1.1.1 (ξ_α p.1.1.1.toNNReal p.1.2)}) (hGraph_β :
    MeasurableSet {p : (Icc (0 : ℝ) T × Ω_β) × EuclideanSpace ℝ (Fin m) | p.2 ∈ Y p.1.1.1 (ξ_β
    p.1.1.1.toNNReal p.1.2)}) (hbeta : IntegrableOn (betaModulus ℓR ℓF ℓΦ mF) (Icc 0 T)) (hLipY :
    HasHausdorffLipschitz T Ξ Y LY) {MPsi : ℝ → ℝ} (hMPsi_nn : ∀ t ∈ Icc 0 T, 0 ≤ MPsi t) (hMPsi :
    ∀ t ∈ Icc 0 T, ∀ γ : PathSpace T Ξ, ∀ x ∈ X, ∀ y ∈ YBar, ‖secondStageOp R F t (extendPath hT γ)
    x y‖ ≤ MPsi t) (hD_int : IntegrableOn (fun s ↦ ℓΦ s * Real.sqrt (MPsi s)) (Icc 0 T))
    {x0_α x0_β : EuclideanSpace ℝ (Fin n)} (hx0_α : x0_α ∈ X) (hx0_β : x0_β ∈ X) (hw_fin :
    TauCeti.wassersteinEDist 1 (P_α.map (pathOfContinuous ξ_α hξ_cont_α hξ_mem_α)) (P_β.map
    (pathOfContinuous ξ_β hξ_cont_β hξ_mem_β)) ≠ ⊤) :
    let μ_α := P_α.map (pathOfContinuous ξ_α hξ_cont_α hξ_mem_α)
    let μ_β := P_β.map (pathOfContinuous ξ_β hξ_cont_β hξ_mem_β)
    let w := (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal
    let C_T := transferStabilityConst T ℓR ℓF ℓΦ mF MPsi LY
    ((∃ x_α, IsClosedLoopDSVISol P_α T X hX R F Φ Y ξ_α x0_α x_α (fun t γ ↦ secondStageSol R F Y t
    γ (x_α t))) ∧ ∀ ⦃x₁ x₂ y₁ y₂⦄, IsClosedLoopDSVISol P_α T X hX R F Φ Y ξ_α x0_α x₁ y₁ →
    IsClosedLoopDSVISol P_α T X hX R F Φ Y ξ_α x0_α x₂ y₂ → EqOn x₁ x₂ (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    ∀ᵐ ω ∂P_α, y₁ t (historyPath ξ_α t ω) = secondStageSol R F Y t (historyPath ξ_α t ω) (x₁ t) ∧
    y₂ t (historyPath ξ_α t ω) = secondStageSol R F Y t (historyPath ξ_α t ω) (x₂ t)) ∧ ((∃ x_β,
    IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x_β (fun t γ ↦ secondStageSol R F Y t γ (x_β
    t))) ∧ ∀ ⦃x₁ x₂ y₁ y₂⦄, IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x₁ y₁ →
    IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x₂ y₂ → EqOn x₁ x₂ (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    ∀ᵐ ω ∂P_β, y₁ t (historyPath ξ_β t ω) = secondStageSol R F Y t (historyPath ξ_β t ω) (x₁ t) ∧
    y₂ t (historyPath ξ_β t ω) = secondStageSol R F Y t (historyPath ξ_β t ω) (x₂ t)) ∧
    (∀ ⦃x_α x_β y_α y_β⦄, IsClosedLoopDSVISol P_α T X hX R F Φ Y ξ_α x0_α x_α y_α →
    IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x_β y_β → (∀ t ∈ Icc 0 T, ‖x_α t - x_β t‖ ≤
    C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)) ∧ (⨆ t : Icc (0 : ℝ) T, ‖x_α t.1 - x_β t.1‖) ≤
    C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)) := by
  intro μ_α μ_β w C_T
  refine ⟨exists_unique_isClosedLoopDSVISol P_α hT hX hξ_α hξ_mem_α hY hA1 hA2 hA3_α hGraph_α
    hbeta hx0_α, exists_unique_isClosedLoopDSVISol P_β hT hX hξ_β hξ_mem_β hY hA1 hA2 hA3_β
    hGraph_β hbeta hx0_β, fun {x_α x_β y_α y_β} hsol_α hsol_β ↦ ?_⟩
  have hμ_α : IsProbabilityMeasure μ_α := (Measure.isProbabilityMeasure_map_iff
    (measurable_pathOfContinuous hξ_α hξ_cont_α hξ_mem_α).aemeasurable).mpr ‹_›
  obtain ⟨_, hℓΦ_int, hℓΦ_nn, hΦ_lip, _, _, _⟩ := hasAssumptionA3_iff.mp hA3_α
  obtain ⟨hCara_α, hint_α, hode_α⟩ := pathSpace_env_properties P_α hT hX hξ_α hξ_mem_α hξ_cont_α
    hY hA1 hA2 hA3_α hGraph_α hbeta hLipY
  obtain ⟨_, hint_β, hode_β⟩ := pathSpace_env_properties P_β hT hX hξ_β hξ_mem_β hξ_cont_β hY hA1
    hA2 hA3_β hGraph_β hbeta hLipY
  exact transfer_stability_laws hT hX hY hA1 hA2 hℓΦ_int hℓΦ_nn hΦ_lip hLipY hMPsi_nn hMPsi hD_int
    hbeta μ_α μ_β hw_fin hCara_α hint_α hint_β (hode_α hsol_α) (hode_β hsol_β)

private lemma wassersteinEDist_ne_top_of_isCompact {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (hΞ_comp : IsCompact Ξ) (μ_α μ_β : Measure (PathSpace T Ξ)) [IsProbabilityMeasure μ_α]
    [IsProbabilityMeasure μ_β] : TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hΞ_comp.isBounded.exists_norm_le
  let B := max R 0
  have hdist_le : ∀ γ₁ γ₂ : PathSpace T Ξ, dist γ₁ γ₂ ≤ 2 * B := fun γ₁ γ₂ ↦ by
    rw [PathSpace.dist_eq, ContinuousMap.dist_le (by positivity)]; intro t; rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [(hR _ (γ₁.2 t)).trans (le_max_left R 0), (hR _ (γ₂.2 t)).trans (le_max_left R 0)])
  let π := μ_α.prod μ_β
  have h1 : TauCeti.wassersteinEDist 1 μ_α μ_β ≤
      eLpNorm (fun z : PathSpace T Ξ × PathSpace T Ξ ↦ edist z.1 z.2) 1 π :=
    TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ_α μ_β) 1
  have h2 : eLpNorm (fun z : PathSpace T Ξ × PathSpace T Ξ ↦ edist z.1 z.2) 1 π =
      ∫⁻ z, edist z.1 z.2 ∂π := by
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist_pathSpace.aestronglyMeasurable]
    simp only [eNorm_eq_self]
  have h3 : (∫⁻ z, edist z.1 z.2 ∂π) ≤ ENNReal.ofReal (2 * B) :=
    (lintegral_mono fun z ↦ (edist_dist z.1 z.2).symm ▸
      ENNReal.ofReal_le_ofReal (hdist_le z.1 z.2)).trans (by simp [π])
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1.trans (h2 ▸ h3))

/-- Compact-domain transfer-stability theorem: when `X` and `Ξ` are compact, `MPsi`,
$L^1([0, T])$ integrability of $s \mapsto \ell_\Phi(s)\sqrt{M_\Psi(s)}$, and finiteness of
`TauCeti.wassersteinEDist 1 μ_α μ_β` all follow from `HasAssumptionA1`–`HasAssumptionA3` and
compactness. -/
theorem thm_transfer_stability_x_of_isCompact {Ω_α Ω_β : Type*} [mΩ_α : MeasurableSpace Ω_α]
    [mΩ_β : MeasurableSpace Ω_β] (P_α : Measure Ω_α) (P_β : Measure Ω_β)
    [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_β] {ℱ_α : Filtration ℝ≥0 mΩ_α} {ℱ_β :
    Filtration ℝ≥0 mΩ_β} (hT : 0 ≤ T) (hX : IsAdmissibleStateSet X) (hX_comp : IsCompact X)
    (hΞ_comp : IsCompact Ξ) {ξ_α : ℝ≥0 → Ω_α → EuclideanSpace ℝ (Fin ℓ)} {ξ_β : ℝ≥0 → Ω_β →
    EuclideanSpace ℝ (Fin ℓ)} (hξ_α : IsProgressive ℱ_α ξ_α) (hξ_mem_α : ∀ t ∈ Icc 0 T, ∀ ω, ξ_α
    t.toNNReal ω ∈ Ξ) (hξ_cont_α : ∀ ω, Continuous (fun t : Icc (0 : ℝ) T ↦ ξ_α t.1.toNNReal ω))
    (hξ_β : IsProgressive ℱ_β ξ_β) (hξ_mem_β : ∀ t ∈ Icc 0 T, ∀ ω, ξ_β t.toNNReal ω ∈ Ξ)
    (hξ_cont_β : ∀ ω, Continuous (fun t : Icc (0 : ℝ) T ↦ ξ_β t.1.toNNReal ω)) (hY :
    IsAdmissibleResponseSet T Ξ Y YBar) (hA1 : HasAssumptionA1 T Ξ YBar R ℓR) (hA2 :
    HasAssumptionA2 T Ξ F ℓF mF) (hA3_α : HasAssumptionA3 P_α T Ξ Φ ℓΦ bΦ ξ_α) (hA3_β :
    HasAssumptionA3 P_β T Ξ Φ ℓΦ bΦ ξ_β) (hGraph_α : MeasurableSet {p : (Icc (0 : ℝ) T × Ω_α) ×
    EuclideanSpace ℝ (Fin m) | p.2 ∈ Y p.1.1.1 (ξ_α p.1.1.1.toNNReal p.1.2)}) (hGraph_β :
    MeasurableSet {p : (Icc (0 : ℝ) T × Ω_β) × EuclideanSpace ℝ (Fin m) | p.2 ∈ Y p.1.1.1 (ξ_β
    p.1.1.1.toNNReal p.1.2)}) (hbeta : IntegrableOn (betaModulus ℓR ℓF ℓΦ mF) (Icc 0 T)) (hLipY :
    HasHausdorffLipschitz T Ξ Y LY) {x0_α x0_β : EuclideanSpace ℝ (Fin n)} (hx0_α : x0_α ∈ X)
    (hx0_β : x0_β ∈ X) :
    let μ_α := P_α.map (pathOfContinuous ξ_α hξ_cont_α hξ_mem_α)
    let μ_β := P_β.map (pathOfContinuous ξ_β hξ_cont_β hξ_mem_β)
    let w := (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal
    ∃ C_T > 0, ((∃ x_α, IsClosedLoopDSVISol P_α T X hX R F Φ Y ξ_α x0_α x_α (fun t γ ↦
    secondStageSol R F Y t γ (x_α t))) ∧ ∀ ⦃x₁ x₂ y₁ y₂⦄, IsClosedLoopDSVISol P_α T X hX R F Φ Y
    ξ_α x0_α x₁ y₁ → IsClosedLoopDSVISol P_α T X hX R F Φ Y ξ_α x0_α x₂ y₂ → EqOn x₁ x₂ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P_α, y₁ t (historyPath ξ_α t ω) = secondStageSol R F Y t (historyPath ξ_α
    t ω) (x₁ t) ∧ y₂ t (historyPath ξ_α t ω) = secondStageSol R F Y t (historyPath ξ_α t ω) (x₂ t))
    ∧ ((∃ x_β, IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x_β (fun t γ ↦ secondStageSol R F Y
    t γ (x_β t))) ∧ ∀ ⦃x₁ x₂ y₁ y₂⦄, IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x₁ y₁ →
    IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x₂ y₂ → EqOn x₁ x₂ (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    ∀ᵐ ω ∂P_β, y₁ t (historyPath ξ_β t ω) = secondStageSol R F Y t (historyPath ξ_β t ω) (x₁ t) ∧
    y₂ t (historyPath ξ_β t ω) = secondStageSol R F Y t (historyPath ξ_β t ω) (x₂ t)) ∧
    (∀ ⦃x_α x_β y_α y_β⦄, IsClosedLoopDSVISol P_α T X hX R F Φ Y ξ_α x0_α x_α y_α →
    IsClosedLoopDSVISol P_β T X hX R F Φ Y ξ_β x0_β x_β y_β → (∀ t ∈ Icc 0 T, ‖x_α t - x_β t‖ ≤
    C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)) ∧ (⨆ t : Icc (0 : ℝ) T, ‖x_α t.1 - x_β t.1‖) ≤
    C_T * (‖x0_α - x0_β‖ + w + Real.sqrt w)) := by
  have hφ_α := measurable_pathOfContinuous hξ_α hξ_cont_α hξ_mem_α
  have hφ_β := measurable_pathOfContinuous hξ_β hξ_cont_β hξ_mem_β
  have : IsProbabilityMeasure (P_α.map (pathOfContinuous ξ_α hξ_cont_α hξ_mem_α)) :=
    (Measure.isProbabilityMeasure_map_iff hφ_α.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (P_β.map (pathOfContinuous ξ_β hξ_cont_β hξ_mem_β)) :=
    (Measure.isProbabilityMeasure_map_iff hφ_β.aemeasurable).mpr ‹_›
  obtain ⟨MPsi, hMPsi_nn, hMPsi⟩ := exists_bound_secondStageOp_of_isCompact hT hX_comp hΞ_comp hY
    hA1 hA2
  exact ⟨transferStabilityConst T ℓR ℓF ℓΦ mF (fun _ ↦ MPsi) LY, transferStabilityConst_pos T ℓR
    ℓF ℓΦ mF (fun _ ↦ MPsi) LY, thm_transfer_stability_x P_α P_β hT hX hξ_α hξ_mem_α hξ_cont_α hξ_β
    hξ_mem_β hξ_cont_β hY hA1 hA2 hA3_α hA3_β hGraph_α hGraph_β hbeta hLipY (fun _ _ ↦ hMPsi_nn)
    hMPsi ((hasAssumptionA3_iff.mp hA3_α).2.1.mul_const (Real.sqrt MPsi)) hx0_α hx0_β
    (wassersteinEDist_ne_top_of_isCompact hΞ_comp _ _)⟩
end TransferStability
end Papers.arxiv_2608_06923
