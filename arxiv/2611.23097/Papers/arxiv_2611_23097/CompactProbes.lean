module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Compact-Space Geometric Fractional Chromatic Number Probes

Formalization of the compact-space geometric fractional chromatic number (GFCN) probe framework
from `main.tex` (`\label{sec:compact}`, `arXiv:2611.23097v1`),
together with finite probe linear programming bounds and decision-tree (`PolyTree`) dual
certificate soundness.

## Main declarations

- **Normalized Haar measure & ambient orbit pushforward**: `haarProbMeasure`,
  `orbitMap_map_haarProbMeasure`.
- **Forbidden configuration families & independence density**: `IsFamilyIndependent`,
  `IsGroupInvariantFamily`, `compactIndepDensity`, `compactIndepDensity_nonneg`,
  `compactIndepDensity_le_one`, `le_compactIndepDensity`,
  `compactIndepDensity_eq_nullMeasurable`, `exists_isCompact_subset_independent_measureReal_gt`.
- **Observation distributions & compact probe LP**: `exactObsEvent`, `gammaObs`, `hitEvent`,
  `piHit`, `admissibleSubsets`, `gammaAgg`, `piHit_eq_gammaAgg`,
  `gammaObs_eq_zero_of_not_independent`, `piHit_eq_of_congruent`, `piHit_singleton_eq_measure`,
  `IsProbeFeasible`, `probeLPVal`, `probeLPVal_eq_of_mem`, `compactIndepDensity_le_probeLPVal`.
- **Abstract finite probe LP & `PolyTree` dual certificates**: `IsAbstractProbeFeasible`,
  `finiteProbeLPVal`, `DualCongruenceRow`, `PolyTree`, `PolyTree.addConst`, `PolyTree.add`,
  `PolyTree.eval`, `PolyTree.ofSubset`, `PolyTree.ofDualRows`, `AvoidsListConfigs`,
  `stepTrisAt`, `checkTreeAt`, `checkTreeAt_node`, `PolyTree.eval_le_of_checkTreeAt`,
  `IsAbstractProbeFeasible.gammaAgg_le_of_scoreBound`,
  `finiteProbeLPVal_le_of_polyTree`, `probeLPVal_le_of_polyTree`,
  `finiteProbeLPVal_le_of_dualRows`, `probeLPVal_le_of_dualRows`.

## Source correspondence

- Section 3 (`\label{sec:compact}`):
  - Ambient measure lemma (`\label{lem:ambient-measure}`): `orbitMap_map_haarProbMeasure`.
  - Forbidden family independence & independence density $m_{\mathcal{P}}(S)$:
    `IsFamilyIndependent`, `IsGroupInvariantFamily`, `compactIndepDensity`.
  - Observation events & aggregate identity (`\label{eq:aggregate-compact}`):
    `exactObsEvent`, `gammaObs`, `hitEvent`, `piHit`, `admissibleSubsets`, `gammaAgg`,
    `piHit_eq_gammaAgg`.
  - Feasibility properties of $\gamma_{A,X}$: `gammaObs_eq_zero_of_not_independent`,
    `piHit_eq_of_congruent`, `piHit_singleton_eq_measure`, `gammaObs_isProbeFeasible`.
  - Probe LP $\Gamma_{\mathcal{P}}(X)$ & base-point invariance:
    `IsProbeFeasible`, `probeLPVal`, `probeLPVal_eq_of_mem`.
  - Compact probe bound (`\label{thm:compact-probe-bound}`):
    `compactIndepDensity_le_probeLPVal`.
  - Remark on $\delta$-measurable sets & compact approximation:
    `compactIndepDensity_eq_nullMeasurable`, `exists_isCompact_subset_independent_measureReal_gt`.
- Dual LP verification (`PolyTree` & `DualCongruenceRow`): `PolyTree.eval_le_of_checkTreeAt`,
  `finiteProbeLPVal_le_of_polyTree`, `probeLPVal_le_of_polyTree`,
  `finiteProbeLPVal_le_of_dualRows`, `probeLPVal_le_of_dualRows`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23097

namespace MeasureTheory

open Filter Set TopologicalSpace _root_.MeasureTheory

/-! ### 1. Normalized Haar Measure and Ambient Measure Lemma -/

section HaarMeasure

variable (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- Normalized Haar probability measure on a compact topological group `G`. -/
noncomputable def haarProbMeasure : Measure G :=
  Measure.haarMeasure (⊤ : PositiveCompacts G)

/-- Definitional formula for `haarProbMeasure`. -/
theorem haarProbMeasure_def :
    haarProbMeasure G = Measure.haarMeasure (⊤ : PositiveCompacts G) := rfl

instance instIsHaarMeasureHaarProbMeasure : Measure.IsHaarMeasure (haarProbMeasure G) := by
  rw [haarProbMeasure_def]
  infer_instance

instance instIsMulLeftInvariantHaarProbMeasure :
    Measure.IsMulLeftInvariant (haarProbMeasure G) := by
  rw [haarProbMeasure_def]
  infer_instance

instance instIsProbabilityMeasureHaarProbMeasure :
    IsProbabilityMeasure (haarProbMeasure G) := by
  constructor
  rw [haarProbMeasure_def]
  simpa using Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))

instance instIsMulRightInvariantHaarProbMeasure :
    Measure.IsMulRightInvariant (haarProbMeasure G) where
  map_mul_right_eq_self g :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure
      ((haarProbMeasure G).map (· * g)) (haarProbMeasure G)

end HaarMeasure

section AmbientMeasure

variable {S G : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G S] [ContinuousSMul G S]
  [MulAction.IsPretransitive G S]

/-- For a continuous transitive action of a compact group `G` on a compact metric space `S`
preserving a Borel probability measure `δ`, pushing forward the normalized Haar measure
`haarProbMeasure G` along the orbit map `g ↦ g • x` yields `δ`. -/
theorem orbitMap_map_haarProbMeasure (x : S) (δ : Measure S) [IsProbabilityMeasure δ]
    (hδ : ∀ g : G, MeasurePreserving (g • ·) δ δ) :
    Measure.map (fun g : G ↦ g • x) (haarProbMeasure G) = δ := by
  have hcont_orb : Continuous (fun g : G ↦ g • x) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fC : C(S, ℝ) := f.toContinuousMap
  change ∫ y, fC y ∂(Measure.map (fun g : G ↦ g • x) (haarProbMeasure G)) =
    ∫ y, fC y ∂δ
  rw [integral_map hcont_orb.aemeasurable fC.continuous.aestronglyMeasurable]
  let Φ : G → C(S, ℝ) :=
    fun g ↦ ⟨fun y ↦ fC (g • y), fC.continuous.comp (continuous_const_smul g)⟩
  have hΦ_cont : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Φ ?_
    exact fC.continuous.comp continuous_smul
  have hΦ_int : Integrable Φ (haarProbMeasure G) := by
    refine Integrable.of_bound hΦ_cont.aestronglyMeasurable ‖fC‖ ?_
    refine Filter.Eventually.of_forall fun g ↦ ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg fC)]
    intro y
    exact ContinuousMap.norm_coe_le_norm fC (g • y)
  let I_lin : C(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ ∫ y, h y ∂δ
      map_add' := fun h₁ h₂ ↦
        integral_add
          (h₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (h₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c h ↦ by
        change ∫ y, c * h y ∂δ = c * ∫ y, h y ∂δ
        exact integral_const_mul c h }
  let I : C(S, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous I_lin 1 fun h ↦ by
    simp only [I_lin, LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
    calc |∫ y, h y ∂δ|
        ≤ ∫ y, |h y| ∂δ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, ‖h‖ ∂δ := by
          refine integral_mono ?_ (integrable_const _)
            (fun y ↦ ContinuousMap.norm_coe_le_norm h y)
          exact h.continuous.abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      _ = ‖h‖ := by simp [measureReal_def]
  have h_comm : I (∫ g, Φ g ∂(haarProbMeasure G)) = ∫ g, I (Φ g) ∂(haarProbMeasure G) :=
    (I.integral_comp_comm hΦ_int).symm
  have h_rhs : ∫ g, I (Φ g) ∂(haarProbMeasure G) = ∫ y, fC y ∂δ := by
    have h_const : ∀ g : G, I (Φ g) = ∫ y, fC y ∂δ := fun g ↦ by
      change ∫ y, fC (g • y) ∂δ = ∫ y, fC y ∂δ
      rw [← integral_map (continuous_const_smul g).aemeasurable
        fC.continuous.aestronglyMeasurable, (hδ g).map_eq]
    simp_rw [h_const, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  have h_lhs :
      I (∫ g, Φ g ∂(haarProbMeasure G)) = ∫ g, fC (g • x) ∂(haarProbMeasure G) := by
    change ∫ y, (∫ g, Φ g ∂(haarProbMeasure G)) y ∂δ =
      ∫ g, fC (g • x) ∂(haarProbMeasure G)
    have h_ev : ∀ y : S,
        (∫ g, Φ g ∂(haarProbMeasure G)) y = ∫ g, fC (g • x) ∂(haarProbMeasure G) := by
      intro y
      have h_ev_comm := ((ContinuousMap.evalCLM ℝ y).integral_comp_comm hΦ_int).symm
      change (∫ g, Φ g ∂(haarProbMeasure G)) y =
        ∫ g, fC (g • y) ∂(haarProbMeasure G) at h_ev_comm
      rw [h_ev_comm]
      obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x y
      have h_smul : (fun g : G ↦ fC (g • (h • x))) = fun g : G ↦ fC ((g * h) • x) := by
        ext g
        rw [mul_smul]
      rw [h_smul]
      exact integral_mul_right_eq_self (μ := haarProbMeasure G) (fun g ↦ fC (g • x)) h
    simp_rw [h_ev, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  rw [← h_lhs, h_comm, h_rhs]

end AmbientMeasure

/-! ### 2. Forbidden Configuration Families and Independence Density -/

section IndependenceDensity

/-- A set `A : Set S` is `F`-independent if it contains no forbidden configuration `P ∈ F`. -/
def IsFamilyIndependent {S : Type*} (F : Set (Finset S)) (A : Set S) : Prop :=
  ∀ P ∈ F, ¬ (P : Set S) ⊆ A

/-- Definitional characterization of `IsFamilyIndependent`. -/
theorem isFamilyIndependent_def {S : Type*} (F : Set (Finset S)) (A : Set S) :
    IsFamilyIndependent F A ↔ ∀ P ∈ F, ¬ (P : Set S) ⊆ A := Iff.rfl

@[simp, grind =]
theorem isFamilyIndependent_iff {S : Type*} (F : Set (Finset S)) (A : Set S) :
    IsFamilyIndependent F A ↔ ∀ P ∈ F, ¬ (P : Set S) ⊆ A := Iff.rfl

/-- Independence with respect to `F` is downward-closed under set inclusion. -/
theorem IsFamilyIndependent.mono {S : Type*} {F : Set (Finset S)} {A B : Set S}
    (hB : IsFamilyIndependent F B) (hAB : A ⊆ B) : IsFamilyIndependent F A :=
  fun P hP hPA ↦ hB P hP (hPA.trans hAB)

/-- The empty set is `F`-independent provided every member of `F` is nonempty. -/
theorem isFamilyIndependent_empty {S : Type*} {F : Set (Finset S)}
    (hF_ne : ∀ P ∈ F, P.Nonempty) : IsFamilyIndependent F ∅ := by
  intro P hP hP_sub
  obtain ⟨x, hx⟩ := hF_ne P hP
  exact hP_sub hx

/-- A family `F` of finite subsets of `S` is `G`-invariant if the image of every member under
any `g : G` belongs to `F`. -/
def IsGroupInvariantFamily (G : Type*) {S : Type*} [SMul G S] (F : Set (Finset S)) : Prop :=
  ∀ g : G, ∀ P ∈ F, ∃ Q ∈ F, (Q : Set S) = (g • ·) '' (P : Set S)

/-- Definitional characterization of `IsGroupInvariantFamily`. -/
theorem isGroupInvariantFamily_def (G : Type*) {S : Type*} [SMul G S] (F : Set (Finset S)) :
    IsGroupInvariantFamily G F ↔
      ∀ g : G, ∀ P ∈ F, ∃ Q ∈ F, (Q : Set S) = (g • ·) '' (P : Set S) := Iff.rfl

@[simp, grind =]
theorem isGroupInvariantFamily_iff (G : Type*) {S : Type*} [SMul G S] (F : Set (Finset S)) :
    IsGroupInvariantFamily G F ↔
      ∀ g : G, ∀ P ∈ F, ∃ Q ∈ F, (Q : Set S) = (g • ·) '' (P : Set S) := Iff.rfl

/-- Equivalence between `IsGroupInvariantFamily` and `Finset.image` closure when `DecidableEq S`
is available. -/
theorem isGroupInvariantFamily_iff_image (G : Type*) {S : Type*} [SMul G S] [DecidableEq S]
    (F : Set (Finset S)) :
    IsGroupInvariantFamily G F ↔ ∀ g : G, ∀ P ∈ F, P.image (g • ·) ∈ F := by
  constructor
  · intro h g P hP
    obtain ⟨Q, hQ, hQ_eq⟩ := h g P hP
    have hPQ : Q = P.image (g • ·) := by
      rw [← Finset.coe_inj, Finset.coe_image, hQ_eq]
    rwa [← hPQ]
  · intro h g P hP
    exact ⟨P.image (g • ·), h g P hP, by simp [Finset.coe_image]⟩

/-- Preimages of an `F`-independent set under a `G`-invariant family remain `F`-independent. -/
theorem IsFamilyIndependent.preimage_smul {G S : Type*} [SMul G S] {F : Set (Finset S)}
    (hF : IsGroupInvariantFamily G F) {A : Set S} (hA : IsFamilyIndependent F A) (g : G) :
    IsFamilyIndependent F ((g • ·) ⁻¹' A) := by
  intro P hP hsub
  obtain ⟨Q, hQ, hQ_eq⟩ := hF g P hP
  apply hA Q hQ
  rw [hQ_eq]
  rintro _ ⟨x, hx, rfl⟩
  exact hsub hx

/-- Independence density $m_{\mathcal{P}}(S)$ with respect to a measure `δ`: the supremum of
`δ.real A` over measurable `F`-independent sets `A`. -/
noncomputable def compactIndepDensity {S : Type*} [MeasurableSpace S]
    (F : Set (Finset S)) (δ : Measure S) : ℝ :=
  sSup {δ.real A | (A : Set S) (_ : MeasurableSet A) (_ : IsFamilyIndependent F A)}

/-- Definitional formula for `compactIndepDensity`. -/
theorem compactIndepDensity_def {S : Type*} [MeasurableSpace S]
    (F : Set (Finset S)) (δ : Measure S) :
    compactIndepDensity F δ =
      sSup {δ.real A | (A : Set S) (_ : MeasurableSet A) (_ : IsFamilyIndependent F A)} := rfl

/-- `compactIndepDensity` is always nonnegative. -/
theorem compactIndepDensity_nonneg {S : Type*} [MeasurableSpace S]
    (F : Set (Finset S)) (δ : Measure S) : 0 ≤ compactIndepDensity F δ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨A, _, _, rfl⟩
  exact measureReal_nonneg

/-- `compactIndepDensity` is at most `1` for any probability measure `δ`. -/
theorem compactIndepDensity_le_one {S : Type*} [MeasurableSpace S]
    (F : Set (Finset S)) (δ : Measure S) [IsProbabilityMeasure δ] :
    compactIndepDensity F δ ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨A, _, _, rfl⟩
  exact measureReal_le_one

/-- Lower bound on `compactIndepDensity` from any measurable `F`-independent set. -/
theorem le_compactIndepDensity {S : Type*} [MeasurableSpace S]
    (F : Set (Finset S)) (δ : Measure S) [IsFiniteMeasure δ]
    {A : Set S} (hA_meas : MeasurableSet A) (hA_indep : IsFamilyIndependent F A) :
    δ.real A ≤ compactIndepDensity F δ := by
  refine le_csSup ?_ ⟨A, hA_meas, hA_indep, rfl⟩
  refine ⟨δ.real univ, ?_⟩
  rintro _ ⟨B, _, _, rfl⟩
  exact measureReal_mono (subset_univ B)

/-- Extending the supremum in `compactIndepDensity` from Borel measurable sets to
`δ`-null-measurable sets leaves the value unchanged. -/
theorem compactIndepDensity_eq_nullMeasurable {S : Type*} [MeasurableSpace S]
    (F : Set (Finset S)) (δ : Measure S) [IsFiniteMeasure δ] :
    sSup {δ.real A | (A : Set S) (_ : NullMeasurableSet A δ) (_ : IsFamilyIndependent F A)} =
      compactIndepDensity F δ := by
  apply le_antisymm
  · refine Real.sSup_le ?_ (compactIndepDensity_nonneg F δ)
    rintro _ ⟨A, hA_null, hA_indep, rfl⟩
    obtain ⟨B, hBA, hB_meas, hBA_ae⟩ := hA_null.exists_measurable_subset_ae_eq
    have hB_indep : IsFamilyIndependent F B := hA_indep.mono hBA
    have h_eq : δ.real A = δ.real B := (measureReal_congr hBA_ae).symm
    rw [h_eq]
    exact le_compactIndepDensity F δ hB_meas hB_indep
  · refine Real.sSup_le ?_ ?_
    · rintro _ ⟨A, hA_meas, hA_indep, rfl⟩
      refine le_csSup ⟨δ.real univ, ?_⟩ ⟨A, hA_meas.nullMeasurableSet, hA_indep, rfl⟩
      rintro _ ⟨B, _, _, rfl⟩
      exact measureReal_mono (subset_univ B)
    · refine Real.sSup_nonneg ?_
      rintro _ ⟨A, _, _, rfl⟩
      exact measureReal_nonneg

/-- Every `δ`-null-measurable `F`-independent set in a compact metric space contains a compact
`F`-independent subset of arbitrarily close `δ`-measure. -/
theorem exists_isCompact_subset_independent_measureReal_gt {S : Type*} [MetricSpace S]
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (F : Set (Finset S)) (δ : Measure S) [IsFiniteMeasure δ]
    {A : Set S} (hA_null : NullMeasurableSet A δ) (hA_indep : IsFamilyIndependent F A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set S, IsCompact K ∧ K ⊆ A ∧
      IsFamilyIndependent F K ∧ δ.real A - ε < δ.real K := by
  obtain ⟨B, hBA, hB_meas, hBA_ae⟩ := hA_null.exists_measurable_subset_ae_eq
  have hB_eq : δ.real B = δ.real A := measureReal_congr hBA_ae
  by_cases hB_zero : δ B = 0
  · refine ⟨∅, isCompact_empty, empty_subset A, ?_, ?_⟩
    · intro P hP hsub
      obtain ⟨x, hx⟩ : P.Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        subst h_empty
        exact hA_indep ∅ hP (by simp)
      exact hsub hx
    · have hA_zero : δ.real A = 0 := by
        rw [← hB_eq, measureReal_def, hB_zero, ENNReal.toReal_zero]
      simp [hA_zero, hε]
  · have : δ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure δ
    have hε_pos : ENNReal.ofReal ε ≠ 0 := by simp [hε]
    obtain ⟨K, hKB, hK_closed, hK_lt⟩ :=
      hB_meas.exists_isClosed_lt_add (measure_ne_top δ B) hε_pos
    refine ⟨K, hK_closed.isCompact, hKB.trans hBA, hA_indep.mono (hKB.trans hBA), ?_⟩
    rw [← hB_eq, measureReal_def, measureReal_def]
    have hB_fin : δ B ≠ ⊤ := measure_ne_top δ B
    have hK_fin : δ K ≠ ⊤ := measure_ne_top δ K
    have h_lt' : (δ B).toReal < (δ K).toReal + ε := by
      have h_ne : δ K + ENNReal.ofReal ε ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hK_fin, ENNReal.ofReal_ne_top⟩
      have h1 := (ENNReal.toReal_lt_toReal hB_fin h_ne).mpr hK_lt
      simpa [ENNReal.toReal_add hK_fin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] using h1
    linarith

end IndependenceDensity

/-! ### 3. Observation Distributions and Compact Probe LP -/

section CompactProbeLP

/-- Exact observation event $E_{A,X}(Y) = \{g \in G : \forall x \in X, g x \in A \iff x \in Y\}$. -/
def exactObsEvent (G : Type*) {S : Type*} [SMul G S] (A : Set S) (X Y : Finset S) : Set G :=
  {g : G | ∀ x ∈ X, g • x ∈ A ↔ x ∈ Y}

/-- Definitional characterization of `exactObsEvent`. -/
theorem exactObsEvent_def (G : Type*) {S : Type*} [SMul G S] (A : Set S) (X Y : Finset S) :
    exactObsEvent G A X Y = {g : G | ∀ x ∈ X, g • x ∈ A ↔ x ∈ Y} := rfl

@[simp, grind =]
theorem mem_exactObsEvent (G : Type*) {S : Type*} [SMul G S]
    (A : Set S) (X Y : Finset S) (g : G) :
    g ∈ exactObsEvent G A X Y ↔ ∀ x ∈ X, g • x ∈ A ↔ x ∈ Y := Iff.rfl

/-- Measurability of `exactObsEvent` for Borel sets `A`. -/
theorem measurableSet_exactObsEvent {S G : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] [ContinuousSMul G S] {A : Set S} (hA : MeasurableSet A) (X Y : Finset S) :
    MeasurableSet (exactObsEvent G A X Y) := by
  classical
  have h_eq : exactObsEvent G A X Y =
      ⋂ x ∈ X, if x ∈ Y then (fun g : G ↦ g • x) ⁻¹' A
        else ((fun g : G ↦ g • x) ⁻¹' A)ᶜ := by
    ext g
    simp only [mem_exactObsEvent, mem_iInter]
    refine forall₂_congr fun x _ ↦ ?_
    by_cases hx : x ∈ Y <;> simp [hx]
  rw [h_eq]
  refine Finset.measurableSet_biInter X fun x _ ↦ ?_
  have hm : Measurable (fun g : G ↦ g • x) :=
    (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable
  split_ifs
  · exact hA.preimage hm
  · exact (hA.preimage hm).compl

/-- Exact observation sets for distinct subsets `Y₁, Y₂ ∈ X.powerset` are disjoint. -/
theorem pairwiseDisjoint_exactObsEvent (G : Type*) {S : Type*} [SMul G S]
    (A : Set S) (X : Finset S) :
    (X.powerset : Set (Finset S)).PairwiseDisjoint (exactObsEvent G A X) := by
  intro Y₁ hY₁ Y₂ hY₂ hne
  rw [Finset.mem_coe, Finset.mem_powerset] at hY₁ hY₂
  refine Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_
  apply hne
  ext x
  constructor
  · intro hx
    have hxX : x ∈ X := hY₁ hx
    exact (hg₂ x hxX).mp ((hg₁ x hxX).mpr hx)
  · intro hx
    have hxX : x ∈ X := hY₂ hx
    exact (hg₁ x hxX).mp ((hg₂ x hxX).mpr hx)

/-- Observation probability $\gamma_{A,X}(Y) = \mu(E_{A,X}(Y))$. -/
noncomputable def gammaObs (G : Type*) {S : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] (A : Set S) (X Y : Finset S) : ℝ :=
  (haarProbMeasure G).real (exactObsEvent G A X Y)

/-- Definitional formula for `gammaObs`. -/
theorem gammaObs_def (G : Type*) {S : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] (A : Set S) (X Y : Finset S) :
    gammaObs G A X Y = (haarProbMeasure G).real (exactObsEvent G A X Y) := rfl

/-- `gammaObs` is nonnegative. -/
theorem gammaObs_nonneg (G : Type*) {S : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] (A : Set S) (X Y : Finset S) : 0 ≤ gammaObs G A X Y :=
  measureReal_nonneg

/-- Hitting event $\{g \in G : g Z \subseteq A\}$. -/
def hitEvent (G : Type*) {S : Type*} [SMul G S] (A : Set S) (Z : Finset S) : Set G :=
  {g : G | ∀ z ∈ Z, g • z ∈ A}

/-- Definitional characterization of `hitEvent`. -/
theorem hitEvent_def (G : Type*) {S : Type*} [SMul G S] (A : Set S) (Z : Finset S) :
    hitEvent G A Z = {g : G | ∀ z ∈ Z, g • z ∈ A} := rfl

@[simp, grind =]
theorem mem_hitEvent (G : Type*) {S : Type*} [SMul G S] (A : Set S) (Z : Finset S) (g : G) :
    g ∈ hitEvent G A Z ↔ ∀ z ∈ Z, g • z ∈ A := Iff.rfl

/-- Measurability of `hitEvent` for Borel sets `A`. -/
theorem measurableSet_hitEvent {S G : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] [ContinuousSMul G S] {A : Set S} (hA : MeasurableSet A) (Z : Finset S) :
    MeasurableSet (hitEvent G A Z) := by
  have h_eq : hitEvent G A Z = ⋂ z ∈ Z, (fun g : G ↦ g • z) ⁻¹' A := by
    ext g
    simp
  rw [h_eq]
  refine Finset.measurableSet_biInter Z fun z _ ↦ hA.preimage ?_
  exact (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable

/-- Hitting probability $\pi_A(Z) = \mu(\{g \in G : g Z \subseteq A\})$. -/
noncomputable def piHit (G : Type*) {S : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] (A : Set S) (Z : Finset S) : ℝ :=
  (haarProbMeasure G).real (hitEvent G A Z)

/-- Definitional formula for `piHit`. -/
theorem piHit_def (G : Type*) {S : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] (A : Set S) (Z : Finset S) :
    piHit G A Z = (haarProbMeasure G).real (hitEvent G A Z) := rfl

/-- Admissible (i.e., `F`-independent) subsets $\mathcal{I}_{\mathcal{P}}(X)$ of a finite probe
`X`. -/
noncomputable def admissibleSubsets {S : Type*} (F : Set (Finset S)) (X : Finset S) :
    Finset (Finset S) :=
  @Finset.filter (Finset S) (IsFamilyIndependent F ·) (Classical.decPred _) X.powerset

/-- Definitional characterization of `admissibleSubsets`. -/
theorem admissibleSubsets_def {S : Type*} (F : Set (Finset S)) (X : Finset S) :
    admissibleSubsets F X =
      @Finset.filter (Finset S) (IsFamilyIndependent F ·) (Classical.decPred _) X.powerset := rfl

@[simp, grind =]
theorem mem_admissibleSubsets {S : Type*} (F : Set (Finset S)) (X Y : Finset S) :
    Y ∈ admissibleSubsets F X ↔ Y ⊆ X ∧ IsFamilyIndependent F Y := by
  simp [admissibleSubsets_def]

/-- `admissibleSubsets F X` is a subset of `X.powerset`. -/
theorem admissibleSubsets_subset_powerset {S : Type*} (F : Set (Finset S)) (X : Finset S) :
    admissibleSubsets F X ⊆ X.powerset := by
  intro Y hY
  rw [mem_admissibleSubsets] at hY
  exact Finset.mem_powerset.mpr hY.1

/-- `admissibleSubsets F X` is nonempty whenever every member of `F` is nonempty. -/
theorem nonempty_admissibleSubsets {S : Type*} {F : Set (Finset S)}
    (hF_ne : ∀ P ∈ F, P.Nonempty) (X : Finset S) :
    (admissibleSubsets F X).Nonempty :=
  ⟨∅, (mem_admissibleSubsets F X ∅).mpr
    ⟨Finset.empty_subset X, by simpa using isFamilyIndependent_empty hF_ne⟩⟩

/-- Aggregate marginal $\overline{\gamma}(Z) = \sum_{Z \subseteq Y \subseteq X} \gamma(Y)$. -/
noncomputable def gammaAgg {S : Type*} (X : Finset S)
    (γ : Finset S → ℝ) (Z : Finset S) : ℝ :=
  ∑ Y ∈ @Finset.filter (Finset S) (Z ⊆ ·) (Classical.decPred _) X.powerset, γ Y

/-- Definitional formula for `gammaAgg`. -/
theorem gammaAgg_def {S : Type*} (X : Finset S) (γ : Finset S → ℝ) (Z : Finset S) :
    gammaAgg X γ Z =
      ∑ Y ∈ @Finset.filter (Finset S) (Z ⊆ ·) (Classical.decPred _) X.powerset, γ Y := rfl

/-- Aggregate probability identity (`\label{eq:aggregate-compact}`): for any `Z ⊆ X` and Borel
set `A`, `piHit G A Z = gammaAgg X (gammaObs G A X) Z`. -/
theorem piHit_eq_gammaAgg {S G : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SMul G S] [ContinuousSMul G S]
    {A : Set S} (hA : MeasurableSet A) {X Z : Finset S} (hZX : Z ⊆ X) :
    piHit G A Z = gammaAgg X (gammaObs G A X) Z := by
  classical
  let s : Finset (Finset S) := X.powerset.filter (Z ⊆ ·)
  have hs_eq : s = @Finset.filter (Finset S) (Z ⊆ ·) (Classical.decPred _) X.powerset := by
    ext Y
    simp [s]
  have h_union : hitEvent G A Z = ⋃ Y ∈ s, exactObsEvent G A X Y := by
    ext g
    simp only [s, mem_hitEvent, mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      mem_exactObsEvent]
    constructor
    · intro hg
      refine ⟨X.filter (fun x ↦ g • x ∈ A), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · intro z hz
        rw [Finset.mem_filter]
        exact ⟨hZX hz, hg z hz⟩
      · intro x hx
        simp [hx]
    · rintro ⟨Y, ⟨_, hZY⟩, hg⟩ z hz
      exact (hg z (hZX hz)).mpr (hZY hz)
  rw [piHit_def, h_union, measureReal_biUnion_finset]
  · simp only [gammaAgg_def, gammaObs_def, ← hs_eq]
  · intro Y₁ hY₁ Y₂ hY₂ hne
    have hY₁' : Y₁ ∈ X.powerset := Finset.mem_of_mem_filter Y₁ (Finset.mem_coe.mp hY₁)
    have hY₂' : Y₂ ∈ X.powerset := Finset.mem_of_mem_filter Y₂ (Finset.mem_coe.mp hY₂)
    exact pairwiseDisjoint_exactObsEvent G A X hY₁' hY₂' hne
  · intro Y _
    exact measurableSet_exactObsEvent hA X Y

/-- Total mass of `gammaObs G A X` over `X.powerset` equals `1`. -/
theorem sum_gammaObs_eq_one {S G : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SMul G S] [ContinuousSMul G S]
    {A : Set S} (hA : MeasurableSet A) (X : Finset S) :
    ∑ Y ∈ X.powerset, gammaObs G A X Y = 1 := by
  have h_empty : gammaAgg X (gammaObs G A X) ∅ = ∑ Y ∈ X.powerset, gammaObs G A X Y := by
    simp [gammaAgg_def]
  rw [← h_empty, ← piHit_eq_gammaAgg hA (Finset.empty_subset X), piHit_def]
  have h_univ : hitEvent G A (∅ : Finset S) = univ := by ext; simp
  rw [h_univ, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Non-independent subsets `Y ⊆ X` receive zero observation probability `gammaObs G A X Y = 0`
whenever `A` is `F`-independent and `F` is `G`-invariant. -/
theorem gammaObs_eq_zero_of_not_independent {S G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SMul G S] {F : Set (Finset S)} (hF : IsGroupInvariantFamily G F)
    {A : Set S} (hA : IsFamilyIndependent F A) {X Y : Finset S}
    (hYX : Y ⊆ X) (hY : ¬ IsFamilyIndependent F Y) :
    gammaObs G A X Y = 0 := by
  have h_empty : exactObsEvent G A X Y = ∅ := by
    ext g
    simp only [mem_exactObsEvent, mem_empty_iff_false, iff_false, not_forall]
    rw [isFamilyIndependent_iff] at hY
    push Not at hY
    obtain ⟨P, hP, hPY⟩ := hY
    obtain ⟨Q, hQ, hQ_eq⟩ := hF g P hP
    have hQA : ¬ (Q : Set S) ⊆ A := hA Q hQ
    rw [hQ_eq, Set.not_subset] at hQA
    obtain ⟨_, ⟨x, hxP, rfl⟩, hxA⟩ := hQA
    have hxY : x ∈ Y := hPY hxP
    exact ⟨x, hYX hxY, fun h_iff ↦ hxA (h_iff.mpr hxY)⟩
  rw [gammaObs_def, h_empty, measureReal_empty]

/-- Hitting probabilities are invariant under congruence by elements of `G`. -/
theorem piHit_eq_of_congruent {S G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G S] (A : Set S) {U V : Finset S} {h : G}
    (hUV : (V : Set S) = (h • ·) '' (U : Set S)) :
    piHit G A U = piHit G A V := by
  have h_pre : hitEvent G A V = (· * h) ⁻¹' hitEvent G A U := by
    ext g
    simp only [mem_hitEvent, mem_preimage]
    constructor
    · intro hg u hu
      have hhu : h • u ∈ V := by
        rw [← Finset.mem_coe, hUV]
        exact ⟨u, hu, rfl⟩
      rw [mul_smul]
      exact hg (h • u) hhu
    · intro hg v hv
      rw [← Finset.mem_coe, hUV] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rw [← mul_smul]
      exact hg u hu
  have hmp : MeasurePreserving (· * h) (haarProbMeasure G) (haarProbMeasure G) :=
    measurePreserving_mul_right (haarProbMeasure G) h
  rw [piHit_def, piHit_def, h_pre, measureReal_def, measureReal_def,
    hmp.measure_preimage_emb (Homeomorph.mulRight h).measurableEmbedding]

/-- For any single point `x : S`, `piHit G A {x}` equals `δ.real A`. -/
theorem piHit_singleton_eq_measure {S G : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G S] [ContinuousSMul G S] [MulAction.IsPretransitive G S]
    {A : Set S} (hA : MeasurableSet A) (x : S) (δ : Measure S) [IsProbabilityMeasure δ]
    (hδ : ∀ g : G, MeasurePreserving (g • ·) δ δ) :
    piHit G A {x} = δ.real A := by
  have h_pre : hitEvent G A {x} = (fun g : G ↦ g • x) ⁻¹' A := by
    ext g
    simp
  rw [piHit_def, h_pre, measureReal_def]
  have hcont : Continuous (fun g : G ↦ g • x) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  rw [← Measure.map_apply hcont.measurable hA,
    orbitMap_map_haarProbMeasure x δ hδ, measureReal_def]

/-- Feasibility predicate for the compact-space probe linear program on `X` with forbidden family
`F` and congruence group `G`. -/
structure IsProbeFeasible (G : Type*) {S : Type*} [SMul G S]
    (F : Set (Finset S)) (X : Finset S) (γ : Finset S → ℝ) : Prop where
  /-- Observation weights are nonnegative on `X.powerset`. -/
  nonneg : ∀ Y ∈ X.powerset, 0 ≤ γ Y
  /-- Non-independent subsets of `X` receive weight `0`. -/
  zero_of_not_indep : ∀ Y ∈ X.powerset, ¬ IsFamilyIndependent F Y → γ Y = 0
  /-- Observation weights sum to `1` over `X.powerset`. -/
  sum_eq_one : ∑ Y ∈ X.powerset, γ Y = 1
  /-- Aggregate marginals coincide on `G`-congruent subsets of `X`. -/
  congr_eq : ∀ U ∈ X.powerset, ∀ V ∈ X.powerset,
    (∃ h : G, (V : Set S) = (h • ·) '' (U : Set S)) → gammaAgg X γ U = gammaAgg X γ V

/-- The observation distribution `gammaObs G A X` of a Borel `F`-independent set `A` is feasible
for the probe LP. -/
theorem gammaObs_isProbeFeasible {S G : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G S] [ContinuousSMul G S] {F : Set (Finset S)}
    (hF : IsGroupInvariantFamily G F) {A : Set S} (hA_meas : MeasurableSet A)
    (hA_indep : IsFamilyIndependent F A) (X : Finset S) :
    IsProbeFeasible G F X (gammaObs G A X) where
  nonneg Y _ := gammaObs_nonneg G A X Y
  zero_of_not_indep Y hY h_not :=
    gammaObs_eq_zero_of_not_independent hF hA_indep (Finset.mem_powerset.mp hY) h_not
  sum_eq_one := sum_gammaObs_eq_one hA_meas X
  congr_eq U hU V hV := by
    rintro ⟨h, hUV⟩
    rw [← piHit_eq_gammaAgg hA_meas (Finset.mem_powerset.mp hU),
      ← piHit_eq_gammaAgg hA_meas (Finset.mem_powerset.mp hV)]
    exact piHit_eq_of_congruent A hUV

/-- The point-mass distribution concentrated at `∅` is feasible for `IsProbeFeasible` whenever
every forbidden configuration in `F` is nonempty. -/
theorem isProbeFeasible_emptyMass (G : Type*) {S : Type*} [SMul G S]
    {F : Set (Finset S)} (hF_ne : ∀ P ∈ F, P.Nonempty) (X : Finset S) :
    IsProbeFeasible G F X (fun Y ↦ by classical exact if Y = ∅ then 1 else 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y _
    split_ifs <;> norm_num
  · intro Y _ hY
    split_ifs with h
    · exfalso
      apply hY
      rw [h]
      simpa using isFamilyIndependent_empty hF_ne
    · rfl
  · simp
  · intro U _ V _ ⟨h, hUV⟩
    have h_iff : U = ∅ ↔ V = ∅ := by
      rw [← Finset.coe_eq_empty, ← Finset.coe_eq_empty, hUV, Set.image_eq_empty]
    have hAgg : ∀ W : Finset S,
        gammaAgg X (fun Y ↦ by classical exact if Y = ∅ then (1 : ℝ) else 0) W =
          if W = ∅ then 1 else 0 := by
      intro W
      rw [gammaAgg_def]
      have h_flt : @Finset.filter (Finset S) (W ⊆ ·) (Classical.decPred _) X.powerset =
          X.powerset.filter (W ⊆ ·) := by
        ext Y; simp
      rw [h_flt]
      split_ifs with hW
      · subst hW
        simp
      · refine Finset.sum_eq_zero fun Y hY ↦ ?_
        rw [Finset.mem_filter] at hY
        split_ifs with hY0
        · subst hY0
          exact absurd (Finset.subset_empty.mp hY.2) hW
        · rfl
    rw [hAgg U, hAgg V]
    simp [h_iff]

/-- Optimum $\Gamma_{\mathcal{P}}(X)$ of the compact-space probe LP anchored at `x₀`. -/
noncomputable def probeLPVal (G : Type*) {S : Type*} [SMul G S]
    (F : Set (Finset S)) (X : Finset S) (x₀ : S) : ℝ :=
  sSup {gammaAgg X γ {x₀} | (γ : Finset S → ℝ) (_ : IsProbeFeasible G F X γ)}

/-- Definitional formula for `probeLPVal`. -/
theorem probeLPVal_def (G : Type*) {S : Type*} [SMul G S]
    (F : Set (Finset S)) (X : Finset S) (x₀ : S) :
    probeLPVal G F X x₀ =
      sSup {gammaAgg X γ {x₀} | (γ : Finset S → ℝ) (_ : IsProbeFeasible G F X γ)} := rfl

/-- `gammaAgg X γ Z` is nonnegative for any feasible `γ`. -/
theorem IsProbeFeasible.gammaAgg_nonneg {G S : Type*} [SMul G S]
    {F : Set (Finset S)} {X : Finset S} {γ : Finset S → ℝ}
    (hγ : IsProbeFeasible G F X γ) (Z : Finset S) : 0 ≤ gammaAgg X γ Z := by
  classical
  rw [gammaAgg_def, Finset.sum_filter]
  refine Finset.sum_nonneg fun Y hY ↦ ?_
  split_ifs
  · exact hγ.nonneg Y hY
  · exact le_rfl

/-- `gammaAgg X γ Z ≤ 1` for any feasible `γ`. -/
theorem IsProbeFeasible.gammaAgg_le_one {G S : Type*} [SMul G S]
    {F : Set (Finset S)} {X : Finset S} {γ : Finset S → ℝ}
    (hγ : IsProbeFeasible G F X γ) (Z : Finset S) : gammaAgg X γ Z ≤ 1 := by
  classical
  rw [gammaAgg_def, Finset.sum_filter, ← hγ.sum_eq_one]
  refine Finset.sum_le_sum fun Y hY ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hγ.nonneg Y hY

/-- `probeLPVal G F X x₀` is nonnegative. -/
theorem probeLPVal_nonneg (G : Type*) {S : Type*} [SMul G S]
    (F : Set (Finset S)) (X : Finset S) (x₀ : S) : 0 ≤ probeLPVal G F X x₀ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hγ.gammaAgg_nonneg {x₀}

/-- `probeLPVal G F X x₀` is at most `1`. -/
theorem probeLPVal_le_one (G : Type*) {S : Type*} [SMul G S]
    (F : Set (Finset S)) (X : Finset S) (x₀ : S) : probeLPVal G F X x₀ ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨γ, hγ, rfl⟩
  exact hγ.gammaAgg_le_one {x₀}

/-- Independence of `probeLPVal G F X x₀` from the choice of base point `x₀ ∈ X` under a
transitive `G`-action. -/
theorem probeLPVal_eq_of_mem {G S : Type*} [Monoid G] [MulAction G S]
    [MulAction.IsPretransitive G S]
    (F : Set (Finset S)) (X : Finset S) {x₀ x₁ : S} (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X) :
    probeLPVal G F X x₀ = probeLPVal G F X x₁ := by
  classical
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G x₀ x₁
  have h_congr :
      ∃ g : G, (({x₁} : Finset S) : Set S) = (g • ·) '' (({x₀} : Finset S) : Set S) :=
    ⟨h, by simp [hh]⟩
  have h_eq : ∀ γ : Finset S → ℝ, IsProbeFeasible G F X γ →
      gammaAgg X γ {x₀} = gammaAgg X γ {x₁} := by
    intro γ hγ
    refine hγ.congr_eq {x₀} ?_ {x₁} ?_ h_congr
    · simpa [Finset.mem_powerset] using hx₀
    · simpa [Finset.mem_powerset] using hx₁
  simp only [probeLPVal_def]
  congr 1
  ext r
  constructor <;> rintro ⟨γ, hγ, rfl⟩
  · exact ⟨γ, hγ, (h_eq γ hγ).symm⟩
  · exact ⟨γ, hγ, h_eq γ hγ⟩

/-- Compact-space probe bound (`\label{thm:compact-probe-bound}`): for any `G`-invariant
forbidden family `F`, finite probe `X`, and `x₀ ∈ X`, we have
`compactIndepDensity F δ ≤ probeLPVal G F X x₀`. -/
theorem compactIndepDensity_le_probeLPVal {S G : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G S] [ContinuousSMul G S] [MulAction.IsPretransitive G S]
    {F : Set (Finset S)} (hF : IsGroupInvariantFamily G F)
    (δ : Measure S) [IsProbabilityMeasure δ]
    (hδ : ∀ g : G, MeasurePreserving (g • ·) δ δ)
    {X : Finset S} {x₀ : S} (hx₀ : x₀ ∈ X) :
    compactIndepDensity F δ ≤ probeLPVal G F X x₀ := by
  refine Real.sSup_le ?_ (probeLPVal_nonneg G F X x₀)
  rintro _ ⟨A, hA_meas, hA_indep, rfl⟩
  have h_feas : IsProbeFeasible G F X (gammaObs G A X) :=
    gammaObs_isProbeFeasible hF hA_meas hA_indep X
  have h_obj : gammaAgg X (gammaObs G A X) {x₀} = δ.real A := by
    rw [← piHit_eq_gammaAgg hA_meas (Finset.singleton_subset_iff.mpr hx₀)]
    exact piHit_singleton_eq_measure hA_meas x₀ δ hδ
  rw [← h_obj]
  refine le_csSup ⟨1, ?_⟩ ⟨gammaObs G A X, h_feas, rfl⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact hγ.gammaAgg_le_one {x₀}

end CompactProbeLP

/-! ### 4. Abstract Finite Probe LP and `PolyTree` Dual Certificates -/

section DualLPAndPolyTree

/-- Abstract feasibility predicate for a finite probe LP on `X : Finset α` with forbidden family
`F` and congruence relation `Congr : Finset α → Finset α → Prop`. -/
structure IsAbstractProbeFeasible {α : Type*} (Congr : Finset α → Finset α → Prop)
    (F : Set (Finset α)) (X : Finset α) (γ : Finset α → ℝ) : Prop where
  /-- Observation weights are nonnegative on `X.powerset`. -/
  nonneg : ∀ Y ∈ X.powerset, 0 ≤ γ Y
  /-- Non-independent subsets of `X` receive weight `0`. -/
  zero_of_not_indep : ∀ Y ∈ X.powerset, ¬ IsFamilyIndependent F Y → γ Y = 0
  /-- Observation weights sum to `1` over `X.powerset`. -/
  sum_eq_one : ∑ Y ∈ X.powerset, γ Y = 1
  /-- Aggregate marginals coincide on congruent subsets of `X`. -/
  congr_eq :
    ∀ U ∈ X.powerset, ∀ V ∈ X.powerset, Congr U V → gammaAgg X γ U = gammaAgg X γ V

/-- Optimum of the abstract finite probe LP anchored at `x₀`. -/
noncomputable def finiteProbeLPVal {α : Type*} (Congr : Finset α → Finset α → Prop)
    (F : Set (Finset α)) (X : Finset α) (x₀ : α) : ℝ :=
  sSup {gammaAgg X γ {x₀} | (γ : Finset α → ℝ) (_ : IsAbstractProbeFeasible Congr F X γ)}

/-- Definitional formula for `finiteProbeLPVal`. -/
theorem finiteProbeLPVal_def {α : Type*} (Congr : Finset α → Finset α → Prop)
    (F : Set (Finset α)) (X : Finset α) (x₀ : α) :
    finiteProbeLPVal Congr F X x₀ = sSup
      {gammaAgg X γ {x₀} | (γ : Finset α → ℝ)
        (_ : IsAbstractProbeFeasible Congr F X γ)} :=
  rfl

/-- `IsProbeFeasible` is equivalent to `IsAbstractProbeFeasible` with `G`-congruence. -/
theorem isProbeFeasible_iff_abstract (G : Type*) {S : Type*} [SMul G S]
    (F : Set (Finset S)) (X : Finset S) (γ : Finset S → ℝ) :
    IsProbeFeasible G F X γ ↔ IsAbstractProbeFeasible
      (fun U V ↦ ∃ h : G, (V : Set S) = (h • ·) '' (U : Set S)) F X γ :=
  ⟨fun h ↦ ⟨h.nonneg, h.zero_of_not_indep, h.sum_eq_one, h.congr_eq⟩,
   fun h ↦ ⟨h.nonneg, h.zero_of_not_indep, h.sum_eq_one, h.congr_eq⟩⟩

/-- `probeLPVal` equals `finiteProbeLPVal` instantiated at `G`-congruence. -/
theorem probeLPVal_eq_finiteProbeLPVal (G : Type*) {S : Type*} [SMul G S]
    (F : Set (Finset S)) (X : Finset S) (x₀ : S) :
    probeLPVal G F X x₀ = finiteProbeLPVal
      (fun U V ↦ ∃ h : G, (V : Set S) = (h • ·) '' (U : Set S)) F X x₀ := by
  simp only [probeLPVal_def, finiteProbeLPVal_def, isProbeFeasible_iff_abstract]

/-- A dual congruence row `(lhs, rhs, coeff)` encoding a weighted congruence constraint
`coeff * (γ̄(lhs) - γ̄(rhs)) = 0` on a probe indexed by `Fin m`. -/
structure DualCongruenceRow (m : Nat) where
  /-- Left-hand subset of the congruent pair. -/
  lhs : List (Fin m)
  /-- Right-hand subset of the congruent pair. -/
  rhs : List (Fin m)
  /-- Integer dual multiplier. -/
  coeff : Int
  deriving Repr, DecidableEq

/-- Binary decision tree representing an integer-valued function on subsets `Y : Finset (Fin m)`. -/
inductive PolyTree where
  /-- Constant zero leaf. -/
  | zero : PolyTree
  /-- Integer constant leaf. -/
  | const (c : Int) : PolyTree
  /-- Branch at the current vertex index: `lo` if absent from `Y`, `hi` if present in `Y`. -/
  | node (lo hi : PolyTree) : PolyTree
  deriving Repr, DecidableEq, Inhabited

/-- Smart constructor collapsing identical constant or zero branches in `PolyTree`. -/
def PolyTree.node' (lo hi : PolyTree) : PolyTree :=
  match lo, hi with
  | .zero, .zero => .zero
  | .const a, .const b => if a = b then .const a else .node (.const a) (.const b)
  | _, _ => .node lo hi

/-- Add an integer constant `c` to every leaf of a `PolyTree`. -/
def PolyTree.addConst (c : Int) : PolyTree → PolyTree
  | .zero => if c = 0 then .zero else .const c
  | .const d => if d + c = 0 then .zero else .const (d + c)
  | .node lo hi => PolyTree.node' (lo.addConst c) (hi.addConst c)

/-- Pointwise sum of two `PolyTree`s. -/
def PolyTree.add : PolyTree → PolyTree → PolyTree
  | .zero, t => t
  | t, .zero => t
  | .const c, t => t.addConst c
  | t, .const c => t.addConst c
  | .node l₁ h₁, .node l₂ h₂ => PolyTree.node' (l₁.add l₂) (h₁.add h₂)

/-- Auxiliary evaluator for `PolyTree` starting at vertex index `k`. -/
def PolyTree.evalAt (k m : Nat) : PolyTree → Finset (Fin m) → Int
  | .zero, _ => 0
  | .const c, _ => c
  | .node lo hi, Y =>
    if h : k < m then
      if ⟨k, h⟩ ∈ Y then hi.evalAt (k + 1) m Y else lo.evalAt (k + 1) m Y
    else lo.evalAt (k + 1) m Y

/-- Evaluate a `PolyTree` on a subset `Y : Finset (Fin m)`. -/
def PolyTree.eval (m : Nat) (t : PolyTree) (Y : Finset (Fin m)) : Int :=
  t.evalAt 0 m Y

/-- Definitional formula for `PolyTree.eval`. -/
theorem PolyTree.eval_def (m : Nat) (t : PolyTree) (Y : Finset (Fin m)) :
    t.eval m Y = t.evalAt 0 m Y := rfl

@[simp]
theorem PolyTree.evalAt_zero (k m : Nat) (Y : Finset (Fin m)) :
    PolyTree.zero.evalAt k m Y = 0 := rfl

@[simp]
theorem PolyTree.evalAt_const (k m : Nat) (c : Int) (Y : Finset (Fin m)) :
    (PolyTree.const c).evalAt k m Y = c := rfl

@[simp]
theorem PolyTree.evalAt_node' (k m : Nat) (lo hi : PolyTree) (Y : Finset (Fin m)) :
    (PolyTree.node' lo hi).evalAt k m Y = (PolyTree.node lo hi).evalAt k m Y := by
  cases lo <;> cases hi <;> simp only [PolyTree.node']
  · simp [PolyTree.evalAt]
  · split_ifs with h
    · subst h; simp [PolyTree.evalAt]
    · rfl

@[simp]
theorem PolyTree.evalAt_addConst (k m : Nat) (c : Int) (t : PolyTree) (Y : Finset (Fin m)) :
    (t.addConst c).evalAt k m Y = t.evalAt k m Y + c := by
  induction t generalizing k with
  | zero =>
    simp only [PolyTree.addConst, PolyTree.evalAt_zero, zero_add]
    split_ifs with h <;> simp [h]
  | const d =>
    simp only [PolyTree.addConst, PolyTree.evalAt_const]
    split_ifs with h <;> simp [h]
  | node lo hi ih_lo ih_hi =>
    simp only [PolyTree.addConst, PolyTree.evalAt_node', PolyTree.evalAt]
    split_ifs <;> simp [ih_lo, ih_hi]

@[simp]
theorem PolyTree.evalAt_add (k m : Nat) (t₁ t₂ : PolyTree) (Y : Finset (Fin m)) :
    (t₁.add t₂).evalAt k m Y = t₁.evalAt k m Y + t₂.evalAt k m Y := by
  induction t₁ generalizing t₂ k with
  | zero =>
    cases t₂ <;> simp [PolyTree.add]
  | const c =>
    cases t₂ with
    | zero => simp [PolyTree.add, PolyTree.evalAt]
    | const d =>
      simp only [PolyTree.add, PolyTree.addConst, PolyTree.evalAt_const]
      split_ifs with h
      · simp only [PolyTree.evalAt_zero]; omega
      · simp [add_comm]
    | node lo hi =>
      simp [PolyTree.add, add_comm]
  | node l₁ h₁ ih_l ih_h =>
    cases t₂ with
    | zero => simp [PolyTree.add]
    | const c => simp [PolyTree.add]
    | node l₂ h₂ =>
      simp only [PolyTree.add, PolyTree.evalAt_node', PolyTree.evalAt]
      split_ifs <;> simp [ih_l, ih_h]

@[simp]
theorem PolyTree.eval_addConst (m : Nat) (c : Int) (t : PolyTree) (Y : Finset (Fin m)) :
    (t.addConst c).eval m Y = t.eval m Y + c :=
  PolyTree.evalAt_addConst 0 m c t Y

@[simp]
theorem PolyTree.eval_add (m : Nat) (t₁ t₂ : PolyTree) (Y : Finset (Fin m)) :
    (t₁.add t₂).eval m Y = t₁.eval m Y + t₂.eval m Y :=
  PolyTree.evalAt_add 0 m t₁ t₂ Y

/-- Structural-recursion auxiliary constructor building a `PolyTree` for `w * 1_{L ⊆ Y}`
starting at depth `k` with fuel `fuel`. -/
def PolyTree.ofSubsetFuel (fuel k m : Nat) (w : Int) (L : List (Fin m)) : PolyTree :=
  if w = 0 then .zero
  else
    match fuel with
    | 0 => .const w
    | fuel + 1 =>
      if h : k < m then
        if L.all (fun i ↦ i.val < k) then .const w
        else
          let hi := PolyTree.ofSubsetFuel fuel (k + 1) m w L
          if L.elem ⟨k, h⟩ then .node .zero hi
          else PolyTree.node' hi hi
      else .const w

/-- Construct a `PolyTree` representing `w * 1_{L ⊆ Y}` on `Y : Finset (Fin m)`. -/
def PolyTree.ofSubset (m : Nat) (w : Int) (L : List (Fin m)) : PolyTree :=
  PolyTree.ofSubsetFuel m 0 m w L

private theorem PolyTree.evalAt_ofSubsetFuel (fuel k m : Nat) (w : Int) (L : List (Fin m))
    (Y : Finset (Fin m)) (hfuel : m ≤ k + fuel) :
    (PolyTree.ofSubsetFuel fuel k m w L).evalAt k m Y =
      if ∀ i ∈ L, k ≤ i.val → i ∈ Y then w else 0 := by
  induction fuel generalizing k with
  | zero =>
    unfold PolyTree.ofSubsetFuel
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte, PolyTree.evalAt_const]
      have hk : m ≤ k := by omega
      have h_vac : ∀ i ∈ L, k ≤ i.val → i ∈ Y :=
        fun i _ hki ↦ absurd i.isLt (Nat.not_lt.mpr (le_trans hk hki))
      exact (ite_eq_left_iff.mpr fun h ↦ absurd h_vac h).symm
  | succ fuel ih =>
    unfold PolyTree.ofSubsetFuel
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      by_cases hk : k < m
      · simp only [hk, ↓reduceDIte]
        by_cases hall : L.all (fun i ↦ i.val < k) = true
        · simp only [hall, ↓reduceIte, PolyTree.evalAt_const]
          have hall' : ∀ i ∈ L, k ≤ i.val → i ∈ Y := by
            intro i hi hki
            simp only [List.all_eq_true, decide_eq_true_eq] at hall
            exact absurd (hall i hi) (Nat.not_lt.mpr hki)
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hall' h).symm
        · simp only [hall, Bool.false_eq_true, ↓reduceIte]
          have ih_sub := ih (k + 1) (by omega)
          by_cases helem : L.elem ⟨k, hk⟩ = true
          · simp only [helem, ↓reduceIte, PolyTree.evalAt, hk, ↓reduceDIte]
            by_cases hkY : (⟨k, hk⟩ : Fin m) ∈ Y
            · simp only [hkY, ↓reduceIte, ih_sub]
              have h_iff : (∀ i ∈ L, k + 1 ≤ i.val → i ∈ Y) ↔
                  (∀ i ∈ L, k ≤ i.val → i ∈ Y) := by
                refine ⟨fun h i hi hki ↦ ?_,
                  fun h i hi hki ↦ h i hi (Nat.le_of_succ_le hki)⟩
                rcases Nat.eq_or_lt_of_le hki with h_eq | h_lt
                · have : i = ⟨k, hk⟩ := Fin.ext h_eq.symm
                  rwa [this]
                · exact h i hi h_lt
              simp only [h_iff]
            · simp only [hkY, ↓reduceIte]
              rw [eq_comm, ite_eq_right_iff]
              intro h_all
              have hmem : (⟨k, hk⟩ : Fin m) ∈ L := List.elem_iff.mp helem
              exact absurd (h_all ⟨k, hk⟩ hmem le_rfl) hkY
          · simp only [helem, Bool.false_eq_true, ↓reduceIte, PolyTree.evalAt_node',
              PolyTree.evalAt, hk, ↓reduceDIte, ite_self, ih_sub]
            have h_nmem : (⟨k, hk⟩ : Fin m) ∉ L :=
              fun hmem ↦ helem (List.elem_iff.mpr hmem)
            have h_iff : (∀ i ∈ L, k + 1 ≤ i.val → i ∈ Y) ↔
                (∀ i ∈ L, k ≤ i.val → i ∈ Y) := by
              refine ⟨fun h i hi hki ↦ ?_,
                fun h i hi hki ↦ h i hi (Nat.le_of_succ_le hki)⟩
              rcases Nat.eq_or_lt_of_le hki with h_eq | h_lt
              · have : i = ⟨k, hk⟩ := Fin.ext h_eq.symm
                subst this
                exact absurd hi h_nmem
              · exact h i hi h_lt
            simp only [h_iff]
      · simp only [hk, ↓reduceDIte, PolyTree.evalAt_const]
        have h_vac : ∀ i ∈ L, k ≤ i.val → i ∈ Y :=
          fun i _ hki ↦ absurd i.isLt (Nat.not_lt.mpr (le_trans (Nat.not_lt.mp hk) hki))
        exact (ite_eq_left_iff.mpr fun h ↦ absurd h_vac h).symm

/-- Evaluation formula for `PolyTree.ofSubset`. -/
@[simp]
theorem PolyTree.eval_ofSubset (m : Nat) (w : Int) (L : List (Fin m)) (Y : Finset (Fin m)) :
    (PolyTree.ofSubset m w L).eval m Y = if ∀ i ∈ L, i ∈ Y then w else 0 := by
  simpa [PolyTree.eval_def, PolyTree.ofSubset] using
    PolyTree.evalAt_ofSubsetFuel m 0 m w L Y (by omega)

/-- Construct the `PolyTree` corresponding to a dual objective multiplier `D` at `i₀` and a list
of `DualCongruenceRow`s. -/
def PolyTree.ofDualRows (m : Nat) (i₀ : Fin m) (D : Int) (rows : List (DualCongruenceRow m)) :
    PolyTree :=
  rows.foldl
    (fun acc r ↦
      acc.add ((PolyTree.ofSubset m r.coeff r.lhs).add (PolyTree.ofSubset m (-r.coeff) r.rhs)))
    (PolyTree.ofSubset m D [i₀])

/-- Evaluation formula for `PolyTree.ofDualRows`. -/
theorem PolyTree.eval_ofDualRows (m : Nat) (i₀ : Fin m) (D : Int)
    (rows : List (DualCongruenceRow m)) (Y : Finset (Fin m)) :
    (PolyTree.ofDualRows m i₀ D rows).eval m Y =
      (if i₀ ∈ Y then D else 0) +
        (rows.map fun r ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y then (1 : Int) else 0))).sum := by
  have h_fold : ∀ (init : PolyTree) (rs : List (DualCongruenceRow m)),
      (rs.foldl
        (fun acc r ↦
          acc.add ((PolyTree.ofSubset m r.coeff r.lhs).add (PolyTree.ofSubset m (-r.coeff) r.rhs)))
        init).eval m Y =
      init.eval m Y +
        (rs.map fun r ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y then (1 : Int) else 0))).sum := by
    intro init rs
    induction rs generalizing init with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, PolyTree.eval_add,
        PolyTree.eval_ofSubset]
      have h_row : (if ∀ i ∈ r.lhs, i ∈ Y then r.coeff else 0) +
          (if ∀ i ∈ r.rhs, i ∈ Y then -r.coeff else 0) =
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y then (1 : Int) else 0)) := by
        split_ifs <;> ring
      rw [h_row]
      ring
  simpa [PolyTree.ofDualRows] using h_fold (PolyTree.ofSubset m D [i₀]) rows

/-- A subset `Y : Finset (Fin m)` avoids all forbidden index configurations in `tris` if every
`T ∈ tris` has at least one index absent from `Y`. -/
def AvoidsListConfigs {m : Nat} (tris : List (List Nat)) (Y : Finset (Fin m)) : Prop :=
  ∀ T ∈ tris, ∃ i ∈ T, ∀ h : i < m, (⟨i, h⟩ : Fin m) ∉ Y

/-- Definitional characterization of `AvoidsListConfigs`. -/
theorem avoidsListConfigs_def {m : Nat} (tris : List (List Nat)) (Y : Finset (Fin m)) :
    AvoidsListConfigs tris Y ↔
      ∀ T ∈ tris, ∃ i ∈ T, ∀ h : i < m, (⟨i, h⟩ : Fin m) ∉ Y := Iff.rfl

/-- Update a list of forbidden index lists when branching at vertex `k` (`inSet = true` for
`k ∈ Y`, `inSet = false` for `k ∉ Y`). Returns `none` when an empty list is reached, certifying
that no avoiding completion exists on that branch. -/
def stepTrisAt (k : Nat) (inSet : Bool) (tris : List (List Nat)) : Option (List (List Nat)) :=
  if tris.any List.isEmpty then none
  else if inSet then
    let tris' := tris.map (·.filter (· != k))
    if tris'.any List.isEmpty then none else some tris'
  else
    some (tris.filter (fun T ↦ !T.contains k))

/-- Definitional characterization of `stepTrisAt`. -/
theorem stepTrisAt_def (k : Nat) (inSet : Bool) (tris : List (List Nat)) :
    stepTrisAt k inSet tris =
      if tris.any List.isEmpty then none
      else if inSet then
        let tris' := tris.map (·.filter (· != k))
        if tris'.any List.isEmpty then none else some tris'
      else
        some (tris.filter (fun T ↦ !T.contains k)) := rfl

/-- Check that a `PolyTree` evaluates to at most `rhs` at every completion avoiding `tris`,
starting from depth `k` on `Fin m`. -/
def checkTreeAt (rhs : Int) (k m : Nat) (t : PolyTree) (tris : List (List Nat)) : Bool :=
  match t with
  | .zero => decide (0 ≤ rhs)
  | .const c => decide (c ≤ rhs)
  | .node lo hi =>
    if k < m then
      (match stepTrisAt k false tris with
       | none => true
       | some trisLo => checkTreeAt rhs (k + 1) m lo trisLo) &&
      (match stepTrisAt k true tris with
       | none => true
       | some trisHi => checkTreeAt rhs (k + 1) m hi trisHi)
    else false

/-- Splitting identity for `checkTreeAt` at an internal `.node lo hi` (for `k < m`), allowing
large depth-14/15 checks to be decomposed into smaller subtrees. -/
@[simp]
theorem checkTreeAt_node (rhs : Int) {k m : Nat} (hk : k < m)
    (lo hi : PolyTree) (tris : List (List Nat)) :
    checkTreeAt rhs k m (.node lo hi) tris =
      ((match stepTrisAt k false tris with
        | none => true
        | some trisLo => checkTreeAt rhs (k + 1) m lo trisLo) &&
       (match stepTrisAt k true tris with
        | none => true
        | some trisHi => checkTreeAt rhs (k + 1) m hi trisHi)) := by
  simp [checkTreeAt, hk]

private theorem avoidsListConfigs_of_stepTrisAt_false {m : Nat} {k : Nat}
    {tris trisLo : List (List Nat)} {Y : Finset (Fin m)}
    (hY : AvoidsListConfigs tris Y)
    (hstep : stepTrisAt k false tris = some trisLo) :
    AvoidsListConfigs trisLo Y := by
  simp only [stepTrisAt, Bool.false_eq_true, ↓reduceIte] at hstep
  split_ifs at hstep
  cases hstep
  intro T hT
  rw [List.mem_filter] at hT
  exact hY T hT.1

private theorem avoidsListConfigs_of_stepTrisAt_true {m : Nat} {k : Nat} (hk : k < m)
    {tris trisHi : List (List Nat)} {Y : Finset (Fin m)}
    (hY : AvoidsListConfigs tris Y) (hk_in : (⟨k, hk⟩ : Fin m) ∈ Y)
    (hstep : stepTrisAt k true tris = some trisHi) :
    AvoidsListConfigs trisHi Y := by
  simp only [stepTrisAt, ↓reduceIte] at hstep
  split_ifs at hstep
  cases hstep
  intro T hT
  rw [List.mem_map] at hT
  obtain ⟨T₀, hT₀, rfl⟩ := hT
  obtain ⟨i, hiT₀, hiY⟩ := hY T₀ hT₀
  refine ⟨i, List.mem_filter.mpr ⟨hiT₀, ?_⟩, hiY⟩
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact hiY hk hk_in

private theorem false_of_stepTrisAt_none {m : Nat} {k : Nat} (hk : k < m)
    (inSet : Bool) {tris : List (List Nat)} {Y : Finset (Fin m)}
    (hY : AvoidsListConfigs tris Y)
    (hin : inSet = true → (⟨k, hk⟩ : Fin m) ∈ Y)
    (hstep : stepTrisAt k inSet tris = none) : False := by
  simp only [stepTrisAt] at hstep
  split_ifs at hstep with h_empty h_in h_empty'
  · rw [List.any_eq_true] at h_empty
    obtain ⟨T, hT, hT_empty⟩ := h_empty
    obtain ⟨i, hiT, _⟩ := hY T hT
    rw [List.isEmpty_iff] at hT_empty
    subst hT_empty
    cases hiT
  · rw [List.any_eq_true] at h_empty'
    obtain ⟨T', hT', hT'_empty⟩ := h_empty'
    rw [List.mem_map] at hT'
    obtain ⟨T, hT, rfl⟩ := hT'
    obtain ⟨i, hiT, hiY⟩ := hY T hT
    rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hT'_empty
    have h_eq : i = k := by
      have h_false := hT'_empty i hiT
      simpa using h_false
    subst h_eq
    exact hiY hk (hin h_in)

private theorem PolyTree.evalAt_le_of_checkTreeAt {rhs : Int} {k m : Nat} {t : PolyTree}
    {tris : List (List Nat)} {Y : Finset (Fin m)}
    (hcheck : checkTreeAt rhs k m t tris = true) (hY : AvoidsListConfigs tris Y) :
    t.evalAt k m Y ≤ rhs := by
  induction t generalizing k tris with
  | zero =>
    simpa [checkTreeAt] using hcheck
  | const c =>
    simpa [checkTreeAt] using hcheck
  | node lo hi ih_lo ih_hi =>
    simp only [checkTreeAt] at hcheck
    split_ifs at hcheck with hk
    rw [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hcheck_lo, hcheck_hi⟩
    simp only [PolyTree.evalAt, hk, dite_true]
    split_ifs with hkY
    · cases hstep : stepTrisAt k true tris with
      | none => exact absurd hstep fun hs ↦ false_of_stepTrisAt_none hk true hY (fun _ ↦ hkY) hs
      | some trisHi =>
        rw [hstep] at hcheck_hi
        exact ih_hi hcheck_hi (avoidsListConfigs_of_stepTrisAt_true hk hY hkY hstep)
    · cases hstep : stepTrisAt k false tris with
      | none => exact absurd hstep fun hs ↦ false_of_stepTrisAt_none hk false hY (by simp) hs
      | some trisLo =>
        rw [hstep] at hcheck_lo
        exact ih_lo hcheck_lo (avoidsListConfigs_of_stepTrisAt_false hY hstep)

/-- Soundness of `checkTreeAt`: if `checkTreeAt rhs 0 m t tris = true` and `Y : Finset (Fin m)`
avoids every forbidden configuration `T ∈ tris`, then `t.eval m Y ≤ rhs`. -/
theorem PolyTree.eval_le_of_checkTreeAt {rhs : Int} {m : Nat} {t : PolyTree}
    {tris : List (List Nat)} {Y : Finset (Fin m)}
    (hcheck : checkTreeAt rhs 0 m t tris = true) (hY : AvoidsListConfigs tris Y) :
    t.eval m Y ≤ rhs :=
  PolyTree.evalAt_le_of_checkTreeAt hcheck hY

/-- Pointwise bound on `gammaAgg X γ {x₀}` from a direct dual-score upper bound on all
`tris`-avoiding subsets of `Fin m`, for any feasible solution `γ` of the abstract probe LP. -/
theorem IsAbstractProbeFeasible.gammaAgg_le_of_scoreBound {α : Type*}
    {Congr : Finset α → Finset α → Prop} {F : Set (Finset α)} {X : Finset α}
    {x₀ : α} {γ : Finset α → ℝ} (hγ : IsAbstractProbeFeasible Congr F X γ)
    {m : Nat} (pts : Fin m → α) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (rows : List (DualCongruenceRow m))
    (hrows_mem : ∀ r ∈ rows, (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ rows, ∀ U V : Finset α,
      (U : Set α) = pts '' (r.lhs.toFinset : Set (Fin m)) →
      (V : Set α) = pts '' (r.rhs.toFinset : Set (Fin m)) → Congr U V)
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hbound : ∀ Y' : Finset (Fin m), AvoidsListConfigs tris Y' →
      (if i₀ ∈ Y' then D else 0) +
        (rows.map fun r ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0))).sum ≤ rhs) :
    gammaAgg X γ {x₀} ≤ (rhs : ℝ) / D := by
  classical
  have hD_pos : (0 : ℝ) < D := Int.cast_pos.mpr hD
  let pullback : Finset α → Finset (Fin m) :=
    fun Y ↦ Finset.univ.filter (fun i ↦ pts i ∈ Y)
  have h_mem_pullback : ∀ Y i, i ∈ pullback Y ↔ pts i ∈ Y := fun Y i ↦ by simp [pullback]
  have h_agg_eq : ∀ L : List (Fin m), gammaAgg X γ (L.toFinset.image pts) =
      ∑ Y ∈ X.powerset, γ Y * (if ∀ i ∈ L, i ∈ pullback Y then (1 : ℝ) else 0) := by
    intro L
    rw [gammaAgg_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have h_iff : L.toFinset.image pts ⊆ Y ↔ ∀ i ∈ L, i ∈ pullback Y := by
      simp [Finset.subset_iff, h_mem_pullback]
    simp only [h_iff]; split_ifs <;> ring
  have h_obj_eq : gammaAgg X γ {x₀} =
      ∑ Y ∈ X.powerset, γ Y * (if i₀ ∈ pullback Y then (1 : ℝ) else 0) := by
    rw [gammaAgg_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have h_iff : ({x₀} : Finset α) ⊆ Y ↔ i₀ ∈ pullback Y := by
      simp [Finset.singleton_subset_iff, h_mem_pullback, hi₀]
    simp only [h_iff]; split_ifs <;> ring
  let score : Finset (Fin m) → Int := fun Y' ↦
    (if i₀ ∈ Y' then D else 0) + (rows.map fun r ↦
      r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
        (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0))).sum
  have h_rows_sum_zero :
      (rows.map fun r ↦ (r.coeff : ℝ) * (gammaAgg X γ (r.lhs.toFinset.image pts) -
        gammaAgg X γ (r.rhs.toFinset.image pts))).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have h_lhs_mem : r.lhs.toFinset.image pts ∈ X.powerset := by
      rw [Finset.mem_powerset, Finset.image_subset_iff]
      exact fun i hi ↦ (hrows_mem r hr).1 i (List.mem_toFinset.mp hi)
    have h_rhs_mem : r.rhs.toFinset.image pts ∈ X.powerset := by
      rw [Finset.mem_powerset, Finset.image_subset_iff]
      exact fun i hi ↦ (hrows_mem r hr).2 i (List.mem_toFinset.mp hi)
    have h_congr := hrows_congr r hr (r.lhs.toFinset.image pts) (r.rhs.toFinset.image pts)
      (by simp) (by simp)
    rw [hγ.congr_eq _ h_lhs_mem _ h_rhs_mem h_congr, sub_self, mul_zero]
  have h_sum_map : ∀ (rs : List (DualCongruenceRow m)),
      (rs.map fun r ↦ ∑ Y ∈ X.powerset, γ Y * ((r.coeff : ℝ) *
        ((if ∀ i ∈ r.lhs, i ∈ pullback Y then (1 : ℝ) else 0) -
          (if ∀ i ∈ r.rhs, i ∈ pullback Y then (1 : ℝ) else 0)))).sum =
        ∑ Y ∈ X.powerset, γ Y * (rs.map fun r ↦ (r.coeff : ℝ) *
          ((if ∀ i ∈ r.lhs, i ∈ pullback Y then (1 : ℝ) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ pullback Y then (1 : ℝ) else 0))).sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib, mul_add]
  have h_lin : (D : ℝ) * gammaAgg X γ {x₀} =
      ∑ Y ∈ X.powerset, γ Y * (score (pullback Y) : ℝ) := by
    calc (D : ℝ) * gammaAgg X γ {x₀}
        = (D : ℝ) * gammaAgg X γ {x₀} +
            (rows.map fun r ↦ (r.coeff : ℝ) * (gammaAgg X γ (r.lhs.toFinset.image pts) -
              gammaAgg X γ (r.rhs.toFinset.image pts))).sum := by rw [h_rows_sum_zero, add_zero]
      _ = ∑ Y ∈ X.powerset, γ Y * (if i₀ ∈ pullback Y then (D : ℝ) else 0) +
            (rows.map fun r ↦ ∑ Y ∈ X.powerset, γ Y * ((r.coeff : ℝ) *
              ((if ∀ i ∈ r.lhs, i ∈ pullback Y then (1 : ℝ) else 0) -
                (if ∀ i ∈ r.rhs, i ∈ pullback Y then (1 : ℝ) else 0)))).sum := by
          congr 1
          · rw [h_obj_eq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun Y _ ↦ by split_ifs <;> ring
          · congr 1
            refine List.map_congr_left fun r _ ↦ ?_
            rw [h_agg_eq r.lhs, h_agg_eq r.rhs, ← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun Y _ ↦ by ring
      _ = ∑ Y ∈ X.powerset, γ Y * (score (pullback Y) : ℝ) := by
          rw [h_sum_map rows, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          rw [← mul_add]; congr 1; simp only [score, Int.cast_add]; congr 1
          · split_ifs <;> simp
          · rw [Int.cast_list_sum, List.map_map]
            refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
            simp only [Function.comp_def, Int.cast_mul, Int.cast_sub]; split_ifs <;> simp
  have h_le : (D : ℝ) * gammaAgg X γ {x₀} ≤ (rhs : ℝ) := by
    rw [h_lin]
    calc ∑ Y ∈ X.powerset, γ Y * (score (pullback Y) : ℝ)
        ≤ ∑ Y ∈ X.powerset, γ Y * (rhs : ℝ) := by
          refine Finset.sum_le_sum fun Y hY ↦ ?_
          by_cases hY_indep : IsFamilyIndependent F Y
          · have h_avoids : AvoidsListConfigs tris (pullback Y) := by
              intro T hT
              obtain ⟨P, hP, hPT⟩ := htris T hT
              have hP_not_sub : ¬ (P : Set α) ⊆ (Y : Set α) := hY_indep P hP
              rw [Set.not_subset] at hP_not_sub
              obtain ⟨x, hxP, hxY⟩ := hP_not_sub
              obtain ⟨i, hiT, hi_lt, hpts_eq⟩ := hPT x hxP
              exact ⟨i, hiT, fun h ↦ by
                have h_fin_eq : (⟨i, h⟩ : Fin m) = ⟨i, hi_lt⟩ := rfl
                rw [h_fin_eq, h_mem_pullback, hpts_eq]; exact hxY⟩
            exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hbound (pullback Y) h_avoids))
              (hγ.nonneg Y hY)
          · simp [hγ.zero_of_not_indep Y hY hY_indep]
      _ = (rhs : ℝ) := by rw [← Finset.sum_mul, hγ.sum_eq_one, one_mul]
  exact (le_div_iff₀' hD_pos).mpr h_le

/-- Pointwise bound on `gammaAgg X γ {x₀}` from a `PolyTree` dual certificate for any feasible
solution `γ` of the abstract probe LP. -/
theorem IsAbstractProbeFeasible.gammaAgg_le_of_polyTree {α : Type*}
    {Congr : Finset α → Finset α → Prop} {F : Set (Finset α)} {X : Finset α}
    {x₀ : α} {γ : Finset α → ℝ} (hγ : IsAbstractProbeFeasible Congr F X γ)
    {m : Nat} (pts : Fin m → α) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (rows : List (DualCongruenceRow m))
    (hrows_mem : ∀ r ∈ rows, (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ rows, ∀ U V : Finset α,
      (U : Set α) = pts '' (r.lhs.toFinset : Set (Fin m)) →
      (V : Set α) = pts '' (r.rhs.toFinset : Set (Fin m)) → Congr U V)
    (t : PolyTree)
    (ht_eval : ∀ Y' : Finset (Fin m),
      (if i₀ ∈ Y' then D else 0) +
        (rows.map fun r ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0))).sum ≤ t.eval m Y')
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hcheck : checkTreeAt rhs 0 m t tris = true) :
    gammaAgg X γ {x₀} ≤ (rhs : ℝ) / D :=
  hγ.gammaAgg_le_of_scoreBound pts i₀ hi₀ hD rows hrows_mem hrows_congr tris htris
    fun Y' hY' ↦ (ht_eval Y').trans (PolyTree.eval_le_of_checkTreeAt hcheck hY')

/-- Upper bound on `finiteProbeLPVal` certified by a `PolyTree` and `checkTreeAt`. -/
theorem finiteProbeLPVal_le_of_polyTree {α : Type*}
    {Congr : Finset α → Finset α → Prop} {F : Set (Finset α)} {X : Finset α} {x₀ : α}
    {m : Nat} (pts : Fin m → α) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs) (rows : List (DualCongruenceRow m))
    (hrows_mem : ∀ r ∈ rows, (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ rows, ∀ U V : Finset α,
      (U : Set α) = pts '' (r.lhs.toFinset : Set (Fin m)) →
      (V : Set α) = pts '' (r.rhs.toFinset : Set (Fin m)) → Congr U V)
    (t : PolyTree)
    (ht_eval : ∀ Y' : Finset (Fin m),
      (if i₀ ∈ Y' then D else 0) +
        (rows.map fun r ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0))).sum ≤ t.eval m Y')
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hcheck : checkTreeAt rhs 0 m t tris = true) :
    finiteProbeLPVal Congr F X x₀ ≤ (rhs : ℝ) / D := by
  refine Real.sSup_le ?_ (div_nonneg (by exact_mod_cast hrhs) (Int.cast_pos.mpr hD).le)
  rintro _ ⟨γ, hγ, rfl⟩
  exact hγ.gammaAgg_le_of_scoreBound pts i₀ hi₀ hD rows hrows_mem hrows_congr tris htris
    fun Y' hY' ↦ (ht_eval Y').trans (PolyTree.eval_le_of_checkTreeAt hcheck hY')

/-- Upper bound on `finiteProbeLPVal` directly from a list of `DualCongruenceRow`s via
`PolyTree.ofDualRows` and `checkTreeAt`. -/
theorem finiteProbeLPVal_le_of_dualRows {α : Type*}
    {Congr : Finset α → Finset α → Prop} {F : Set (Finset α)} {X : Finset α} {x₀ : α}
    {m : Nat} (pts : Fin m → α) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs) (rows : List (DualCongruenceRow m))
    (hrows_mem : ∀ r ∈ rows, (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ rows, ∀ U V : Finset α,
      (U : Set α) = pts '' (r.lhs.toFinset : Set (Fin m)) →
      (V : Set α) = pts '' (r.rhs.toFinset : Set (Fin m)) → Congr U V)
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hcheck : checkTreeAt rhs 0 m (PolyTree.ofDualRows m i₀ D rows) tris = true) :
    finiteProbeLPVal Congr F X x₀ ≤ (rhs : ℝ) / D :=
  finiteProbeLPVal_le_of_polyTree pts i₀ hi₀ hD hrhs rows hrows_mem hrows_congr
    (PolyTree.ofDualRows m i₀ D rows)
    (fun Y' ↦ (PolyTree.eval_ofDualRows m i₀ D rows Y').ge)
    tris htris hcheck

/-- Upper bound on the compact-space `probeLPVal` certified by a `PolyTree` and `checkTreeAt`. -/
theorem probeLPVal_le_of_polyTree {G S : Type*} [SMul G S]
    {F : Set (Finset S)} {X : Finset S} {x₀ : S}
    {m : Nat} (pts : Fin m → S) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs) (rows : List (DualCongruenceRow m))
    (hrows_mem : ∀ r ∈ rows, (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ rows,
      ∃ h : G, (pts '' (r.rhs.toFinset : Set (Fin m))) =
        (h • ·) '' (pts '' (r.lhs.toFinset : Set (Fin m))))
    (t : PolyTree)
    (ht_eval : ∀ Y' : Finset (Fin m),
      (if i₀ ∈ Y' then D else 0) +
        (rows.map fun r ↦
          r.coeff * ((if ∀ i ∈ r.lhs, i ∈ Y' then (1 : Int) else 0) -
            (if ∀ i ∈ r.rhs, i ∈ Y' then (1 : Int) else 0))).sum ≤ t.eval m Y')
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hcheck : checkTreeAt rhs 0 m t tris = true) :
    probeLPVal G F X x₀ ≤ (rhs : ℝ) / D := by
  rw [probeLPVal_eq_finiteProbeLPVal]
  refine finiteProbeLPVal_le_of_polyTree pts i₀ hi₀ hD hrhs rows hrows_mem ?_ t ht_eval
    tris htris hcheck
  intro r hr U V hU hV
  rw [hU, hV]
  exact hrows_congr r hr

/-- Upper bound on the compact-space `probeLPVal` directly from a list of `DualCongruenceRow`s via
`PolyTree.ofDualRows` and `checkTreeAt`. -/
theorem probeLPVal_le_of_dualRows {G S : Type*} [SMul G S]
    {F : Set (Finset S)} {X : Finset S} {x₀ : S}
    {m : Nat} (pts : Fin m → S) (i₀ : Fin m) (hi₀ : pts i₀ = x₀)
    {D rhs : Int} (hD : 0 < D) (hrhs : 0 ≤ rhs) (rows : List (DualCongruenceRow m))
    (hrows_mem : ∀ r ∈ rows, (∀ i ∈ r.lhs, pts i ∈ X) ∧ (∀ i ∈ r.rhs, pts i ∈ X))
    (hrows_congr : ∀ r ∈ rows,
      ∃ h : G, (pts '' (r.rhs.toFinset : Set (Fin m))) =
        (h • ·) '' (pts '' (r.lhs.toFinset : Set (Fin m))))
    (tris : List (List Nat))
    (htris : ∀ T ∈ tris, ∃ P ∈ F,
      ∀ x ∈ P, ∃ i ∈ T, ∃ h : i < m, pts ⟨i, h⟩ = x)
    (hcheck : checkTreeAt rhs 0 m (PolyTree.ofDualRows m i₀ D rows) tris = true) :
    probeLPVal G F X x₀ ≤ (rhs : ℝ) / D := by
  rw [probeLPVal_eq_finiteProbeLPVal]
  refine finiteProbeLPVal_le_of_dualRows pts i₀ hi₀ hD hrhs rows hrows_mem ?_ tris htris
    hcheck
  intro r hr U V hU hV
  rw [hU, hV]
  exact hrows_congr r hr

end DualLPAndPolyTree

end MeasureTheory

end Papers.arxiv_2611_23097
