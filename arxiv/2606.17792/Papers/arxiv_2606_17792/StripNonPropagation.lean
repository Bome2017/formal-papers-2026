module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Early, Stanislav Volkov, "The Loss of
   Tension in an Infinite Membrane with Holes of Decaying Spatial Density", arXiv:2606.17792,
   https://arxiv.org/abs/2606.17792. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17792.Model
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import Mathlib.Probability.BorelCantelli

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Connected.Clopen
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Non-Propagation Regimes for Planar Membrane Loss of Tension

This module formalizes Section 3 (Non-propagation) of Early and Volkov (`arXiv:2606.17792`),
establishing almost-sure survival `L_∞ ≠ ℝ²` of the infinite membrane under two spatial
decay regimes for the inhomogeneous Poisson hole intensity `λ(z)` (finite total intensity,
and integrable antitone radial bound with bounded connected components).

## Source correspondence

- `article.tex`:
  - Proposition 3.1 (`\label{prop2}`, `\label{eqfinite}`):
    `Papers.«arxiv-2606.17792».nonDestruction_of_finite_intensity`,
    `Papers.«arxiv-2606.17792».unitDisc_nonDestruction_of_finite_intensity`.
  - Theorem 3.2 (`\label{th3}`):
    `Papers.«arxiv-2606.17792».nonDestruction_of_integrable_antitone_radial_bound`.
  - Corollary 3.3:
    `Papers.«arxiv-2606.17792».ae_isBounded_connectedComponentIn_lossLimit`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2606_17792

/-! ### Poisson void, independence, and planar Lebesgue helpers -/

private def planeMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma volume_preserving_planeMeasEquiv :
    MeasurePreserving planeMeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma mem_support_open_ne_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {x : α} (hx : x ∈ μ.support) {U : Set α} (hU : IsOpen U) (hxU : x ∈ U) :
    μ U ≠ 0 := fun h0 ↦
  (μ.support_subset_of_isClosed hU.isClosed_compl (by rw [mem_ae_iff, compl_compl]; exact h0))
    hx hxU

private lemma mem_support_of_open_ne_zero {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α]
    {μ : Measure α} {x : α} (h : ∀ U, IsOpen U → x ∈ U → μ U ≠ 0) :
    x ∈ μ.support := by
  by_contra hnot
  exact h (μ.supportᶜ) μ.isClosed_support.isOpen_compl hnot μ.measure_compl_support

private lemma support_map_of_isClosedEmbedding {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) {f : α → β} (hf : Topology.IsClosedEmbedding f) :
    (μ.map f).support = f '' μ.support := by
  apply Subset.antisymm
  · have hclosed : IsClosed (f '' μ.support) := hf.isClosedMap _ μ.isClosed_support
    refine (μ.map f).support_subset_of_isClosed hclosed ?_
    rw [mem_ae_iff, Measure.map_apply hf.measurable hclosed.isOpen_compl.measurableSet,
      preimage_compl, hf.injective.preimage_image]
    exact μ.measure_compl_support
  · rintro _ ⟨x, hx, rfl⟩
    refine mem_support_of_open_ne_zero fun U hU hfxU ↦ ?_
    rw [Measure.map_apply hf.measurable hU.measurableSet]
    exact mem_support_open_ne_zero hx (hf.continuous.isOpen_preimage U hU) hfxU

private lemma isBounded_biUnion_finite {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set (EuclideanSpace ℝ (Fin 2))} (hf : ∀ i ∈ s, Bornology.IsBounded (f i)) :
    Bornology.IsBounded (⋃ i ∈ s, f i) :=
  (Bornology.isBounded_biUnion hs).mpr hf

section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma iIndepSet_measure_eq_zero
    (h : IsPoissonRandomMeasure P N Λ) {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) :
    ProbabilityTheory.iIndepSet (fun n ↦ {ω | N ω (A n) = 0}) P := by
  refine (ProbabilityTheory.iIndepSet_iff_meas_biInter fun n ↦
    (Measure.measurable_coe (hA n)).comp h.measurable (measurableSet_singleton 0)).mpr fun S ↦ ?_
  exact (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (h.iIndepFun_eval hA hd)) S (sets := fun _ ↦ {0}) fun _ _ ↦ measurableSet_singleton 0

private lemma prob_measure_eq_zero_of_lt_top
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    P {ω | N ω A = 0} = ENNReal.ofReal (Real.exp (-(Λ A).toReal)) := by
  change P (((fun μ : Measure X ↦ μ A) ∘ N) ⁻¹' {0}) = _
  rw [← Measure.map_apply ((Measure.measurable_coe hA).comp h.measurable)
      (measurableSet_singleton 0),
    show Measure.map ((fun μ : Measure X ↦ μ A) ∘ N) P = Measure.map (fun ω ↦ N ω A) P from rfl,
    (h.hasLaw hA hfin).map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
    show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} by ext n; simp, poissonMeasure_singleton]
  simp [ENNReal.toReal]

private lemma prob_measure_ge_two_le_sq
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    P {ω | (2 : ℝ≥0∞) ≤ N ω A} ≤ ENNReal.ofReal ((Λ A).toReal ^ 2) := by
  let r : ℝ≥0 := (Λ A).toNNReal
  change P (((fun μ : Measure X ↦ μ A) ∘ N) ⁻¹' Set.Ici (2 : ℝ≥0∞)) ≤ _
  rw [← Measure.map_apply ((Measure.measurable_coe hA).comp h.measurable) measurableSet_Ici,
    show Measure.map ((fun μ : Measure X ↦ μ A) ∘ N) P = Measure.map (fun ω ↦ N ω A) P from rfl,
    (h.hasLaw hA hfin).map_eq, Measure.map_apply Measurable.of_discrete measurableSet_Ici,
    show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ici (2 : ℝ≥0∞) = ({0, 1} : Set ℕ)ᶜ by
      ext n; simp only [mem_preimage, mem_Ici, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      norm_cast; omega,
    prob_compl_eq_one_sub (by measurability), ← singleton_union,
    measure_union (by simp) (measurableSet_singleton 1),
    poissonMeasure_singleton r 0, poissonMeasure_singleton r 1]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, r, ENNReal.toReal]
  have hnonneg0 : 0 ≤ Real.exp (-↑(Λ A).toNNReal) := Real.exp_nonneg _
  have hnonneg1 : 0 ≤ Real.exp (-↑(Λ A).toNNReal) * ↑(Λ A).toNNReal :=
    mul_nonneg hnonneg0 (NNReal.coe_nonneg _)
  rw [← ENNReal.ofReal_add hnonneg0 hnonneg1, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (add_nonneg hnonneg0 hnonneg1)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.add_one_le_exp (-↑(Λ A).toNNReal), NNReal.coe_nonneg (Λ A).toNNReal,
    sq_nonneg (↑(Λ A).toNNReal : ℝ)]

end

private lemma prob_eq_zero_of_ae_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Set (EuclideanSpace ℝ (Fin 2))} (hae : ∀ᵐ ω ∂P, S ω ≠ Set.univ) :
    P {ω | S ω = Set.univ} = 0 := by
  rw [ae_iff] at hae; simpa [ne_eq, not_not] using hae

/-! ### Proposition 3.1: Finite total intensity (`\label{prop2}`) -/

private lemma finite_support_of_isIntegerValued_of_isFiniteMeasure
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ.IsIntegerValued) :
    μ.support.Finite := by
  have hsum : μ Set.univ =
      ∑' _ : Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊, (1 : ℝ≥0∞) := by
    conv_lhs => rw [hμ.eq_sum_dirac]
    rw [Measure.sum_apply _ MeasurableSet.univ]; simp [Measure.dirac_apply' _ MeasurableSet.univ]
  have hfin_ι : Finite (Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊) := by
    by_contra hinf
    have hinf' : Infinite (Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊) :=
      not_finite_iff_infinite.mp hinf
    rw [ENNReal.tsum_const, @ENat.card_eq_top_of_infinite _ hinf'] at hsum
    simp [measure_ne_top μ Set.univ] at hsum
  have hfin_pos : Finite μ.positiveSingletons := Finite.of_surjective
      (Sigma.fst : (Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : X)}).toNNReal⌋₊) → _) fun x ↦ by
    have hx_one := hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ x).mp x.2)
    have hx_nn : 1 ≤ (μ {(x : X)}).toNNReal := by
      rw [← ENNReal.coe_toNNReal (measure_ne_top μ {(x : X)})] at hx_one; exact_mod_cast hx_one
    exact ⟨⟨x, ⟨0, Nat.floor_pos.mpr hx_nn⟩⟩, rfl⟩
  rw [hμ.support_eq_positiveSingletons]; exact Set.toFinite _

section

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [PolishSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × E)}
  {Λ : Measure (EuclideanSpace ℝ (Fin 2))} {μH : Measure E} [IsProbabilityMeasure μH]
  {shape : E → Set (EuclideanSpace ℝ (Fin 2))}

/-- Almost-sure non-destruction under finite total intensity (Proposition 3.1, `\label{prop2}`):
if `Λ(ℝ²) < ∞`, then almost surely `L_∞ ≠ ℝ²`. -/
theorem ae_nonDestruction_of_finite_intensity
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH))
    (hshape : ∀ e, IsHole (shape e) 0) (hΛ : Λ Set.univ < ∞) :
    ∀ᵐ ω ∂P, lossLimit (markedHoleInitial shape (M ω)) ≠ Set.univ := by
  have hΛ_fin : IsFiniteMeasure Λ := ⟨hΛ⟩
  have hprod_fin : (Λ.prod μH) Set.univ < ∞ := by
    rw [← univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_lt_top hΛ (measure_lt_top μH Set.univ)
  filter_upwards [hM.ae_lt_top MeasurableSet.univ hprod_fin, hM.ae_isIntegerValued] with
    ω hω_fin hω_int
  have hsupp_fin : (M ω).support.Finite :=
    @finite_support_of_isIntegerValued_of_isFiniteMeasure _ _ _ _ _ (M ω) ⟨hω_fin⟩ hω_int
  obtain ⟨R, hR⟩ := (isBounded_biUnion_finite hsupp_fin
    fun p _ ↦ (hshape p.2).isBounded.vadd p.1).subset_closedBall 0
  rw [← markedHoleInitial_def] at hR
  intro huniv
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2))
    ((Metric.isBounded_closedBall (x := 0) (r := R)).subset
      (huniv ▸ lossLimit_subset_of_convex (convex_closedBall 0 R) hR))

/-- Proposition 3.1 (`\label{prop2}`, `\label{eqfinite}`): if the spatial intensity measure `Λ` has
finite total mass `Λ(ℝ²) < ∞`, then `ℙ(L_∞ = ℝ²) = 0`. -/
theorem nonDestruction_of_finite_intensity
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH))
    (hshape : ∀ e, IsHole (shape e) 0) (hΛ : Λ Set.univ < ∞) :
    P {ω | lossLimit (markedHoleInitial shape (M ω)) = Set.univ} = 0 :=
  prob_eq_zero_of_ae_ne (ae_nonDestruction_of_finite_intensity hM hshape hΛ)

end

/-- Specialization of Proposition 3.1 to unit-disc holes. -/
theorem unitDisc_nonDestruction_of_finite_intensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Λ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hN : IsPoissonRandomMeasure P N Λ) (hΛ : Λ Set.univ < ∞) :
    P {ω | lossLimit (unitDiscInitial (N ω)) = Set.univ} = 0 := by
  let emb : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × Unit := fun z ↦ (z, ())
  have hemb_meas : Measurable emb := by fun_prop
  have hmap : Λ.map emb = Λ.prod (Measure.dirac ()) := by
    ext s hs; rw [Measure.map_apply hemb_meas hs, Measure.prod_apply hs,
      ← lintegral_indicator_one (hemb_meas hs)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : (z, ()) ∈ s <;>
      simp [emb, hz, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
  have hM : IsPoissonRandomMeasure P (fun ω ↦ (N ω).map emb) (Λ.prod (Measure.dirac ())) := by
    simpa [hmap] using hN.map hemb_meas
  have hsupp : ∀ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      markedHoleInitial (fun _ : Unit ↦ Metric.closedBall 0 1) (μ.map emb) =
        unitDiscInitial μ := fun μ ↦ by
    have hemb_ce : Topology.IsClosedEmbedding emb :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (by fun_prop) (fun a b h ↦ (Prod.mk.inj h).1) fun s hs ↦ by
          rw [show emb '' s = s ×ˢ ({()} : Set Unit) by ext ⟨z, u⟩; simp [emb]]
          exact hs.prod isClosed_singleton
    rw [markedHoleInitial_def, unitDiscInitial_def, support_map_of_isClosedEmbedding μ hemb_ce]
    ext w; simp [emb, Metric.mem_closedBall, dist_eq_norm]
  refine prob_eq_zero_of_ae_ne ?_
  filter_upwards [ae_nonDestruction_of_finite_intensity (μH := Measure.dirac ())
    hM (fun _ ↦ IsHole.closedBall 0 zero_lt_one) hΛ] with ω hω
  rwa [hsupp (N ω)] at hω

/-! ### Theorem 3.2 and Corollary 3.3: Integrable antitone radial bound (`\label{th3}`) -/

private def axisStrip (idx : Fin 2) (sgn D : ℝ) (h : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 2 * D * (h : ℝ) < sgn * z idx ∧ sgn * z idx ≤ 2 * D * ((h : ℝ) + 1)}

private lemma measurableSet_axisStrip (idx : Fin 2) (sgn D : ℝ) (h : ℕ) :
    MeasurableSet (axisStrip idx sgn D h) :=
  measurableSet_Ioc.preimage (by fun_prop)

private lemma pairwise_disjoint_axisStrip (idx : Fin 2) (sgn : ℝ) {D : ℝ} (hD : 0 < D) :
    Pairwise (Disjoint on axisStrip idx sgn D) := by
  intro h₁ h₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (h₁ : ℝ) + 1 ≤ (h₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [hz₁.2, hz₂.1]
  · have : (h₂ : ℝ) + 1 ≤ (h₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [hz₂.2, hz₁.1]

private lemma lossLimit_disjoint_hyperplane_of_empty_axisStrip
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {shape : E → Set (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    (hshape : ∀ e, IsHole (shape e) 0 ∧ Metric.diam (shape e) < D)
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × E)}
    {idx : Fin 2} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {h : ℕ}
    (hempty : μ (axisStrip idx sgn D h ×ˢ Set.univ) = 0) :
    ∀ w ∈ lossLimit (markedHoleInitial shape μ), sgn * w idx ≠ 2 * D * (h : ℝ) + D := by
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {w | sgn * w idx < 2 * D * (h : ℝ) + D}
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {w | 2 * D * (h : ℝ) + D < sgn * w idx}
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ sgn * w idx) := by fun_prop
  have hlin : IsLinearMap ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ sgn * w idx) :=
    ⟨fun x y ↦ by simp [mul_add], fun c x ↦ by simp; ring⟩
  let Sopen : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | 2 * D * (h : ℝ) < sgn * z idx ∧ sgn * z idx < 2 * D * ((h : ℝ) + 1)}
  have hempty_open : μ (Sopen ×ˢ (Set.univ : Set E)) = 0 :=
    measure_mono_null (Set.prod_mono
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (hz : _ ∈ Sopen) ↦
        (⟨hz.1, hz.2.le⟩ : _ ∈ axisStrip idx sgn D h))
      Set.Subset.rfl) hempty
  have hA : markedHoleInitial shape μ ⊆ U₁ ∪ U₂ := by
    rw [markedHoleInitial_def]
    refine iUnion₂_subset fun p hp w hw ↦ ?_
    rcases Set.mem_vadd_set.mp hw with ⟨y, hy, hyw⟩
    have hp_not : p ∉ Sopen ×ˢ (Set.univ : Set E) := fun hmem ↦
      mem_support_open_ne_zero hp
        (((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)).prod
          isOpen_univ) hmem hempty_open
    have hw_sub : w - p.1 ∈ shape p.2 := by
      rw [← hyw]; simpa [vadd_eq_add] using hy
    have hdist : ‖w - p.1‖ < D :=
      (by simpa [Metric.mem_closedBall] using
        (hshape p.2).1.subset_closedBall_diam hw_sub : ‖w - p.1‖ ≤ _).trans_lt (hshape p.2).2
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hcoord : |sgn * w idx - sgn * p.1 idx| < D := by
      rw [show sgn * w idx - sgn * p.1 idx = sgn * (w - p.1) idx by simp [mul_sub],
        abs_mul, habs_sgn, one_mul]
      exact (PiLp.norm_apply_le (w - p.1) idx).trans_lt hdist
    rw [abs_lt] at hcoord
    by_cases h1 : 2 * D * (h : ℝ) < sgn * p.1 idx
    · right; change 2 * D * (h : ℝ) + D < sgn * w idx
      have h2 : 2 * D * ((h : ℝ) + 1) ≤ sgn * p.1 idx := by
        by_contra hlt; push Not at hlt; exact hp_not ⟨⟨h1, hlt⟩, mem_univ _⟩
      linarith
    · left; change sgn * w idx < 2 * D * (h : ℝ) + D; linarith [not_lt.mp h1]
  have hlim := lossLimit_subset_union_of_isOpen_disjoint
    (isOpen_lt hcont continuous_const) (isOpen_lt continuous_const hcont)
    (convex_halfSpace_lt hlin _) (convex_halfSpace_gt hlin _)
    (Set.disjoint_left.mpr fun w (hw₁ : sgn * w idx < _) (hw₂ : _ < sgn * w idx) ↦ by linarith) hA
  intro w hw heq
  rcases hlim hw with (hw₁ : sgn * w idx < _) | (hw₂ : _ < sgn * w idx) <;> linarith

private lemma antitoneOn_nonneg_of_integrableOn_Ioi {f : ℝ → ℝ} {r₀ : ℝ}
    (hf_anti : AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0)) :
    ∀ r ≥ r₀, 0 ≤ f r := by
  intro r hr
  by_contra hlt; push Not at hlt
  let R₁ := max r 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ -f r) (Set.Ioi R₁) := by
    refine (hf_int.mono_set (Set.Ioi_subset_Ioi hR₁_pos.le)).norm.mono'
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hrt : r ≤ t := (le_max_left r 1).trans ht.le
    simp only [Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hlt),
      abs_of_neg (lt_of_le_of_lt (hf_anti hr (hr.trans hrt) hrt) hlt)]
    linarith [hf_anti hr (hr.trans hrt) hrt]
  have hfin := hint_const.hasFiniteIntegral
  dsimp [HasFiniteIntegral] at hfin
  rw [setLIntegral_const, ENNReal.mul_lt_top_iff] at hfin
  simp [Real.volume_Ioi, hlt.ne] at hfin

private lemma tendsto_antitoneOn_zero_of_integrableOn_Ioi {f : ℝ → ℝ} {r₀ : ℝ}
    (hf_anti : AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hnonneg := antitoneOn_nonneg_of_integrableOn_Ioi hf_anti hf_int
  rw [Metric.tendsto_atTop]; intro ε hε
  let M := max r₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  have hM_r₀ : r₀ ≤ M := le_max_left r₀ 1
  let L := (∫ t in Set.Ioi M, f t) / ε + 1
  have hint_pos : 0 ≤ ∫ t in Set.Ioi M, f t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hnonneg t (hM_r₀.trans ht.le)
  refine ⟨M + L, fun r hr ↦ ?_⟩
  have hMr : M ≤ r := by dsimp [L] at hr; linarith [div_nonneg hint_pos hε.le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg r (hM_r₀.trans hMr))]
  by_contra hge; push Not at hge
  have hsub2 : Set.Ioi M ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi hM_pos.le
  have hle_int : ∫ t in Set.Ioc M r, f t ≤ ∫ t in Set.Ioi M, f t :=
    setIntegral_mono_set (hf_int.mono_set hsub2)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hnonneg t (hM_r₀.trans ht.le))
      Set.Ioc_subset_Ioi_self.eventuallySubset
  have hge_int : ε * (r - M) ≤ ∫ t in Set.Ioc M r, f t := by
    have hconst : ∫ _ in Set.Ioc M r, ε = ε * (r - M) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hMr), mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioc]))
      ((hf_int.mono_set hsub2).mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    exact hge.trans (hf_anti (hM_r₀.trans ht.1.le) (hM_r₀.trans hMr) ht.2)
  have hmul : ∫ t in Set.Ioi M, f t < (r - M) * ε :=
    (div_lt_iff₀ hε).mp (show (∫ t in Set.Ioi M, f t) / ε < r - M by dsimp [L] at hr; linarith)
  nlinarith [mul_comm ε (r - M)]

private lemma sqrt_sq_add_sq_ge_right {x a : ℝ} (ha : 0 ≤ a) : a ≤ Real.sqrt (x ^ 2 + a ^ 2) :=
  (Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x]))

private lemma sqrt_sq_add_sq_ge_left {x a : ℝ} (hx : 0 ≤ x) : x ≤ Real.sqrt (x ^ 2 + a ^ 2) :=
  (Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a]))

private lemma measurable_f_sqrt_sq_add_sq {f : ℝ → ℝ} {r₀ a : ℝ}
    (ha : 0 ≤ a) (har₀ : r₀ ≤ a) (hf_anti : AntitoneOn f (Set.Ici r₀)) :
    Measurable (fun x : ℝ ↦ f (Real.sqrt (x ^ 2 + a ^ 2))) := by
  let g₀ : ℝ → ℝ := fun t ↦ f (Real.sqrt ((max t 0) ^ 2 + a ^ 2))
  have hg₀_anti : Antitone g₀ := fun t₁ t₂ hle ↦ by
    have h1 : a ≤ Real.sqrt ((max t₁ 0) ^ 2 + a ^ 2) := sqrt_sq_add_sq_ge_right ha
    have h12 : Real.sqrt ((max t₁ 0) ^ 2 + a ^ 2) ≤ Real.sqrt ((max t₂ 0) ^ 2 + a ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [max_le_max hle (le_refl (0 : ℝ)), le_max_right t₁ 0])
    exact hf_anti (har₀.trans h1) (har₀.trans (h1.trans h12)) h12
  rw [show (fun x : ℝ ↦ f (Real.sqrt (x ^ 2 + a ^ 2))) = g₀ ∘ abs by ext x; simp [g₀, sq_abs]]
  exact hg₀_anti.measurable.comp continuous_abs.measurable

private lemma integrableOn_f_sqrt_sq_add_sq {f : ℝ → ℝ} {r₀ a : ℝ}
    (ha_pos : 0 < a) (ha_r₀ : r₀ ≤ a)
    (hf_anti : AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ f (Real.sqrt (x ^ 2 + a ^ 2))) (Set.Ioi 0) := by
  have hnonneg := antitoneOn_nonneg_of_integrableOn_Ioi hf_anti hf_int
  have hmeas := measurable_f_sqrt_sq_add_sq ha_pos.le ha_r₀ hf_anti
  have h1 : IntegrableOn (fun x : ℝ ↦ f (Real.sqrt (x ^ 2 + a ^ 2))) (Set.Ioc 0 a) := by
    refine (integrableOn_const (hs := by simp [Real.volume_Ioc]) (C := f a)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    have ha_le : a ≤ Real.sqrt (x ^ 2 + a ^ 2) := sqrt_sq_add_sq_ge_right ha_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _ (ha_r₀.trans ha_le))]
    exact hf_anti ha_r₀ (ha_r₀.trans ha_le) ha_le
  have h2 : IntegrableOn (fun x : ℝ ↦ f (Real.sqrt (x ^ 2 + a ^ 2))) (Set.Ioi a) := by
    refine (hf_int.mono_set (Set.Ioi_subset_Ioi ha_pos.le)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_le : x ≤ Real.sqrt (x ^ 2 + a ^ 2) := sqrt_sq_add_sq_ge_left (ha_pos.trans hx).le
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _ ((ha_r₀.trans hx.le).trans hx_le))]
    exact hf_anti (ha_r₀.trans hx.le) ((ha_r₀.trans hx.le).trans hx_le) hx_le
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha_pos.le]
  exact h1.union h2

private lemma axisStrip_intensity_le {lam : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Λ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    {f : ℝ → ℝ} {r₀ R₀ D : ℝ}
    (hf_anti : AntitoneOn f (Set.Ici r₀))
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hdom : ∀ z, R₀ ≤ ‖z‖ → lam z ≤ f ‖z‖)
    {idx : Fin 2} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {h : ℕ} (hh : max (max r₀ R₀) 1 ≤ 2 * D * (h : ℝ)) :
    Λ (axisStrip idx sgn D h) ≤
      ENNReal.ofReal (4 * D *
        ∫ x in Set.Ioi (0 : ℝ), f (Real.sqrt (x ^ 2 + (2 * D * (h : ℝ)) ^ 2))) := by
  let a : ℝ := 2 * D * (h : ℝ)
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) hh
  have ha_r₀ : r₀ ≤ a := (le_max_left r₀ R₀).trans ((le_max_left _ 1).trans hh)
  have ha_R₀ : R₀ ≤ a := (le_max_right r₀ R₀).trans ((le_max_left _ 1).trans hh)
  let g : ℝ → ℝ := fun x ↦ f (Real.sqrt (x ^ 2 + a ^ 2))
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    antitoneOn_nonneg_of_integrableOn_Ioi hf_anti hf_int _
      (ha_r₀.trans (sqrt_sq_add_sq_ge_right ha_pos.le))
  have hmeas_g : Measurable g := measurable_f_sqrt_sq_add_sq ha_pos.le ha_r₀ hf_anti
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    integrableOn_f_sqrt_sq_add_sq ha_pos ha_r₀ hf_anti hf_int
  have hpt : ∀ z ∈ axisStrip idx sgn D h,
      ENNReal.ofReal (lam z) ≤ ENNReal.ofReal (g (z (1 - idx))) := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hz_abs : a ≤ |z idx| := by
      rw [show |z idx| = |sgn * z idx| by rw [abs_mul, habs_sgn, one_mul]]
      exact hz.1.le.trans (le_abs_self _)
    have hnorm_ge : Real.sqrt ((z (1 - idx)) ^ 2 + a ^ 2) ≤ ‖z‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      apply Real.sqrt_le_sqrt
      fin_cases idx <;> dsimp at hz_abs ⊢ <;> simp only [sq_abs] <;>
        nlinarith [sq_abs (z 0), sq_abs (z 1), abs_nonneg (z 0), abs_nonneg (z 1)]
    have ha_le_sq : a ≤ Real.sqrt ((z (1 - idx)) ^ 2 + a ^ 2) := sqrt_sq_add_sq_ge_right ha_pos.le
    exact (hdom z (ha_R₀.trans (ha_le_sq.trans hnorm_ge))).trans
      (hf_anti (ha_r₀.trans ha_le_sq) (ha_r₀.trans (ha_le_sq.trans hnorm_ge)) hnorm_ge)
  rw [hΛ, withDensity_apply _ (measurableSet_axisStrip idx sgn D h)]
  calc
    ∫⁻ z in axisStrip idx sgn D h, ENNReal.ofReal (lam z) ≤
        ∫⁻ z in axisStrip idx sgn D h, ENNReal.ofReal (g (z (1 - idx))) :=
      setLIntegral_mono' (measurableSet_axisStrip idx sgn D h) hpt
    _ = ENNReal.ofReal (4 * D * ∫ x in Set.Ioi (0 : ℝ), g x) := by
      let ψ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
        { toFun := fun p ↦ (if idx = 0 then p.2 else p.1, sgn * (if idx = 0 then p.1 else p.2))
          invFun := fun q ↦ (if idx = 0 then sgn * q.2 else q.1, if idx = 0 then q.1 else sgn * q.2)
          left_inv := fun p ↦ by ext <;> fin_cases idx <;> rcases hsgn with rfl | rfl <;> simp
          right_inv := fun q ↦ by ext <;> fin_cases idx <;> rcases hsgn with rfl | rfl <;> simp
          measurable_toFun :=
            Measurable.prodMk (by split_ifs <;> fun_prop) (by split_ifs <;> fun_prop)
          measurable_invFun :=
            Measurable.prodMk (by split_ifs <;> fun_prop) (by split_ifs <;> fun_prop) }
      let φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ := planeMeasEquiv.trans ψ
      have hφ_apply : ∀ z : EuclideanSpace ℝ (Fin 2), φ z = (z (1 - idx), sgn * z idx) := fun z ↦ by
        fin_cases idx <;> rfl
      have hmp_ψ : MeasurePreserving ψ volume volume := by
        rw [Measure.volume_eq_prod]
        have hneg : MeasurePreserving (Prod.map (id : ℝ → ℝ) Neg.neg)
            ((volume : Measure ℝ).prod (volume : Measure ℝ))
            ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)
        have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
            ((volume : Measure ℝ).prod (volume : Measure ℝ))
            ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          Measure.measurePreserving_swap
        fin_cases idx <;> rcases hsgn with rfl | rfl
        · exact hswap.congr (by fun_prop) (ae_of_all _ fun ⟨x, y⟩ ↦ by simp [ψ])
        · exact (hneg.comp hswap).congr (by fun_prop) (ae_of_all _ fun ⟨x, y⟩ ↦ by simp [ψ])
        · exact (MeasurePreserving.id _).congr (by fun_prop) (ae_of_all _ fun ⟨x, y⟩ ↦ by simp [ψ])
        · exact hneg.congr (by fun_prop) (ae_of_all _ fun ⟨x, y⟩ ↦ by simp [ψ])
      have hmp : MeasurePreserving φ volume volume := hmp_ψ.comp volume_preserving_planeMeasEquiv
      have hbox : φ '' axisStrip idx sgn D h = (Set.univ : Set ℝ) ×ˢ Set.Ioc a (a + 2 * D) := by
        ext p; simp only [mem_image, axisStrip, mem_prod, mem_univ, mem_Ioc, true_and]
        constructor
        · rintro ⟨z, hz, rfl⟩; rw [hφ_apply]; exact ⟨hz.1, by linarith [hz.2]⟩
        · rintro ⟨hp1, hp2⟩
          refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
          have hcoord : sgn * (φ.symm p) idx = p.2 := by
            have := congrArg Prod.snd (φ.apply_symm_apply p); rwa [hφ_apply] at this
          change a < sgn * (φ.symm p) idx ∧ sgn * (φ.symm p) idx ≤ 2 * D * ((h : ℝ) + 1)
          rw [hcoord]; exact ⟨hp1, by linarith⟩
      have hpre_int : ∫⁻ z in axisStrip idx sgn D h, ENNReal.ofReal (g (z (1 - idx))) =
          ∫⁻ p in (Set.univ : Set ℝ) ×ˢ Set.Ioc a (a + 2 * D), ENNReal.ofReal (g p.1) := by
        rw [show axisStrip idx sgn D h = φ ⁻¹' ((Set.univ : Set ℝ) ×ˢ Set.Ioc a (a + 2 * D)) by
          rw [← hbox, φ.preimage_image]]
        have hs_box : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioc a (a + 2 * D)) :=
          MeasurableSet.univ.prod measurableSet_Ioc
        have h0 := hmp.setLIntegral_comp_preimage hs_box
          (ENNReal.measurable_ofReal.comp (hmeas_g.comp measurable_fst))
        simp only [Function.comp_apply, hφ_apply] at h0
        exact h0
      rw [hpre_int, Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.1))
        (ENNReal.measurable_ofReal.comp (hmeas_g.comp measurable_fst)).aemeasurable]
      simp only [setLIntegral_const, Measure.restrict_univ, Real.volume_Ioc, add_sub_cancel_left]
      have hsymm : ∫⁻ x : ℝ, ENNReal.ofReal (g x) =
          ENNReal.ofReal (2 * ∫ x in Set.Ioi (0 : ℝ), g x) := by
        have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := Set.Iic_union_Ioi.symm
        rw [← setLIntegral_univ, huniv, lintegral_union measurableSet_Ioi
          (Set.disjoint_left.mpr fun _ (hx1 : _ ≤ 0) (hx2 : 0 < _) ↦ not_lt_of_ge hx1 hx2)]
        have hIic : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (g x) =
            ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x) := by
          have hneg : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext x; simp
          rw [setLIntegral_congr Iio_ae_eq_Iic.symm, ← hneg]
          have h0 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
            (s := Set.Ioi 0) measurableSet_Ioi (ENNReal.measurable_ofReal.comp hmeas_g)
          simpa [Function.comp_def, g, neg_sq] using h0
        rw [hIic, ← two_mul, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      have hmc : (∫⁻ x : ℝ, ENNReal.ofReal (g x) * ENNReal.ofReal (2 * D)) =
          (∫⁻ x : ℝ, ENNReal.ofReal (g x)) * ENNReal.ofReal (2 * D) :=
        lintegral_mul_const (ENNReal.ofReal (2 * D)) (ENNReal.measurable_ofReal.comp hmeas_g)
      rw [hmc, hsymm, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two
        (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hg_nonneg x))]
      congr 1; ring

private lemma tendsto_setIntegral_Ioi_atTop {f : ℝ → ℝ} {r₀ : ℝ}
    (hf_anti : AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun R : ℝ ↦ ∫ x in Set.Ioi R, f x) atTop (𝓝 0) := by
  have hf_nonneg := antitoneOn_nonneg_of_integrableOn_Ioi hf_anti hf_int
  have hlim := MeasureTheory.tendsto_setIntegral_of_antitone
    (f := f) (s := fun n : ℕ ↦ Set.Ioi (n : ℝ)) (fun _ ↦ measurableSet_Ioi)
    (fun _ _ hij ↦ Set.Ioi_subset_Ioi (Nat.cast_le.mpr hij))
    ⟨1, hf_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg 1))⟩
  rw [show (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ by
    ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge x, setIntegral_empty, Metric.tendsto_atTop] at hlim
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  let N₁ := max N ⌈max r₀ 0⌉₊
  have hr₀N₁ : r₀ ≤ (N₁ : ℝ) :=
    (le_max_left r₀ 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨max ((N₁ : ℝ) + 1) 1, fun R hR ↦ ?_⟩
  have hNR : (N₁ : ℝ) ≤ R := by linarith [le_max_left ((N₁ : ℝ) + 1) 1]
  have hr₀R : r₀ ≤ R := hr₀N₁.trans hNR
  have hnonneg_R : 0 ≤ ∫ x in Set.Ioi R, f x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦ hf_nonneg x (hr₀R.trans hx.le)
  have hle_N : ∫ x in Set.Ioi R, f x ≤ ∫ x in Set.Ioi (N₁ : ℝ), f x :=
    setIntegral_mono_set (hf_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg N₁)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hf_nonneg x (hr₀N₁.trans hx.le))
      (Set.Ioi_subset_Ioi hNR).eventuallySubset
  have hN_lt := hN N₁ (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg_R.trans hle_N)] at hN_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_R]; exact hle_N.trans_lt hN_lt

private lemma tendsto_const_mul_natCast_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : ℕ ↦ c * (h : ℝ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈b / c⌉₊, fun _ hn ↦ by
    have := (div_le_iff₀ hc).mp ((Nat.le_ceil (b / c)).trans (Nat.cast_le.mpr hn)); linarith⟩

private lemma eventually_axisStrip_intensity_lt_log {lam : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Λ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    {f : ℝ → ℝ} {r₀ R₀ D : ℝ} (hD : 0 < D)
    (hf_anti : AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hdom : ∀ z, R₀ ≤ ‖z‖ → lam z ≤ f ‖z‖)
    {idx : Fin 2} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ᶠ h : ℕ in atTop, Λ (axisStrip idx sgn D h) ≤ ENNReal.ofReal (Real.log (h : ℝ)) := by
  let g : ℕ → ℝ := fun h ↦ max (f (2 * D * (h : ℝ))) (1 / (h : ℝ))
  have hg_pos : ∀ h : ℕ, 1 ≤ h → 0 < g h :=
    fun _ _ ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    simpa [g] using ((tendsto_antitoneOn_zero_of_integrableOn_Ioi hf_anti hf_int).comp
      (tendsto_const_mul_natCast_atTop (by positivity : 0 < 2 * D))).max
      tendsto_one_div_atTop_nhds_zero_nat
  let c : ℕ → ℝ := fun h ↦ Real.log (h : ℝ) / (5 * D * g h)
  have hlog_atTop : Tendsto (fun h : ℕ ↦ Real.log (h : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc_tendsto : Tendsto c atTop atTop := by
    have hdenom : Tendsto (fun h : ℕ ↦ 5 * D * g h) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := 5 * D)).mul hg_tendsto,
         by filter_upwards [eventually_ge_atTop 1] with h hh
            exact mul_pos (by positivity) (hg_pos h hh)⟩
    refine tendsto_atTop_mono' atTop ?_ (tendsto_inv_nhdsGT_zero.comp hdenom)
    filter_upwards [hlog_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with h hlog1 hh
    have hinv_nn : 0 ≤ (5 * D * g h)⁻¹ := inv_nonneg.mpr (by positivity [hg_pos h hh])
    calc
      (5 * D * g h)⁻¹ = 1 * (5 * D * g h)⁻¹ := (one_mul _).symm
      _ ≤ Real.log (h : ℝ) * (5 * D * g h)⁻¹ := mul_le_mul_of_nonneg_right hlog1 hinv_nn
  have hsmall : ∀ᶠ h : ℕ in atTop, 4 * D * ∫ x in Set.Ioi (c h), f x ≤ 1 := by
    have h1 := Metric.tendsto_atTop.mp (by
      simpa using (tendsto_const_nhds (x := 4 * D)).mul
        ((tendsto_setIntegral_Ioi_atTop hf_anti hf_int).comp hc_tendsto) :
      Tendsto (fun h : ℕ ↦ 4 * D * ∫ x in Set.Ioi (c h), f x) atTop (𝓝 0)) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop h1.choose] with h hh
    have hd := h1.choose_spec h hh
    rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans hd.le
  filter_upwards [eventually_ge_atTop 2, hsmall, hlog_atTop.eventually_ge_atTop 5,
    (tendsto_const_mul_natCast_atTop (by positivity : 0 < 2 * D)).eventually_ge_atTop
      (max (max r₀ R₀) 1), hc_tendsto.eventually_ge_atTop (max r₀ 1)] with h hh2 hsm hlg hbg hc1
  refine (axisStrip_intensity_le hΛ hf_anti hf_int hdom hsgn hbg).trans
    (ENNReal.ofReal_le_ofReal ?_)
  let a : ℝ := 2 * D * (h : ℝ)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hbg)
  have ha_r₀ : r₀ ≤ a := (le_max_left r₀ R₀).trans ((le_max_left _ 1).trans hbg)
  let φ : ℝ → ℝ := fun x ↦ f (Real.sqrt (x ^ 2 + a ^ 2))
  have hφ_int : IntegrableOn φ (Set.Ioi 0) :=
    integrableOn_f_sqrt_sq_add_sq ha_pos ha_r₀ hf_anti hf_int
  have hc_pos : 0 < c h := lt_of_lt_of_le zero_lt_one ((le_max_right r₀ 1).trans hc1)
  have hr₀_c : r₀ ≤ c h := (le_max_left r₀ 1).trans hc1
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), φ x =
      (∫ x in Set.Ioc 0 (c h), φ x) + ∫ x in Set.Ioi (c h), φ x := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hφ_int.mono_set Set.Ioc_subset_Ioi_self) (hφ_int.mono_set (Set.Ioi_subset_Ioi hc_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi hc_pos.le]
  have hpart1 : ∫ x in Set.Ioc 0 (c h), φ x ≤ c h * g h := by
    rw [← show ∫ _ in Set.Ioc 0 (c h), g h = c h * g h by
      simp [Measure.real, Real.volume_Ioc, hc_pos.le, mul_comm]]
    refine setIntegral_mono_on (hφ_int.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc fun x _ ↦ ?_
    have ha_le : a ≤ Real.sqrt (x ^ 2 + a ^ 2) := sqrt_sq_add_sq_ge_right ha_pos.le
    exact (hf_anti ha_r₀ (ha_r₀.trans ha_le) ha_le).trans (le_max_left _ _)
  have hpart2 : ∫ x in Set.Ioi (c h), φ x ≤ ∫ x in Set.Ioi (c h), f x := by
    refine setIntegral_mono_on (hφ_int.mono_set (Set.Ioi_subset_Ioi hc_pos.le))
      (hf_int.mono_set (Set.Ioi_subset_Ioi hc_pos.le)) measurableSet_Ioi fun x hx ↦ ?_
    have hx_le : x ≤ Real.sqrt (x ^ 2 + a ^ 2) := sqrt_sq_add_sq_ge_left (hc_pos.trans hx).le
    exact hf_anti (hr₀_c.trans hx.le) ((hr₀_c.trans hx.le).trans hx_le) hx_le
  have hmain : 4 * D * (c h * g h) = (4 / 5 : ℝ) * Real.log (h : ℝ) := by
    have hg_ne : g h ≠ 0 := (hg_pos h (by omega)).ne'; dsimp [c]; field_simp [hD.ne', hg_ne]
  rw [hsplit]; nlinarith [hpart1, hpart2, hD]

private lemma ae_frequently_empty_of_sum_top
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X}
    (hM : IsPoissonRandomMeasure P M Λ) {S : ℕ → Set X}
    (hS_meas : ∀ n, MeasurableSet (S n)) (hS_disj : Pairwise (Disjoint on S))
    (hsum_top : (∑' n : ℕ, P {ω | M ω (S n) = 0}) = ∞) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ n ≥ N, M ω (S n) = 0 := by
  let ev : ℕ → Set Ω := fun n ↦ {ω | M ω (S n) = 0}
  have hev_meas : ∀ n, MeasurableSet (ev n) := fun n ↦
    measurableSet_eq_fun ((Measure.measurable_coe (hS_meas n)).comp hM.measurable) measurable_const
  have hbc := ProbabilityTheory.measure_limsup_eq_one hev_meas
    (iIndepSet_measure_eq_zero hM hS_meas hS_disj) hsum_top
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hlim_eq : limsup ev atTop = ⋂ N : ℕ, ⋃ k ≥ N, ev k := Filter.limsup_eq_iInf_iSup_of_nat
  have hlim_meas : MeasurableSet (limsup ev atTop) := by
    rw [hlim_eq]; exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hev_meas k
  have hae_lim : ∀ᵐ ω ∂P, ω ∈ limsup ev atTop := by
    rw [ae_iff, show {a | a ∉ limsup ev atTop} = (limsup ev atTop)ᶜ from rfl,
      prob_compl_eq_one_sub hlim_meas, hbc]; simp
  filter_upwards [hae_lim] with ω hω N
  rw [hlim_eq, mem_iInter] at hω; simpa [ev] using Set.mem_iUnion₂.mp (hω N)

section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × E)}
  {Λ : Measure (EuclideanSpace ℝ (Fin 2))} {μH : Measure E} [IsProbabilityMeasure μH]
  {shape : E → Set (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
  {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {f : ℝ → ℝ}

private lemma ae_frequently_empty_axisStrip
    (hD : 0 < D)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH))
    (hf_anti : ∃ r₀, AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hdom : ∃ R₀, ∀ z, R₀ ≤ ‖z‖ → lam z ≤ f ‖z‖)
    {idx : Fin 2} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ᵐ ω ∂P, ∃ᶠ h : ℕ in atTop, M ω (axisStrip idx sgn D h ×ˢ Set.univ) = 0 := by
  obtain ⟨r₀, hf_anti'⟩ := hf_anti
  obtain ⟨R₀, hdom'⟩ := hdom
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (eventually_axisStrip_intensity_lt_log (idx := idx)
    hΛ hD hf_anti' hf_int hdom' hsgn)
  let H₁ := max H₀ 2
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2) × E) :=
    fun n ↦ axisStrip idx sgn D (n + H₁) ×ˢ Set.univ
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (measurableSet_axisStrip idx sgn D (n + H₁)).prod MeasurableSet.univ
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦
    Set.disjoint_prod.mpr (Or.inl ((pairwise_disjoint_axisStrip idx sgn hD) (by omega)))
  have hprob_ge : ∀ n, ENNReal.ofReal (1 / ((n + H₁ : ℕ) : ℝ)) ≤ P {ω | M ω (S n) = 0} := fun n ↦ by
    have hle := hH₀ (n + H₁) (le_trans (le_max_left H₀ 2) (Nat.le_add_left H₁ n))
    have hS_fin : (Λ.prod μH) (S n) < ∞ := by
      rw [Measure.prod_prod, measure_univ, mul_one]; exact hle.trans_lt ENNReal.ofReal_lt_top
    rw [prob_measure_eq_zero_of_lt_top hM (hS_meas n) hS_fin]
    apply ENNReal.ofReal_le_ofReal
    rw [Measure.prod_prod, measure_univ, mul_one]
    have h2le : 2 ≤ n + H₁ := le_trans (le_max_right H₀ 2) (Nat.le_add_left H₁ n)
    have hlog_ge0 : 0 ≤ Real.log ((n + H₁ : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + H₁))
    have htoReal : (Λ (axisStrip idx sgn D (n + H₁))).toReal ≤ Real.log ((n + H₁ : ℕ) : ℝ) := by
      have h1 := (ENNReal.toReal_le_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne
        ENNReal.ofReal_ne_top).mpr hle
      rwa [ENNReal.toReal_ofReal hlog_ge0] at h1
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((n + H₁ : ℕ) : ℝ)), one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg htoReal)
  have hsum_top : (∑' n : ℕ, P {ω | M ω (S n) = 0}) = ∞ := by
    rw [eq_top_iff]; refine le_trans ?_ (tsum_le_tsum hprob_ge)
    by_contra hlt; push Not at hlt
    have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + H₁ : ℕ) : ℝ)) :=
      (ENNReal.summable_toReal hlt.ne).congr fun n ↦ ENNReal.toReal_ofReal (by positivity)
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff H₁).mp
      (by simpa [one_div, Nat.cast_add] using hsumm))
  filter_upwards [ae_frequently_empty_of_sum_top hM hS_meas hS_disj hsum_top] with ω hω
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨k, _, hk2⟩ := hω (N - H₁); exact ⟨k + H₁, by omega, hk2⟩

/-- Almost-sure non-destruction under an integrable eventually antitone radial intensity bound
(Theorem 3.2, `\label{th3}`). -/
theorem ae_nonDestruction_of_integrable_antitone_radial_bound [TopologicalSpace E]
    (hD : 0 < D) (hshape : ∀ e, IsHole (shape e) 0 ∧ Metric.diam (shape e) < D)
    (_hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH))
    (hf_anti : ∃ r₀, AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hdom : ∃ R₀, ∀ z, R₀ ≤ ‖z‖ → lam z ≤ f ‖z‖) :
    ∀ᵐ ω ∂P, lossLimit (markedHoleInitial shape (M ω)) ≠ Set.univ := by
  filter_upwards [ae_frequently_empty_axisStrip hD hΛ hM hf_anti hf_int hdom
    (idx := 1) (sgn := 1) (Or.inl rfl)] with ω hω
  obtain ⟨h, _, hempty⟩ := Filter.frequently_atTop.mp hω 0
  intro huniv
  let p₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2 * D * (h : ℝ) + D]
  have hne := lossLimit_disjoint_hyperplane_of_empty_axisStrip hshape (Or.inl rfl) hempty p₀
    (by rw [huniv]; exact mem_univ p₀)
  simp [p₀] at hne

/-- Theorem 3.2 (`\label{th3}`): if all holes have diameter `< D` and the spatial intensity
satisfies `λ(z) ≤ f(‖z‖)` for large `‖z‖` with `f ∈ L¹(0, ∞)` eventually antitone, then
`ℙ(L_∞ = ℝ²) = 0`. -/
theorem nonDestruction_of_integrable_antitone_radial_bound [TopologicalSpace E]
    (hD : 0 < D) (hshape : ∀ e, IsHole (shape e) 0 ∧ Metric.diam (shape e) < D)
    (hlam_nonneg : ∀ z, 0 ≤ lam z) (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH))
    (hf_anti : ∃ r₀, AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hdom : ∃ R₀, ∀ z, R₀ ≤ ‖z‖ → lam z ≤ f ‖z‖) :
    P {ω | lossLimit (markedHoleInitial shape (M ω)) = Set.univ} = 0 :=
  prob_eq_zero_of_ae_ne (ae_nonDestruction_of_integrable_antitone_radial_bound
    hD hshape hlam_nonneg hΛ hM hf_anti hf_int hdom)

private lemma norm_plane_le_of_coord_abs_le {z : EuclideanSpace ℝ (Fin 2)} {b₀ b₁ : ℝ}
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hz₀ : |z 0| ≤ b₀) (hz₁ : |z 1| ≤ b₁) : ‖z‖ ≤ b₀ + b₁ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_le_sqrt (by
    nlinarith [sq_abs (z 0), sq_abs (z 1), abs_nonneg (z 0), abs_nonneg (z 1)])).trans_eq
    (Real.sqrt_sq (by positivity))

/-- Corollary 3.3: in the setup of Theorem 3.2, every connected component of `L_∞` is almost
surely bounded. -/
theorem ae_isBounded_connectedComponentIn_lossLimit [TopologicalSpace E]
    (hD : 0 < D) (hshape : ∀ e, IsHole (shape e) 0 ∧ Metric.diam (shape e) < D)
    (_hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH))
    (hf_anti : ∃ r₀, AntitoneOn f (Set.Ici r₀)) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hdom : ∃ R₀, ∀ z, R₀ ≤ ‖z‖ → lam z ≤ f ‖z‖) :
    ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      Bornology.IsBounded (connectedComponentIn (lossLimit (markedHoleInitial shape (M ω))) z) := by
  filter_upwards [ae_frequently_empty_axisStrip hD hΛ hM hf_anti hf_int hdom
      (idx := 1) (sgn := 1) (Or.inl rfl),
    ae_frequently_empty_axisStrip hD hΛ hM hf_anti hf_int hdom
      (idx := 1) (sgn := -1) (Or.inr rfl),
    ae_frequently_empty_axisStrip hD hΛ hM hf_anti hf_int hdom
      (idx := 0) (sgn := 1) (Or.inl rfl),
    ae_frequently_empty_axisStrip hD hΛ hM hf_anti hf_int hdom
      (idx := 0) (sgn := -1) (Or.inr rfl)] with ω hω1 hω2 hω3 hω4 z
  by_cases hz : z ∈ lossLimit (markedHoleInitial shape (M ω))
  · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|z 1| / (2 * D))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|z 0| / (2 * D))
    obtain ⟨k₁, hk₁N, hk₁⟩ := Filter.frequently_atTop.mp hω1 N₁
    obtain ⟨k₂, hk₂N, hk₂⟩ := Filter.frequently_atTop.mp hω2 N₁
    obtain ⟨k₃, hk₃N, hk₃⟩ := Filter.frequently_atTop.mp hω3 N₀
    obtain ⟨k₄, hk₄N, hk₄⟩ := Filter.frequently_atTop.mp hω4 N₀
    let t : Fin 2 → ℝ → ℝ := fun _ k ↦ 2 * D * k + D
    have hlines₁ := lossLimit_disjoint_hyperplane_of_empty_axisStrip hshape (Or.inl rfl) hk₁
    have hlines₂ := lossLimit_disjoint_hyperplane_of_empty_axisStrip hshape (Or.inr rfl) hk₂
    have hlines₃ := lossLimit_disjoint_hyperplane_of_empty_axisStrip hshape (Or.inl rfl) hk₃
    have hlines₄ := lossLimit_disjoint_hyperplane_of_empty_axisStrip hshape (Or.inr rfl) hk₄
    let c0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0
    let c1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 1
    let Uin : Set (EuclideanSpace ℝ (Fin 2)) :=
      (c0 ⁻¹' Set.Ioo (-t 0 k₄) (t 0 k₃)) ∩ (c1 ⁻¹' Set.Ioo (-t 1 k₂) (t 1 k₁))
    let Uout : Set (EuclideanSpace ℝ (Fin 2)) :=
      (c0 ⁻¹' (Set.Iio (-t 0 k₄) ∪ Set.Ioi (t 0 k₃))) ∪
      (c1 ⁻¹' (Set.Iio (-t 1 k₂) ∪ Set.Ioi (t 1 k₁)))
    have hUin_open : IsOpen Uin :=
      (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
    have hUout_open : IsOpen Uout :=
      ((isOpen_Iio.union isOpen_Ioi).preimage (by fun_prop)).union
        ((isOpen_Iio.union isOpen_Ioi).preimage (by fun_prop))
    have hdisj : Disjoint Uin Uout := Set.disjoint_left.mpr fun w hwi hwo ↦ by
      simp only [Uin, Uout, c0, c1, mem_inter_iff, mem_union, mem_preimage, mem_Ioo, mem_Iio,
        mem_Ioi] at hwi hwo
      rcases hwo with (h | h) | (h | h) <;> linarith [hwi.1.1, hwi.1.2, hwi.2.1, hwi.2.2]
    have hsubU :
        connectedComponentIn (lossLimit (markedHoleInitial shape (M ω))) z ⊆ Uin ∪ Uout := by
      intro w hw
      have hwL := connectedComponentIn_subset _ z hw
      have hw1 : w 1 ≠ t 1 k₁ := by simpa [t] using hlines₁ w hwL
      have hw2 : w 1 ≠ -t 1 k₂ := by
        have := hlines₂ w hwL; dsimp [t]; intro heq; apply this; linarith
      have hw3 : w 0 ≠ t 0 k₃ := by simpa [t] using hlines₃ w hwL
      have hw4 : w 0 ≠ -t 0 k₄ := by
        have := hlines₄ w hwL; dsimp [t]; intro heq; apply this; linarith
      simp only [Uin, Uout, c0, c1, mem_union, mem_inter_iff, mem_preimage, mem_Ioo,
        mem_Iio, mem_Ioi]
      by_cases h0l : w 0 < -t 0 k₄; · exact Or.inr (Or.inl (Or.inl h0l))
      by_cases h0g : t 0 k₃ < w 0; · exact Or.inr (Or.inl (Or.inr h0g))
      by_cases h1l : w 1 < -t 1 k₂; · exact Or.inr (Or.inr (Or.inl h1l))
      by_cases h1g : t 1 k₁ < w 1; · exact Or.inr (Or.inr (Or.inr h1g))
      exact Or.inl
        ⟨⟨lt_of_le_of_ne (not_lt.mp h0l) hw4.symm, lt_of_le_of_ne (not_lt.mp h0g) hw3⟩,
         ⟨lt_of_le_of_ne (not_lt.mp h1l) hw2.symm, lt_of_le_of_ne (not_lt.mp h1g) hw1⟩⟩
    have hbnd : ∀ {x : ℝ} {N k : ℕ},
        |x| / (2 * D) < (N : ℝ) → N ≤ k → -t 0 k < x ∧ x < t 0 k := fun hN hk ↦
      abs_lt.mp (by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * D)).mp (hN.trans_le (Nat.cast_le.mpr hk))
        dsimp [t]; linarith)
    have hz_in : z ∈ Uin :=
      ⟨⟨(hbnd hN₀ hk₄N).1, (hbnd hN₀ hk₃N).2⟩, ⟨(hbnd hN₁ hk₂N).1, (hbnd hN₁ hk₁N).2⟩⟩
    have hcomp_sub : connectedComponentIn (lossLimit (markedHoleInitial shape (M ω))) z ⊆ Uin :=
      (isPreconnected_connectedComponentIn.subset_or_subset hUin_open hUout_open hdisj hsubU
        ).resolve_right fun hsub2 ↦ Set.disjoint_left.mp hdisj hz_in
          (hsub2 (mem_connectedComponentIn hz))
    refine (isBounded_iff_forall_norm_le.mpr
      ⟨max (t 0 k₃) (t 0 k₄) + max (t 1 k₁) (t 1 k₂), fun w hw ↦ ?_⟩).subset hcomp_sub
    have ht₃ : 0 ≤ max (t 0 k₃) (t 0 k₄) := le_trans (by dsimp [t]; positivity) (le_max_left _ _)
    have ht₁ : 0 ≤ max (t 1 k₁) (t 1 k₂) := le_trans (by dsimp [t]; positivity) (le_max_left _ _)
    exact norm_plane_le_of_coord_abs_le ht₃ ht₁
      (abs_le.mpr ⟨by linarith [hw.1.1, le_max_right (t 0 k₃) (t 0 k₄)],
        hw.1.2.le.trans (le_max_left _ _)⟩)
      (abs_le.mpr ⟨by linarith [hw.2.1, le_max_right (t 1 k₁) (t 1 k₂)],
        hw.2.2.le.trans (le_max_left _ _)⟩)
  · simp [connectedComponentIn, hz, Bornology.isBounded_empty]

end


end Papers.arxiv_2606_17792
