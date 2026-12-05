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

public import Papers.arxiv_2606_17792.StripNonPropagation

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
# Non-Destruction under Square-Integrable Spatial Intensity (`Theorem 3.4`)

This module formalizes `Theorem 3.4` (`\label{th3b}`, `\label{eq:rfr}`) of Early and Volkov
(`arXiv:2606.17792`, Section 3): when hole diameters are uniformly bounded by `D > 0` and
`∬_{ℝ²} λ(z)² dz < ∞`, almost surely only finitely many `4 × 4` shifted grid boxes contain two
or more hole centres and infinitely many concentric annuli `B_{2k+2}(0) \ B_{2k}(0)` are empty,
so `L_∞ ≠ ℝ²` almost surely (`Papers.«arxiv-2606.17792».nonDestruction_of_integrable_sq_intensity`).

## Source correspondence

- `article.tex`:
  - `Theorem 3.4` (`\label{th3b}`, `\label{eq:rfr}`):
    `Papers.«arxiv-2606.17792».ae_nonDestruction_of_integrable_sq_intensity`,
    `Papers.«arxiv-2606.17792».nonDestruction_of_integrable_sq_intensity`.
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

private lemma norm_plane_le_of_coord_abs_le {z : EuclideanSpace ℝ (Fin 2)} {b₀ b₁ : ℝ}
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hz₀ : |z 0| ≤ b₀) (hz₁ : |z 1| ≤ b₁) : ‖z‖ ≤ b₀ + b₁ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_le_sqrt (by
    nlinarith [sq_abs (z 0), sq_abs (z 1), abs_nonneg (z 0), abs_nonneg (z 1)])).trans_eq
    (Real.sqrt_sq (by positivity))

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


/-! ### Theorem 3.4: Square-integrable intensity (`\label{th3b}`, `\label{eq:rfr}`) -/

private lemma integrableOn_of_integrableOn_sq {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hSfin : volume S < ∞) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_meas : Measurable g) (hg_sq : IntegrableOn (fun z ↦ (g z) ^ 2) S) :
    IntegrableOn g S := by
  refine ((integrableOn_const (C := (1 : ℝ)) (hs := hSfin.ne)).add hg_sq).mono'
    hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|g z| - 1), sq_abs (g z)]

private lemma sq_setIntegral_le_volume_mul_setIntegral_sq
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hSfin : volume S < ∞) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_meas : Measurable g) (hg_sq : IntegrableOn (fun z ↦ (g z) ^ 2) S) :
    (∫ z in S, g z) ^ 2 ≤ volume.real S * ∫ z in S, (g z) ^ 2 := by
  have hg_int := integrableOn_of_integrableOn_sq hSfin hg_meas hg_sq
  by_cases hvol0 : volume.real S = 0
  · have hS0 : volume S = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hvol0; exact hvol0.resolve_right hSfin.ne
    simp [hS0, setIntegral_measure_zero]
  · let t : ℝ := (∫ z in S, g z) / volume.real S
    have hquad : 0 ≤ ∫ z in S, ((g z) ^ 2 - 2 * t * g z + t ^ 2) :=
      setIntegral_nonneg hS fun z _ ↦ by nlinarith [sq_nonneg (g z - t)]
    have hadd : (∫ z in S, ((g z) ^ 2 - 2 * t * g z + t ^ 2)) =
        (∫ z in S, ((g z) ^ 2 - 2 * t * g z)) + ∫ _ in S, t ^ 2 :=
      integral_add (hg_sq.sub (hg_int.const_mul (2 * t))) (integrableOn_const (hs := hSfin.ne))
    rw [hadd, integral_sub hg_sq (hg_int.const_mul (2 * t)), integral_const_mul,
      show ∫ _ in S, t ^ 2 = t ^ 2 * volume.real S by simp [mul_comm]] at hquad
    dsimp [t] at hquad; field_simp [hvol0] at hquad; nlinarith

private lemma withDensity_sq_lt_top_and_toReal {lam : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_sq : Integrable (fun z ↦ (lam z) ^ 2) volume)
    {Λ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) (hSfin : volume S < ∞) :
    Λ S < ∞ ∧ (Λ S).toReal = ∫ z in S, lam z := by
  have hint := integrableOn_of_integrableOn_sq hSfin hlam_meas hlam_sq.integrableOn
  have hEq : Λ S = ENNReal.ofReal (∫ z in S, lam z) := by
    rw [hΛ, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hlam_nonneg)]
  exact ⟨hEq ▸ ENNReal.ofReal_lt_top, by
    rw [hEq, ENNReal.toReal_ofReal (setIntegral_nonneg hS fun z _ ↦ hlam_nonneg z)]⟩

private def gridBox (i j : Fin 2) (a b : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 4 * (a : ℝ) - 2 < z 0 - 2 * (i : ℝ) ∧ z 0 - 2 * (i : ℝ) ≤ 4 * (a : ℝ) + 2 ∧
       4 * (b : ℝ) - 2 < z 1 - 2 * (j : ℝ) ∧ z 1 - 2 * (j : ℝ) ≤ 4 * (b : ℝ) + 2}

private def gridBoxOpen (i j : Fin 2) (a b : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 4 * (a : ℝ) - 2 < z 0 - 2 * (i : ℝ) ∧ z 0 - 2 * (i : ℝ) < 4 * (a : ℝ) + 2 ∧
       4 * (b : ℝ) - 2 < z 1 - 2 * (j : ℝ) ∧ z 1 - 2 * (j : ℝ) < 4 * (b : ℝ) + 2}

private lemma measurableSet_gridBox (i j : Fin 2) (a b : ℤ) : MeasurableSet (gridBox i j a b) := by
  rw [show gridBox i j a b =
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 2 * (i : ℝ)) ⁻¹'
        Set.Ioc (4 * (a : ℝ) - 2) (4 * (a : ℝ) + 2)) ∩
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 2 * (j : ℝ)) ⁻¹'
        Set.Ioc (4 * (b : ℝ) - 2) (4 * (b : ℝ) + 2)) by ext z; simp [gridBox, and_assoc]]
  exact (measurableSet_Ioc.preimage (by fun_prop)).inter (measurableSet_Ioc.preimage (by fun_prop))

private lemma isOpen_gridBoxOpen (i j : Fin 2) (a b : ℤ) : IsOpen (gridBoxOpen i j a b) := by
  rw [show gridBoxOpen i j a b =
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 2 * (i : ℝ)) ⁻¹'
        Set.Ioo (4 * (a : ℝ) - 2) (4 * (a : ℝ) + 2)) ∩
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 2 * (j : ℝ)) ⁻¹'
        Set.Ioo (4 * (b : ℝ) - 2) (4 * (b : ℝ) + 2)) by ext z; simp [gridBoxOpen, and_assoc]]
  exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

private lemma gridBoxOpen_subset_gridBox (i j : Fin 2) (a b : ℤ) :
    gridBoxOpen i j a b ⊆ gridBox i j a b :=
  fun _ hz ↦ ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2.le⟩

private lemma pairwise_disjoint_gridBox (i j : Fin 2) :
    Pairwise (Disjoint on fun p : ℤ × ℤ ↦ gridBox i j p.1 p.2) := by
  have h1d : ∀ (k : Fin 2) {c₁ c₂ : ℤ}, c₁ < c₂ →
      Disjoint ((fun x : ℝ ↦ x - 2 * (k : ℝ)) ⁻¹' Set.Ioc (4 * (c₁ : ℝ) - 2) (4 * (c₁ : ℝ) + 2))
        ((fun x : ℝ ↦ x - 2 * (k : ℝ)) ⁻¹' Set.Ioc (4 * (c₂ : ℝ) - 2) (4 * (c₂ : ℝ) + 2)) := by
    intro k c₁ c₂ hlt
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [hx₁.2, hx₂.1]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  by_cases ha : a₁ = a₂
  · rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext ha h)) with h | h
    · exact Set.disjoint_left.mp (h1d j h) ⟨hz₁.2.2.1, hz₁.2.2.2⟩ ⟨hz₂.2.2.1, hz₂.2.2.2⟩
    · exact Set.disjoint_left.mp (h1d j h) ⟨hz₂.2.2.1, hz₂.2.2.2⟩ ⟨hz₁.2.2.1, hz₁.2.2.2⟩
  · rcases lt_or_gt_of_ne ha with h | h
    · exact Set.disjoint_left.mp (h1d i h) ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩
    · exact Set.disjoint_left.mp (h1d i h) ⟨hz₂.1, hz₂.2.1⟩ ⟨hz₁.1, hz₁.2.1⟩

private lemma volume_gridBox (i j : Fin 2) (a b : ℤ) :
    volume (gridBox i j a b) = ENNReal.ofReal 16 := by
  let R : Set (ℝ × ℝ) :=
    Set.Ioc (4 * (a : ℝ) - 2 + 2 * (i : ℝ)) (4 * (a : ℝ) + 2 + 2 * (i : ℝ)) ×ˢ
    Set.Ioc (4 * (b : ℝ) - 2 + 2 * (j : ℝ)) (4 * (b : ℝ) + 2 + 2 * (j : ℝ))
  have hpre : gridBox i j a b = planeMeasEquiv ⁻¹' R := by
    ext z; simp only [gridBox, mem_preimage, R, mem_prod, mem_Ioc, mem_ofPred_eq,
      show (planeMeasEquiv z).1 = z 0 from rfl, show (planeMeasEquiv z).2 = z 1 from rfl]
    exact ⟨fun h ↦ ⟨⟨by linarith [h.1], by linarith [h.2.1]⟩,
      ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩⟩,
      fun h ↦ ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  rw [hpre, volume_preserving_planeMeasEquiv.measure_preimage
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    show 4 * (a : ℝ) + 2 + 2 * (i : ℝ) - (4 * (a : ℝ) - 2 + 2 * (i : ℝ)) = 4 by ring,
    show 4 * (b : ℝ) + 2 + 2 * (j : ℝ) - (4 * (b : ℝ) - 2 + 2 * (j : ℝ)) = 4 by ring,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma isBounded_gridBox (i j : Fin 2) (a b : ℤ) :
    Bornology.IsBounded (gridBox i j a b) := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨(4 * |(a : ℝ)| + 2 + 2 * (i : ℝ)) + (4 * |(b : ℝ)| + 2 + 2 * (j : ℝ)), fun z hz ↦ ?_⟩
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  exact norm_plane_le_of_coord_abs_le (by positivity) (by positivity)
    (abs_le.mpr ⟨by linarith [hz.1, neg_le_abs (a : ℝ)], by linarith [hz.2.1, le_abs_self (a : ℝ)]⟩)
    (abs_le.mpr ⟨by linarith [hz.2.2.1, neg_le_abs (b : ℝ)],
      by linarith [hz.2.2.2, le_abs_self (b : ℝ)]⟩)

private lemma exists_gridBoxOpen_of_sub_norm_lt_two
    {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} (hdist : ‖z₁ - z₂‖ < 2) :
    ∃ (i j : Fin 2) (a b : ℤ), z₁ ∈ gridBoxOpen i j a b ∧ z₂ ∈ gridBoxOpen i j a b := by
  have h1d_le : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → x₂ - x₁ < 2 →
      ∃ (i : Fin 2) (a : ℤ),
        4 * (a : ℝ) - 2 < x₁ - 2 * (i : ℝ) ∧ x₁ - 2 * (i : ℝ) < 4 * (a : ℝ) + 2 ∧
        4 * (a : ℝ) - 2 < x₂ - 2 * (i : ℝ) ∧ x₂ - 2 * (i : ℝ) < 4 * (a : ℝ) + 2 := by
    intro x₁ x₂ hle hx'
    let a₀ : ℤ := ⌊(x₁ + 2) / 4⌋
    have ha₀_le : 4 * (a₀ : ℝ) - 2 ≤ x₁ := by have := Int.floor_le ((x₁ + 2) / 4); linarith
    have hx₁_lt : x₁ < 4 * (a₀ : ℝ) + 2 := by
      have := Int.lt_floor_add_one ((x₁ + 2) / 4); linarith
    by_cases hx₁_eq : 4 * (a₀ : ℝ) - 2 = x₁
    · refine ⟨1, a₀ - 1, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Fin.val_one, Nat.cast_one, mul_one, Int.cast_sub, Int.cast_one] <;> linarith
    · by_cases hx₂_lt : x₂ < 4 * (a₀ : ℝ) + 2
      · refine ⟨0, a₀, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] <;>
          linarith [lt_of_le_of_ne ha₀_le hx₁_eq]
      · push Not at hx₂_lt
        refine ⟨1, a₀, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Fin.val_one, Nat.cast_one, mul_one] <;> linarith
  have h1d : ∀ x₁ x₂ : ℝ, |x₁ - x₂| < 2 →
      ∃ (i : Fin 2) (a : ℤ),
        4 * (a : ℝ) - 2 < x₁ - 2 * (i : ℝ) ∧ x₁ - 2 * (i : ℝ) < 4 * (a : ℝ) + 2 ∧
        4 * (a : ℝ) - 2 < x₂ - 2 * (i : ℝ) ∧ x₂ - 2 * (i : ℝ) < 4 * (a : ℝ) + 2 := by
    intro x₁ x₂ hx
    rcases le_total x₁ x₂ with h | h
    · exact h1d_le x₁ x₂ h (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hx)
    · obtain ⟨i, a, h1, h2, h3, h4⟩ :=
        h1d_le x₂ x₁ h (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hx)
      exact ⟨i, a, h3, h4, h1, h2⟩
  obtain ⟨i, a, ha1, ha2, ha3, ha4⟩ :=
    h1d (z₁ 0) (z₂ 0) ((PiLp.norm_apply_le (z₁ - z₂) 0).trans_lt hdist)
  obtain ⟨j, b, hb1, hb2, hb3, hb4⟩ :=
    h1d (z₁ 1) (z₂ 1) ((PiLp.norm_apply_le (z₁ - z₂) 1).trans_lt hdist)
  exact ⟨i, j, a, b, ⟨ha1, ha2, hb1, hb2⟩, ⟨ha3, ha4, hb3, hb4⟩⟩

private def annulusShell (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 (2 * (k : ℝ) + 2) \ Metric.closedBall 0 (2 * (k : ℝ))

private lemma measurableSet_annulusShell (k : ℕ) : MeasurableSet (annulusShell k) :=
  Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet

private lemma pairwise_disjoint_annulusShell : Pairwise (Disjoint on annulusShell) := by
  intro k₁ k₂ hne
  wlog hlt : k₁ < k₂
  · exact (this (hne.symm) (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hnorm : ‖z‖ ≤ 2 * (k₁ : ℝ) + 2 := by simpa [Metric.mem_closedBall] using hz₁.1
  exact hz₂.2 (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))

private lemma volume_annulusShell (k : ℕ) :
    volume (annulusShell k) = ENNReal.ofReal (Real.pi * (8 * (k : ℝ) + 4)) := by
  rw [annulusShell, measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
      Metric.isClosed_closedBall.nullMeasurableSet
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * (k : ℝ))).measure_lt_top.ne,
    EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × E)}
  {Λ : Measure (EuclideanSpace ℝ (Fin 2))} {μH : Measure E} [IsProbabilityMeasure μH]
  {lam : EuclideanSpace ℝ (Fin 2) → ℝ}

private lemma ae_finite_ball_support [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_sq : Integrable (fun z ↦ (lam z) ^ 2) volume)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH)) :
    ∀ᵐ ω ∂P, (M ω).IsIntegerValued ∧
      ∀ R : ℕ, {p ∈ (M ω).support | p.1 ∈ Metric.closedBall 0 (R : ℝ)}.Finite := by
  have hΛ_ball_fin : ∀ R : ℝ, Λ (Metric.closedBall 0 R) < ∞ := fun R ↦
    (withDensity_sq_lt_top_and_toReal hlam_meas hlam_nonneg hlam_sq hΛ
      Metric.isClosed_closedBall.measurableSet
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).measure_lt_top).1
  have hΛ_sf : SigmaFinite Λ := ⟨⟨⟨fun n ↦ Metric.closedBall 0 (n : ℝ), fun _ ↦ mem_univ _,
    fun n ↦ hΛ_ball_fin n, by
      ext z; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact exists_nat_ge ‖z‖⟩⟩⟩
  have : SigmaFinite (Λ.prod μH) := inferInstance
  have hR : ∀ R : ℕ, ∀ᵐ ω ∂P, M ω (Metric.closedBall 0 ((R : ℝ) + 1) ×ˢ Set.univ) < ∞ := fun R ↦
    hM.ae_lt_top (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ)
      (by rw [Measure.prod_prod, measure_univ, mul_one]; exact hΛ_ball_fin ((R : ℝ) + 1))
  filter_upwards [hM.ae_isIntegerValued, ae_all_iff.mpr hR] with ω hω_int hω_R
  refine ⟨hω_int, fun R ↦ ?_⟩
  let μR := (M ω).restrict (Metric.closedBall 0 ((R : ℝ) + 1) ×ˢ (Set.univ : Set E))
  have hsuppR : μR.support.Finite :=
    @finite_support_of_isIntegerValued_of_isFiniteMeasure _ _ _ _ _ μR
      ⟨by simp [μR, hω_R R]⟩ hω_int.restrict
  refine hsuppR.subset fun (p : EuclideanSpace ℝ (Fin 2) × E) hmem ↦
    mem_support_of_open_ne_zero fun U hU hpU ↦ ?_
  rw [Measure.restrict_apply hU.measurableSet]; intro h0
  let V := U ∩ (Metric.ball 0 ((R : ℝ) + 1) ×ˢ (Set.univ : Set E))
  have hpV : p ∈ V := ⟨hpU, Metric.mem_ball.mpr (by
    have := Metric.mem_closedBall.mp hmem.2; linarith), mem_univ p.2⟩
  apply mem_support_open_ne_zero hmem.1 (hU.inter (Metric.isOpen_ball.prod isOpen_univ)) hpV
  exact measure_mono_null
    (Set.inter_subset_inter_right U
      (Set.prod_mono Metric.ball_subset_closedBall Set.Subset.rfl)) h0

private lemma ae_finite_bad_boxes_of_equiv
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_sq : Integrable (fun z ↦ (lam z) ^ 2) volume)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH))
    (e : ℕ ≃ ℤ × ℤ) (i j : Fin 2) :
    ∀ᵐ ω ∂P, {p : ℤ × ℤ | (2 : ℝ≥0∞) ≤ M ω (gridBox i j p.1 p.2 ×ˢ Set.univ)}.Finite := by
  let box : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ gridBox i j (e n).1 (e n).2
  have hbox_meas : ∀ n, MeasurableSet (box n) := fun n ↦ measurableSet_gridBox i j (e n).1 (e n).2
  have hbox_disj : Pairwise (Disjoint on box) := fun m n hmn ↦
    pairwise_disjoint_gridBox i j (e.injective.ne hmn)
  have hbox_wd : ∀ n, Λ (box n) < ∞ ∧ (Λ (box n)).toReal = ∫ z in box n, lam z := fun n ↦
    withDensity_sq_lt_top_and_toReal hlam_meas hlam_nonneg hlam_sq hΛ (hbox_meas n)
      (by rw [volume_gridBox]; exact ENNReal.ofReal_lt_top)
  have hle_n : ∀ n : ℕ, (Λ (box n)).toReal ^ 2 ≤ 16 * ∫ z in box n, (lam z) ^ 2 := fun n ↦ by
    have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq (hbox_meas n)
      (by rw [volume_gridBox]; exact ENNReal.ofReal_lt_top) hlam_meas hlam_sq.integrableOn
    rw [← (hbox_wd n).2, show volume.real (box n) = 16 by
      rw [Measure.real, volume_gridBox, ENNReal.toReal_ofReal (by norm_num)]] at hcs
    exact hcs
  have hsumm_nat : Summable (fun n : ℕ ↦ (Λ (box n)).toReal ^ 2) :=
    ((MeasureTheory.hasSum_integral_iUnion hbox_meas hbox_disj
      (hlam_sq.integrableOn.mono_set (subset_univ _))).summable.mul_left 16).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) hle_n
  let B : ℕ → Set Ω := fun n ↦ {ω | (2 : ℝ≥0∞) ≤ M ω (box n ×ˢ Set.univ)}
  have hsum_B : ∑' n : ℕ, P (B n) ≠ ∞ := by
    refine ne_of_lt ((tsum_le_tsum (g := fun n ↦ ENNReal.ofReal ((Λ (box n)).toReal ^ 2))
      fun n ↦ ?_).trans_lt ?_)
    · have hfin : (Λ.prod μH) (box n ×ˢ Set.univ) < ∞ := by
        rw [Measure.prod_prod, measure_univ, mul_one]; exact (hbox_wd n).1
      have hle := prob_measure_ge_two_le_sq hM ((hbox_meas n).prod MeasurableSet.univ) hfin
      rwa [Measure.prod_prod, measure_univ, mul_one] at hle
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_nat]
      exact ENNReal.ofReal_lt_top
  have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup B atTop := by
    rw [ae_iff]; simpa [not_not] using MeasureTheory.measure_limsup_atTop_eq_zero hsum_B
  filter_upwards [hae_not] with ω hω
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists, not_and] at hω
  obtain ⟨N, hN⟩ := hω
  refine ((Finset.range N).image e).finite_toSet.subset fun p hp ↦ ?_
  rw [Finset.coe_image, mem_image]
  refine ⟨e.symm p, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), e.apply_symm_apply p⟩
  by_contra hge; push Not at hge; exact hN (e.symm p) hge (by simpa [B, box] using hp)

private lemma ae_frequently_empty_annulusShell
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_sq : Integrable (fun z ↦ (lam z) ^ 2) volume)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH)) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ k ≥ N, M ω (annulusShell k ×ˢ Set.univ) = 0 := by
  have hann_wd : ∀ k, Λ (annulusShell k) < ∞ ∧
      (Λ (annulusShell k)).toReal = ∫ z in annulusShell k, lam z := fun k ↦
    withDensity_sq_lt_top_and_toReal hlam_meas hlam_nonneg hlam_sq hΛ
      (measurableSet_annulusShell k) (by rw [volume_annulusShell]; exact ENNReal.ofReal_lt_top)
  let GoodK : Set ℕ := {k : ℕ | (Λ (annulusShell k)).toReal ≤ 1}
  have hGoodK_inf : GoodK.Infinite := by
    by_contra hfin; rw [Set.not_infinite] at hfin
    obtain ⟨K₀, hK₀⟩ := hfin.bddAbove
    have hsumm_ann : Summable (fun k : ℕ ↦ ∫ z in annulusShell k, (lam z) ^ 2) :=
      (MeasureTheory.hasSum_integral_iUnion measurableSet_annulusShell
        pairwise_disjoint_annulusShell (hlam_sq.integrableOn.mono_set (subset_univ _))).summable
    have hle_k : ∀ k : ℕ, K₀ + 1 ≤ k →
        1 / (Real.pi * (8 * (k : ℝ) + 4)) ≤ ∫ z in annulusShell k, (lam z) ^ 2 := fun k hk ↦ by
      have hnot : ¬((Λ (annulusShell k)).toReal ≤ 1) := fun hmem ↦ by linarith [hK₀ hmem]
      push Not at hnot
      have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq (measurableSet_annulusShell k)
        (by rw [volume_annulusShell]; exact ENNReal.ofReal_lt_top) hlam_meas hlam_sq.integrableOn
      rw [← (hann_wd k).2, show volume.real (annulusShell k) = Real.pi * (8 * (k : ℝ) + 4) by
        rw [Measure.real, volume_annulusShell, ENNReal.toReal_ofReal (by positivity)]] at hcs
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hsumm_tail : Summable (fun m : ℕ ↦ 1 / (Real.pi * (8 * ((m + (K₀ + 1) : ℕ) : ℝ) + 4))) :=
      (hsumm_ann.comp_injective (add_left_injective (K₀ + 1))).of_nonneg_of_le
        (fun _ ↦ by positivity) (fun m ↦ hle_k (m + (K₀ + 1)) (Nat.le_add_left _ _))
    refine Real.not_summable_natCast_inv ((summable_nat_add_iff (K₀ + 1)).mp ?_)
    refine (hsumm_tail.mul_left (12 * Real.pi)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hm_pos : (1 : ℝ) ≤ ((m + (K₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ m + (K₀ + 1))
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden : 0 < Real.pi * (8 * ((m + (K₀ + 1) : ℕ) : ℝ) + 4) := by positivity
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hden]; nlinarith
  let seqK : ℕ → ℕ := Nat.nth (· ∈ GoodK)
  have hseqK_mono : StrictMono seqK := Nat.nth_strictMono hGoodK_inf
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2) × E) := fun m ↦ annulusShell (seqK m) ×ˢ Set.univ
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦
    (measurableSet_annulusShell (seqK m)).prod MeasurableSet.univ
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦
    Set.disjoint_prod.mpr (Or.inl (pairwise_disjoint_annulusShell (hseqK_mono.injective.ne hij)))
  have hprob_ge : ∀ m, ENNReal.ofReal (Real.exp (-1)) ≤ P {ω | M ω (S m) = 0} := fun m ↦ by
    have hS_fin : (Λ.prod μH) (S m) < ∞ := by
      rw [Measure.prod_prod, measure_univ, mul_one]; exact (hann_wd (seqK m)).1
    rw [prob_measure_eq_zero_of_lt_top hM (hS_meas m) hS_fin]
    apply ENNReal.ofReal_le_ofReal
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact Real.exp_le_exp.mpr (neg_le_neg (Nat.nth_mem_of_infinite hGoodK_inf m))
  have hsum_top : (∑' m : ℕ, P {ω | M ω (S m) = 0}) = ∞ := by
    rw [eq_top_iff]; refine le_trans ?_ (tsum_le_tsum hprob_ge)
    rw [ENNReal.tsum_const, ENat.card_eq_top_of_infinite (α := ℕ)]; simp [Real.exp_pos]
  filter_upwards [ae_frequently_empty_of_sum_top hM hS_meas hS_disj hsum_top] with ω hω N
  obtain ⟨m, hm1, hm2⟩ := hω N; exact ⟨seqK m, le_trans hm1 (hseqK_mono.id_le m), hm2⟩

end

private lemma nonDestruction_of_isolated_exterior_and_empty_shell
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {shape : E → Set (EuclideanSpace ℝ (Fin 2))}
    (hshape : ∀ e, IsHole (shape e) 0 ∧ Metric.diam (shape e) < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × E)}
    (hμ_int : μ.IsIntegerValued)
    (hμ_ball : ∀ R : ℕ, {p ∈ μ.support | p.1 ∈ Metric.closedBall 0 (R : ℝ)}.Finite)
    (hμ_boxes : ∀ i j : Fin 2,
      {p : ℤ × ℤ | (2 : ℝ≥0∞) ≤ μ (gridBox i j p.1 p.2 ×ˢ Set.univ)}.Finite)
    (hμ_ann : ∀ N : ℕ, ∃ k ≥ N, μ (annulusShell k ×ˢ Set.univ) = 0) :
    lossLimit (markedHoleInitial shape μ) ≠ Set.univ := by
  let BadUnion : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ (i ∈ (Set.univ : Set (Fin 2))) (j ∈ (Set.univ : Set (Fin 2))) (p ∈ {p : ℤ × ℤ |
      (2 : ℝ≥0∞) ≤ μ (gridBox i j p.1 p.2 ×ˢ Set.univ)}), gridBox i j p.1 p.2
  have hbnd_bad : Bornology.IsBounded BadUnion :=
    isBounded_biUnion_finite (Set.toFinite _) fun i _ ↦
      isBounded_biUnion_finite (Set.toFinite _) fun j _ ↦
        isBounded_biUnion_finite (hμ_boxes i j) fun p _ ↦ isBounded_gridBox i j p.1 p.2
  obtain ⟨R₀, hR₀⟩ := hbnd_bad.subset_closedBall 0
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max R₀ 0 / 2)
  obtain ⟨k, hk_ge, hk_empty⟩ := hμ_ann k₀
  have hbad_sub : BadUnion ⊆ Metric.closedBall 0 (2 * (k : ℝ)) :=
    hR₀.trans (Metric.closedBall_subset_closedBall (by
      have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge; linarith [le_max_left R₀ 0]))
  let Copen : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball 0 (2 * (k : ℝ) + 2) \ Metric.closedBall 0 (2 * (k : ℝ))
  have hCempty : μ (Copen ×ˢ (Set.univ : Set E)) = 0 :=
    measure_mono_null (Set.prod_mono
      (fun z (hz : z ∈ Copen) ↦ (⟨Metric.ball_subset_closedBall hz.1, hz.2⟩ : z ∈ annulusShell k))
      Subset.rfl) hk_empty
  have hvadd_lt_one : ∀ {p : EuclideanSpace ℝ (Fin 2) × E} {w},
      w ∈ p.1 +ᵥ shape p.2 → ‖w - p.1‖ < 1 := by
    intro p w ⟨y, hy, hyw⟩; rw [← hyw]
    exact (by simpa [vadd_eq_add, Metric.mem_closedBall] using
      (hshape p.2).1.subset_closedBall_diam hy : ‖(p.1 +ᵥ y) - p.1‖ ≤ _).trans_lt (hshape p.2).2
  have hnot_bad : ∀ {i j a b} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin 2) × E)},
      IsOpen U₂ → Disjoint U₁ U₂ →
      U₁ ⊆ gridBox i j a b ×ˢ Set.univ → U₂ ⊆ gridBox i j a b ×ˢ Set.univ →
      (1 : ℝ≥0∞) ≤ μ U₁ → (1 : ℝ≥0∞) ≤ μ U₂ → gridBox i j a b ⊆ BadUnion := by
    intro i j a b U₁ U₂ hU₂ hdisj hsub1 hsub2 hm1 hm2
    have hm_ge2 : (2 : ℝ≥0∞) ≤ μ (gridBox i j a b ×ˢ Set.univ) :=
      (show (2 : ℝ≥0∞) = 1 + 1 by norm_num).trans_le ((add_le_add hm1 hm2).trans
        ((measure_union hdisj hU₂.measurableSet) ▸ measure_mono (union_subset hsub1 hsub2)))
    exact subset_iUnion₂_of_subset i (mem_univ i)
      (subset_iUnion₂_of_subset j (mem_univ j) (subset_iUnion₂_of_subset (a, b) hm_ge2 Subset.rfl))
  have hsupp_split : ∀ p ∈ μ.support, ‖p.1‖ ≤ 2 * (k : ℝ) ∨ 2 * (k : ℝ) + 2 ≤ ‖p.1‖ := by
    intro p hp
    have hp_not : p ∉ Copen ×ˢ (Set.univ : Set E) := fun hmem ↦ mem_support_open_ne_zero hp
      ((Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).prod isOpen_univ) hmem hCempty
    by_cases hle2k : ‖p.1‖ ≤ 2 * (k : ℝ)
    · exact Or.inl hle2k
    · right; by_contra hlt2k2; push Not at hlt2k2 hle2k
      exact hp_not ⟨⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt2k2),
        by rw [Metric.mem_closedBall, dist_zero_right]; exact not_le.mpr hle2k⟩, mem_univ _⟩
  let ExtIdx := {p : μ.support // 2 * (k : ℝ) + 2 ≤ ‖p.1.1‖}
  let F : Option ExtIdx → Set (EuclideanSpace ℝ (Fin 2))
    | none => Metric.closedBall 0 (2 * (k : ℝ) + 1)
    | some q => q.1.1.1 +ᵥ shape q.1.1.2
  have hF_closed : ∀ j, IsClosed (F j) := fun j ↦ match j with
    | none => Metric.isClosed_closedBall
    | some q => (hshape q.1.1.2).1.isClosed.vadd _
  have hF_conv : ∀ j, Convex ℝ (F j) := fun j ↦ match j with
    | none => convex_closedBall 0 (2 * (k : ℝ) + 1)
    | some q => (hshape q.1.1.2).1.convex.vadd _
  have hF_disj : Pairwise (Disjoint on F) := by
    have hdisj_none : ∀ q : ExtIdx, Disjoint (F none) (F (some q)) := by
      intro q; rw [Set.disjoint_left]; intro w hw_ball hw_hole
      have hd := hvadd_lt_one hw_hole
      have hw_norm : ‖w‖ ≤ 2 * (k : ℝ) + 1 := by simpa [F, Metric.mem_closedBall] using hw_ball
      linarith [norm_sub_le w (w - q.1.1.1),
        show ‖w - (w - q.1.1.1)‖ = ‖q.1.1.1‖ by congr 1; abel, q.2]
    rintro (_ | q₁) (_ | q₂) hne
    · exact False.elim (hne rfl)
    · exact hdisj_none q₂
    · exact (hdisj_none q₁).symm
    · have hp_ne : q₁.1.1 ≠ q₂.1.1 := fun h ↦ hne (congrArg some (Subtype.ext (Subtype.ext h)))
      by_cases hz_eq : q₁.1.1.1 = q₂.1.1.1
      · obtain ⟨V₁, V₂, hV₁, hV₂, he₁, he₂, hVdisj⟩ :=
          t2_separation (fun h ↦ hp_ne (Prod.ext hz_eq h))
        obtain ⟨i, j, a, b, hbox1, _⟩ := exists_gridBoxOpen_of_sub_norm_lt_two
          (z₁ := q₁.1.1.1) (z₂ := q₁.1.1.1) (by simp)
        have hz_bad := hbad_sub (hnot_bad
          (U₁ := gridBoxOpen i j a b ×ˢ V₁) (U₂ := gridBoxOpen i j a b ×ˢ V₂)
          ((isOpen_gridBoxOpen i j a b).prod hV₂) (Set.disjoint_prod.mpr (Or.inr hVdisj))
          (Set.prod_mono (gridBoxOpen_subset_gridBox i j a b) (subset_univ _))
          (Set.prod_mono (gridBoxOpen_subset_gridBox i j a b) (subset_univ _))
          (hμ_int.one_le_apply (mem_support_open_ne_zero q₁.1.2
            ((isOpen_gridBoxOpen i j a b).prod hV₁) ⟨hbox1, he₁⟩))
          (hμ_int.one_le_apply (mem_support_open_ne_zero q₂.1.2
            ((isOpen_gridBoxOpen i j a b).prod hV₂) ⟨by rwa [← hz_eq], he₂⟩))
          (gridBoxOpen_subset_gridBox i j a b hbox1))
        rw [Metric.mem_closedBall, dist_zero_right] at hz_bad; exact False.elim (by linarith [q₁.2])
      · by_cases hdist2 : 2 ≤ dist q₁.1.1.1 q₂.1.1.1
        · have hd : ∀ q : ExtIdx, Metric.diam (q.1.1.1 +ᵥ shape q.1.1.2) < 1 := fun q ↦
            lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
              fun _ ⟨x, hx, hxw⟩ _ ⟨y, hy, hyw⟩ ↦ by
                rw [← hxw, ← hyw]; simpa [vadd_eq_add, dist_add_left] using
                  Metric.dist_le_diam_of_mem (hshape q.1.1.2).1.isBounded hx hy)
              (hshape q.1.1.2).2
          exact IsHole.disjoint_of_dist_ge
            (by simpa using (hshape q₁.1.1.2).1.vadd q₁.1.1.1)
            (by simpa using (hshape q₂.1.1.2).1.vadd q₂.1.1.1) (hd q₁) (hd q₂) (by linarith)
        · push Not at hdist2; rw [dist_eq_norm] at hdist2
          obtain ⟨i, j, a, b, hbox1, hbox2⟩ := exists_gridBoxOpen_of_sub_norm_lt_two hdist2
          obtain ⟨B₁, B₂, hB₁, hB₂, hz₁B, hz₂B, hBdisj⟩ := t2_separation hz_eq
          have hz_bad := hbad_sub (hnot_bad
            (U₁ := (gridBoxOpen i j a b ∩ B₁) ×ˢ (Set.univ : Set E))
            (U₂ := (gridBoxOpen i j a b ∩ B₂) ×ˢ (Set.univ : Set E))
            (((isOpen_gridBoxOpen i j a b).inter hB₂).prod isOpen_univ)
            (Set.disjoint_prod.mpr (Or.inl (hBdisj.mono inter_subset_right inter_subset_right)))
            (Set.prod_mono
              (inter_subset_left.trans (gridBoxOpen_subset_gridBox i j a b)) Subset.rfl)
            (Set.prod_mono
              (inter_subset_left.trans (gridBoxOpen_subset_gridBox i j a b)) Subset.rfl)
            (hμ_int.one_le_apply (mem_support_open_ne_zero q₁.1.2
              (((isOpen_gridBoxOpen i j a b).inter hB₁).prod isOpen_univ)
              ⟨⟨hbox1, hz₁B⟩, mem_univ _⟩))
            (hμ_int.one_le_apply (mem_support_open_ne_zero q₂.1.2
              (((isOpen_gridBoxOpen i j a b).inter hB₂).prod isOpen_univ)
              ⟨⟨hbox2, hz₂B⟩, mem_univ _⟩))
            (gridBoxOpen_subset_gridBox i j a b hbox1))
          rw [Metric.mem_closedBall, dist_zero_right] at hz_bad
          exact False.elim (by linarith [q₁.2])
  have hF_loc : ∀ R : ℝ, {j | (F j ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
    intro R; obtain ⟨N, hN⟩ := exists_nat_ge (max R 0 + 1)
    have hfin_some : {q : ExtIdx | (F (some q) ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
      refine ((hμ_ball N).preimage fun q₁ _ q₂ _ h ↦ Subtype.ext (Subtype.ext h)).subset ?_
      rintro q ⟨w, hw_hole, hw_ball⟩
      have hd := hvadd_lt_one hw_hole
      have hw_norm : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall] using hw_ball
      refine ⟨q.1.2, Metric.mem_closedBall.mpr ?_⟩; rw [dist_zero_right]
      linarith [norm_sub_le w (w - q.1.1.1),
        show ‖w - (w - q.1.1.1)‖ = ‖q.1.1.1‖ by congr 1; abel, le_max_left R 0]
    exact ((hfin_some.image some).insert none).subset fun j hj ↦ match j with
      | none => mem_insert _ _
      | some q => mem_insert_of_mem _ (mem_image_of_mem some hj)
  have hA_sub : markedHoleInitial shape μ ⊆ ⋃ j, F j := by
    rw [markedHoleInitial_def]; refine iUnion₂_subset fun p hp ↦ ?_
    rcases hsupp_split p hp with hin | hout
    · refine Subset.trans (fun w hw ↦ ?_) (subset_iUnion F none)
      have hd := hvadd_lt_one hw
      dsimp [F]; rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_add_le p.1 (w - p.1), show ‖p.1 + (w - p.1)‖ = ‖w‖ by congr 1; abel]
    · exact subset_iUnion F (some ⟨⟨p, hp⟩, hout⟩)
  intro huniv
  have hunion_univ : (⋃ j, F j) = Set.univ := Subset.antisymm (subset_univ _)
    (huniv ▸ lossLimit_subset_iUnion_of_pairwiseDisjoint_convex
      hF_closed hF_conv hF_disj hF_loc hA_sub)
  let Kext : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ q : ExtIdx, F (some q)
  have hunion_eq : F none ∪ Kext = Set.univ := by
    rw [← hunion_univ]; ext w; simp only [mem_union, mem_iUnion, Option.exists, Kext]
  have hdisj_ext : Disjoint (F none) Kext :=
    Set.disjoint_iUnion_right.mpr fun q ↦ hF_disj (i := none) (j := some q) (by simp)
  have hKext_closed : IsClosed Kext := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z hz
    simp only [Kext, mem_compl_iff, mem_iUnion, not_exists] at hz
    let R := ‖z‖ + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    let S := {q : ExtIdx | (F (some q) ∩ Metric.closedBall 0 R).Nonempty}
    have hclosedS : IsClosed (⋃ q ∈ S, F (some q)) :=
      (((hF_loc R).preimage (Option.some_injective ExtIdx).injOn).subset
        fun _ hq ↦ hq).isClosed_biUnion fun q _ ↦ hF_closed (some q)
    exact Filter.mem_of_superset
      (((Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := R)).inter
        hclosedS.isOpen_compl).mem_nhds
        ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; dsimp [R]; linarith), by
          rw [mem_compl_iff]; simp only [mem_iUnion, exists_prop, not_exists, not_and]
          exact fun q _ ↦ hz q⟩) fun w ⟨hwBall, hwNotS⟩ ↦ by
      simp only [Kext, mem_compl_iff, mem_iUnion, not_exists]
      exact fun q hwq ↦ hwNotS (mem_biUnion ⟨w, hwq, Metric.ball_subset_closedBall hwBall⟩ hwq)
  have hKext_eq_compl : Kext = (F none)ᶜ := Subset.antisymm hdisj_ext.subset_compl_left
    (fun w hw ↦ ((by rw [hunion_eq]; exact mem_univ w : w ∈ F none ∪ Kext)).resolve_left hw)
  rcases isClopen_iff.mp ⟨hKext_closed, by
      rw [hKext_eq_compl]; exact (hF_closed none).isOpen_compl⟩ with hemp | huniv_ext
  · have hbnd :=
      Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2 * (k : ℝ) + 1)
    rw [show Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * (k : ℝ) + 1) = Set.univ by
      simpa [F, hemp] using hunion_eq] at hbnd
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2)) hbnd
  · exact Set.disjoint_left.mp hdisj_ext (Metric.mem_closedBall_self (by positivity))
      (by rw [huniv_ext]; exact mem_univ 0)

private lemma volume_map_smul_plane {c : ℝ} (hc : 0 < c) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ c • z) =
      ENNReal.ofReal (c⁻¹ ^ 2) • volume := by
  ext s hs
  have hpre : (fun z : EuclideanSpace ℝ (Fin 2) ↦ c • z) ⁻¹' s = c⁻¹ • s := by
    ext z; simp only [mem_preimage, mem_smul_set]
    exact ⟨fun hz ↦ ⟨c • z, hz, inv_smul_smul₀ hc.ne' z⟩,
      fun ⟨w, hw, hwz⟩ ↦ by rwa [← hwz, smul_inv_smul₀ hc.ne']⟩
  have hha := Measure.addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin 2))) c (c⁻¹ • s)
  rw [show c • (c⁻¹ • s) = s by
      ext z; simp only [mem_smul_set]
      exact ⟨fun ⟨w, ⟨y, hy, hwy⟩, hwz⟩ ↦ by rwa [← hwz, ← hwy, smul_inv_smul₀ hc.ne'],
        fun hz ↦ ⟨c⁻¹ • z, ⟨z, hz, rfl⟩, smul_inv_smul₀ hc.ne' z⟩⟩,
    abs_pow, abs_of_pos hc, finrank_euclideanSpace, Fintype.card_fin] at hha
  have hmul := congrArg (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (c⁻¹ ^ 2) * x) hha
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    show c⁻¹ ^ 2 * c ^ 2 = 1 by field_simp [hc.ne'], ENNReal.ofReal_one, one_mul] at hmul
  rw [Measure.map_apply (measurable_const_smul c) hs, hpre, smul_apply, smul_eq_mul, hmul]

section

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [PolishSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × E)}
  {Λ : Measure (EuclideanSpace ℝ (Fin 2))} {μH : Measure E} [IsProbabilityMeasure μH]
  {shape : E → Set (EuclideanSpace ℝ (Fin 2))} {D : ℝ} {lam : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Almost-sure non-destruction under square-integrable spatial intensity (Theorem 3.4,
`\label{th3b}`, `\label{eq:rfr}`). -/
theorem ae_nonDestruction_of_integrable_sq_intensity
    (hD : 0 < D) (hshape : ∀ e, IsHole (shape e) 0 ∧ Metric.diam (shape e) < D)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_sq : Integrable (fun z ↦ (lam z) ^ 2) volume)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH)) :
    ∀ᵐ ω ∂P, lossLimit (markedHoleInitial shape (M ω)) ≠ Set.univ := by
  let c : ℝ := D⁻¹
  have hc : 0 < c := inv_pos.mpr hD
  have hcD : c * D = 1 := inv_mul_cancel₀ hD.ne'
  have hDc : D * c = 1 := mul_inv_cancel₀ hD.ne'
  let shape' : E → Set (EuclideanSpace ℝ (Fin 2)) := fun e ↦ c • shape e
  have hshape' : ∀ e, IsHole (shape' e) 0 ∧ Metric.diam (shape' e) < 1 := fun e ↦ by
    refine ⟨(hshape e).1.smul_zero hc, lt_of_le_of_lt ?_ (by
      simpa [hcD] using mul_lt_mul_of_pos_left (hshape e).2 hc)⟩
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le Metric.diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem (hshape e).1.isBounded hx hy) hc.le
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ c • z, invFun := fun w ↦ D • w
      left_inv := fun z ↦ by dsimp; rw [smul_smul, hDc, one_smul]
      right_inv := fun w ↦ by dsimp; rw [smul_smul, hcD, one_smul]
      continuous_toFun := continuous_const_smul c, continuous_invFun := continuous_const_smul D }
  let Ψ := φ.prodCongr (Homeomorph.refl E)
  let lam' : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ D ^ 2 * lam (D • w)
  have hvol_φ : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map φ =
      ENNReal.ofReal (D ^ 2) • volume := by
    have h := volume_map_smul_plane hc; dsimp [φ, c] at h ⊢; rwa [inv_inv] at h
  have hlam'_sq : Integrable (fun w ↦ (lam' w) ^ 2) volume := by
    have hint_map : Integrable (fun z ↦ (lam z) ^ 2) (volume.map φ.symm) := by
      rw [show (volume : Measure (EuclideanSpace ℝ (Fin 2))).map φ.symm =
        ENNReal.ofReal (c ^ 2) • volume by simpa [φ, c] using volume_map_smul_plane hD]
      exact hlam_sq.smul_measure ENNReal.ofReal_ne_top
    exact ((hint_map.comp_measurable φ.symm.measurable).const_mul (D ^ 4)).congr
      (ae_of_all _ fun w ↦ by dsimp [lam', φ]; ring)
  let Λ' := volume.withDensity (fun w ↦ ENNReal.ofReal (lam' w))
  have hΛ_map : Λ.map φ = Λ' := by
    ext s hs
    rw [Measure.map_apply φ.measurable hs, hΛ, withDensity_apply _ (φ.measurable hs)]
    dsimp [Λ']; rw [withDensity_apply _ hs]
    have h0 := (⟨φ.measurable, hvol_φ⟩ : MeasurePreserving φ volume _).setLIntegral_comp_preimage
      hs (ENNReal.measurable_ofReal.comp (hlam_meas.comp φ.symm.measurable))
    simp only [Function.comp_apply, φ.symm_apply_apply] at h0
    rw [h0, setLIntegral_smul_measure, smul_eq_mul, ← lintegral_const_mul (ENNReal.ofReal (D ^ 2))
      (f := fun a ↦ ENNReal.ofReal (lam (φ.symm a)))
      (ENNReal.measurable_ofReal.comp (hlam_meas.comp φ.symm.measurable))]
    refine setLIntegral_congr_fun hs fun w _ ↦ ?_
    dsimp [lam', φ]; rw [← ENNReal.ofReal_mul (sq_nonneg D)]
  have hM' : IsPoissonRandomMeasure P (fun ω ↦ (M ω).map Ψ) (Λ'.prod μH) := by
    simpa [show (Λ.prod μH).map Ψ = Λ'.prod μH by
      rw [show (Ψ : EuclideanSpace ℝ (Fin 2) × E → EuclideanSpace ℝ (Fin 2) × E) =
        Prod.map φ id from rfl, ← Measure.map_prod_map Λ μH φ.measurable measurable_id,
        hΛ_map, Measure.map_id]] using hM.map Ψ.measurable
  have hlam'_meas : Measurable lam' :=
    measurable_const.mul (hlam_meas.comp (measurable_const_smul D))
  have hlam'_nn : ∀ w, 0 ≤ lam' w := fun w ↦ mul_nonneg (sq_nonneg D) (hlam_nonneg _)
  filter_upwards [ae_finite_ball_support hlam'_meas hlam'_nn hlam'_sq rfl hM',
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_finite_bad_boxes_of_equiv
      hlam'_meas hlam'_nn hlam'_sq rfl hM' (Denumerable.eqv (ℤ × ℤ)).symm i j,
    ae_frequently_empty_annulusShell hlam'_meas hlam'_nn hlam'_sq rfl hM'] with
    ω ⟨hω_int, hω_ball⟩ hω_boxes hω_ann
  have hω :=
    nonDestruction_of_isolated_exterior_and_empty_shell hshape' hω_int hω_ball hω_boxes hω_ann
  have hsupp_eq : markedHoleInitial shape' ((M ω).map Ψ) = c • markedHoleInitial shape (M ω) := by
    rw [markedHoleInitial_def, markedHoleInitial_def,
      support_map_of_isClosedEmbedding (M ω) Ψ.isClosedEmbedding]
    ext w; simp only [mem_iUnion, mem_image, Prod.exists, exists_prop, mem_smul_set]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨z, e, hsupp, hzeq⟩, hyw⟩
      rcases Prod.mk.inj hzeq with ⟨h1, rfl⟩; rw [← h1] at hyw
      rcases hyw with ⟨y, ⟨y₀, hy₀, hy_eq⟩, hyw'⟩
      refine ⟨z + y₀, ⟨z, e, hsupp, ⟨y₀, hy₀, vadd_eq_add z y₀⟩⟩, ?_⟩
      rw [← hyw', ← hy_eq]; simp [φ, vadd_eq_add, smul_add]
    · rintro ⟨_, ⟨z, e, hsupp, ⟨y, hy, hy_eq⟩⟩, hw_eq⟩
      refine ⟨c • z, e, ⟨z, e, hsupp, rfl⟩, ⟨c • y, ⟨y, hy, by simp⟩, ?_⟩⟩
      rw [← hw_eq, ← hy_eq]; simp [vadd_eq_add, smul_add]
  intro huniv; apply hω; rw [hsupp_eq, lossLimit_smul hc, huniv]
  ext w; simp only [mem_smul_set, mem_univ, true_and, iff_true]
  exact ⟨D • w, by rw [smul_smul, hcD, one_smul]⟩

/-- Theorem 3.4 (`\label{th3b}`, `\label{eq:rfr}`): if all holes have diameter `< D` and the
spatial intensity satisfies `∫_{ℝ²} λ(z)² dz < ∞`, then `ℙ(L_∞ = ℝ²) = 0`. -/
theorem nonDestruction_of_integrable_sq_intensity
    (hD : 0 < D) (hshape : ∀ e, IsHole (shape e) 0 ∧ Metric.diam (shape e) < D)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_sq : Integrable (fun z ↦ (lam z) ^ 2) volume)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH)) :
    P {ω | lossLimit (markedHoleInitial shape (M ω)) = Set.univ} = 0 :=
  prob_eq_zero_of_ae_ne (ae_nonDestruction_of_integrable_sq_intensity
    hD hshape hlam_meas hlam_nonneg hlam_sq hΛ hM)

end

end Papers.arxiv_2606_17792
