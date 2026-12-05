module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import PaperLib.Analysis.FunctionalSpaces.Basic
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic

import Papers.arxiv_2606_30574.Structural
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth-Density Besov Model on `[0, 1]^d` and `m = 1` Boundary Counterexample

Formalization of the smooth-density Besov model `besovDensityClass d φ s p' q L m` on `[0, 1]^d`
from Section 3.2 of Balakrishnan (`arXiv:2606.30574v1`), together with the Case-1 boundary
counterexample at `m = 1` (`cor_smooth_density_counterexample_m_one`) and Wasserstein/KL helpers.

## Main declarations
* `Papers.«arxiv-2606.30574».unitCube`, `RepresentsDensityOnCube`, `besovDensityClass`,
  `unifUnitCube`
* `Papers.«arxiv-2606.30574».cor_smooth_density_counterexample_m_one`
* `Papers.«arxiv-2606.30574».integrable_of_abs_le`,
  `Papers.«arxiv-2606.30574».klDiv_iid_one_add_pair_le`, `twoPoint_integral_abs_sub_ge`,
  `ofReal_sq_integral_le_lintegral_wasserstein_sq`
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2606_30574

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev SC (d : ℕ) := 𝓢(Euc d, ℂ)

section CubeModel

/-- The unit cube `[0, 1]^d` in `ℝ^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) : unitCube d = {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `unitCube`. -/
theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- `unitCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  rw [show unitCube d = ⋂ i : Fin d, (fun x : Euc d ↦ x i) ⁻¹' Icc 0 1 by ext; simp [unitCube]]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `unitCube d` is Borel measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

/-- `unitCube d` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_unitCube (d : ℕ) : Bornology.IsBounded (unitCube d) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨√d, fun x hx ↦ ?_⟩; rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt <| (Finset.sum_le_sum fun i _ ↦ show ‖x i‖ ^ 2 ≤ 1 by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx i).1, (hx i).2]).trans_eq (by simp)

/-- `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_unitCube d) (isBounded_unitCube d)

/-- Interior of `unitCube d` is the open unit cube `(0, 1)^d`. -/
theorem interior_unitCube (d : ℕ) :
    interior (unitCube d) = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  have hU : IsOpen {x : Euc d | ∀ i, x i ∈ Ioo (0 : ℝ) 1} := by
    rw [show {x : Euc d | ∀ i, x i ∈ Ioo (0 : ℝ) 1} =
        ⋂ i : Fin d, (fun x : Euc d ↦ x i) ⁻¹' Ioo 0 1 by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  refine Subset.antisymm (fun x hx i ↦ ?_)
    (interior_maximal (fun _ h i ↦ Ioo_subset_Icc_self (h i)) hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let e : Euc d := PiLp.single 2 i 1
  have hb : ∀ t : ℝ, |t| < r → x + t • e ∈ unitCube d := fun t ht ↦ hball <| by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, e] using ht
  have hm := (hb (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)) i
  have hp := (hb (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)) i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, ↓reduceIte,
    mul_one] at hm hp
  exact ⟨by linarith [hm.1], by linarith [hp.2]⟩

/-- Lebesgue volume of `unitCube d` equals `1`. -/
theorem volume_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) = 1 := by
  have hpre : unitCube d = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext x; simp [unitCube, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    show (Set.pi univ fun _ : Fin d ↦ Icc (0 : ℝ) 1) =
      Icc (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ 1) by ext; simp [Pi.le_def]]
  simp [Real.volume_Icc_pi]

/-- A density `f` on `ℝ^d` represents an element of the Besov ball of radius `L` in `B^s_{p',q}`
on `(0, 1)^d` if it agrees in distribution on `C_c^∞((0, 1)^d)` with some
`g : BesovSpace ℂ φ s p' q` satisfying `‖g‖ ≤ L`. -/
def RepresentsDensityOnCube {d : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (p' q : ℝ≥0∞) [Fact (1 ≤ p')] [Fact (1 ≤ q)] (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ g : TauCeti.BesovSpace ℂ φ s p' q, ‖g‖ ≤ L ∧
    ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), tsupport ψ ⊆ interior (unitCube d) →
      g.toDistr ψ = ∫ x, (f x : ℂ) * ψ x

/-- Definitional unfolding of `RepresentsDensityOnCube`. -/
theorem representsDensityOnCube_def {d : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (p' q : ℝ≥0∞) [Fact (1 ≤ p')] [Fact (1 ≤ q)] (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    RepresentsDensityOnCube φ s p' q L f ↔
      ∃ g : TauCeti.BesovSpace ℂ φ s p' q, ‖g‖ ≤ L ∧
        ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), tsupport ψ ⊆ interior (unitCube d) →
          g.toDistr ψ = ∫ x, (f x : ℂ) * ψ x := by rfl

/-- The smooth-density target class `𝔑^s_{p',q}(L; m)` on `[0, 1]^d`. -/
def besovDensityClass (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (p' q : ℝ≥0∞) (L m : ℝ) [Fact (1 ≤ p')] [Fact (1 ≤ q)] :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {ν | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f ∧
    (∀ x ∈ unitCube d, m ≤ f x) ∧ (∀ x ∉ unitCube d, f x = 0) ∧
    (∫ x in unitCube d, f x = 1) ∧ RepresentsDensityOnCube φ s p' q L f ∧
    ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))}

/-- Definitional unfolding of `besovDensityClass`. -/
theorem besovDensityClass_def (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (p' q : ℝ≥0∞) (L m : ℝ) [Fact (1 ≤ p')] [Fact (1 ≤ q)] :
    besovDensityClass d φ s p' q L m =
      {ν | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f ∧
        (∀ x ∈ unitCube d, m ≤ f x) ∧ (∀ x ∉ unitCube d, f x = 0) ∧
        (∫ x in unitCube d, f x = 1) ∧ RepresentsDensityOnCube φ s p' q L f ∧
        ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))} := by rfl

/-- A nonnegative density supported on `unitCube d` with integral `1` defines a probability
measure under `volume.withDensity`. -/
theorem isProbabilityMeasure_withDensity_unitCube {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ x ∈ unitCube d, 0 ≤ f x) (hf0 : ∀ x ∉ unitCube d, f x = 0)
    (hf_int : ∫ x in unitCube d, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  have hf_on : IntegrableOn f (unitCube d) volume := by
    by_contra h; rw [integral_undef h] at hf_int; norm_num at hf_int
  have hf_int' : Integrable f volume := by
    rw [show f = (unitCube d).indicator f by ext x; by_cases hx : x ∈ unitCube d <;> simp [hx, hf0]]
    exact (integrable_indicator_iff (measurableSet_unitCube d)).mpr hf_on
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int' (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ unitCube d <;> simp [hx, hf_nn, hf0]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, hf_int, ENNReal.ofReal_one]

/-- Every measure in `besovDensityClass d φ s p' q L m` with `0 ≤ m` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_besovDensityClass {d : ℕ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {s : ℝ} {p' q : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q)] {L m : ℝ} (hm : 0 ≤ m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν ∈ besovDensityClass d φ s p' q L m) : IsProbabilityMeasure ν := by
  obtain ⟨f, -, hfm, hf0, hf_int, -, rfl⟩ := hν
  exact isProbabilityMeasure_withDensity_unitCube (fun x hx ↦ hm.trans (hfm x hx)) hf0 hf_int

/-- Uniform probability measure on `[0, 1]^d`. -/
def unifUnitCube (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitCube d)

/-- Definitional unfolding of `unifUnitCube`. -/
theorem unifUnitCube_def (d : ℕ) : unifUnitCube d = volume.restrict (unitCube d) := by rfl

/-- `unifUnitCube d` is a probability measure. -/
instance unifUnitCube_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (unifUnitCube d) :=
  ⟨by rw [unifUnitCube_def, Measure.restrict_apply_univ, volume_unitCube]⟩

/-- `unifUnitCube d` has finite second moment (`∈ 𝒫₂(ℝ^d)`). -/
theorem unifUnitCube_hasFiniteMoment_two (d : ℕ) : HasFiniteMoment 2 (unifUnitCube d) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isCompact_unitCube d).isBounded
    (ae_restrict_mem (measurableSet_unitCube d))

/-- When `g₀` represents `1` on `(0, 1)^d` with `‖g₀‖ ≤ L`, and `m ≤ 1`, `unifUnitCube d` belongs
to `besovDensityClass d φ s p' q L m`. -/
theorem unifUnitCube_mem_besovDensityClass {d : ℕ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))} {s : ℝ} {p' q : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q)] {L m : ℝ} (hm : m ≤ 1)
    (hg₀ : ∃ g₀ : TauCeti.BesovSpace ℂ φ s p' q, ‖g₀‖ ≤ L ∧
      ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), tsupport ψ ⊆ interior (unitCube d) →
        g₀.toDistr ψ = ∫ x, ψ x) :
    unifUnitCube d ∈ besovDensityClass d φ s p' q L m := by
  obtain ⟨g₀, hg₀_norm, hg₀_eq⟩ := hg₀
  let f : Euc d → ℝ := (unitCube d).indicator 1
  refine ⟨f, measurable_const.indicator (measurableSet_unitCube d), fun x hx ↦ by simp [f, hx, hm],
    fun x hx ↦ by simp [f, hx], ?_, ⟨g₀, hg₀_norm, fun ψ hψ ↦ ?_⟩, ?_⟩
  · rw [setIntegral_congr_fun (measurableSet_unitCube d) fun _ hx ↦
        show f _ = (1 : ℝ) from Set.indicator_of_mem hx _,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitCube]; norm_num
  · rw [hg₀_eq ψ hψ]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ unitCube d
    · simp [f, hx]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hψ h))]
  · rw [unifUnitCube_def, ← withDensity_indicator_one (measurableSet_unitCube d)]
    congr 1; ext x; by_cases hx : x ∈ unitCube d <;> simp [f, hx]

end CubeModel

section CounterexampleMOne

/-- **Case-1 Boundary Counterexample (`m = 1`)**: for every `d`, `s`, `p'`, `q`, there exists
`L > 0` such that the Besov density class `besovDensityClass d φ s p' q L 1` is the nonempty
singleton `{unifUnitCube d}` and, for `μ = unifUnitCube d ∈ 𝒫₂(ℝ^d)`, the valid minimax risk
vanishes identically for every sample size `n`. -/
theorem cor_smooth_density_counterexample_m_one (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) (p' q : ℝ≥0∞)
    [Fact (1 ≤ p')] [Fact (1 ≤ q)] :
    ∃ L : ℝ, 0 < L ∧ besovDensityClass d φ s p' q L 1 = {unifUnitCube d} ∧
      (besovDensityClass d φ s p' q L 1).Nonempty ∧ IsProbabilityMeasure (unifUnitCube d) ∧
      HasFiniteMoment 2 (unifUnitCube d) ∧
      ∀ n : ℕ, validminimaxrisk n (unifUnitCube d) (besovDensityClass d φ s p' q L 1) = 0 := by
  obtain ⟨ζ, hζ_s, -, hζ1, hζ_c, -⟩ :=
    (isCompact_unitCube d).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let ζc : SC d :=
    (hζ_c.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hζ_s)
  let g₁ := SchwartzMap.toBesovSpaceCLM ℂ φ s p' q ζc; let L : ℝ := ‖g₁‖ + 1
  have hg₁_repr : ∀ ψ : SC d, tsupport ψ ⊆ interior (unitCube d) →
      g₁.toDistr ψ = ∫ x, ψ x := fun ψ hψ ↦ by
    rw [SchwartzMap.toDistr_toBesovSpaceCLM]; change (ζc : 𝓢'(_, ℂ)) ψ = _
    rw [SchwartzMap.coe_apply]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ unitCube d
    · rw [show ζc x = 1 by change (ζ x : ℂ) = 1; rw [interior_subset (hζ1 hx)]; simp,
        smul_eq_mul, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (interior_subset (hψ h)), zero_smul]
  have hunif_mem : unifUnitCube d ∈ besovDensityClass d φ s p' q L 1 :=
    unifUnitCube_mem_besovDensityClass le_rfl ⟨g₁, by dsimp [L]; linarith, hg₁_repr⟩
  have hclass : besovDensityClass d φ s p' q L 1 = {unifUnitCube d} := by
    refine Subset.antisymm (fun ν hν ↦ ?_) (singleton_subset_iff.mpr hunif_mem)
    obtain ⟨f, -, hf1, hf0, hf_int, -, rfl⟩ := hν
    have hf_on : IntegrableOn f (unitCube d) volume := by
      by_contra h; rw [integral_undef h] at hf_int; norm_num at hf_int
    have h1_on : IntegrableOn (fun _ : Euc d ↦ (1 : ℝ)) (unitCube d) volume :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_lt_top.ne)
    have hdiff0 : ∫ x in unitCube d, (f x - 1) = 0 := by
      rw [integral_sub hf_on h1_on, hf_int, setIntegral_const, smul_eq_mul]
      simp [Measure.real, volume_unitCube]
    have hae1 : f =ᵐ[volume.restrict (unitCube d)] 1 := by
      have hnn : 0 ≤ᵐ[volume.restrict (unitCube d)] fun x ↦ f x - 1 := by
        filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
        exact sub_nonneg.mpr (hf1 x hx)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hf_on.sub h1_on)).mp hdiff0]
        with x hx using sub_eq_zero.mp hx
    have hae_d : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] (unitCube d).indicator 1 := by
      refine ae_of_ae_restrict_of_ae_restrict_compl (unitCube d) ?_ ?_
      · filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hae1] with x hx hfx
        simp [hfx, hx]
      · filter_upwards [ae_restrict_mem (measurableSet_unitCube d).compl] with x hx
        have hnx : x ∉ unitCube d := hx; simp [hnx, hf0 x hnx]
    rw [mem_singleton_iff, withDensity_congr_ae hae_d,
      withDensity_indicator_one (measurableSet_unitCube d), unifUnitCube_def]
  refine ⟨L, by positivity, hclass, ⟨unifUnitCube d, hunif_mem⟩, inferInstance,
    unifUnitCube_hasFiniteMoment_two d, fun n ↦ le_antisymm ?_ bot_le⟩
  rw [hclass]; refine (validminimaxrisk_le n (unifUnitCube d) {unifUnitCube d} (T_hat := fun _ ↦ id)
    measurable_snd).trans (iSup₂_le fun ν hν ↦ ?_)
  have hl0 : lvalid (unifUnitCube d) (unifUnitCube d) id = 0 := le_antisymm
    ((lvalid_le_lintegral (isValidTransportMap_iff.mpr ⟨measurable_id, Measure.map_id⟩)).trans
      (by simp)) bot_le
  simp [mem_singleton_iff.mp hν, rvalid_def, hl0]

end CounterexampleMOne

section WassersteinAndDivergenceHelpers

/-- Any measurable uniformly bounded real function on a finite measure space is integrable. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x ↦ by simpa using hB x)

/-- Markov-type lower bound `δ * P.real s ≤ ∫ |g| dP` when `δ ≤ |g|` on `s`. -/
theorem mul_measureReal_le_integral_abs {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsFiniteMeasure P] {g : α → ℝ} (hg : Measurable g)
    {B δ : ℝ} (hg_bdd : ∀ y, |g y| ≤ B) {s : Set α} (hs : MeasurableSet s)
    (hδ : ∀ y ∈ s, δ ≤ |g y|) : δ * P.real s ≤ ∫ y, |g y| ∂P := by
  have h_int : Integrable (fun y ↦ |g y|) P :=
    integrable_of_abs_le P (continuous_abs.measurable.comp hg) fun y ↦ by simpa using hg_bdd y
  calc δ * P.real s = ∫ _y in s, δ ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in s, |g y| ∂P := setIntegral_mono_on (integrableOn_const (by simp))
        h_int.integrableOn hs hδ
    _ ≤ ∫ y, |g y| ∂P := setIntegral_le_integral h_int (ae_of_all _ fun _ ↦ abs_nonneg _)

/-- Measurability of `μ ↦ ∫ Φ dμ` on `ProbabilityMeasure E` for bounded measurable `Φ`. -/
theorem measurable_integral_of_bounded {E : Type*} [MeasurableSpace E]
    {Φ : E → ℝ} (hΦ_meas : Measurable Φ) {B : ℝ} (hΦ_bdd : ∀ x, |Φ x| ≤ B) :
    Measurable fun μ : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(μ : Measure E) := by
  have hnn : ∀ x, 0 ≤ Φ x + B := fun x ↦ by linarith [(abs_le.mp (hΦ_bdd x)).1]
  have heq : (fun μ : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(μ : Measure E)) =
      fun μ : ProbabilityMeasure E ↦
        (∫⁻ x, ENNReal.ofReal (Φ x + B) ∂(μ : Measure E)).toReal - B := by
    ext μ; have hΦ_int := integrable_of_abs_le (μ : Measure E) hΦ_meas hΦ_bdd
    have hΦB_int : Integrable (fun x ↦ Φ x + B) (μ : Measure E) := hΦ_int.add (integrable_const B)
    rw [← ofReal_integral_eq_lintegral_ofReal hΦB_int (ae_of_all _ hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn), integral_add hΦ_int (integrable_const B),
      integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  rw [heq]; exact (((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
    (hΦ_meas.add_const B))).comp measurable_subtype_coe).ennreal_toReal).sub_const B

/-- Kantorovich–Rubinstein duality lower bound `|∫ Φ dμ₁ - ∫ Φ dμ₂| ≤ W₁(μ₁, μ₂)` for
bounded `1`-Lipschitz functions `Φ`. -/
theorem ofReal_abs_integral_sub_le_wassersteinEDist_one {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Φ : E → ℝ} (hΦ_lip : LipschitzWith 1 Φ) {B : ℝ} (hΦ_bdd : ∀ x, |Φ x| ≤ B) :
    ENNReal.ofReal |∫ x, Φ x ∂μ₁ - ∫ x, Φ x ∂μ₂| ≤ wassersteinEDist 1 μ₁ μ₂ := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist μ₁ μ₂]
  refine TauCeti.le_transportCost fun π hπ ↦ ?_; have := hπ.isProbabilityMeasure
  have hπ1 := hπ.integrable_comp_fst (integrable_of_abs_le μ₁ hΦ_lip.continuous.measurable hΦ_bdd)
  have hπ2 := hπ.integrable_comp_snd (integrable_of_abs_le μ₂ hΦ_lip.continuous.measurable hΦ_bdd)
  have hnorm_le : |∫ x, Φ x ∂μ₁ - ∫ x, Φ x ∂μ₂| ≤ ∫ z : E × E, |Φ z.1 - Φ z.2| ∂π := by
    rw [← hπ.integral_comp_fst hΦ_lip.continuous.aestronglyMeasurable,
      ← hπ.integral_comp_snd hΦ_lip.continuous.aestronglyMeasurable, ← integral_sub hπ1 hπ2]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun z : E × E ↦ Φ z.1 - Φ z.2
  calc ENNReal.ofReal |∫ x, Φ x ∂μ₁ - ∫ x, Φ x ∂μ₂|
      ≤ ENNReal.ofReal (∫ z : E × E, |Φ z.1 - Φ z.2| ∂π) := ENNReal.ofReal_le_ofReal hnorm_le
    _ = ∫⁻ z : E × E, ENNReal.ofReal |Φ z.1 - Φ z.2| ∂π :=
        ofReal_integral_eq_lintegral_ofReal (hπ1.sub hπ2).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    _ ≤ ∫⁻ z : E × E, edist z.1 z.2 ∂π := lintegral_mono fun z ↦ by
        simpa [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs] using hΦ_lip.edist_le_mul z.1 z.2

/-- Product KL-divergence upper bound for pairs of Schwartz perturbations `1 + h₁`, `1 + h₂`
supported on `[0, 1]^d` with `1 + h₂ ≥ 1 / 2`. -/
theorem klDiv_iid_one_add_pair_le {d : ℕ} (n : ℕ)
    (h₁ h₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hh₁_nn : ∀ x ∈ unitCube d, 0 ≤ 1 + h₁ x) (hh₂_half : ∀ x ∈ unitCube d, 1 / 2 ≤ 1 + h₂ x)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (hP₁ : P₁ = volume.withDensity fun x ↦
      ENNReal.ofReal ((unitCube d).indicator (fun y ↦ 1 + h₁ y) x))
    (hP₂ : P₂ = volume.withDensity fun x ↦
      ENNReal.ofReal ((unitCube d).indicator (fun y ↦ 1 + h₂ y) x))
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    klDiv (iidSampleMeasure n P₁) (iidSampleMeasure n P₂) ≤
      ENNReal.ofReal (2 * (n : ℝ) * ∫ x in unitCube d, (h₁ x - h₂ x) ^ 2) := by
  let f₁ := (unitCube d).indicator fun y ↦ 1 + h₁ y
  let f₂ := (unitCube d).indicator fun y ↦ 1 + h₂ y
  have hf₁_m : Measurable f₁ := (measurable_const.add h₁.continuous.measurable).indicator
    (measurableSet_unitCube d)
  have hf₂_m : Measurable f₂ := (measurable_const.add h₂.continuous.measurable).indicator
    (measurableSet_unitCube d)
  have hdiff_int : IntegrableOn (fun x ↦ (f₁ x - f₂ x) ^ 2) (unitCube d) volume :=
    (((h₁.continuous.sub h₂.continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_unitCube d)).congr_fun (fun x hx ↦ by simp [f₁, f₂, hx]) (measurableSet_unitCube d)
  let r := (unitCube d).indicator fun x ↦ ENNReal.ofReal (f₁ x / f₂ x)
  have hr_m : Measurable r := (hf₁_m.div hf₂_m).ennreal_ofReal.indicator (measurableSet_unitCube d)
  have hmul_eq : (fun x ↦ ENNReal.ofReal (f₂ x)) * r = fun x ↦ ENNReal.ofReal (f₁ x) := by
    ext x; dsimp only [Pi.mul_apply, r]; by_cases hx : x ∈ unitCube d
    · have hg_pos : 0 < f₂ x := by
        have := hh₂_half x hx; simp only [f₂, Set.indicator_of_mem hx]; linarith
      rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul hg_pos.le, mul_div_cancel₀ _ hg_pos.ne']
    · simp [Set.indicator_of_notMem hx, f₁, f₂]
  have hP_eq : P₁ = P₂.withDensity r := by
    rw [hP₂, ← withDensity_mul volume hf₂_m.ennreal_ofReal hr_m, hmul_eq, hP₁]
  have hcongr : ∫⁻ x, ENNReal.ofReal (((P₁.rnDeriv P₂ x).toReal - 1) ^ 2) ∂P₂ =
      ∫⁻ x, ENNReal.ofReal (((r x).toReal - 1) ^ 2) ∂P₂ := lintegral_congr_ae <| by
    filter_upwards [hP_eq ▸ Measure.rnDeriv_withDensity P₂ hr_m] with x hx; rw [hx]
  have hchi : chiSqDiv P₁ P₂ ≤ ENNReal.ofReal (2 * ∫ x in unitCube d, (f₁ x - f₂ x) ^ 2) := by
    rw [chiSqDiv_of_ac (hP_eq ▸ withDensity_absolutelyContinuous P₂ r), hcongr, hP₂,
      lintegral_withDensity_eq_lintegral_mul volume hf₂_m.ennreal_ofReal
        (((hr_m.ennreal_toReal.sub_const 1).pow_const 2).ennreal_ofReal)]
    calc ∫⁻ x, (fun y ↦ ENNReal.ofReal (f₂ y)) x * ENNReal.ofReal (((r x).toReal - 1) ^ 2)
        ≤ ∫⁻ x, (unitCube d).indicator (fun y ↦ ENNReal.ofReal (2 * (f₁ y - f₂ y) ^ 2)) x :=
          lintegral_mono fun x ↦ by
            by_cases hx : x ∈ unitCube d
            · simp only [r, Set.indicator_of_mem hx]
              have hg_pos : 0 < f₂ x := by
                have := hh₂_half x hx; simp only [f₂, Set.indicator_of_mem hx]; linarith
              have hf_nn : 0 ≤ f₁ x := by simpa [f₁, hx] using hh₁_nn x hx
              rw [ENNReal.toReal_ofReal (div_nonneg hf_nn hg_pos.le),
                ← ENNReal.ofReal_mul hg_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [show f₂ x * (f₁ x / f₂ x - 1) ^ 2 = (f₁ x - f₂ x) ^ 2 / f₂ x by
                field_simp [hg_pos.ne'], div_le_iff₀ hg_pos]
              have hg_ge : 1 / 2 ≤ f₂ x := by simpa [f₂, hx] using hh₂_half x hx
              nlinarith [sq_nonneg (f₁ x - f₂ x)]
            · simp [Set.indicator_of_notMem hx, f₂]
      _ = ENNReal.ofReal (2 * ∫ x in unitCube d, (f₁ x - f₂ x) ^ 2) := by
          rw [lintegral_indicator (measurableSet_unitCube d),
            ← ofReal_integral_eq_lintegral_ofReal (hdiff_int.const_mul 2)
              (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
  rw [iidSampleMeasure_def, iidSampleMeasure_def, klDiv_pi_const, Fintype.card_fin]
  calc (n : ℝ≥0∞) * klDiv P₁ P₂
      ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * ∫ x in unitCube d, (f₁ x - f₂ x) ^ 2) :=
        mul_le_mul_of_nonneg_left ((klDiv_le_chiSqDiv P₁ P₂).trans hchi) zero_le
    _ = ENNReal.ofReal (2 * (n : ℝ) * ∫ x in unitCube d, (h₁ x - h₂ x) ^ 2) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]; congr 1
        rw [setIntegral_congr_fun (measurableSet_unitCube d) fun x hx ↦
          show (f₁ x - f₂ x) ^ 2 = (h₁ x - h₂ x) ^ 2 by
            simp only [f₁, f₂, Set.indicator_of_mem hx]; ring]; ring

/-- Bretagnolle–Huber two-point lower bound on `L¹` estimation error of a scalar functional. -/
theorem twoPoint_integral_abs_sub_ge {α : Type*} [MeasurableSpace α]
    {P₀ P₁ : Measure α} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {I_hat : α → ℝ} (hI_meas : Measurable I_hat) {B : ℝ} (hI_bdd : ∀ y, |I_hat y| ≤ B)
    {v₀ v₁ δ K : ℝ} (hδ : 0 ≤ δ) (hsep : δ ≤ |v₀ - v₁|) (hK_nn : 0 ≤ K)
    (hkl : klDiv P₁ P₀ ≤ ENNReal.ofReal K) :
    (δ / 4) * Real.exp (-K) ≤ ∫ y, |I_hat y - v₀| ∂P₀ + ∫ y, |I_hat y - v₁| ∂P₁ := by
  let s : Set α := {y | δ / 2 ≤ |I_hat y - v₀|}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hI_meas.sub_const v₀))
  have hbdd : ∀ v y, |I_hat y - v| ≤ B + |v| :=
    fun v y ↦ (abs_sub _ _).trans (add_le_add (hI_bdd y) le_rfl)
  have hI₀ := mul_measureReal_le_integral_abs P₀ (hI_meas.sub_const v₀) (hbdd v₀) hs fun _ hy ↦ hy
  have hI₁ : (δ / 2) * P₁.real sᶜ ≤ ∫ y, |I_hat y - v₁| ∂P₁ :=
    mul_measureReal_le_integral_abs P₁ (hI_meas.sub_const v₁) (hbdd v₁) hs.compl fun y hy ↦ by
      have hlt : |I_hat y - v₀| < δ / 2 := not_le.mp hy
      have htri : |v₀ - v₁| ≤ |I_hat y - v₀| + |I_hat y - v₁| := by
        rw [abs_sub_comm (I_hat y) v₀]
        simpa [sub_add_sub_cancel] using abs_add_le (v₀ - I_hat y) (I_hat y - v₁)
      linarith
  have hbh := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl) hs
  have hkl_real : (klDiv P₁ P₀).toReal ≤ K :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq (ENNReal.toReal_ofReal hK_nn)
  have hsum : (δ / 2) * (2⁻¹ * Real.exp (-K)) ≤ (δ / 2) * P₀.real s + (δ / 2) * P₁.real sᶜ := by
    rw [← mul_add, add_comm (P₀.real s)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hkl_real)) (by positivity)).trans hbh) (by positivity)
  linarith

private theorem sq_integral_abs_le_integral_sq {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) : (∫ y, |f y| ∂P) ^ 2 ≤ ∫ y, f y ^ 2 ∂P := by
  let m : ℝ := ∫ y, |f y| ∂P
  have hf_int : Integrable (fun y ↦ |f y|) P :=
    integrable_of_abs_le P (continuous_abs.measurable.comp hf_meas) fun y ↦ by simpa using hf_bdd y
  have hf2_int : Integrable (fun y ↦ f y ^ 2) P :=
    integrable_of_abs_le P (hf_meas.pow_const 2) (B := B ^ 2) fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd y) 2
  have hnn : 0 ≤ ∫ y, (|f y| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun y ↦ f y ^ 2 - 2 * m * |f y|) P :=
    hf2_int.sub (hf_int.const_mul (2 * m))
  have h1 := integral_add hsub_int (integrable_const (m ^ 2))
  rw [show (fun y ↦ (|f y| - m) ^ 2) = fun y ↦ f y ^ 2 - 2 * m * |f y| + m ^ 2 by
      ext y; rw [sub_sq, sq_abs]; ring, h1,
    integral_sub hf2_int (hf_int.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  change 0 ≤ ∫ y, f y ^ 2 ∂P - 2 * m * m + m ^ 2 at hnn; dsimp only [m] at hnn ⊢; linarith

/-- Uniform integral bound `|∫ Φ dP| ≤ B` for a probability measure when `|Φ x| ≤ B`. -/
theorem abs_integral_le_of_bounded {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {Φ : α → ℝ} (hΦ_meas : Measurable Φ)
    {B : ℝ} (hΦ_bdd : ∀ x, |Φ x| ≤ B) : |∫ x, Φ x ∂P| ≤ B := by
  have h_int : Integrable (fun x ↦ |Φ x|) P :=
    integrable_of_abs_le P (continuous_abs.measurable.comp hΦ_meas) fun x ↦ by simpa using hΦ_bdd x
  calc |∫ x, Φ x ∂P| ≤ ∫ x, |Φ x| ∂P := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Φ
    _ ≤ ∫ _x, B ∂P := integral_mono h_int (integrable_const B) hΦ_bdd
    _ = B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Converts an `L¹` lower bound on a `W₁`-dominated estimator discrepancy `|Z|` into a
squared `W₂` Bayes risk lower bound. -/
theorem ofReal_sq_integral_le_lintegral_wasserstein_sq {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (ν_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {Z : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hZ_meas : Measurable Z) {B : ℝ}
    (hZ_bdd : ∀ y, |Z y| ≤ B)
    (hZ_w1 : ∀ y, ENNReal.ofReal |Z y| ≤ wassersteinEDist 1 (ν_hat y : Measure _) P)
    {r : ℝ} (hr : 0 ≤ r) (hZ_ge : r ≤ ∫ y, |Z y| ∂(iidSampleMeasure n P)) :
    ENNReal.ofReal (r ^ 2) ≤
      ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure _) P ^ (2 : ℝ) ∂(iidSampleMeasure n P) := by
  have hZ2_int := integrable_of_abs_le (iidSampleMeasure n P) (hZ_meas.pow_const 2) (B := B ^ 2)
    fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd y) 2
  calc ENNReal.ofReal (r ^ 2)
      ≤ ENNReal.ofReal (∫ y, Z y ^ 2 ∂(iidSampleMeasure n P)) := ENNReal.ofReal_le_ofReal
          ((pow_le_pow_left₀ hr hZ_ge 2).trans
            (sq_integral_abs_le_integral_sq (iidSampleMeasure n P) hZ_meas hZ_bdd))
    _ = ∫⁻ y, ENNReal.ofReal (Z y ^ 2) ∂(iidSampleMeasure n P) :=
        ofReal_integral_eq_lintegral_ofReal hZ2_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    _ ≤ ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure _) P ^ (2 : ℝ) ∂(iidSampleMeasure n P) :=
        lintegral_mono fun y ↦ by
          have : IsProbabilityMeasure (ν_hat y : Measure (Euc d)) := (ν_hat y).prop
          have h2 := ENNReal.rpow_le_rpow
            ((hZ_w1 y).trans (TauCeti.wassersteinEDist_mono_exponent one_le_two _ P)) zero_le_two
          rwa [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at h2

end WassersteinAndDivergenceHelpers

end Papers.arxiv_2606_30574

end
