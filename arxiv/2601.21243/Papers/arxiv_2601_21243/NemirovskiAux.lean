module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21243.LovaszProperties
public import PaperLib.Optimization.FirstOrder.StochasticVI
public import PaperLib.Optimization.Minimax.SaddleOperator

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Nemirovski Auxiliary-Sequence Convergence for Ergodic-Average Offline ZO-EG

Shared ergodic-average convergence analysis via Nemirovski's auxiliary sequence
(`arXiv:2601.21243v5`, Theorem `\label{th:off}` and Appendix C.1 `\label{app:rem}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open GameTheory (hilbertProjection continuous_hilbertProjection
  lipschitzWith_one_hilbertProjection hilbertProjection_eq_self)
open Optimization (prodSetLp stochasticVIStep ergodicAvg mem_prodSetLp_iff convex_prodSetLp
  isClosed_prodSetLp nonempty_prodSetLp isComplete_prodSetLp)
open scoped BigOperators InnerProductSpace NNReal Papers.arxiv_2601_21243

namespace Papers.arxiv_2601_21243

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ZSp (n m : ℕ) := WithLp 2 (Vec n × Vec m)
private abbrev ProdZ {n m : ℕ} (Y : Set (Vec m)) := prodSetLp (unitHypercube n) Y
private abbrev SFun (n m : ℕ) := Finset (Fin n) → Vec m → ℝ
private abbrev StepS (m t k : ℕ) := ∀ _i : Fin k, ZoegStepSample m t
private noncomputable abbrev gaussPi (m t : ℕ) := Measure.pi fun _ : Fin t ↦ stdGaussian (Vec m)
private abbrev PreDom (m t k : ℕ) := StepS m t k × (Fin t → Vec m)

private noncomputable abbrev zStep {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) :=
  stochasticVIStep (ProdZ (n := n) Y) (nonempty_prodSetLp (nonempty_unitHypercube n) hne)
    (isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
    (convex_prodSetLp (convex_unitHypercube n) hconv)

/-! ### Private Measure, Integrability, and Projection Helpers -/

private lemma integrable_finset_sum_n {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_n {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (by simp)) (integrable_finset_sum_n s fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_integral_of_map_n {Ω Ω' F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    (hmφ : Measurable φ) (hmap : P.map φ = Q) {g : Ω' → F} (hg : Integrable g Q) :
    Integrable (fun ω ↦ g (φ ω)) P ∧ ∫ ω, g (φ ω) ∂P = ∫ q, g q ∂Q :=
  have hsm : AEStronglyMeasurable g (P.map φ) := hmap ▸ hg.aestronglyMeasurable
  ⟨(integrable_map_measure hsm hmφ.aemeasurable).mp (hmap ▸ hg),
    by rw [← hmap]; exact (integral_map hmφ.aemeasurable hsm).symm⟩

private lemma integral_map_prod_le_n {Ω Q U : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace U] {P : Measure Ω} {P₀ : Measure Q} {ν : Measure U}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure ν] {φ : Ω → Q} {ψ : Ω → U}
    (hmφ : Measurable φ) (hmψ : Measurable ψ) (hmap : P.map (fun ω ↦ (φ ω, ψ ω)) = P₀.prod ν)
    (F : Q → U → ℝ) (hmF : Measurable (fun p : Q × U ↦ F p.1 p.2)) {M : U → ℝ} (hM : Integrable M ν)
    (C : ℝ) (hbd : ∀ q u, |F q u| ≤ M u) (hF_le : ∀ q, ∫ u, F q u ∂ν ≤ C) :
    Integrable (fun ω ↦ F (φ ω) (ψ ω)) P ∧ ∫ ω, F (φ ω) (ψ ω) ∂P ≤ C := by
  have hint : Integrable (fun p : Q × U ↦ F p.1 p.2) (P₀.prod ν) := (hM.comp_snd P₀).mono'
    hmF.aestronglyMeasurable (Eventually.of_forall fun p ↦ by simpa using hbd p.1 p.2)
  have ⟨h1, h2⟩ := integrable_integral_of_map_n (hmφ.prodMk hmψ) hmap hint
  refine ⟨h1, h2.symm ▸ ?_⟩; rw [integral_prod _ hint]
  exact (integral_mono hint.integral_prod_left (integrable_const _) hF_le).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

private lemma integral_map_prod_eq_n {Ω Q U : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace U] {P : Measure Ω} {ν : Measure U} [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] {φ : Ω → Q} {ψ : Ω → U} (hmφ : Measurable φ) (hmψ : Measurable ψ)
    (hmap : P.map (fun ω ↦ (φ ω, ψ ω)) = (P.map φ).prod ν) (F : Q → U → ℝ) (G : Q → ℝ)
    (hmF : Measurable (fun p : Q × U ↦ F p.1 p.2)) (hmG : Measurable G) {M : U → ℝ}
    (hM : Integrable M ν) (C : ℝ) (hbdF : ∀ q u, |F q u| ≤ M u)
    (hbdG : ∀ q, |G q| ≤ C) (heq : ∀ q, ∫ u, F q u ∂ν = G q) :
    Integrable (fun ω ↦ F (φ ω) (ψ ω)) P ∧ ∫ ω, F (φ ω) (ψ ω) ∂P = ∫ ω, G (φ ω) ∂P := by
  have : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hmφ.aemeasurable).mpr inferInstance
  have hint : Integrable (fun p : Q × U ↦ F p.1 p.2) ((P.map φ).prod ν) := (hM.comp_snd _).mono'
    hmF.aestronglyMeasurable (Eventually.of_forall fun p ↦ by simpa using hbdF p.1 p.2)
  have ⟨h1, h2⟩ := integrable_integral_of_map_n (hmφ.prodMk hmψ) hmap hint
  have hintG : Integrable G (P.map φ) := (integrable_const C).mono' hmG.aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by simpa using hbdG q)
  refine ⟨h1, ?_⟩; rw [h2, integral_prod _ hint]; simp_rw [heq]
  exact (integrable_integral_of_map_n hmφ rfl hintG).2.symm

private lemma integrable_bounded_of_measurable_n {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {g : Ω → E} (hm : Measurable g) {C : ℝ}
    (hbd : ∀ ω, ‖g ω‖ ≤ C) : Integrable g P :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hbd ω))] using hbd ω)

private lemma prodSetLp_bounded_norm_n {n m : ℕ} {Y : Set (Vec m)} (hbd : Bornology.IsBounded Y) :
    ∃ R : ℝ, ∀ z ∈ ProdZ (n := n) Y, ‖z‖ ≤ R := by
  obtain ⟨rY, hrY⟩ := hbd.subset_closedBall 0
  obtain ⟨rX, hrX⟩ := (isCompact_unitHypercube n).isBounded.subset_closedBall 0
  refine ⟨Real.sqrt (max rX 0 ^ 2 + max rY 0 ^ 2), fun z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [mem_prodSetLp_iff] at hz; rw [WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((by
    simpa [dist_zero_right] using hrX hz.1 : ‖z.fst‖ ≤ rX).trans (le_max_left _ _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((by
      simpa [dist_zero_right] using hrY hz.2 : ‖z.snd‖ ≤ rY).trans (le_max_left _ _)) 2)

private lemma norm_sub_zStep_le_n {n m : ℕ} {Y : Set (Vec m)} (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) {η : ℝ} (hη : 0 ≤ η) {z : ZSp n m}
    (hz : z ∈ ProdZ (n := n) Y) (g : ZSp n m) :
    ‖z - zStep Y hne hcomp hconv η z g‖ ≤ η * ‖g‖ := by
  have hl := (lipschitzWith_one_hilbertProjection (ProdZ (n := n) Y)
    (nonempty_prodSetLp (nonempty_unitHypercube n) hne)
    (isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
    (convex_prodSetLp (convex_unitHypercube n) hconv)).dist_le_mul z (z - η • g)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hilbertProjection_eq_self _ _ _ hz,
    ← Optimization.stochasticVIStep_def] at hl
  change ‖z - zStep Y hne hcomp hconv η z g‖ ≤ _ at hl
  rwa [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hη] at hl

private lemma lovaszDualityGap_nonneg_aux {n m : ℕ} {Y : Set (Vec m)} (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → Vec m → ℝ} (hcont : ∀ S, Continuous (fun y ↦ f S y))
    {z : ZSp n m} (hz : z ∈ ProdZ (n := n) Y) : 0 ≤ lovaszDualityGap Y f z := by
  rw [mem_prodSetLp_iff] at hz; rw [lovaszDualityGap_def, sub_nonneg]
  have hba : BddAbove ((fun y ↦ lovaszKernel f z.fst y) '' Y) :=
    (hY_comp.image_of_continuousOn ((continuous_lovaszKernel hcont).comp
      (continuous_const.prodMk continuous_id)).continuousOn).bddAbove
  have hbb : BddBelow ((fun x ↦ lovaszKernel f x z.snd) '' unitHypercube n) :=
    ((isCompact_unitHypercube n).image_of_continuousOn ((continuous_lovaszKernel hcont).comp
      (continuous_id.prodMk continuous_const)).continuousOn).bddBelow
  exact (csInf_le hbb ⟨z.fst, hz.1, rfl⟩).trans (le_csSup hba ⟨z.snd, hz.2, rfl⟩)

private lemma tauDualityGap_levelSet_eq_aux {n m : ℕ} (Y : Set (Vec m))
    (f : Finset (Fin n) → Vec m → ℝ) {z : ZSp n m} (hz : z.fst ∈ unitHypercube n) :
    tauDualityGap Y f (levelSet z.fst) z.snd = lovaszDualityGap Y f z := by
  rw [tauDualityGap_def, lovaszDualityGap_def,
    sSup_lovaszKernel_eq_sSup_intervalIntegral f hz Y, discretePhiUnder_eq_sInf_lovaszKernel]

/-! ### 1. Continuity of the Lovász Duality Gap -/

/-- Joint continuity of `lovaszDualityGap Y f` on `[0, 1]^n × Y` when `Y` is compact and
`y ↦ f S y` is continuous for every `S`. -/
theorem continuousOn_lovaszDualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S, Continuous (fun y ↦ f S y)) :
    ContinuousOn (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      lovaszDualityGap Y f z) (Optimization.prodSetLp (unitHypercube n) Y) := by
  have huc : UniformContinuousOn (Function.uncurry (lovaszKernel f)) (unitHypercube n ×ˢ Y) :=
    ((isCompact_unitHypercube n).prod hY_comp).uniformContinuousOn_of_continuous
      (continuousOn_lovaszKernel hcont Y)
  rw [Metric.continuousOn_iff]; intro z hz ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun z' hz' hdist ↦ ?_⟩
  have hz_mem := mem_prodSetLp_iff.mp hz; have hz'_mem := mem_prodSetLp_iff.mp hz'
  have hfst_dist : dist z'.fst z.fst < δ := by
    have hle : ‖z'.fst - z.fst‖ ≤ ‖z' - z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← WithLp.sub_fst, WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(z' - z).snd‖]
    simpa [dist_eq_norm] using hle.trans_lt hdist
  have hsnd_dist : dist z'.snd z.snd < δ := by
    have hle : ‖z'.snd - z.snd‖ ≤ ‖z' - z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← WithLp.sub_snd, WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(z' - z).fst‖]
    simpa [dist_eq_norm] using hle.trans_lt hdist
  have hba (x : Vec n) : BddAbove ((fun y ↦ lovaszKernel f x y) '' Y) :=
    (hY_comp.image_of_continuousOn ((continuous_lovaszKernel hcont).comp
      (continuous_const.prodMk continuous_id)).continuousOn).bddAbove
  have hbb (y : Vec m) : BddBelow ((fun x ↦ lovaszKernel f x y) '' unitHypercube n) :=
    ((isCompact_unitHypercube n).image_of_continuousOn ((continuous_lovaszKernel hcont).comp
      (continuous_id.prodMk continuous_const)).continuousOn).bddBelow
  have hsup_le (x₁ x₂ : Vec n) (hx₁ : x₁ ∈ unitHypercube n) (hx₂ : x₂ ∈ unitHypercube n)
      (hdx : dist x₁ x₂ < δ) :
      sSup ((fun y ↦ lovaszKernel f x₁ y) '' Y) ≤
        sSup ((fun y ↦ lovaszKernel f x₂ y) '' Y) + ε / 3 := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
    have hval := hδ_unif (x₁, y) ⟨hx₁, hy⟩ (x₂, y) ⟨hx₂, hy⟩
      (by simpa [Prod.dist_eq] using hdx)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hval
    linarith [(le_abs_self _).trans hval.le, le_csSup (hba x₂) ⟨y, hy, rfl⟩]
  have hinf_le (y₁ y₂ : Vec m) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hdy : dist y₁ y₂ < δ) :
      sInf ((fun x ↦ lovaszKernel f x y₁) '' unitHypercube n) - ε / 3 ≤
        sInf ((fun x ↦ lovaszKernel f x y₂) '' unitHypercube n) := by
    refine le_csInf ((nonempty_unitHypercube n).image _) ?_; rintro _ ⟨x, hx, rfl⟩
    have hval := hδ_unif (x, y₂) ⟨hx, hy₂⟩ (x, y₁) ⟨hx, hy₁⟩
      (by simpa [Prod.dist_eq, dist_comm] using hdy)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hval
    linarith [(neg_le_abs _).trans hval.le, csInf_le (hbb y₁) ⟨x, hx, rfl⟩]
  have hs1 := hsup_le z'.fst z.fst hz'_mem.1 hz_mem.1 hfst_dist
  have hs2 := hsup_le z.fst z'.fst hz_mem.1 hz'_mem.1 (dist_comm z'.fst z.fst ▸ hfst_dist)
  have hi1 := hinf_le z.snd z'.snd hz_mem.2 hz'_mem.2 (dist_comm z'.snd z.snd ▸ hsnd_dist)
  have hi2 := hinf_le z'.snd z.snd hz'_mem.2 hz_mem.2 hsnd_dist
  rw [Real.dist_eq, lovaszDualityGap_def, lovaszDualityGap_def, abs_lt]
  constructor <;> linarith

/-! ### 2. Nemirovski Two-Projection Step and Auxiliary Trajectory -/

/-- Deterministic Nemirovski two-projection inequality
(`\label{eq:th1eq13}`–`\label{eq:th1eq15}`). -/
theorem nemirovski_two_proj_step_le {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    {h1 h2 : ℝ} (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    {zk vk z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzk : zk ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (_hvk : vk ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hz : z ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (gProp gUpd FHat : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    let Z := Optimization.prodSetLp (unitHypercube n) Y
    let zHat := Optimization.stochasticVIStep Z
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv) h1 zk gProp
    let zNext := Optimization.stochasticVIStep Z
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv) h2 zk gUpd
    let vNext := Optimization.stochasticVIStep Z
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv) h2 vk (FHat - gUpd)
    2 * h2 * ⟪FHat, zHat - z⟫_ℝ ≤
      (‖zk - z‖ ^ 2 - ‖zNext - z‖ ^ 2) + (‖vk - z‖ ^ 2 - ‖vNext - z‖ ^ 2) +
      h2 ^ 2 * (‖gUpd‖ ^ 2 + ‖gUpd - FHat‖ ^ 2) + 2 * h2 * h1 * (‖gUpd‖ * ‖gProp‖) +
      2 * h2 * ⟪gUpd - FHat, vk - zHat⟫_ℝ := by
  dsimp only
  let zHat := zStep Y hne hcomp hconv h1 zk gProp
  let zNext := zStep Y hne hcomp hconv h2 zk gUpd
  let vNext := zStep Y hne hcomp hconv h2 vk (FHat - gUpd)
  have hz_proj := Optimization.norm_stochasticVIStep_sub_sq_le
    (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
    (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
    (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv) hz h2 zk gUpd
  change ‖zNext - z‖ ^ 2 ≤ ‖zk - z‖ ^ 2 - 2 * h2 * ⟪gUpd, zk - z⟫_ℝ + h2 ^ 2 * ‖gUpd‖ ^ 2
    at hz_proj
  have hv_proj := Optimization.norm_stochasticVIStep_sub_sq_le
    (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
    (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
    (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv) hz h2 vk (FHat - gUpd)
  change ‖vNext - z‖ ^ 2 ≤ ‖vk - z‖ ^ 2 - 2 * h2 * ⟪FHat - gUpd, vk - z⟫_ℝ +
    h2 ^ 2 * ‖FHat - gUpd‖ ^ 2 at hv_proj
  rw [norm_sub_rev FHat gUpd] at hv_proj
  have herr_prop : -⟪gUpd, zk - zHat⟫_ℝ ≤ h1 * (‖gUpd‖ * ‖gProp‖) := by
    have h1n := norm_sub_zStep_le_n hne hcomp hconv hh1 hzk gProp
    change ‖zk - zHat‖ ≤ h1 * ‖gProp‖ at h1n
    exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      ((mul_le_mul_of_nonneg_left h1n (norm_nonneg _)).trans_eq (by ring))
  have herr_scaled : -(2 * h2 * ⟪gUpd, zk - zHat⟫_ℝ) ≤ 2 * h2 * h1 * (‖gUpd‖ * ‖gProp‖) := by
    have hmul := mul_le_mul_of_nonneg_left herr_prop (by positivity : 0 ≤ 2 * h2)
    linarith
  have hid_inner : ⟪FHat, zHat - z⟫_ℝ =
      ⟪gUpd, zk - z⟫_ℝ - ⟪gUpd, zk - zHat⟫_ℝ + ⟪FHat - gUpd, vk - z⟫_ℝ +
        ⟪gUpd - FHat, vk - zHat⟫_ℝ := by
    have h1' : ⟪gUpd, zk - z⟫_ℝ - ⟪gUpd, zk - zHat⟫_ℝ = ⟪gUpd, zHat - z⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    have h2' : ⟪FHat - gUpd, vk - z⟫_ℝ + ⟪gUpd - FHat, vk - zHat⟫_ℝ =
        ⟪FHat - gUpd, zHat - z⟫_ℝ := by
      rw [show gUpd - FHat = -(FHat - gUpd) by abel, inner_neg_left, ← sub_eq_add_neg,
        ← inner_sub_right]
      congr 1; abel
    rw [h1', add_assoc, h2', ← inner_add_left]
    congr 1; abel
  have hid_scaled : 2 * h2 * ⟪FHat, zHat - z⟫_ℝ =
      2 * h2 * ⟪gUpd, zk - z⟫_ℝ - 2 * h2 * ⟪gUpd, zk - zHat⟫_ℝ +
        2 * h2 * ⟪FHat - gUpd, vk - z⟫_ℝ + 2 * h2 * ⟪gUpd - FHat, vk - zHat⟫_ℝ := by
    rw [hid_inner]; ring
  linarith

/-- Time-homogeneous stochastic extragradient trajectory `(z_k, \hat{z}_k)` driven by
proposal/update oracles `(GProp, GUpd)`. -/
noncomputable def nemirovskiTraj {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  | 0 =>
    let zHat := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv) h1 z0 (GProp z0 (ω 0).1)
    (z0, zHat)
  | k + 1 =>
    let prev := nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k
    let z := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      h2 prev.1 (GUpd prev.2 (ω k).2)
    let zHat := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      h1 z (GProp z (ω (k + 1)).1)
    (z, zHat)

@[simp]
theorem nemirovskiTraj_zero_fst {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) :
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω 0).1 = z0 := (rfl)

@[simp]
theorem nemirovskiTraj_zero_snd {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) :
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω 0).2 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        h1 z0 (GProp z0 (ω 0).1) := (rfl)

@[simp]
theorem nemirovskiTraj_succ_fst {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω (k + 1)).1 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        h2 (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).1
        (GUpd (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2 (ω k).2) := (rfl)

@[simp]
theorem nemirovskiTraj_succ_snd {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω (k + 1)).2 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        h1 (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω (k + 1)).1
        (GProp (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω (k + 1)).1
          (ω (k + 1)).1) := (rfl)

theorem nemirovskiTraj_fst_mem {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).1 ∈
      Optimization.prodSetLp (unitHypercube n) Y := by
  cases k with
  | zero => rw [nemirovskiTraj_zero_fst]; exact hz0
  | succ k => rw [nemirovskiTraj_succ_fst]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _

theorem nemirovskiTraj_snd_mem {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2 ∈
      Optimization.prodSetLp (unitHypercube n) Y := by
  cases k with
  | zero => rw [nemirovskiTraj_zero_snd]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _
  | succ k => rw [nemirovskiTraj_succ_snd]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _

/-- Nemirovski's virtual auxiliary sequence `v_k`, initialized at `z_0` and
updated with the oracle noise `Δ_k = GUpd(\hat{z}_k) - F(\hat{z}_k)`. -/
noncomputable def nemirovskiAuxV {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  | 0 => z0
  | k + 1 =>
    let zHat := (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2
    let vk := nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k
    Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      h2 vk (F zHat - GUpd zHat (ω k).2)

@[simp]
theorem nemirovskiAuxV_zero {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) :
    nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω 0 = z0 := (rfl)

@[simp]
theorem nemirovskiAuxV_succ {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω (k + 1) =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        h2 (nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k)
        (F (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2 -
          GUpd (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2 (ω k).2) := (rfl)

theorem nemirovskiAuxV_mem {n m t : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℝ) {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k ∈
      Optimization.prodSetLp (unitHypercube n) Y := by
  cases k with
  | zero => rw [nemirovskiAuxV_zero]; exact hz0
  | succ k => rw [nemirovskiAuxV_succ]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _

/-! ### 3. Private Prefix Factorization and Conditional Laws -/

private def nemPreMap (m t k : ℕ) (ω : ∀ _j : ℕ, ZoegStepSample m t) : PreDom m t k :=
  (fun i ↦ ω i.val, (ω k).1)

private lemma measurable_nemPreMap (m t k : ℕ) : Measurable (nemPreMap m t k) :=
  (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
    (measurable_pi_apply (X := fun _j ↦ ZoegStepSample m t) k).fst

private lemma indepFun_prefix_step_n (m t k : ℕ) :
    IndepFun (fun ω : ∀ _j : ℕ, ZoegStepSample m t ↦ fun i : Fin k ↦ ω i.val) (fun ω ↦ ω k)
      (zoegMeasure m fun _ ↦ t) := by
  rw [zoegMeasure_def]
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _j ↦ zoegStepMeasure m t)
    (S := Set.Iio k) (T := {k}) (Set.disjoint_singleton_right.2 Set.self_notMem_Iio)).comp
    (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply (⟨i.val, i.isLt⟩ : Set.Iio k))
    (measurable_pi_apply (⟨k, Set.mem_singleton k⟩ : ({k} : Set ℕ)))

private lemma zoegMeasure_map_prefix_pair_n (m t k : ℕ) :
    (zoegMeasure m fun _ ↦ t).map (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) =
      ((zoegMeasure m fun _ ↦ t).map (fun ω ↦ fun i : Fin k ↦ ω i.val)).prod
        ((gaussPi m t).prod (gaussPi m t)) := by
  have hm_pre : Measurable (fun ω : ∀ _j, ZoegStepSample m t ↦ fun i : Fin k ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [(indepFun_prefix_step_n m t k).map_prod_eq_prod_map_map hm_pre.aemeasurable
    (measurable_pi_apply k).aemeasurable]
  congr 1; rw [zoegMeasure_def, Measure.infinitePi_map_eval, zoegStepMeasure_def]

private lemma zoegMeasure_map_nemPrefix_fst_prod (m t k : ℕ) :
    (zoegMeasure m fun _ ↦ t).map (fun ω ↦ (fun i : Fin k ↦ ω i.val, (ω k).1)) =
      ((zoegMeasure m fun _ ↦ t).map (fun ω ↦ fun i : Fin k ↦ ω i.val)).prod (gaussPi m t) := by
  have hm := (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.val).prodMk
    (measurable_pi_apply (X := fun _j ↦ ZoegStepSample m t) k)
  rw [show (fun ω : ∀ _j, ZoegStepSample m t ↦ (fun i : Fin k ↦ ω i.val, (ω k).1)) =
      (Prod.map id Prod.fst) ∘ (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) from rfl,
    ← Measure.map_map (measurable_id.prodMap measurable_fst) hm, zoegMeasure_map_prefix_pair_n,
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma zoegMeasure_map_nemPreMap_prod (m t k : ℕ) :
    (zoegMeasure m fun _ ↦ t).map (fun ω ↦ (nemPreMap m t k ω, (ω k).2)) =
      ((zoegMeasure m fun _ ↦ t).map (nemPreMap m t k)).prod (gaussPi m t) := by
  let e := (MeasurableEquiv.prodAssoc : PreDom m t k × (Fin t → Vec m) ≃ᵐ _).symm
  have hm := (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.val).prodMk
    (measurable_pi_apply (X := fun _j ↦ ZoegStepSample m t) k)
  rw [show (fun ω ↦ (nemPreMap m t k ω, (ω k).2)) =
      e ∘ (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) from rfl,
    ← Measure.map_map e.measurable hm, zoegMeasure_map_prefix_pair_n,
    (measurePreserving_prodAssoc _ _ _).symm.map_eq, ← zoegMeasure_map_nemPrefix_fst_prod]; rfl

private noncomputable def nemPreZ {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m) (h1 h2 : ℝ) (z0 : ZSp n m) :
    (k : ℕ) → StepS m t k → ZSp n m
  | 0, _ => z0
  | k + 1, p =>
      let pz := nemPreZ Y hne hcomp hconv GProp GUpd h1 h2 z0 k (fun i ↦ p i.castSucc)
      let pzHat := zStep Y hne hcomp hconv h1 pz (GProp pz (p (Fin.last k)).1)
      zStep Y hne hcomp hconv h2 pz (GUpd pzHat (p (Fin.last k)).2)

private noncomputable def nemPreZHat {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m) (h1 h2 : ℝ) (z0 : ZSp n m)
    (k : ℕ) (q : PreDom m t k) : ZSp n m :=
  let zk := nemPreZ Y hne hcomp hconv GProp GUpd h1 h2 z0 k q.1
  zStep Y hne hcomp hconv h1 zk (GProp zk q.2)

private noncomputable def nemPreV {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m) (F : ZSp n m → ZSp n m)
    (h1 h2 : ℝ) (z0 : ZSp n m) : (k : ℕ) → StepS m t k → ZSp n m
  | 0, _ => z0
  | k + 1, p =>
      let vk := nemPreV Y hne hcomp hconv GProp GUpd F h1 h2 z0 k (fun i ↦ p i.castSucc)
      let pz := nemPreZ Y hne hcomp hconv GProp GUpd h1 h2 z0 k (fun i ↦ p i.castSucc)
      let pzHat := zStep Y hne hcomp hconv h1 pz (GProp pz (p (Fin.last k)).1)
      zStep Y hne hcomp hconv h2 vk (F pzHat - GUpd pzHat (p (Fin.last k)).2)

private lemma measurable_zStep_n {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Set (Vec m))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (η : ℝ) {z g : Ω → ZSp n m}
    (hmz : Measurable z) (hmg : Measurable g) :
    Measurable (fun ω ↦ zStep Y hne hcomp hconv η (z ω) (g ω)) := by
  simp_rw [zStep, Optimization.stochasticVIStep_def]
  exact (continuous_hilbertProjection _ _ _ _).measurable.comp (hmz.sub (hmg.const_smul η))

private lemma measurable_nemPreZ {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    {GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m}
    (hmProp : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GProp p.1 p.2))
    (hmUpd : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GUpd p.1 p.2))
    (h1 h2 : ℝ) (z0 : ZSp n m) (k : ℕ) :
    Measurable (nemPreZ Y hne hcomp hconv GProp GUpd h1 h2 z0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hpre := ih.comp (show Measurable (fun (p : StepS m t (k + 1)) (i : Fin k) ↦ p i.castSucc)
      from measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    have hlast : Measurable (fun p : StepS m t (k + 1) ↦ p (Fin.last k)) := measurable_pi_apply _
    exact measurable_zStep_n Y hne hcomp hconv h2 hpre (hmUpd.comp
      ((measurable_zStep_n Y hne hcomp hconv h1 hpre (hmProp.comp
        (hpre.prodMk hlast.fst))).prodMk hlast.snd))

private lemma measurable_nemPreZHat {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    {GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m}
    (hmProp : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GProp p.1 p.2))
    (hmUpd : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GUpd p.1 p.2))
    (h1 h2 : ℝ) (z0 : ZSp n m) (k : ℕ) :
    Measurable (nemPreZHat Y hne hcomp hconv GProp GUpd h1 h2 z0 k) := by
  have hzk := (measurable_nemPreZ Y hne hcomp hconv hmProp hmUpd h1 h2 z0 k).comp
    (measurable_fst : Measurable (Prod.fst : PreDom m t k → _))
  exact measurable_zStep_n Y hne hcomp hconv h1 hzk (hmProp.comp (hzk.prodMk measurable_snd))

private lemma measurable_nemPreV {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    {GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m}
    (hmProp : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GProp p.1 p.2))
    (hmUpd : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GUpd p.1 p.2))
    {F : ZSp n m → ZSp n m} (hmF : Measurable F) (h1 h2 : ℝ) (z0 : ZSp n m) (k : ℕ) :
    Measurable (nemPreV Y hne hcomp hconv GProp GUpd F h1 h2 z0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hm_cast : Measurable (fun (p : StepS m t (k + 1)) (i : Fin k) ↦ p i.castSucc) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hvk := ih.comp hm_cast
    have hpz := (measurable_nemPreZ Y hne hcomp hconv hmProp hmUpd h1 h2 z0 k).comp hm_cast
    have hlast : Measurable (fun p : StepS m t (k + 1) ↦ p (Fin.last k)) := measurable_pi_apply _
    have hzH := measurable_zStep_n Y hne hcomp hconv h1 hpz (hmProp.comp (hpz.prodMk hlast.fst))
    exact measurable_zStep_n Y hne hcomp hconv h2 hvk
      ((hmF.comp hzH).sub (hmUpd.comp (hzH.prodMk hlast.snd)))

private lemma nemirovskiTraj_eq_prefix {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m) (h1 h2 : ℝ) (z0 : ZSp n m)
    (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).1 =
        nemPreZ Y hne hcomp hconv GProp GUpd h1 h2 z0 k (fun i : Fin k ↦ ω i.val) ∧
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2 =
        nemPreZHat Y hne hcomp hconv GProp GUpd h1 h2 z0 k (nemPreMap m t k ω) := by
  induction k with
  | zero => exact ⟨by rw [nemirovskiTraj_zero_fst]; rfl, by rw [nemirovskiTraj_zero_snd]; rfl⟩
  | succ k ih =>
    have hfst : (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω (k + 1)).1 =
        nemPreZ Y hne hcomp hconv GProp GUpd h1 h2 z0 (k + 1) (fun i ↦ ω i.val) := by
      rw [nemirovskiTraj_succ_fst, ih.1, ih.2]; rfl
    exact ⟨hfst, by rw [nemirovskiTraj_succ_snd, hfst]; rfl⟩

private lemma nemirovskiAuxV_eq_prefix {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m) (F : ZSp n m → ZSp n m)
    (h1 h2 : ℝ) (z0 : ZSp n m) (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k =
      nemPreV Y hne hcomp hconv GProp GUpd F h1 h2 z0 k (fun i : Fin k ↦ ω i.val) := by
  induction k with
  | zero => rw [nemirovskiAuxV_zero]; rfl
  | succ k ih =>
    have htr := nemirovskiTraj_eq_prefix Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k
    rw [nemirovskiAuxV_succ, ih, htr.2]; rfl

/-! ### 4. Modular Measure, Expectation, and Pointwise Helpers for Ergodic Average -/

private noncomputable def nemErrTerm {n m t : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m) (F : ZSp n m → ZSp n m)
    (h1 h2 bias : ℝ) (z0 : ZSp n m) (k : ℕ) (ω : ℕ → ZoegStepSample m t) : ℝ :=
  let traj := nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k
  let vk := nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k
  h2 ^ 2 * (‖GUpd traj.2 (ω k).2‖ ^ 2 + ‖GUpd traj.2 (ω k).2 - F traj.2‖ ^ 2) +
    h2 * h1 * (‖GUpd traj.2 (ω k).2‖ ^ 2 + ‖GProp traj.1 (ω k).1‖ ^ 2) +
    2 * h2 * ⟪GUpd traj.2 (ω k).2 - F traj.2, vk - traj.2⟫_ℝ + 2 * h2 * bias

private lemma nemirovski_ergodicAvg_mem_and_gap {n m t : ℕ} {Y : Set (Vec m)}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : SFun n m} (hcont : ∀ S, Continuous (fun y ↦ f S y))
    {GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m}
    (hm_GProp : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GProp p.1 p.2))
    (hm_GUpd : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GUpd p.1 p.2))
    (h1 h2 : ℝ) (z0 : ZSp n m) (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)
    (∀ ω, zAv ω ∈ ProdZ (n := n) Y) ∧ (∫ ω, zAv ω ∂P) ∈ ProdZ (n := n) Y ∧
      Integrable (fun ω ↦ lovaszDualityGap Y f (zAv ω)) P ∧
      0 ≤ ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P := by
  dsimp only; let P := zoegMeasure m (fun _ ↦ t)
  let zAv := fun ω ↦ ergodicAvg (fun k ↦
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)
  have hzAv_mem (ω) : zAv ω ∈ ProdZ (n := n) Y := Optimization.ergodicAvg_mem_convex
    (convex_prodSetLp (convex_unitHypercube n) hconv) (Nat.succ_le_succ (Nat.zero_le N))
    fun k _ ↦ nemirovskiTraj_snd_mem Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k
  have hm_zHat (k : ℕ) : Measurable (fun ω ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) := by
    simp_rw [show (fun ω ↦ (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) =
        fun ω ↦ nemPreZHat Y hne hcomp hconv GProp GUpd h1 h2 z0 k (nemPreMap m t k ω) from
      funext fun ω ↦ (nemirovskiTraj_eq_prefix Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2]
    exact (measurable_nemPreZHat Y hne hcomp hconv hm_GProp hm_GUpd h1 h2 z0 k).comp
      (measurable_nemPreMap m t k)
  have hm_zAv : Measurable zAv := by
    simp_rw [zAv, Optimization.ergodicAvg_def]
    exact (Finset.measurable_sum _ fun k _ ↦ hm_zHat k).const_smul (((N + 1 : ℕ) : ℝ)⁻¹)
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm_n (n := n) hY_comp.isBounded
  have hint_zAv : Integrable zAv P :=
    integrable_bounded_of_measurable_n (C := R) hm_zAv fun ω ↦ hR _ (hzAv_mem ω)
  have hzAv_int_mem : (∫ ω, zAv ω ∂P) ∈ ProdZ (n := n) Y :=
    (convex_prodSetLp (convex_unitHypercube n) hconv).integral_mem
      (isClosed_prodSetLp (isClosed_unitHypercube n) hY_comp.isClosed)
      (Eventually.of_forall hzAv_mem) hint_zAv
  have hm_gap : Measurable (fun ω ↦ lovaszDualityGap Y f (zAv ω)) := by
    have hcont_sub : Continuous ((ProdZ (n := n) Y).domRestrict (lovaszDualityGap Y f)) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_lovaszDualityGap hne hY_comp hcont)
    exact hcont_sub.measurable.comp (hm_zAv.codRestrict hzAv_mem)
  obtain ⟨M, hM⟩ := ((isCompact_unitHypercube n).prod hY_comp).exists_bound_of_continuousOn
    (continuous_lovaszKernel hcont).continuousOn
  have hM' : ∀ x ∈ unitHypercube n, ∀ y ∈ Y, |lovaszKernel f x y| ≤ M := fun x hx y hy ↦ by
    simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hM (x, y) ⟨hx, hy⟩
  have hint_gap : Integrable (fun ω ↦ lovaszDualityGap Y f (zAv ω)) P := by
    refine integrable_bounded_of_measurable_n (C := M + M) hm_gap fun ω ↦ ?_
    have hzM := mem_prodSetLp_iff.mp (hzAv_mem ω)
    obtain ⟨y0, hy0⟩ := hne
    have hba : BddAbove ((fun y ↦ lovaszKernel f (zAv ω).fst y) '' Y) :=
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hM' _ hzM.1 y hy)⟩
    have hs_bd : |sSup ((fun y ↦ lovaszKernel f (zAv ω).fst y) '' Y)| ≤ M := abs_le.mpr
      ⟨by linarith [(neg_le_abs _).trans (hM' _ hzM.1 y0 hy0), le_csSup hba ⟨y0, hy0, rfl⟩],
       csSup_le ⟨_, y0, hy0, rfl⟩ fun _ ⟨y, hy, hye⟩ ↦
         hye ▸ (le_abs_self _).trans (hM' _ hzM.1 y hy)⟩
    have hbb : BddBelow ((fun x ↦ lovaszKernel f x (zAv ω).snd) '' unitHypercube n) :=
      ⟨-M, by rintro _ ⟨x, hx, rfl⟩; linarith [(neg_le_abs _).trans (hM' x hx _ hzM.2)]⟩
    have hi_bd : |sInf ((fun x ↦ lovaszKernel f x (zAv ω).snd) '' unitHypercube n)| ≤ M :=
      abs_le.mpr ⟨le_csInf ((nonempty_unitHypercube n).image _) fun _ ⟨x, hx, hxe⟩ ↦ by
          rw [← hxe]; linarith [(neg_le_abs _).trans (hM' x hx _ hzM.2)],
        by linarith [(le_abs_self _).trans (hM' 0 (zero_mem_unitHypercube n) _ hzM.2),
          csInf_le hbb ⟨0, zero_mem_unitHypercube n, rfl⟩]⟩
    rw [Real.norm_eq_abs, lovaszDualityGap_def]
    exact (abs_sub _ _).trans (add_le_add hs_bd hi_bd)
  exact ⟨hzAv_mem, hzAv_int_mem, hint_gap,
    integral_nonneg fun ω ↦ lovaszDualityGap_nonneg_aux hY_comp hcont (hzAv_mem ω)⟩

private lemma nemirovski_upd_var_le {n m t : ℕ} {Y : Set (Vec m)}
    {GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m}
    (hm_GUpd : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GUpd p.1 p.2))
    {F : ZSp n m → ZSp n m} {Q : ℝ}
    (hunb : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, GUpd z u ∂gaussPi m t = F z)
    {MUpd : (Fin t → Vec m) → ℝ} (hMUpd_int : Integrable MUpd (gaussPi m t))
    (hMUpd_pt : ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m, ‖GUpd z u‖ ^ 2 ≤ MUpd u)
    (hUpd_sq : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, ‖GUpd z u‖ ^ 2 ∂gaussPi m t ≤ Q)
    {w : ZSp n m} (hw : w ∈ ProdZ (n := n) Y) :
    Integrable (fun u : Fin t → Vec m ↦ GUpd w u) (gaussPi m t) ∧
      ∫ u : Fin t → Vec m, ‖GUpd w u - F w‖ ^ 2 ∂gaussPi m t ≤ Q := by
  have hm_gu : Measurable (fun u : Fin t → Vec m ↦ GUpd w u) :=
    hm_GUpd.comp (measurable_const.prodMk measurable_id)
  have hgu : Integrable (fun u : Fin t → Vec m ↦ GUpd w u) (gaussPi m t) :=
    ((integrable_const (1 : ℝ)).add hMUpd_int).mono' hm_gu.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ (by nlinarith [sq_nonneg (‖GUpd w u‖ - 1)] :
        ‖GUpd w u‖ ≤ 1 + ‖GUpd w u‖ ^ 2).trans (add_le_add le_rfl (hMUpd_pt w hw u)))
  refine ⟨hgu, ?_⟩
  have hgsq : Integrable (fun u : Fin t → Vec m ↦ ‖GUpd w u‖ ^ 2) (gaussPi m t) :=
    hMUpd_int.mono' (hm_gu.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMUpd_pt w hw u)
  have hin_int : Integrable (fun u : Fin t → Vec m ↦ ⟪GUpd w u, F w⟫_ℝ) (gaussPi m t) := by
    have hp := (innerSL ℝ (F w)).integrable_comp hgu
    simpa only [innerSL_apply_apply, real_inner_comm] using hp
  have hin_eq : ∫ u : Fin t → Vec m, ⟪GUpd w u, F w⟫_ℝ ∂(gaussPi m t) = ‖F w‖ ^ 2 := by
    have hp := (innerSL ℝ (F w)).integral_comp_comm hgu
    simp only [innerSL_apply_apply] at hp
    rw [show (fun u ↦ ⟪GUpd w u, F w⟫_ℝ) = fun u ↦ ⟪F w, GUpd w u⟫_ℝ from
      funext fun _ ↦ real_inner_comm _ _, hp, hunb w hw, real_inner_self_eq_norm_sq]
  have hsub : Integrable (fun u : Fin t → Vec m ↦ ‖GUpd w u‖ ^ 2 - 2 * ⟪GUpd w u, F w⟫_ℝ)
      (gaussPi m t) := hgsq.sub (hin_int.const_mul 2)
  have hexp : (fun u : Fin t → Vec m ↦ ‖GUpd w u - F w‖ ^ 2) = fun u ↦
      ‖GUpd w u‖ ^ 2 - 2 * ⟪GUpd w u, F w⟫_ℝ + ‖F w‖ ^ 2 :=
    funext fun u ↦ norm_sub_sq_real (GUpd w u) (F w)
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hgsq (hin_int.const_mul 2),
    integral_const_mul, hin_eq, integral_const, probReal_univ, one_smul]
  linarith [hUpd_sq w hw, sq_nonneg ‖F w‖]

private lemma nemirovski_step_sq_expectations {n m t : ℕ} {Y : Set (Vec m)}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    {GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m}
    (hm_GProp : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GProp p.1 p.2))
    (hm_GUpd : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GUpd p.1 p.2))
    {F : ZSp n m → ZSp n m} (hmF : Measurable F) {SF Q : ℝ}
    (hF_bd : ∀ z ∈ ProdZ (n := n) Y, ‖F z‖ ≤ SF)
    (hunb : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, GUpd z u ∂gaussPi m t = F z)
    {MUpd MProp : (Fin t → Vec m) → ℝ}
    (hMUpd_int : Integrable MUpd (gaussPi m t))
    (hMUpd_pt : ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m, ‖GUpd z u‖ ^ 2 ≤ MUpd u)
    (hUpd_sq : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, ‖GUpd z u‖ ^ 2 ∂gaussPi m t ≤ Q)
    (hMProp_int : Integrable MProp (gaussPi m t))
    (hMProp_pt : ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m, ‖GProp z u‖ ^ 2 ≤ MProp u)
    (hProp_sq : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, ‖GProp z u‖ ^ 2 ∂gaussPi m t ≤ Q)
    (h1 h2 : ℝ) {z0 : ZSp n m} (hz0 : z0 ∈ ProdZ (n := n) Y) (k : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let z := fun ω ↦ (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).1
    let zHat := fun ω ↦ (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2
    (Integrable (fun ω ↦ ‖GUpd (zHat ω) (ω k).2‖ ^ 2) P ∧
        ∫ ω, ‖GUpd (zHat ω) (ω k).2‖ ^ 2 ∂P ≤ Q) ∧
      (Integrable (fun ω ↦ ‖GUpd (zHat ω) (ω k).2 - F (zHat ω)‖ ^ 2) P ∧
        ∫ ω, ‖GUpd (zHat ω) (ω k).2 - F (zHat ω)‖ ^ 2 ∂P ≤ Q) ∧
      (Integrable (fun ω ↦ ‖GProp (z ω) (ω k).1‖ ^ 2) P ∧
        ∫ ω, ‖GProp (z ω) (ω k).1‖ ^ 2 ∂P ≤ Q) := by
  dsimp only; let P := zoegMeasure m (fun _ ↦ t)
  let z := fun ω ↦ (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).1
  let zHat := fun ω ↦ (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2
  let zPre := nemPreZ Y hne hcomp hconv GProp GUpd h1 h2 z0 k
  let zHatPre := nemPreZHat Y hne hcomp hconv GProp GUpd h1 h2 z0 k
  have hzPre_mem (p : StepS m t k) : zPre p ∈ ProdZ (n := n) Y := by
    cases k <;> [exact hz0; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _]
  have hzHPre_mem (q : PreDom m t k) : zHatPre q ∈ ProdZ (n := n) Y :=
    Optimization.stochasticVIStep_mem _ _ _ _ _ _ _
  have hm_pre0 : Measurable (fun ω : ∀ _j, ZoegStepSample m t ↦ fun i : Fin k ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hm_zPre := measurable_nemPreZ Y hne hcomp hconv hm_GProp hm_GUpd h1 h2 z0 k
  have hm_zHPre := measurable_nemPreZHat Y hne hcomp hconv hm_GProp hm_GUpd h1 h2 z0 k
  have : IsProbabilityMeasure (P.map (nemPreMap m t k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_nemPreMap m t k).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure (P.map fun ω : ∀ _j,
      ZoegStepSample m t ↦ fun i : Fin k ↦ ω i.val) :=
    (Measure.isProbabilityMeasure_map_iff hm_pre0.aemeasurable).mpr inferInstance
  have mk := measurable_pi_apply (X := fun _j ↦ ZoegStepSample m t) k
  obtain ⟨h1a, h2a⟩ := integral_map_prod_le_n (measurable_nemPreMap m t k) mk.snd
    (zoegMeasure_map_nemPreMap_prod m t k)
    (fun (q : PreDom m t k) (u : Fin t → Vec m) ↦ ‖GUpd (zHatPre q) u‖ ^ 2)
    ((hm_GUpd.comp (hm_zHPre.comp measurable_fst |>.prodMk measurable_snd)).norm.pow_const 2)
    hMUpd_int Q (fun q u ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (hMUpd_pt _ (hzHPre_mem q) u))
    (fun q ↦ hUpd_sq _ (hzHPre_mem q))
  have heqa : (fun ω ↦ ‖GUpd (zHat ω) (ω k).2‖ ^ 2) =
      fun ω ↦ ‖GUpd (zHatPre (nemPreMap m t k ω)) (ω k).2‖ ^ 2 :=
    funext fun ω ↦ by dsimp only [zHat]; rw [(nemirovskiTraj_eq_prefix Y hne hcomp hconv
      GProp GUpd h1 h2 z0 ω k).2]
  have hMdom : Integrable (fun u : Fin t → Vec m ↦ 2 * MUpd u + 2 * SF ^ 2) (gaussPi m t) :=
    (hMUpd_int.const_mul 2).add (integrable_const (2 * SF ^ 2))
  obtain ⟨h1b, h2b⟩ := integral_map_prod_le_n (measurable_nemPreMap m t k) mk.snd
    (zoegMeasure_map_nemPreMap_prod m t k)
    (fun (q : PreDom m t k) (u : Fin t → Vec m) ↦ ‖GUpd (zHatPre q) u - F (zHatPre q)‖ ^ 2)
    (((hm_GUpd.comp (hm_zHPre.comp measurable_fst |>.prodMk measurable_snd)).sub
      (hmF.comp (hm_zHPre.comp measurable_fst))).norm.pow_const 2)
    hMdom Q
    (fun q u ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖GUpd (zHatPre q) u - F (zHatPre q)‖ ^ 2 ≤
          (‖GUpd (zHatPre q) u‖ + ‖F (zHatPre q)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      have hm := hMUpd_pt _ (hzHPre_mem q) u
      have hfsq : ‖F (zHatPre q)‖ ^ 2 ≤ SF ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hF_bd _ (hzHPre_mem q)) 2
      nlinarith [sq_nonneg (‖GUpd (zHatPre q) u‖ - ‖F (zHatPre q)‖)])
    (fun q ↦ (nemirovski_upd_var_le hm_GUpd hunb hMUpd_int hMUpd_pt hUpd_sq (hzHPre_mem q)).2)
  have heqb : (fun ω ↦ ‖GUpd (zHat ω) (ω k).2 - F (zHat ω)‖ ^ 2) =
      fun ω ↦ ‖GUpd (zHatPre (nemPreMap m t k ω)) (ω k).2 -
        F (zHatPre (nemPreMap m t k ω))‖ ^ 2 :=
    funext fun ω ↦ by dsimp only [zHat]; rw [(nemirovskiTraj_eq_prefix Y hne hcomp hconv
      GProp GUpd h1 h2 z0 ω k).2]
  obtain ⟨h1c, h2c⟩ := integral_map_prod_le_n hm_pre0 mk.fst
    (zoegMeasure_map_nemPrefix_fst_prod m t k)
    (fun (p : StepS m t k) (u : Fin t → Vec m) ↦ ‖GProp (zPre p) u‖ ^ 2)
    ((hm_GProp.comp (hm_zPre.comp measurable_fst |>.prodMk measurable_snd)).norm.pow_const 2)
    hMProp_int Q (fun p u ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (hMProp_pt _ (hzPre_mem p) u))
    (fun p ↦ hProp_sq _ (hzPre_mem p))
  have heqc : (fun ω ↦ ‖GProp (z ω) (ω k).1‖ ^ 2) =
      fun ω ↦ ‖GProp (zPre fun i : Fin k ↦ ω i.val) (ω k).1‖ ^ 2 :=
    funext fun ω ↦ by dsimp only [z]; rw [(nemirovskiTraj_eq_prefix Y hne hcomp hconv
      GProp GUpd h1 h2 z0 ω k).1]
  exact ⟨⟨heqa ▸ h1a, heqa ▸ h2a⟩, ⟨heqb ▸ h1b, heqb ▸ h2b⟩, ⟨heqc ▸ h1c, heqc ▸ h2c⟩⟩

private lemma nemirovski_step_zero_cross {n m t : ℕ} {Y : Set (Vec m)}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hbd : Bornology.IsBounded Y)
    {GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m}
    (hm_GProp : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GProp p.1 p.2))
    (hm_GUpd : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ GUpd p.1 p.2))
    {F : ZSp n m → ZSp n m} (hmF : Measurable F) {SF Q : ℝ}
    (hF_bd : ∀ z ∈ ProdZ (n := n) Y, ‖F z‖ ≤ SF)
    (hunb : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, GUpd z u ∂gaussPi m t = F z)
    {MUpd : (Fin t → Vec m) → ℝ} (hMUpd_int : Integrable MUpd (gaussPi m t))
    (hMUpd_pt : ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m, ‖GUpd z u‖ ^ 2 ≤ MUpd u)
    (hUpd_sq : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, ‖GUpd z u‖ ^ 2 ∂gaussPi m t ≤ Q)
    (h1 h2 : ℝ) {z0 : ZSp n m} (hz0 : z0 ∈ ProdZ (n := n) Y) (k : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω ↦ (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2
    let vk := fun ω ↦ nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k
    Integrable (fun ω ↦ ⟪GUpd (zHat ω) (ω k).2 - F (zHat ω), vk ω - zHat ω⟫_ℝ) P ∧
      ∫ ω, ⟪GUpd (zHat ω) (ω k).2 - F (zHat ω), vk ω - zHat ω⟫_ℝ ∂P = 0 := by
  dsimp only; let P := zoegMeasure m (fun _ ↦ t)
  let zHat := fun ω ↦ (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2
  let vk := fun ω ↦ nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k
  let zHatPre := nemPreZHat Y hne hcomp hconv GProp GUpd h1 h2 z0 k
  let vPre := nemPreV Y hne hcomp hconv GProp GUpd F h1 h2 z0 k
  have hzHPre_mem (q : PreDom m t k) : zHatPre q ∈ ProdZ (n := n) Y :=
    Optimization.stochasticVIStep_mem _ _ _ _ _ _ _
  have hvPre_mem (p : StepS m t k) : vPre p ∈ ProdZ (n := n) Y := by
    cases k <;> [exact hz0; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _]
  have hm_zHPre := measurable_nemPreZHat Y hne hcomp hconv hm_GProp hm_GUpd h1 h2 z0 k
  have hm_vPre := measurable_nemPreV Y hne hcomp hconv hm_GProp hm_GUpd hmF h1 h2 z0 k
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm_n (n := n) hbd
  have mk := measurable_pi_apply (X := fun _j ↦ ZoegStepSample m t) k
  let diff : PreDom m t k → ZSp n m := fun q ↦ vPre q.1 - zHatPre q
  have hm_diff : Measurable diff := (hm_vPre.comp measurable_fst).sub hm_zHPre
  have hdiff_bd (q) : ‖diff q‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by linarith [hR _ (hvPre_mem q.1), hR _ (hzHPre_mem q)])
  have hMdom : Integrable (fun u : Fin t → Vec m ↦ (1 + SF + MUpd u) * (2 * R)) (gaussPi m t) :=
    ((integrable_const (1 + SF)).add hMUpd_int).mul_const (2 * R)
  have hm_prod : Measurable (fun p : PreDom m t k × (Fin t → Vec m) ↦
      ⟪GUpd (zHatPre p.1) p.2 - F (zHatPre p.1), diff p.1⟫_ℝ) :=
    continuous_inner.measurable.comp
      (((hm_GUpd.comp ((hm_zHPre.comp measurable_fst).prodMk measurable_snd)).sub
        (hmF.comp (hm_zHPre.comp measurable_fst))).prodMk (hm_diff.comp measurable_fst))
  have hbdF (q : PreDom m t k) (u : Fin t → Vec m) :
      |⟪GUpd (zHatPre q) u - F (zHatPre q), diff q⟫_ℝ| ≤ (1 + SF + MUpd u) * (2 * R) := by
    have hgn : ‖GUpd (zHatPre q) u‖ ≤ 1 + MUpd u :=
      (by nlinarith [sq_nonneg (‖GUpd (zHatPre q) u‖ - 1)] :
        ‖GUpd (zHatPre q) u‖ ≤ 1 + ‖GUpd (zHatPre q) u‖ ^ 2).trans
        (add_le_add le_rfl (hMUpd_pt _ (hzHPre_mem q) u))
    have hfn : ‖F (zHatPre q)‖ ≤ SF := hF_bd _ (hzHPre_mem q)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (by linarith))
      (hdiff_bd q) (norm_nonneg _)
      (by linarith [norm_nonneg (GUpd (zHatPre q) u), norm_nonneg (F (zHatPre q))]))
  have heq_q (q : PreDom m t k) :
      ∫ u : Fin t → Vec m, ⟪GUpd (zHatPre q) u - F (zHatPre q), diff q⟫_ℝ ∂gaussPi m t = 0 := by
    have hu := (nemirovski_upd_var_le hm_GUpd hunb hMUpd_int hMUpd_pt hUpd_sq (hzHPre_mem q)).1
    have hsub : Integrable (fun u : Fin t → Vec m ↦
        GUpd (zHatPre q) u - F (zHatPre q)) (gaussPi m t) := hu.sub (integrable_const _)
    have hp := (innerSL ℝ (diff q)).integral_comp_comm hsub
    simp only [innerSL_apply_apply] at hp
    rw [show (fun u ↦ ⟪GUpd (zHatPre q) u - F (zHatPre q), diff q⟫_ℝ) = fun u ↦
        ⟪diff q, GUpd (zHatPre q) u - F (zHatPre q)⟫_ℝ from
        funext fun _ ↦ real_inner_comm _ _, hp,
      integral_sub hu (integrable_const _), hunb _ (hzHPre_mem q),
      integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
  obtain ⟨h1', h2'⟩ := integral_map_prod_eq_n (measurable_nemPreMap m t k) mk.snd
    (zoegMeasure_map_nemPreMap_prod m t k)
    (fun (q : PreDom m t k) (u : Fin t → Vec m) ↦
      ⟪GUpd (zHatPre q) u - F (zHatPre q), diff q⟫_ℝ)
    (fun _ ↦ (0 : ℝ)) hm_prod measurable_const hMdom 0 hbdF (fun _ ↦ by simp) heq_q
  have heq : (fun ω ↦ ⟪GUpd (zHat ω) (ω k).2 - F (zHat ω), vk ω - zHat ω⟫_ℝ) =
      fun ω ↦ ⟪GUpd (zHatPre (nemPreMap m t k ω)) (ω k).2 -
        F (zHatPre (nemPreMap m t k ω)), diff (nemPreMap m t k ω)⟫_ℝ :=
    funext fun ω ↦ by
      dsimp only [zHat, vk, diff]
      rw [(nemirovskiTraj_eq_prefix Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2,
        nemirovskiAuxV_eq_prefix Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k, nemPreMap]
  exact ⟨heq ▸ h1', by rw [heq, h2', integral_const, smul_zero]⟩

private lemma nemirovski_pointwise_ergodic_gap_le {n m t : ℕ} {Y : Set (Vec m)}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : SFun n m} (hf : IsSubmodularConcave f) (hcont : ∀ S, Continuous (fun y ↦ f S y))
    (GProp GUpd : ZSp n m → (Fin t → Vec m) → ZSp n m) (F : ZSp n m → ZSp n m) {bias : ℝ}
    (hbias : ∀ z ∈ ProdZ (n := n) Y, ∀ w ∈ ProdZ (n := n) Y,
      lovaszKernel f z.fst w.snd - lovaszKernel f w.fst z.snd ≤ ⟪F z, z - w⟫_ℝ + bias)
    {h1 h2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) {z0 : ZSp n m} (hz0 : z0 ∈ ProdZ (n := n) Y)
    {barR0 : ℝ} (hbarR0 : ∀ z ∈ ProdZ (n := n) Y, ‖z0 - z‖ ≤ barR0) (N : ℕ)
    (ω : ℕ → ZoegStepSample m t) :
    let zAv := ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)
    2 * h2 * ((N : ℝ) + 1) * lovaszDualityGap Y f zAv ≤ 2 * barR0 ^ 2 +
      ∑ k ∈ Finset.range (N + 1), nemErrTerm Y hne hcomp hconv GProp GUpd F h1 h2 bias z0 k ω := by
  dsimp only
  let traj := nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω
  let z := fun k ↦ (traj k).1
  let zHat := fun k ↦ (traj k).2
  let v := fun k ↦ nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k
  let zAv := ergodicAvg zHat (N + 1)
  have hcont_x : Continuous (fun x ↦ lovaszKernel f x zAv.snd) := by
    rw [show (fun x ↦ lovaszKernel f x zAv.snd) = setFnLovasz (fun S ↦ f S zAv.snd) from
      funext fun x ↦ lovaszKernel_def f x zAv.snd]
    exact continuous_setFnLovasz _
  have hcont_y : Continuous (fun y ↦ lovaszKernel f zAv.fst y) :=
    (continuous_lovaszKernel hcont).comp (continuous_const.prodMk continuous_id)
  obtain ⟨yBar, hyBar_mem, hyBar_max⟩ := hY_comp.exists_isMaxOn hne hcont_y.continuousOn
  obtain ⟨xBar, hxBar_mem, hxBar_min⟩ := (isCompact_unitHypercube n).exists_isMinOn
    (nonempty_unitHypercube n) hcont_x.continuousOn
  let zBar : ZSp n m := WithLp.toLp 2 (xBar, yBar)
  have hzBar : zBar ∈ ProdZ (n := n) Y := ⟨hxBar_mem, hyBar_mem⟩
  have hgap_eq : lovaszDualityGap Y f zAv =
      lovaszKernel f zAv.fst zBar.snd - lovaszKernel f zBar.fst zAv.snd := by
    have hsup : IsGreatest ((fun y ↦ lovaszKernel f zAv.fst y) '' Y)
        (lovaszKernel f zAv.fst yBar) :=
      ⟨⟨yBar, hyBar_mem, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hyBar_max hy⟩
    have hinf : IsLeast ((fun x ↦ lovaszKernel f x zAv.snd) '' unitHypercube n)
        (lovaszKernel f xBar zAv.snd) :=
      ⟨⟨xBar, hxBar_mem, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hxBar_min hx⟩
    rw [lovaszDualityGap_def, hsup.csSup_eq, hinf.csInf_eq]; rfl
  have hw : ∑ _k ∈ Finset.range (N + 1), ((N + 1 : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (by positivity)]
  have hjen1 : lovaszKernel f zAv.fst zBar.snd ≤ ((N + 1 : ℝ)⁻¹) *
      ∑ k ∈ Finset.range (N + 1), lovaszKernel f (zHat k).fst zBar.snd := by
    rw [show zAv.fst = ∑ k ∈ Finset.range (N + 1), ((N + 1 : ℝ)⁻¹) • (zHat k).fst by
      dsimp only [zAv]; rw [Optimization.ergodicAvg_prod_fst, Optimization.ergodicAvg_def,
        Finset.smul_sum]; push_cast; rfl, Finset.mul_sum]
    exact (convexOn_lovaszKernel hf zBar.snd).map_sum_le (fun _ _ ↦ by positivity) hw
      (fun _ _ ↦ Set.mem_univ _)
  have hjen2 : ((N + 1 : ℝ)⁻¹) *
      ∑ k ∈ Finset.range (N + 1), lovaszKernel f zBar.fst (zHat k).snd ≤
      lovaszKernel f zBar.fst zAv.snd := by
    rw [show zAv.snd = ∑ k ∈ Finset.range (N + 1), ((N + 1 : ℝ)⁻¹) • (zHat k).snd by
      dsimp only [zAv]; rw [Optimization.ergodicAvg_prod_snd, Optimization.ergodicAvg_def,
        Finset.smul_sum]; push_cast; rfl, Finset.mul_sum]
    exact (concaveOn_lovaszKernel hf hzBar.1).le_map_sum (fun _ _ ↦ by positivity) hw
      (fun _ _ ↦ Set.mem_univ _)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNgap : ((N : ℝ) + 1) * lovaszDualityGap Y f zAv ≤
      ∑ k ∈ Finset.range (N + 1), (lovaszKernel f (zHat k).fst zBar.snd -
        lovaszKernel f zBar.fst (zHat k).snd) := by
    have hsub : ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        (lovaszKernel f (zHat k).fst zBar.snd - lovaszKernel f zBar.fst (zHat k).snd) =
        ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1), lovaszKernel f (zHat k).fst zBar.snd -
          ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
            lovaszKernel f zBar.fst (zHat k).snd := by rw [Finset.sum_sub_distrib, mul_sub]
    have hinv : lovaszDualityGap Y f zAv ≤ ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        (lovaszKernel f (zHat k).fst zBar.snd - lovaszKernel f zBar.fst (zHat k).snd) := by linarith
    calc ((N : ℝ) + 1) * lovaszDualityGap Y f zAv
        ≤ ((N : ℝ) + 1) * (((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
            (lovaszKernel f (zHat k).fst zBar.snd - lovaszKernel f zBar.fst (zHat k).snd)) :=
          mul_le_mul_of_nonneg_left hinv hNpos.le
      _ = ∑ k ∈ Finset.range (N + 1), (lovaszKernel f (zHat k).fst zBar.snd -
            lovaszKernel f zBar.fst (zHat k).snd) := by
          rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hstep (k : ℕ) :
      2 * h2 * (lovaszKernel f (zHat k).fst zBar.snd - lovaszKernel f zBar.fst (zHat k).snd) ≤
        (‖z k - zBar‖ ^ 2 - ‖z (k + 1) - zBar‖ ^ 2) +
          (‖v k - zBar‖ ^ 2 - ‖v (k + 1) - zBar‖ ^ 2) +
          nemErrTerm Y hne hcomp hconv GProp GUpd F h1 h2 bias z0 k ω := by
    have hzk_m : z k ∈ ProdZ (n := n) Y :=
      nemirovskiTraj_fst_mem Y hne hcomp hconv GProp GUpd h1 h2 hz0 ω k
    have hvk_m : v k ∈ ProdZ (n := n) Y :=
      nemirovskiAuxV_mem Y hne hcomp hconv GProp GUpd F h1 h2 hz0 ω k
    have hzHk_m : zHat k ∈ ProdZ (n := n) Y :=
      nemirovskiTraj_snd_mem Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k
    have hb := hbias (zHat k) hzHk_m zBar hzBar
    have hproj := nemirovski_two_proj_step_le hne hcomp hconv hh1.le hh2.le hzk_m hvk_m hzBar
      (GProp (z k) (ω k).1) (GUpd (zHat k) (ω k).2) (F (zHat k))
    dsimp only at hproj
    have hzH_eq : zHat k = zStep Y hne hcomp hconv h1 (z k) (GProp (z k) (ω k).1) := by
      dsimp only [z, zHat, traj]; cases k <;> simp
    have hzN_eq : z (k + 1) = zStep Y hne hcomp hconv h2 (z k) (GUpd (zHat k) (ω k).2) := by
      dsimp only [z, zHat, traj]; rw [nemirovskiTraj_succ_fst]
    have hvN_eq : v (k + 1) = zStep Y hne hcomp hconv h2 (v k)
        (F (zHat k) - GUpd (zHat k) (ω k).2) := by
      dsimp only [v, zHat, traj]; rw [nemirovskiAuxV_succ]
    dsimp only [zStep] at hzH_eq hzN_eq hvN_eq
    rw [← hzH_eq, ← hzN_eq, ← hvN_eq] at hproj
    have hcross : 2 * ‖GUpd (zHat k) (ω k).2‖ * ‖GProp (z k) (ω k).1‖ ≤
        ‖GUpd (zHat k) (ω k).2‖ ^ 2 + ‖GProp (z k) (ω k).1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖GUpd (zHat k) (ω k).2‖ - ‖GProp (z k) (ω k).1‖)]
    have hcross' : 2 * h2 * h1 * (‖GUpd (zHat k) (ω k).2‖ * ‖GProp (z k) (ω k).1‖) ≤
        h2 * h1 * (‖GUpd (zHat k) (ω k).2‖ ^ 2 + ‖GProp (z k) (ω k).1‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hcross (mul_nonneg hh2.le hh1.le)
      linarith
    have h_b : 2 * h2 * (lovaszKernel f (zHat k).fst zBar.snd -
        lovaszKernel f zBar.fst (zHat k).snd) ≤
        2 * h2 * ⟪F (zHat k), zHat k - zBar⟫_ℝ + 2 * h2 * bias := by
      have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * h2)
      linarith
    dsimp only [nemErrTerm]
    change _ ≤ _ + (h2 ^ 2 * (‖GUpd (zHat k) (ω k).2‖ ^ 2 + ‖GUpd (zHat k) (ω k).2 -
      F (zHat k)‖ ^ 2) + h2 * h1 * (‖GUpd (zHat k) (ω k).2‖ ^ 2 + ‖GProp (z k) (ω k).1‖ ^ 2) +
      2 * h2 * ⟪GUpd (zHat k) (ω k).2 - F (zHat k), v k - zHat k⟫_ℝ + 2 * h2 * bias)
    linarith
  have hsum : 2 * h2 * ∑ k ∈ Finset.range (N + 1), (lovaszKernel f (zHat k).fst zBar.snd -
      lovaszKernel f zBar.fst (zHat k).snd) ≤ 2 * barR0 ^ 2 +
      ∑ k ∈ Finset.range (N + 1), nemErrTerm Y hne hcomp hconv GProp GUpd F h1 h2 bias z0 k ω := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k ↦ ‖z k - zBar‖ ^ 2) (N + 1),
      Finset.sum_range_sub' (fun k ↦ ‖v k - zBar‖ ^ 2) (N + 1)]
    have h0z : ‖z 0 - zBar‖ ^ 2 ≤ barR0 ^ 2 := by
      dsimp only [z, traj]; rw [nemirovskiTraj_zero_fst]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbarR0 zBar hzBar) 2
    have h0v : ‖v 0 - zBar‖ ^ 2 ≤ barR0 ^ 2 := by
      dsimp only [v]; rw [nemirovskiAuxV_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbarR0 zBar hzBar) 2
    linarith [sq_nonneg ‖z (N + 1) - zBar‖, sq_nonneg ‖v (N + 1) - zBar‖]
  have hmul_N := mul_le_mul_of_nonneg_left hNgap (by positivity : 0 ≤ 2 * h2)
  linarith

/-! ### 5. Expected Ergodic-Average Duality Gap and ε-Saddle Guarantee -/

/-- Expected ergodic-average Lovász duality gap bound via Nemirovski's auxiliary sequence. -/
theorem nemirovski_ergodicAvg_dualityGap_le {n m t : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f)
    (hcont : ∀ S, Continuous (fun y ↦ f S y))
    {GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hm_GProp : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) × (Fin t → EuclideanSpace ℝ (Fin m)) ↦ GProp p.1 p.2))
    (hm_GUpd : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) × (Fin t → EuclideanSpace ℝ (Fin m)) ↦ GUpd p.1 p.2))
    {F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmF : Measurable F) {SF Q bias : ℝ} (_hSF : 0 ≤ SF) (_hQ : 0 ≤ Q)
    (hF_bd : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖F z‖ ≤ SF)
    (hunb : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin t → EuclideanSpace ℝ (Fin m), GUpd z u
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) = F z)
    {MUpd MProp : (Fin t → EuclideanSpace ℝ (Fin m)) → ℝ}
    (hMUpd_int : Integrable MUpd
      (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hMUpd_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GUpd z u‖ ^ 2 ≤ MUpd u)
    (hUpd_sq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GUpd z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ Q)
    (hMProp_int : Integrable MProp
      (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hMProp_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GProp z u‖ ^ 2 ≤ MProp u)
    (hProp_sq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GProp z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ Q)
    (hbias : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ w ∈ Optimization.prodSetLp (unitHypercube n) Y,
        lovaszKernel f z.fst w.snd - lovaszKernel f w.fst z.snd ≤ ⟪F z, z - w⟫_ℝ + bias)
    {h1 h2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {barR0 : ℝ} (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)
    (∀ ω, zAv ω ∈ Optimization.prodSetLp (unitHypercube n) Y) ∧
      (∫ ω, zAv ω ∂P) ∈ Optimization.prodSetLp (unitHypercube n) Y ∧
      0 ≤ ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤
        barR0 ^ 2 / (h2 * ((N : ℝ) + 1)) + (h2 + h1) * Q + bias := by
  dsimp only; let P := zoegMeasure m (fun _ ↦ t)
  let errTerm := fun k ω ↦ nemErrTerm Y hne hcomp hconv GProp GUpd F h1 h2 bias z0 k ω
  obtain ⟨hzAv_mem, hzAv_int, hint_gap, hgap_nn⟩ := nemirovski_ergodicAvg_mem_and_gap
    hne hcomp hconv hY_comp hcont hm_GProp hm_GUpd h1 h2 z0 N
  have hsq (k : ℕ) := nemirovski_step_sq_expectations hne hcomp hconv hm_GProp hm_GUpd hmF
    hF_bd hunb hMUpd_int hMUpd_pt hUpd_sq hMProp_int hMProp_pt hProp_sq h1 h2 hz0 k
  have hzero (k : ℕ) := nemirovski_step_zero_cross hne hcomp hconv hY_comp.isBounded hm_GProp
    hm_GUpd hmF hF_bd hunb hMUpd_int hMUpd_pt hUpd_sq h1 h2 hz0 k
  have herr_int (k : ℕ) : Integrable (errTerm k) P :=
    ((((hsq k).1.1.add (hsq k).2.1.1).const_mul (h2 ^ 2)).add
      (((hsq k).1.1.add (hsq k).2.2.1).const_mul (h2 * h1))).add
      ((hzero k).1.const_mul (2 * h2)) |>.add (integrable_const _)
  have herr_E (k : ℕ) : ∫ ω, errTerm k ω ∂P ≤ 2 * h2 * ((h2 + h1) * Q + bias) := by
    let tr := fun ω ↦ nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k
    let vk := fun ω ↦ nemirovskiAuxV Y hne hcomp hconv GProp GUpd F h1 h2 z0 ω k
    have h1a : Integrable (fun ω ↦ ‖GUpd (tr ω).2 (ω k).2‖ ^ 2) P := (hsq k).1.1
    have h1b : Integrable (fun ω ↦ ‖GUpd (tr ω).2 (ω k).2 - F (tr ω).2‖ ^ 2) P := (hsq k).2.1.1
    have h1c : Integrable (fun ω ↦ ‖GProp (tr ω).1 (ω k).1‖ ^ 2) P := (hsq k).2.2.1
    have h1i : Integrable (fun ω ↦ h2 ^ 2 *
        (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 + ‖GUpd (tr ω).2 (ω k).2 - F (tr ω).2‖ ^ 2)) P :=
      (h1a.add h1b).const_mul (h2 ^ 2)
    have h2i : Integrable (fun ω ↦ h2 * h1 *
        (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 + ‖GProp (tr ω).1 (ω k).1‖ ^ 2)) P :=
      (h1a.add h1c).const_mul (h2 * h1)
    have h3i : Integrable (fun ω ↦ 2 * h2 *
        ⟪GUpd (tr ω).2 (ω k).2 - F (tr ω).2, vk ω - (tr ω).2⟫_ℝ) P :=
      (hzero k).1.const_mul (2 * h2)
    have h12i : Integrable (fun ω ↦
        h2 ^ 2 * (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 + ‖GUpd (tr ω).2 (ω k).2 - F (tr ω).2‖ ^ 2) +
        h2 * h1 * (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 + ‖GProp (tr ω).1 (ω k).1‖ ^ 2)) P :=
      h1i.add h2i
    have h123i : Integrable (fun ω ↦
        (h2 ^ 2 * (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 + ‖GUpd (tr ω).2 (ω k).2 - F (tr ω).2‖ ^ 2) +
          h2 * h1 * (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 + ‖GProp (tr ω).1 (ω k).1‖ ^ 2)) +
        2 * h2 * ⟪GUpd (tr ω).2 (ω k).2 - F (tr ω).2, vk ω - (tr ω).2⟫_ℝ) P :=
      h12i.add h3i
    have hz_eq : ∫ ω, ⟪GUpd (tr ω).2 (ω k).2 - F (tr ω).2, vk ω - (tr ω).2⟫_ℝ ∂P = 0 :=
      (hzero k).2
    dsimp only [errTerm, nemErrTerm]
    change ∫ ω, ((h2 ^ 2 * (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 +
        ‖GUpd (tr ω).2 (ω k).2 - F (tr ω).2‖ ^ 2) +
      h2 * h1 * (‖GUpd (tr ω).2 (ω k).2‖ ^ 2 + ‖GProp (tr ω).1 (ω k).1‖ ^ 2)) +
      2 * h2 * ⟪GUpd (tr ω).2 (ω k).2 - F (tr ω).2, vk ω - (tr ω).2⟫_ℝ) +
      2 * h2 * bias ∂P ≤ _
    rw [integral_add h123i (integrable_const _), integral_add h12i h3i, integral_add h1i h2i,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add h1a h1b, integral_add h1a h1c,
      hz_eq, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    have hsq1 := add_le_add (hsq k).1.2 (hsq k).2.1.2
    have hsq2 := add_le_add (hsq k).1.2 (hsq k).2.2.2
    nlinarith [sq_nonneg h2, mul_nonneg hh2.le hh1.le]
  have hE_le := integral_mono (hint_gap.const_mul (2 * h2 * ((N : ℝ) + 1)))
    ((integrable_const _).add (integrable_finset_sum_n _ fun k _ ↦ herr_int k))
    (fun ω ↦ nemirovski_pointwise_ergodic_gap_le hne hcomp hconv hY_comp hf hcont GProp GUpd F
      hbias hh1 hh2 hz0 hbarR0 N ω)
  change ∫ ω, 2 * h2 * ((N : ℝ) + 1) * lovaszDualityGap Y f (ergodicAvg (fun k ↦
    (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)) ∂P ≤
    ∫ ω, (2 * barR0 ^ 2 + ∑ k ∈ Finset.range (N + 1), errTerm k ω) ∂P at hE_le
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_finset_sum_n _ fun k _ ↦
      herr_int k), integral_const, probReal_univ, one_smul,
    integral_finset_sum_n _ fun k _ ↦ herr_int k] at hE_le
  have hsum_E : ∑ k ∈ Finset.range (N + 1), ∫ ω, errTerm k ω ∂P ≤
      ((N : ℝ) + 1) * (2 * h2 * ((h2 + h1) * Q + bias)) := by
    refine (Finset.sum_le_sum fun k _ ↦ herr_E k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hcomb : 2 * h2 * ((N : ℝ) + 1) * ∫ ω, lovaszDualityGap Y f (ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)) ∂P ≤
      2 * barR0 ^ 2 + ((N : ℝ) + 1) * (2 * h2 * ((h2 + h1) * Q + bias)) := by linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * h2 * ((N : ℝ) + 1))
  have hlhs : (2 * h2 * ((N : ℝ) + 1) * ∫ ω, lovaszDualityGap Y f (ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)) ∂P) /
      (2 * h2 * ((N : ℝ) + 1)) = ∫ ω, lovaszDualityGap Y f (ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)) ∂P := by
    field_simp [hh2.ne', (by positivity : (N : ℝ) + 1 ≠ 0)]
  have hrhs_eq : (2 * barR0 ^ 2 + ((N : ℝ) + 1) * (2 * h2 * ((h2 + h1) * Q + bias))) /
      (2 * h2 * ((N : ℝ) + 1)) = barR0 ^ 2 / (h2 * ((N : ℝ) + 1)) + (h2 + h1) * Q + bias := by
    field_simp [hh2.ne', (by positivity : (N : ℝ) + 1 ≠ 0)]; ring
  rw [hlhs, hrhs_eq] at hdiv
  exact ⟨hzAv_mem, hzAv_int, hgap_nn, hdiv⟩

/-- Expected ergodic-average `ε`-saddle guarantee in both `lovaszDualityGap` and `tauDualityGap`. -/
theorem nemirovski_ergodicAvg_eps_saddle {n m t : ℕ} (hm : 0 < m)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsSubmodularConcave f)
    (hcont : ∀ S, Continuous (fun y ↦ f S y))
    {GProp GUpd : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin t → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hm_GProp : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) × (Fin t → EuclideanSpace ℝ (Fin m)) ↦ GProp p.1 p.2))
    (hm_GUpd : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) × (Fin t → EuclideanSpace ℝ (Fin m)) ↦ GUpd p.1 p.2))
    {F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmF : Measurable F) {SF Q : ℝ} (hSF : 0 ≤ SF) (hQ_pos : 0 < Q)
    (hF_bd : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖F z‖ ≤ SF)
    (hunb : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin t → EuclideanSpace ℝ (Fin m), GUpd z u
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) = F z)
    {MUpd MProp : (Fin t → EuclideanSpace ℝ (Fin m)) → ℝ}
    (hMUpd_int : Integrable MUpd
      (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hMUpd_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GUpd z u‖ ^ 2 ≤ MUpd u)
    (hUpd_sq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GUpd z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ Q)
    (hMProp_int : Integrable MProp
      (Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hMProp_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GProp z u‖ ^ 2 ≤ MProp u)
    (hProp_sq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖GProp z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ Q)
    {L0y : ℝ≥0} (hL0y : (0 : ℝ) < L0y) {ε μ : ℝ} (hε : 0 < ε) (_hμ_pos : 0 < μ)
    (hμ_le : μ ≤ ε / (2 * (L0y : ℝ) * Real.sqrt m))
    (hbias : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ w ∈ Optimization.prodSetLp (unitHypercube n) Y,
        lovaszKernel f z.fst w.snd - lovaszKernel f w.fst z.snd ≤
          ⟪F z, z - w⟫_ℝ + μ * (L0y : ℝ) * Real.sqrt m)
    {h1 h2 : ℝ} (hh1 : 0 < h1)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {barR0 : ℝ} (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (hbarR0_pos : 0 < barR0) (N : ℕ)
    (hh1_le : h1 ≤ 1 / (Real.sqrt ((N : ℝ) + 1) * Real.sqrt Q))
    (hh2_eq : h2 = barR0 / (Real.sqrt ((N : ℝ) + 1) * Real.sqrt Q))
    (hN : Nat.ceil (4 * (2 * barR0 + 1) ^ 2 * Q / ε ^ 2 - 1) ≤ N) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)
    (∀ ω, zAv ω ∈ Optimization.prodSetLp (unitHypercube n) Y) ∧
      (∫ ω, zAv ω ∂P) ∈ Optimization.prodSetLp (unitHypercube n) Y ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤ ε ∧
      ∫ ω, tauDualityGap Y f (levelSet (zAv ω).fst) (zAv ω).snd ∂P ≤ ε := by
  dsimp only
  let S : ℝ := Real.sqrt Q; let R1 : ℝ := Real.sqrt ((N : ℝ) + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hQ_pos
  have hS_sq : S ^ 2 = Q := Real.sq_sqrt hQ_pos.le
  have hR1_pos : 0 < R1 := Real.sqrt_pos.mpr (by positivity)
  have hR1_sq : R1 ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hh2_pos : 0 < h2 := by rw [hh2_eq]; positivity
  obtain ⟨hzAv_mem, hzAv_int, _, hgap_le⟩ := nemirovski_ergodicAvg_dualityGap_le
    hne hcomp hconv hY_comp hf hcont hm_GProp hm_GUpd hmF hSF hQ_pos.le hF_bd hunb
    hMUpd_int hMUpd_pt hUpd_sq hMProp_int hMProp_pt hProp_sq hbias hh1 hh2_pos hz0 hbarR0 N
  dsimp only at hzAv_mem hzAv_int hgap_le
  have hceil : 4 * (2 * barR0 + 1) ^ 2 * Q / ε ^ 2 - 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr hN)
  have hN_ge : 4 * (2 * barR0 + 1) ^ 2 * S ^ 2 ≤ ε ^ 2 * ((N : ℝ) + 1) := by
    rw [hS_sq]; exact ((div_le_iff₀ (sq_pos_of_pos hε)).mp (by linarith)).trans_eq (mul_comm _ _)
  have hsqrt_le : (2 * barR0 + 1) * S / R1 ≤ ε / 2 := by
    rw [div_le_div_iff₀ hR1_pos two_pos]
    refine le_of_sq_le_sq ?_ (mul_nonneg hε.le hR1_pos.le)
    rw [mul_pow, mul_pow, mul_pow, hR1_sq]; nlinarith
  have hterm1 : barR0 ^ 2 / (h2 * ((N : ℝ) + 1)) = barR0 * S / R1 := by
    have hh2' : h2 = barR0 / (R1 * S) := hh2_eq
    rw [hh2', ← hR1_sq]; field_simp [hbarR0_pos.ne', hR1_pos.ne', hS_pos.ne']
  have hterm2 : (h2 + h1) * Q ≤ (barR0 + 1) * S / R1 := by
    have hsum : h2 + h1 ≤ (barR0 + 1) / (R1 * S) := by
      have h1' : h1 ≤ 1 / (R1 * S) := hh1_le
      rw [hh2_eq]; change barR0 / (R1 * S) + h1 ≤ (barR0 + 1) / (R1 * S)
      linarith [show barR0 / (R1 * S) + 1 / (R1 * S) = (barR0 + 1) / (R1 * S) by
        field_simp [hR1_pos.ne', hS_pos.ne']]
    exact ((mul_le_mul_of_nonneg_right hsum (sq_nonneg S)).trans_eq' (by rw [hS_sq])).trans_eq
      (by field_simp [hR1_pos.ne', hS_pos.ne'])
  have hterm3 : μ * (L0y : ℝ) * Real.sqrt m ≤ ε / 2 := by
    have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ_le L0y.coe_nonneg)
      hm_pos.le).trans_eq (by field_simp [hL0y.ne', hm_pos.ne'])
  have hlov : ∫ ω, lovaszDualityGap Y f (ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1))
        ∂(zoegMeasure m fun _ ↦ t) ≤ ε := by
    have hsum12 : barR0 * S / R1 + (barR0 + 1) * S / R1 = (2 * barR0 + 1) * S / R1 := by
      field_simp [hR1_pos.ne']; ring
    linarith
  have htau_eq : (fun ω ↦ tauDualityGap Y f (levelSet (ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)).fst)
      (ergodicAvg (fun k ↦
      (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)).snd) =
      fun ω ↦ lovaszDualityGap Y f (ergodicAvg (fun k ↦
        (nemirovskiTraj Y hne hcomp hconv GProp GUpd h1 h2 z0 ω k).2) (N + 1)) :=
    funext fun ω ↦ tauDualityGap_levelSet_eq_aux Y f (hzAv_mem ω).1
  exact ⟨hzAv_mem, hzAv_int, hlov, by rwa [htau_eq]⟩

end Papers.arxiv_2601_21243
