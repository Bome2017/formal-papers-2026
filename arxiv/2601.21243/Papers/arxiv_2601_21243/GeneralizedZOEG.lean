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

public import Papers.arxiv_2601_21243.OnlineZOEG

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Generalized Extragradient Engine for Online `ZO-EG` Variants

Provides a unified extragradient trajectory `genZoegStates` with step-indexed proposal and update
oracles `(GProp, GUpd)`, prefix factorization, Borel measurability, one-step expected inner-product
bound `gen_one_step_expected_inner_le`, telescoping online gap bound
`gen_sum_one_step_expected_lovaszGap_le`, and the measurable best-response bridge
`gen_online_dualityGap_le`. Used in `AlternativeOracles` and `OracleRemarks`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open GameTheory (hilbertProjection continuous_hilbertProjection
  lipschitzWith_one_hilbertProjection hilbertProjection_eq_self)
open Optimization (prodSetLp stochasticVIStep mem_prodSetLp_iff convex_prodSetLp
  isClosed_prodSetLp nonempty_prodSetLp isComplete_prodSetLp)
open scoped BigOperators InnerProductSpace NNReal Papers.arxiv_2601_21243

namespace Papers.arxiv_2601_21243

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ZSp (n m : ℕ) := WithLp 2 (Vec n × Vec m)
private abbrev ProdZ {n m : ℕ} (Y : Set (Vec m)) := prodSetLp (unitHypercube n) Y
private abbrev SFun (n m : ℕ) := Finset (Fin n) → Vec m → ℝ
private abbrev StepS (m : ℕ) (t : ℕ → ℕ) (k : ℕ) := ∀ i : Fin k, ZoegStepSample m (t i)
private noncomputable abbrev gaussPi (m t : ℕ) := Measure.pi fun _ : Fin t ↦ stdGaussian (Vec m)
private abbrev PreDom (m : ℕ) (t : ℕ → ℕ) (k : ℕ) := StepS m t k × (Fin (t k) → Vec m)

/-! ### Private measure, integrability, and projection helpers -/

private lemma integrable_finset_sum_g {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_g {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (by simp)) (integrable_finset_sum_g s fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_finset_sum_g {X ι E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_integral_of_map_g {Ω Ω' F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    (hmφ : Measurable φ) (hmap : P.map φ = Q) {g : Ω' → F} (hg : Integrable g Q) :
    Integrable (fun ω ↦ g (φ ω)) P ∧ ∫ ω, g (φ ω) ∂P = ∫ q, g q ∂Q :=
  have hsm : AEStronglyMeasurable g (P.map φ) := hmap ▸ hg.aestronglyMeasurable
  ⟨(integrable_map_measure hsm hmφ.aemeasurable).mp (hmap ▸ hg),
    by rw [← hmap]; exact (integral_map hmφ.aemeasurable hsm).symm⟩

private lemma integrable_integral_eval_pi_g {t : ℕ} {E F : Type*} [MeasurableSpace E]
    {γ : Measure E} [IsProbabilityMeasure γ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Integrable g γ) (i : Fin t) :
    Integrable (fun u : Fin t → E ↦ g (u i)) (Measure.pi fun _ : Fin t ↦ γ) ∧
      ∫ u : Fin t → E, g (u i) ∂(Measure.pi fun _ : Fin t ↦ γ) = ∫ v, g v ∂γ :=
  integrable_integral_of_map_g (measurable_pi_apply i)
    (measurePreserving_eval (fun _ : Fin t ↦ γ) i).map_eq hg

private lemma integral_map_prod_le_g {Ω Q U : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace U] {P : Measure Ω} {P₀ : Measure Q} {ν : Measure U}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure ν] {φ : Ω → Q} {ψ : Ω → U}
    (hmφ : Measurable φ) (hmψ : Measurable ψ) (hmap : P.map (fun ω ↦ (φ ω, ψ ω)) = P₀.prod ν)
    (F : Q → U → ℝ) (hmF : Measurable (fun p : Q × U ↦ F p.1 p.2)) {M : U → ℝ} (hM : Integrable M ν)
    (C : ℝ) (hbd : ∀ q u, |F q u| ≤ M u) (hF_le : ∀ q, ∫ u, F q u ∂ν ≤ C) :
    Integrable (fun ω ↦ F (φ ω) (ψ ω)) P ∧ ∫ ω, F (φ ω) (ψ ω) ∂P ≤ C := by
  have hint : Integrable (fun p : Q × U ↦ F p.1 p.2) (P₀.prod ν) := (hM.comp_snd P₀).mono'
    hmF.aestronglyMeasurable (Eventually.of_forall fun p ↦ by simpa using hbd p.1 p.2)
  have ⟨h1, h2⟩ := integrable_integral_of_map_g (hmφ.prodMk hmψ) hmap hint
  refine ⟨h1, h2.symm ▸ ?_⟩; rw [integral_prod _ hint]
  exact (integral_mono hint.integral_prod_left (integrable_const _) hF_le).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

private lemma integral_map_prod_eq_g {Ω Q U : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace U] {P : Measure Ω} {ν : Measure U} [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] {φ : Ω → Q} {ψ : Ω → U} (hmφ : Measurable φ) (hmψ : Measurable ψ)
    (hmap : P.map (fun ω ↦ (φ ω, ψ ω)) = (P.map φ).prod ν) (F : Q → U → ℝ) (G : Q → ℝ)
    (hmF : Measurable (fun p : Q × U ↦ F p.1 p.2)) (hmG : Measurable G) {M : U → ℝ}
    (hM : Integrable M ν) (C : ℝ) (hbdF : ∀ᵐ q ∂(P.map φ), ∀ u, |F q u| ≤ M u)
    (hbdG : ∀ᵐ q ∂(P.map φ), |G q| ≤ C) (heq : ∀ q, ∫ u, F q u ∂ν = G q) :
    Integrable (fun ω ↦ F (φ ω) (ψ ω)) P ∧ ∫ ω, F (φ ω) (ψ ω) ∂P = ∫ ω, G (φ ω) ∂P := by
  have : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hmφ.aemeasurable).mpr inferInstance
  have hint : Integrable (fun p : Q × U ↦ F p.1 p.2) ((P.map φ).prod ν) := (hM.comp_snd _).mono'
    hmF.aestronglyMeasurable ((Measure.quasiMeasurePreserving_fst.ae hbdF).mono fun p hp ↦ by
      simpa using hp p.2)
  have ⟨h1, h2⟩ := integrable_integral_of_map_g (hmφ.prodMk hmψ) hmap hint
  have hintG : Integrable G (P.map φ) := (integrable_const C).mono' hmG.aestronglyMeasurable
    (hbdG.mono fun q hq ↦ by simpa using hq)
  refine ⟨h1, ?_⟩; rw [h2, integral_prod _ hint]; simp_rw [heq]
  exact (integrable_integral_of_map_g hmφ rfl hintG).2.symm

private lemma integrable_bounded_of_measurable_g {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {g : Ω → E} (hm : Measurable g) {C : ℝ}
    (hbd : ∀ ω, ‖g ω‖ ≤ C) : Integrable g P :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hbd ω))] using hbd ω)

private lemma prodSetLp_bounded_norm_g {n m : ℕ} {Y : Set (Vec m)} (hbd : Bornology.IsBounded Y) :
    ∃ R : ℝ, ∀ z ∈ ProdZ (n := n) Y, ‖z‖ ≤ R := by
  obtain ⟨rY, hrY⟩ := hbd.subset_closedBall 0
  obtain ⟨rX, hrX⟩ := (isCompact_unitHypercube n).isBounded.subset_closedBall 0
  refine ⟨Real.sqrt (max rX 0 ^ 2 + max rY 0 ^ 2), fun z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [mem_prodSetLp_iff] at hz; rw [WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((by
    simpa [dist_zero_right] using hrX hz.1 : ‖z.fst‖ ≤ rX).trans (le_max_left _ _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((by
      simpa [dist_zero_right] using hrY hz.2 : ‖z.snd‖ ≤ rY).trans (le_max_left _ _)) 2)

private lemma indepFun_prefix_step_g {m : ℕ} (t : ℕ → ℕ) (k : ℕ) :
    IndepFun (fun ω : ∀ j : ℕ, ZoegStepSample m (t j) ↦ fun i : Fin k ↦ ω i.val) (fun ω ↦ ω k)
      (zoegMeasure m t) := by
  rw [zoegMeasure_def]
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun j ↦ zoegStepMeasure m (t j))
    (S := Set.Iio k) (T := {k}) (Set.disjoint_singleton_right.2 Set.self_notMem_Iio)).comp
    (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply (⟨i.val, i.isLt⟩ : Set.Iio k))
    (measurable_pi_apply (⟨k, Set.mem_singleton k⟩ : ({k} : Set ℕ)))

private lemma zoegMeasure_map_prefix_pair_g (m : ℕ) (t : ℕ → ℕ) (k : ℕ) :
    (zoegMeasure m t).map (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) =
      ((zoegMeasure m t).map (fun ω ↦ fun i : Fin k ↦ ω i.val)).prod
        ((gaussPi m (t k)).prod (gaussPi m (t k))) := by
  have hm_pre : Measurable (fun ω : ∀ j, ZoegStepSample m (t j) ↦ fun i : Fin k ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [(indepFun_prefix_step_g t k).map_prod_eq_prod_map_map hm_pre.aemeasurable
    (measurable_pi_apply k).aemeasurable]
  congr 1; rw [zoegMeasure_def, Measure.infinitePi_map_eval, zoegStepMeasure_def]

private lemma zoegMeasure_map_prefix_fst_prod_g (m : ℕ) (t : ℕ → ℕ) (k : ℕ) :
    (zoegMeasure m t).map (fun ω ↦ (fun i : Fin k ↦ ω i.val, (ω k).1)) =
      ((zoegMeasure m t).map (fun ω ↦ fun i : Fin k ↦ ω i.val)).prod (gaussPi m (t k)) := by
  have hm := (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.val).prodMk
    (measurable_pi_apply (X := fun j ↦ ZoegStepSample m (t j)) k)
  rw [show (fun ω : ∀ j, ZoegStepSample m (t j) ↦ (fun i : Fin k ↦ ω i.val, (ω k).1)) =
      (Prod.map id Prod.fst) ∘ (fun ω ↦ (fun i : Fin k ↦ ω i.val, ω k)) from rfl,
    ← Measure.map_map (measurable_id.prodMap measurable_fst) hm, zoegMeasure_map_prefix_pair_g,
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul]

private noncomputable abbrev zStep {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) :=
  stochasticVIStep (ProdZ (n := n) Y) (nonempty_prodSetLp (nonempty_unitHypercube n) hne)
    (isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
    (convex_prodSetLp (convex_unitHypercube n) hconv)

private lemma norm_sub_zStep_le_g {n m : ℕ} {Y : Set (Vec m)} (hne : Y.Nonempty)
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

/-! ### 1. Generalized Extragradient Trajectory, Measurability, and Telescoping Bound -/

/-- Generalized extragradient trajectory `(z_k, \hat{z}_k)` on `[0, 1]^n × Y` driven by
step-indexed proposal oracles `GProp k` and update oracles `GUpd k`. -/
noncomputable def genZoegStates {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  | 0 =>
    let zHat := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      (h1 0) z0 (GProp 0 z0 (ω 0).1)
    (z0, zHat)
  | k + 1 =>
    let prev := genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k
    let z := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      (h2 k) prev.1 (GUpd k prev.2 (ω k).2)
    let zHat := Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
      (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
      (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
      (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
      (h1 (k + 1)) z (GProp (k + 1) z (ω (k + 1)).1)
    (z, zHat)

@[simp]
theorem genZoegStates_zero_fst {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) :
    (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω 0).1 = z0 := (rfl)

@[simp]
theorem genZoegStates_zero_snd {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) :
    (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω 0).2 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        (h1 0) z0 (GProp 0 z0 (ω 0).1) := (rfl)

@[simp]
theorem genZoegStates_succ_fst {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω (k + 1)).1 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        (h2 k) (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).1
        (GUpd k (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).2 (ω k).2) := (rfl)

@[simp]
theorem genZoegStates_succ_snd {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω (k + 1)).2 =
      Optimization.stochasticVIStep (Optimization.prodSetLp (unitHypercube n) Y)
        (Optimization.nonempty_prodSetLp (nonempty_unitHypercube n) hne)
        (Optimization.isComplete_prodSetLp (isComplete_unitHypercube n) hcomp)
        (Optimization.convex_prodSetLp (convex_unitHypercube n) hconv)
        (h1 (k + 1)) (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω (k + 1)).1
        (GProp (k + 1) (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω (k + 1)).1
          (ω (k + 1)).1) := (rfl)

theorem genZoegStates_fst_mem {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℕ → ℝ) {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).1 ∈
      Optimization.prodSetLp (unitHypercube n) Y := by
  cases k with
  | zero => rw [genZoegStates_zero_fst]; exact hz0
  | succ k => rw [genZoegStates_succ_fst]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _

theorem genZoegStates_snd_mem {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).2 ∈
      Optimization.prodSetLp (unitHypercube n) Y := by
  cases k with
  | zero => rw [genZoegStates_zero_snd]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _
  | succ k => rw [genZoegStates_succ_snd]; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _

private noncomputable def genPrefixZ {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → ZSp n m → (Fin (t k) → Vec m) → ZSp n m)
    (h1 h2 : ℕ → ℝ) (z0 : ZSp n m) : (k : ℕ) → StepS m t k → ZSp n m
  | 0, _ => z0
  | k + 1, p =>
      let pz := genPrefixZ Y hne hcomp hconv t GProp GUpd h1 h2 z0 k (fun i ↦ p i.castSucc)
      let pzHat := zStep Y hne hcomp hconv (h1 k) pz (GProp k pz (p (Fin.last k)).1)
      zStep Y hne hcomp hconv (h2 k) pz (GUpd k pzHat (p (Fin.last k)).2)

private noncomputable def genPrefixZHat {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → ZSp n m → (Fin (t k) → Vec m) → ZSp n m)
    (h1 h2 : ℕ → ℝ) (z0 : ZSp n m) (k : ℕ) (q : PreDom m t k) : ZSp n m :=
  let zk := genPrefixZ Y hne hcomp hconv t GProp GUpd h1 h2 z0 k q.1
  zStep Y hne hcomp hconv (h1 k) zk (GProp k zk q.2)

private lemma measurable_zStep_g {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Y : Set (Vec m))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (η : ℝ) {z g : Ω → ZSp n m}
    (hmz : Measurable z) (hmg : Measurable g) :
    Measurable (fun ω ↦ zStep Y hne hcomp hconv η (z ω) (g ω)) := by
  simp_rw [zStep, Optimization.stochasticVIStep_def]
  exact (continuous_hilbertProjection _ _ _ _).measurable.comp (hmz.sub (hmg.const_smul η))

private lemma measurable_genPrefixZ {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → ZSp n m → (Fin (t k) → Vec m) → ZSp n m}
    (hmProp : ∀ j, Measurable (fun p : ZSp n m × (Fin (t j) → Vec m) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : ZSp n m × (Fin (t j) → Vec m) ↦ GUpd j p.1 p.2))
    (h1 h2 : ℕ → ℝ) (z0 : ZSp n m) (k : ℕ) :
    Measurable (genPrefixZ Y hne hcomp hconv t GProp GUpd h1 h2 z0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hpre := ih.comp (show Measurable (fun (p : StepS m t (k + 1)) (i : Fin k) ↦ p i.castSucc)
      from measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    have hlast : Measurable (fun p : StepS m t (k + 1) ↦ p (Fin.last k)) := measurable_pi_apply _
    exact measurable_zStep_g Y hne hcomp hconv (h2 k) hpre ((hmUpd k).comp
      ((measurable_zStep_g Y hne hcomp hconv (h1 k) hpre ((hmProp k).comp
        (hpre.prodMk hlast.fst))).prodMk hlast.snd))

private lemma measurable_genPrefixZHat {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → ZSp n m → (Fin (t k) → Vec m) → ZSp n m}
    (hmProp : ∀ j, Measurable (fun p : ZSp n m × (Fin (t j) → Vec m) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : ZSp n m × (Fin (t j) → Vec m) ↦ GUpd j p.1 p.2))
    (h1 h2 : ℕ → ℝ) (z0 : ZSp n m) (k : ℕ) :
    Measurable (genPrefixZHat Y hne hcomp hconv t GProp GUpd h1 h2 z0 k) := by
  have hzk := (measurable_genPrefixZ Y hne hcomp hconv t hmProp hmUpd h1 h2 z0 k).comp
    (measurable_fst : Measurable (Prod.fst : PreDom m t k → _))
  unfold genPrefixZHat
  exact measurable_zStep_g Y hne hcomp hconv (h1 k) hzk
    ((hmProp k).comp (hzk.prodMk measurable_snd))

private lemma genZoegStates_eq_prefix {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    (GProp GUpd : (k : ℕ) → ZSp n m → (Fin (t k) → Vec m) → ZSp n m)
    (h1 h2 : ℕ → ℝ) (z0 : ZSp n m) (ω : ∀ k : ℕ, ZoegStepSample m (t k)) (k : ℕ) :
    (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).1 =
        genPrefixZ Y hne hcomp hconv t GProp GUpd h1 h2 z0 k (fun i : Fin k ↦ ω i.val) ∧
      (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).2 =
        genPrefixZHat Y hne hcomp hconv t GProp GUpd h1 h2 z0 k (zoegPreMap m t k ω) := by
  induction k with
  | zero =>
    refine ⟨by rw [genZoegStates_zero_fst]; rfl, ?_⟩
    rw [genZoegStates_zero_snd]; dsimp only [genPrefixZHat]; rw [zoegPreMap_def]; rfl
  | succ k ih =>
    have hfst : (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω (k + 1)).1 =
        genPrefixZ Y hne hcomp hconv t GProp GUpd h1 h2 z0 (k + 1) (fun i ↦ ω i.val) := by
      rw [genZoegStates_succ_fst, ih.1, ih.2]
      dsimp only [genPrefixZ, genPrefixZHat]
      rw [zoegPreMap_def]
      simp only [Fin.val_castSucc, Fin.val_last]
    refine ⟨hfst, ?_⟩
    rw [genZoegStates_succ_snd, hfst]
    dsimp only [genPrefixZHat]
    rw [zoegPreMap_def]

/-- Prefix factorization of `(genZoegStates ... ω k).2` through `zoegPreMap m t k`. -/
theorem genZoegStates_snd_factors_through_zoegPreMap {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmProp : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GUpd j p.1 p.2))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) :
    ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) × (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).2 =
        g (zoegPreMap m t k ω) :=
  ⟨genPrefixZHat Y hne hcomp hconv t GProp GUpd h1 h2 z0 k,
    measurable_genPrefixZHat Y hne hcomp hconv t hmProp hmUpd h1 h2 z0 k,
    fun ω ↦ (genZoegStates_eq_prefix Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).2⟩

/-- Measurability of `ω ↦ genZoegStates ... ω k`. -/
theorem measurable_genZoegStates {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmProp : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GUpd j p.1 p.2))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) :
    Measurable (fun ω : ∀ j : ℕ, ZoegStepSample m (t j) ↦
      genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k) :=
  Measurable.prodMk
    (by simp_rw [fun ω ↦ (genZoegStates_eq_prefix Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).1]
        exact (measurable_genPrefixZ Y hne hcomp hconv t hmProp hmUpd h1 h2 z0 k).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val))
    (by simp_rw [fun ω ↦ (genZoegStates_eq_prefix Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).2]
        exact (measurable_genPrefixZHat Y hne hcomp hconv t hmProp hmUpd h1 h2 z0 k).comp
          (measurable_zoegPreMap m t k))

/-- Unified one-step expected extragradient inner-product bound for `genZoegStates`. -/
theorem gen_one_step_expected_inner_le {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hbd : Bornology.IsBounded Y)
    (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmProp : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GUpd j p.1 p.2))
    (k : ℕ) (h1 h2 : ℕ → ℝ) (hh1 : 0 < h1 k) (hh2 : 0 < h2 k)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {zRef : (∀ j : ℕ, ZoegStepSample m (t j)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzRef_fac : ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) ×
        (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, zRef ω = g (zoegPreMap m t k ω))
    (hzRef_mem : ∀ ω, zRef ω ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {FRef : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmF : Measurable FRef) {QUpd SProp SUpd : ℝ} (hSU_nn : 0 ≤ SUpd)
    (hunbiased : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), GUpd k z u
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) = FRef z)
    (hF_bd : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖FRef z‖ ≤ SUpd)
    {MUpdSq : (Fin (t k) → EuclideanSpace ℝ (Fin m)) → ℝ}
    (hmUpdSq : Integrable MUpdSq
      (Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hUpd_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GUpd k z u‖ ^ 2 ≤ MUpdSq u)
    (hUpd_sq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GUpd k z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ QUpd)
    {MProp : (Fin (t k) → EuclideanSpace ℝ (Fin m)) → ℝ}
    (hmProp_int : Integrable MProp
      (Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hProp_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GProp k z u‖ ≤ MProp u)
    (hProp_mean : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GProp k z u‖
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ SProp) :
    let P := zoegMeasure m t
    let z := fun ω j ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω j).1
    let zHat := fun ω j ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω j).2
    2 * h2 k * ∫ ω, ⟪FRef (zHat ω k), zHat ω k - zRef ω⟫_ℝ ∂P ≤
      (∫ ω, ‖z ω k - zRef ω‖ ^ 2 ∂P - ∫ ω, ‖z ω (k + 1) - zRef ω‖ ^ 2 ∂P) +
        ((h2 k) ^ 2 * QUpd + 2 * h2 k * h1 k * (SUpd * SProp)) := by
  dsimp only; let P := zoegMeasure m t
  let z := fun ω j ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω j).1
  let zHat := fun ω j ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω j).2
  let zPre := genPrefixZ Y hne hcomp hconv t GProp GUpd h1 h2 z0 k
  let zHatPre := genPrefixZHat Y hne hcomp hconv t GProp GUpd h1 h2 z0 k
  obtain ⟨gRef, hgRef_meas, hgRef_eq⟩ := hzRef_fac
  have hm_st := measurable_genZoegStates Y hne hcomp hconv t hmProp hmUpd h1 h2 z0
  have hm_preMap := measurable_zoegPreMap m t k
  have hm_zRef : Measurable zRef :=
    (show zRef = gRef ∘ zoegPreMap m t k from funext hgRef_eq) ▸ hgRef_meas.comp hm_preMap
  have hm_zPre := measurable_genPrefixZ Y hne hcomp hconv t hmProp hmUpd h1 h2 z0 k
  have hm_zHatPre := measurable_genPrefixZHat Y hne hcomp hconv t hmProp hmUpd h1 h2 z0 k
  have : IsProbabilityMeasure (P.map (zoegPreMap m t k)) :=
    (Measure.isProbabilityMeasure_map_iff hm_preMap.aemeasurable).mpr inferInstance
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm_g (n := n) hbd
  have hz_mem (j) (ω) := genZoegStates_fst_mem Y hne hcomp hconv t GProp GUpd h1 h2 hz0 ω j
  have hzHat_mem (ω) := genZoegStates_snd_mem Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k
  have hzPre_mem (p) : zPre p ∈ ProdZ (n := n) Y := by
    cases k <;> [exact hz0; exact Optimization.stochasticVIStep_mem _ _ _ _ _ _ _]
  have hzH_mem (q) : zHatPre q ∈ ProdZ (n := n) Y := Optimization.stochasticVIStep_mem _ _ _ _ _ _ _
  have hbd2 : ∀ a ∈ ProdZ (n := n) Y, ∀ b ∈ ProdZ (n := n) Y, ‖a - b‖ ≤ 2 * R := fun _ ha _ hb ↦
    (norm_sub_le _ _).trans (by linarith [hR _ ha, hR _ hb])
  have hint_sq {v : (∀ j, ZoegStepSample m (t j)) → ZSp n m} (hm : Measurable v)
      (hb : ∀ ω, ‖v ω‖ ≤ 2 * R) : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P :=
    integrable_bounded_of_measurable_g (C := (2 * R) ^ 2) (hm.norm.pow_const 2) fun ω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v ω‖)] using
        pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2
  have hint_rk : Integrable (fun ω ↦ ‖z ω k - zRef ω‖ ^ 2) P :=
    hint_sq ((hm_st k).fst.sub hm_zRef) fun ω ↦ hbd2 _ (hz_mem k ω) _ (hzRef_mem ω)
  have hint_rnext : Integrable (fun ω ↦ ‖z ω (k + 1) - zRef ω‖ ^ 2) P :=
    hint_sq ((hm_st (k + 1)).fst.sub hm_zRef) fun ω ↦ hbd2 _ (hz_mem (k + 1) ω) _ (hzRef_mem ω)
  have hint_F {v : (∀ j, ZoegStepSample m (t j)) → ZSp n m} (hm_v : Measurable v)
      (hv_bd : ∀ ω, ‖v ω‖ ≤ 2 * R) : Integrable (fun ω ↦ ⟪FRef (zHat ω k), v ω⟫_ℝ) P :=
    integrable_bounded_of_measurable_g (C := SUpd * (2 * R))
      (continuous_inner.measurable.comp ((hmF.comp (hm_st k).snd).prodMk hm_v)) fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hF_bd _ (hzHat_mem ω)) (hv_bd ω) (norm_nonneg _) hSU_nn)
  have hint_in_hat : Integrable (fun ω ↦ ⟪FRef (zHat ω k), zHat ω k - zRef ω⟫_ℝ) P :=
    hint_F ((hm_st k).snd.sub hm_zRef) fun ω ↦ hbd2 _ (hzHat_mem ω) _ (hzRef_mem ω)
  have hint_in_diff : Integrable (fun ω ↦ ⟪FRef (zHat ω k), z ω k - zHat ω k⟫_ℝ) P :=
    hint_F ((hm_st k).fst.sub (hm_st k).snd) fun ω ↦ hbd2 _ (hz_mem k ω) _ (hzHat_mem ω)
  have hgRef_ae : ∀ᵐ q ∂(P.map (zoegPreMap m t k)), gRef q ∈ ProdZ (n := n) Y :=
    (ae_map_iff hm_preMap.aemeasurable ((isClosed_prodSetLp
      (isClosed_unitHypercube n) hcomp.isClosed).measurableSet.preimage hgRef_meas)).mpr
      (Eventually.of_forall fun ω ↦ by rw [← hgRef_eq]; exact hzRef_mem ω)
  let mk := measurable_pi_apply (X := fun j ↦ ZoegStepSample m (t j)) k
  let diff : PreDom m t k → ZSp n m := fun q ↦ zPre q.1 - gRef q
  have hm_diff : Measurable diff := (hm_zPre.comp measurable_fst).sub hgRef_meas
  have hM1 : Integrable (fun u : Fin (t k) → Vec m ↦ (1 + MUpdSq u) * (2 * R)) (gaussPi m (t k)) :=
    ((integrable_const (1 : ℝ)).add hmUpdSq).mul_const (2 * R)
  have h_u_int (z' : ZSp n m) (hz' : z' ∈ ProdZ (n := n) Y) :
      Integrable (fun u : Fin (t k) → Vec m ↦ GUpd k z' u) (gaussPi m (t k)) :=
    ((integrable_const (1 : ℝ)).add hmUpdSq).mono'
      ((hmUpd k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        dsimp only [Pi.add_apply]
        exact (by nlinarith [sq_nonneg (‖GUpd k z' u‖ - 1)] :
          ‖GUpd k z' u‖ ≤ 1 + ‖GUpd k z' u‖ ^ 2).trans (add_le_add le_rfl (hUpd_pt z' hz' u)))
  obtain ⟨hint_G_in0, hcond_in0⟩ := integral_map_prod_eq_g hm_preMap mk.snd
    (zoegMeasure_map_zoegPreMap_prod m t k)
    (fun (q : PreDom m t k) (u : Fin (t k) → Vec m) ↦ ⟪GUpd k (zHatPre q) u, diff q⟫_ℝ)
    (fun q ↦ ⟪FRef (zHatPre q), diff q⟫_ℝ)
    (continuous_inner.measurable.comp (((hmUpd k).comp ((hm_zHatPre.comp measurable_fst).prodMk
      measurable_snd)).prodMk (hm_diff.comp measurable_fst)))
    (continuous_inner.measurable.comp ((hmF.comp hm_zHatPre).prodMk hm_diff)) hM1 (SUpd * (2 * R))
    (hgRef_ae.mono fun q hq u ↦ (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((by nlinarith [sq_nonneg (‖GUpd k (zHatPre q) u‖ - 1)] :
        ‖GUpd k (zHatPre q) u‖ ≤ 1 + ‖GUpd k (zHatPre q) u‖ ^ 2).trans
          (add_le_add le_rfl (hUpd_pt _ (hzH_mem q) u)))
      (hbd2 _ (hzPre_mem q.1) _ hq) (norm_nonneg _)
      (by linarith [sq_nonneg (‖GUpd k (zHatPre q) u‖), hUpd_pt _ (hzH_mem q) u])))
    (hgRef_ae.mono fun q hq ↦ (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (hF_bd _ (hzH_mem q)) (hbd2 _ (hzPre_mem q.1) _ hq) (norm_nonneg _) hSU_nn))
    (fun q ↦ by
      have hp := (innerSL ℝ (diff q)).integral_comp_comm (h_u_int _ (hzH_mem q))
      simp only [innerSL_apply_apply] at hp
      rw [show (fun u ↦ ⟪GUpd k (zHatPre q) u, diff q⟫_ℝ) = fun u ↦
        ⟪diff q, GUpd k (zHatPre q) u⟫_ℝ from funext fun _ ↦ real_inner_comm _ _,
        hp, real_inner_comm, hunbiased _ (hzH_mem q)])
  have hpre (ω) := genZoegStates_eq_prefix Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k
  have heq1 : (fun ω ↦ ⟪GUpd k (zHat ω k) (ω k).2, z ω k - zRef ω⟫_ℝ) = fun ω ↦
      ⟪GUpd k (zHatPre (zoegPreMap m t k ω)) (ω k).2, diff (zoegPreMap m t k ω)⟫_ℝ :=
    funext fun ω ↦ by
      dsimp only [z, zHat, diff]; rw [(hpre ω).1, (hpre ω).2, hgRef_eq, zoegPreMap_def]
  have heq2 : (fun ω ↦ ⟪FRef (zHat ω k), z ω k - zRef ω⟫_ℝ) = fun ω ↦
      ⟪FRef (zHatPre (zoegPreMap m t k ω)), diff (zoegPreMap m t k ω)⟫_ℝ :=
    funext fun ω ↦ by
      dsimp only [z, zHat, diff]; rw [(hpre ω).1, (hpre ω).2, hgRef_eq, zoegPreMap_def]
  obtain ⟨hint_sq0, hcond_sq0⟩ := integral_map_prod_le_g hm_preMap mk.snd
    (zoegMeasure_map_zoegPreMap_prod m t k)
    (fun (q : PreDom m t k) (u : Fin (t k) → Vec m) ↦ ‖GUpd k (zHatPre q) u‖ ^ 2)
    (((hmUpd k).comp ((hm_zHatPre.comp measurable_fst).prodMk measurable_snd)).norm.pow_const 2)
    hmUpdSq QUpd
    (fun q u ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (hUpd_pt _ (hzH_mem q) u))
    (fun q ↦ hUpd_sq _ (hzH_mem q))
  have hsq_eq : (fun ω ↦ ‖GUpd k (zHat ω k) (ω k).2‖ ^ 2) = fun ω ↦
      ‖GUpd k (zHatPre (zoegPreMap m t k ω)) (ω k).2‖ ^ 2 :=
    funext fun ω ↦ by dsimp only [zHat]; rw [(hpre ω).2]
  have hm_pre0 : Measurable (fun ω : ∀ j, ZoegStepSample m (t j) ↦ fun i : Fin k ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have : IsProbabilityMeasure (P.map (fun ω ↦ fun i : Fin k ↦ ω i.val)) :=
    (Measure.isProbabilityMeasure_map_iff hm_pre0.aemeasurable).mpr inferInstance
  obtain ⟨hint_Gk0, hE_Gk0⟩ := integral_map_prod_le_g hm_pre0 mk.fst
    (zoegMeasure_map_prefix_fst_prod_g m t k)
    (fun (p : StepS m t k) (u : Fin (t k) → Vec m) ↦ ‖GProp k (zPre p) u‖)
    ((hmProp k).comp ((hm_zPre.comp measurable_fst).prodMk measurable_snd)).norm hmProp_int SProp
    (fun p u ↦ (abs_of_nonneg (norm_nonneg _)).trans_le (hProp_pt _ (hzPre_mem p) u))
    (fun p ↦ hProp_mean _ (hzPre_mem p))
  have hGk_eq : (fun ω ↦ ‖GProp k (z ω k) (ω k).1‖) = fun ω ↦
      ‖GProp k (zPre fun i : Fin k ↦ ω i.val) (ω k).1‖ :=
    funext fun ω ↦ by dsimp only [z]; rw [(hpre ω).1]
  have herr : (-∫ ω, ⟪FRef (zHat ω k), z ω k - zHat ω k⟫_ℝ ∂P) ≤ h1 k * (SUpd * SProp) := by
    have hpt : ∀ ω, -⟪FRef (zHat ω k), z ω k - zHat ω k⟫_ℝ ≤
        (SUpd * h1 k) * ‖GProp k (z ω k) (ω k).1‖ := fun ω ↦ by
      have hzH_eq : zHat ω k = zStep Y hne hcomp hconv (h1 k) (z ω k)
          (GProp k (z ω k) (ω k).1) := by dsimp only [z, zHat]; cases k <;> simp
      exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans ((mul_le_mul
        (hF_bd _ (hzHat_mem ω))
        (hzH_eq ▸ norm_sub_zStep_le_g hne hcomp hconv hh1.le (hz_mem k ω)
          (GProp k (z ω k) (ω k).1)) (norm_nonneg _) hSU_nn).trans_eq (by ring))
    rw [← integral_neg]; refine (integral_mono hint_in_diff.neg ((hGk_eq ▸ hint_Gk0).const_mul _)
      hpt).trans ?_
    rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left (hGk_eq ▸ hE_Gk0)
      (mul_nonneg hSU_nn hh1.le)).trans_eq (by ring)
  have hint_t2 := (heq1 ▸ hint_G_in0).const_mul (2 * h2 k)
  have hint_t3 := (hsq_eq ▸ hint_sq0).const_mul ((h2 k) ^ 2)
  have hint_12 : Integrable (fun ω ↦ ‖z ω k - zRef ω‖ ^ 2 -
      2 * h2 k * ⟪GUpd k (zHat ω k) (ω k).2, z ω k - zRef ω⟫_ℝ) P := hint_rk.sub hint_t2
  have hE_proj := integral_mono hint_rnext (hint_12.add hint_t3) fun ω ↦ by
    dsimp only [Pi.add_apply, z]; rw [genZoegStates_succ_fst]
    exact Optimization.norm_stochasticVIStep_sub_sq_le _ _ _ (hzRef_mem ω) (h2 k)
      (z ω k) (GUpd k (zHat ω k) (ω k).2)
  dsimp only [Pi.add_apply] at hE_proj
  rw [integral_add hint_12 hint_t3, integral_sub hint_rk hint_t2, integral_const_mul,
    integral_const_mul, show ∫ ω, ⟪GUpd k (zHat ω k) (ω k).2, z ω k - zRef ω⟫_ℝ ∂P =
      ∫ ω, ⟪FRef (zHat ω k), z ω k - zRef ω⟫_ℝ ∂P by rw [heq1, heq2]; exact hcond_in0,
    show ∫ ω, ⟪FRef (zHat ω k), z ω k - zRef ω⟫_ℝ ∂P =
      ∫ ω, ⟪FRef (zHat ω k), zHat ω k - zRef ω⟫_ℝ ∂P +
      ∫ ω, ⟪FRef (zHat ω k), z ω k - zHat ω k⟫_ℝ ∂P by
      rw [← integral_add hint_in_hat hint_in_diff]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [← inner_add_right]; congr 1; abel)] at hE_proj
  linarith [mul_le_mul_of_nonneg_left (hsq_eq ▸ hcond_sq0) (sq_nonneg (h2 k)),
    mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * h2 k)]

/-- Telescoping expected online Lovász gap bound for `genZoegStates` with arbitrary adapted
bounded reference sequence `zRef k` and per-step bias `bias`. -/
theorem gen_sum_one_step_expected_lovaszGap_le {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmProp : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GUpd j p.1 p.2))
    {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    {h1 h2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {zRef : ℕ → (∀ j : ℕ, ZoegStepSample m (t j)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzRef_fac : ∀ k ≤ N, ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) ×
        (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, zRef k ω = g (zoegPreMap m t k ω))
    (hzRef_mem : ∀ k ≤ N, ∀ ω, zRef k ω ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (FRef : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hmF : ∀ k ≤ N, Measurable (FRef k)) {QUpd SProp SUpd bias : ℝ} (hSU_nn : 0 ≤ SUpd)
    (hunbiased : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), GUpd k z u
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) = FRef k z)
    (hF_bd : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖FRef k z‖ ≤ SUpd)
    (MUpdSq : (k : ℕ) → (Fin (t k) → EuclideanSpace ℝ (Fin m)) → ℝ)
    (hmUpdSq : ∀ k ≤ N, Integrable (MUpdSq k)
      (Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hUpd_pt : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GUpd k z u‖ ^ 2 ≤ MUpdSq k u)
    (hUpd_sq : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GUpd k z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ QUpd)
    (MProp : (k : ℕ) → (Fin (t k) → EuclideanSpace ℝ (Fin m)) → ℝ)
    (hmProp_int : ∀ k ≤ N, Integrable (MProp k)
      (Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hProp_pt : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GProp k z u‖ ≤ MProp k u)
    (hProp_mean : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GProp k z u‖
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ SProp)
    (hgap_le : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        lovaszKernel (f k) z.fst w.snd - lovaszKernel (f k) w.fst z.snd ≤
          ⟪FRef k z, z - w⟫_ℝ + bias) :
    let P := zoegMeasure m t
    let zHat := fun k ω ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd
      (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k).2
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
      ((∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
          3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) +
        (h2 / 2 * QUpd + h1 * (SUpd * SProp) + bias) := by
  dsimp only
  let P := zoegMeasure m t
  let z := fun k ω ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd
    (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k).1
  let zHat := fun k ω ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd
    (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k).2
  let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
  let C : ℝ := h2 / 2 * QUpd + h1 * (SUpd * SProp) + bias
  have hhm_zRef : ∀ k ≤ N, Measurable (zRef k) := fun k hk ↦ by
    obtain ⟨g, hmg, hgeq⟩ := hzRef_fac k hk
    exact (show zRef k = g ∘ zoegPreMap m t k from funext hgeq) ▸
      hmg.comp (measurable_zoegPreMap m t k)
  have hm_z (j : ℕ) : Measurable (z j) :=
    (measurable_genZoegStates Y hne hcomp hconv t hmProp hmUpd (fun _ ↦ h1) (fun _ ↦ h2) z0 j).fst
  have hm_zHat (j : ℕ) : Measurable (zHat j) :=
    (measurable_genZoegStates Y hne hcomp hconv t hmProp hmUpd (fun _ ↦ h1) (fun _ ↦ h2) z0 j).snd
  have hz_mem (j : ℕ) (ω) := genZoegStates_fst_mem Y hne hcomp hconv t GProp GUpd
    (fun _ ↦ h1) (fun _ ↦ h2) hz0 ω j
  have hzHat_mem (j : ℕ) (ω) := genZoegStates_snd_mem Y hne hcomp hconv t GProp GUpd
    (fun _ ↦ h1) (fun _ ↦ h2) z0 ω j
  have hdist_zRef {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N) (ω) :
      ‖zRef k₁ ω - zRef k₂ ω‖ ≤ Dz :=
    norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy (hzRef_mem k₁ hk₁ ω) (hzRef_mem k₂ hk₂ ω)
  have hdist_zzRef {j k : ℕ} (hk : k ≤ N) (ω) : ‖z j ω - zRef k ω‖ ≤ Dz :=
    norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy (hz_mem j ω) (hzRef_mem k hk ω)
  have hint_err (j k : ℕ) (hk : k ≤ N) : Integrable (fun ω ↦ ‖z j ω - zRef k ω‖ ^ 2) P :=
    (integrable_const (Dz ^ 2)).mono'
      (((hm_z j).sub (hhm_zRef k hk)).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdist_zzRef hk ω) 2)
  have hint_step (k : ℕ) (hk : k < N) : Integrable (fun ω ↦ ‖zRef (k + 1) ω - zRef k ω‖) P :=
    (integrable_const Dz).mono'
      ((hhm_zRef (k + 1) hk).sub (hhm_zRef k hk.le)).norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hdist_zRef hk hk.le ω)
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm_g (n := n) hY_comp.isBounded
  have hstep (k : ℕ) (hk : k ≤ N) :
      2 * h2 * ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
        (∫ ω, ‖z k ω - zRef k ω‖ ^ 2 ∂P - ∫ ω, ‖z (k + 1) ω - zRef k ω‖ ^ 2 ∂P) +
          (h2 ^ 2 * QUpd + 2 * h2 * h1 * (SUpd * SProp) + 2 * h2 * bias) := by
    have hin := gen_one_step_expected_inner_le hne hcomp hconv hY_comp.isBounded t hmProp hmUpd k
      (fun _ ↦ h1) (fun _ ↦ h2) hh1 hh2 hz0 (hzRef_fac k hk) (hzRef_mem k hk) (hmF k hk) hSU_nn
      (hunbiased k hk) (hF_bd k hk) (hmUpdSq k hk) (hUpd_pt k hk) (hUpd_sq k hk)
      (hmProp_int k hk) (hProp_pt k hk) (hProp_mean k hk)
    dsimp only at hin
    have hlov_cont := continuous_lovaszKernel (hcont k)
    obtain ⟨M, hM⟩ := ((isCompact_unitHypercube n).prod hY_comp).exists_bound_of_continuousOn
      hlov_cont.continuousOn
    have hm_fst : Measurable (fun z' : ZSp n m ↦ z'.fst) :=
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
    have hm_snd : Measurable (fun z' : ZSp n m ↦ z'.snd) :=
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
    have hint_gap : Integrable (fun ω ↦ lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
        lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) P :=
      integrable_bounded_of_measurable_g (C := M + M)
        ((hlov_cont.measurable.comp ((hm_fst.comp (hm_zHat k)).prodMk
          (hm_snd.comp (hhm_zRef k hk)))).sub
          (hlov_cont.measurable.comp ((hm_fst.comp (hhm_zRef k hk)).prodMk
            (hm_snd.comp (hm_zHat k))))) fun ω ↦ by
        rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · simpa [Real.norm_eq_abs] using hM ((zHat k ω).fst, (zRef k ω).snd)
            ⟨(hzHat_mem k ω).1, (hzRef_mem k hk ω).2⟩
        · simpa [Real.norm_eq_abs] using hM ((zRef k ω).fst, (zHat k ω).snd)
            ⟨(hzRef_mem k hk ω).1, (hzHat_mem k ω).2⟩
    have hint_in : Integrable (fun ω ↦ ⟪FRef k (zHat k ω), zHat k ω - zRef k ω⟫_ℝ) P :=
      integrable_bounded_of_measurable_g (C := SUpd * (2 * R))
        (continuous_inner.measurable.comp (((hmF k hk).comp (hm_zHat k)).prodMk
          ((hm_zHat k).sub (hhm_zRef k hk)))) fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
          (hF_bd k hk _ (hzHat_mem k ω))
          ((norm_sub_le _ _).trans (by linarith [hR _ (hzHat_mem k ω), hR _ (hzRef_mem k hk ω)]))
          (norm_nonneg _) hSU_nn)
    have hE_gap : ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
        lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
        (∫ ω, ⟪FRef k (zHat k ω), zHat k ω - zRef k ω⟫_ℝ ∂P) + bias := by
      have hle := integral_mono hint_gap (hint_in.add (integrable_const bias)) fun ω ↦
        hgap_le k hk (zHat k ω) (hzHat_mem k ω) (zRef k ω)
      change _ ≤ ∫ ω, ⟪FRef k (zHat k ω), zHat k ω - zRef k ω⟫_ℝ + bias ∂P at hle
      rwa [integral_add hint_in (integrable_const _), integral_const, probReal_univ, one_smul]
        at hle
    linarith [mul_le_mul_of_nonneg_left hE_gap (by positivity : 0 ≤ 2 * h2)]
  let E := fun k ↦ ∫ ω, ‖z k ω - zRef k ω‖ ^ 2 ∂P
  have hdrift_lt (k : ℕ) (hk : k < N) :
      2 * h2 * ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
        (E k - E (k + 1)) + 3 * Dz * ∫ ω, ‖zRef (k + 1) ω - zRef k ω‖ ∂P + 2 * h2 * C := by
    have hs := hstep k hk.le
    have hpt : ∀ ω, ‖z (k + 1) ω - zRef (k + 1) ω‖ ^ 2 ≤
        ‖z (k + 1) ω - zRef k ω‖ ^ 2 + 3 * Dz * ‖zRef (k + 1) ω - zRef k ω‖ := fun ω ↦ by
      let a := ‖z (k + 1) ω - zRef k ω‖; let b := ‖zRef (k + 1) ω - zRef k ω‖
      have haD : a ≤ Dz := hdist_zzRef hk.le ω; have hbD : b ≤ Dz := hdist_zRef hk hk.le ω
      have htri : ‖z (k + 1) ω - zRef (k + 1) ω‖ ≤ a + b := by
        rw [show z (k + 1) ω - zRef (k + 1) ω =
          (z (k + 1) ω - zRef k ω) - (zRef (k + 1) ω - zRef k ω) by abel]
        exact norm_sub_le _ _
      have hsq : ‖z (k + 1) ω - zRef (k + 1) ω‖ ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcross : 2 * a * b + b * b ≤ 3 * Dz * b := by
        nlinarith [mul_le_mul_of_nonneg_right haD (norm_nonneg (zRef (k + 1) ω - zRef k ω)),
          mul_le_mul_of_nonneg_right hbD (norm_nonneg (zRef (k + 1) ω - zRef k ω))]
      linarith [show (a + b) ^ 2 = a ^ 2 + (2 * a * b + b * b) by ring]
    have hE_le : E (k + 1) ≤ ∫ ω, ‖z (k + 1) ω - zRef k ω‖ ^ 2 ∂P +
        3 * Dz * ∫ ω, ‖zRef (k + 1) ω - zRef k ω‖ ∂P := by
      refine (integral_mono (hint_err (k + 1) (k + 1) hk)
        ((hint_err (k + 1) k hk.le).add ((hint_step k hk).const_mul (3 * Dz))) hpt).trans_eq ?_
      change ∫ ω, ‖z (k + 1) ω - zRef k ω‖ ^ 2 + 3 * Dz * ‖zRef (k + 1) ω - zRef k ω‖ ∂P = _
      rw [integral_add (hint_err (k + 1) k hk.le) ((hint_step k hk).const_mul _),
        integral_const_mul]
    have hC_eq : h2 ^ 2 * QUpd + 2 * h2 * h1 * (SUpd * SProp) + 2 * h2 * bias = 2 * h2 * C := by
      dsimp only [C]; ring
    dsimp only [E] at hE_le ⊢; linarith
  have hdrift_N : 2 * h2 * ∫ ω, (lovaszKernel (f N) (zHat N ω).fst (zRef N ω).snd -
        lovaszKernel (f N) (zRef N ω).fst (zHat N ω).snd) ∂P ≤
      E N + 2 * h2 * C := by
    have hs := hstep N le_rfl
    have hnn : 0 ≤ ∫ ω, ‖z (N + 1) ω - zRef N ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hC_eq : h2 ^ 2 * QUpd + 2 * h2 * h1 * (SUpd * SProp) + 2 * h2 * bias = 2 * h2 * C := by
      dsimp only [C]; ring
    dsimp only [E]; linarith
  have hpath_eq : ∑ k ∈ Finset.range N, ∫ ω, ‖zRef (k + 1) ω - zRef k ω‖ ∂P =
      ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P := by
    simp_rw [pathLength_def]
    exact (integral_finset_sum_g (Finset.range N) fun k hk ↦
      hint_step k (Finset.mem_range.mp hk)).symm
  have hsum : 2 * h2 * ∑ k ∈ Finset.range (N + 1),
      ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
        lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
      (∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P + (N + 1 : ℝ) * (2 * h2 * C) := by
    rw [Finset.mul_sum, Finset.sum_range_succ]
    have hlt_sum : ∑ k ∈ Finset.range N, 2 * h2 *
        ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
        (E 0 - E N) + 3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P +
          (N : ℝ) * (2 * h2 * C) := by
      refine (Finset.sum_le_sum fun k hk ↦ hdrift_lt k (Finset.mem_range.mp hk)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub' E N,
        ← Finset.mul_sum, hpath_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hE0 : E 0 = ∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P := by
      dsimp only [E, z]; simp_rw [genZoegStates_zero_fst]
    linarith [hlt_sum, hdrift_N, hE0]
  have hne0 : (N + 1 : ℝ) ≠ 0 := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 2 * h2 * (N + 1 : ℝ))
  have hlhs : (2 * h2 * ∑ k ∈ Finset.range (N + 1),
      ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
        lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P) / (2 * h2 * (N + 1 : ℝ)) =
      ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P := by
    field_simp [hh2.ne', hne0]
  have hrhs : ((∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
      3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P + (N + 1 : ℝ) * (2 * h2 * C)) /
      (2 * h2 * (N + 1 : ℝ)) =
      ((∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) + C := by
    field_simp [hh2.ne', hne0]
  rw [hlhs, hrhs] at hdiv
  simpa only [C, add_assoc] using hdiv

/-! ### 2. Measurable Best-Response Selector and Online Duality Gap for `genZoegStates` -/

/-- Canonical Borel-measurable best-response pair `\bar{z}_k(ω)` for `genZoegStates`. -/
noncomputable def genOnlineBestResponse {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (t : ℕ → ℕ) (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) → (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  let zHat := fun ω' ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω' k).2
  let xBar := lexArgmin (unitHypercube n) (nonempty_unitHypercube n) (isCompact_unitHypercube n)
    (fun ω' x ↦ lovaszKernel (f k) x (zHat ω').snd)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_id.prodMk continuous_const)).continuousOn) ω
  let yBar := lexArgmax Y hne hY_comp
    (fun ω' y ↦ lovaszKernel (f k) (zHat ω').fst y)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_const.prodMk continuous_id)).continuousOn) ω
  WithLp.toLp 2 (xBar, yBar)

theorem genOnlineBestResponse_mem {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (t : ℕ → ℕ) (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) → (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    genOnlineBestResponse Y hne hcomp hconv hY_comp t GProp GUpd f hcont h1 h2 z0 k ω ∈
      Optimization.prodSetLp (unitHypercube n) Y :=
  mem_prodSetLp_iff.mpr ⟨lexArgmin_mem _ _ _ _ _ ω, lexArgmax_mem _ _ _ _ _ ω⟩

theorem lovaszDualityGap_eq_genOnlineBestResponse {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (t : ℕ → ℕ) (GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) → (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    let zHat := (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω k).2
    let barZ := genOnlineBestResponse Y hne hcomp hconv hY_comp t GProp GUpd f hcont h1 h2 z0 k ω
    lovaszDualityGap Y (f k) zHat =
      lovaszKernel (f k) zHat.fst barZ.snd - lovaszKernel (f k) barZ.fst zHat.snd := by
  dsimp only [genOnlineBestResponse]
  let zHatFn := fun ω' ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd h1 h2 z0 ω' k).2
  let φx := fun ω' x ↦ lovaszKernel (f k) x (zHatFn ω').snd
  let hφx : ∀ ω', ContinuousOn (φx ω') (unitHypercube n) :=
    fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  let φy := fun ω' y ↦ lovaszKernel (f k) (zHatFn ω').fst y
  let hφy : ∀ ω', ContinuousOn (φy ω') Y :=
    fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hsup : IsGreatest ((fun y ↦ lovaszKernel (f k) (zHatFn ω).fst y) '' Y)
      (lovaszKernel (f k) (zHatFn ω).fst (lexArgmax Y hne hY_comp φy hφy ω)) :=
    ⟨⟨_, lexArgmax_mem _ _ _ φy hφy ω, rfl⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact lexArgmax_isMaxOn _ _ _ φy hφy ω hy⟩
  have hinf : IsLeast ((fun x ↦ lovaszKernel (f k) x (zHatFn ω).snd) '' unitHypercube n)
      (lovaszKernel (f k) (lexArgmin (unitHypercube n) (nonempty_unitHypercube n)
        (isCompact_unitHypercube n) φx hφx ω) (zHatFn ω).snd) :=
    ⟨⟨_, lexArgmin_mem _ _ _ φx hφx ω, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact lexArgmin_isMinOn _ _ _ φx hφx ω hx⟩
  rw [lovaszDualityGap_def, hsup.csSup_eq, hinf.csInf_eq]
  rfl

theorem genOnlineBestResponse_factors_through_zoegPreMap {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m))) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (hY_comp : IsCompact Y) (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmProp : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GUpd j p.1 p.2))
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) :
    ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) × (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, genOnlineBestResponse Y hne hcomp hconv hY_comp t GProp GUpd f hcont
        h1 h2 z0 k ω = g (zoegPreMap m t k ω) := by
  obtain ⟨qHat, hm_qHat, hqeq⟩ :=
    genZoegStates_snd_factors_through_zoegPreMap Y hne hcomp hconv t hmProp hmUpd h1 h2 z0 k
  have hm_fst : Measurable (fun z : ZSp n m ↦ z.fst) :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  have hm_snd : Measurable (fun z : ZSp n m ↦ z.snd) :=
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  let xPre := lexArgmin (unitHypercube n) (nonempty_unitHypercube n) (isCompact_unitHypercube n)
    (fun q x ↦ lovaszKernel (f k) x (qHat q).snd)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
  let yPre := lexArgmax Y hne hY_comp
    (fun q y ↦ lovaszKernel (f k) (qHat q).fst y)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
  have hm_x : Measurable xPre := measurable_lexArgmin (unitHypercube n) (nonempty_unitHypercube n)
    (isCompact_unitHypercube n) _ (fun x _ ↦ (continuous_lovaszKernel (hcont k)).measurable.comp
      (measurable_const.prodMk (hm_snd.comp hm_qHat))) _
  have hm_y : Measurable yPre := measurable_lexArgmax Y hne hY_comp _
    (fun y _ ↦ (continuous_lovaszKernel (hcont k)).measurable.comp
      ((hm_fst.comp hm_qHat).prodMk measurable_const)) _
  refine ⟨fun q ↦ WithLp.toLp 2 (xPre q, yPre q),
    (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hm_x.prodMk hm_y), fun ω ↦ ?_⟩
  dsimp only [genOnlineBestResponse]
  congr 1; ext1
  · exact lexArgmin_congr _ _ _ _ fun x _ ↦ by rw [hqeq ω]
  · exact lexArgmax_congr _ _ _ _ fun y _ ↦ by rw [hqeq ω]

/-- Online Lovász and threshold duality-gap bound for `genZoegStates` against
`genOnlineBestResponse`. -/
theorem gen_online_dualityGap_le {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) (t : ℕ → ℕ)
    {GProp GUpd : (k : ℕ) → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      (Fin (t k) → EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmProp : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GProp j p.1 p.2))
    (hmUpd : ∀ j, Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) × (Fin (t j) → EuclideanSpace ℝ (Fin m)) ↦ GUpd j p.1 p.2))
    {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    {h1 h2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (FRef : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hmF : ∀ k ≤ N, Measurable (FRef k)) {QUpd SProp SUpd bias : ℝ} (hSU_nn : 0 ≤ SUpd)
    (hunbiased : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), GUpd k z u
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) = FRef k z)
    (hF_bd : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖FRef k z‖ ≤ SUpd)
    (MUpdSq : (k : ℕ) → (Fin (t k) → EuclideanSpace ℝ (Fin m)) → ℝ)
    (hmUpdSq : ∀ k ≤ N, Integrable (MUpdSq k)
      (Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hUpd_pt : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GUpd k z u‖ ^ 2 ≤ MUpdSq k u)
    (hUpd_sq : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GUpd k z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ QUpd)
    (MProp : (k : ℕ) → (Fin (t k) → EuclideanSpace ℝ (Fin m)) → ℝ)
    (hmProp_int : ∀ k ≤ N, Integrable (MProp k)
      (Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hProp_pt : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GProp k z u‖ ≤ MProp k u)
    (hProp_mean : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : Fin (t k) → EuclideanSpace ℝ (Fin m), ‖GProp k z u‖
        ∂(Measure.pi fun _ : Fin (t k) ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤ SProp)
    (hgap_le : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        lovaszKernel (f k) z.fst w.snd - lovaszKernel (f k) w.fst z.snd ≤
          ⟪FRef k z, z - w⟫_ℝ + bias) :
    let P := zoegMeasure m t
    let zHat := fun ω k ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd
      (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k).2
    let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp t GProp GUpd f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let B := ((∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) +
      (h2 / 2 * QUpd + h1 * (SUpd * SProp) + bias)
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ B ∧
      0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ B := by
  dsimp only
  let P := zoegMeasure m t
  let zHat := fun ω k ↦ (genZoegStates Y hne hcomp hconv t GProp GUpd
    (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k).2
  let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp t GProp GUpd f hcont
    (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
  have hfac : ∀ k ≤ N, ∃ g : PreDom m t k → ZSp n m,
      Measurable g ∧ ∀ ω, barZ k ω = g (zoegPreMap m t k ω) := fun k _ ↦
    genOnlineBestResponse_factors_through_zoegPreMap Y hne hcomp hconv hY_comp t hmProp hmUpd
      f hcont (fun _ ↦ h1) (fun _ ↦ h2) z0 k
  have hmem : ∀ k ≤ N, ∀ ω, barZ k ω ∈ ProdZ (n := n) Y := fun k _ ω ↦
    genOnlineBestResponse_mem Y hne hcomp hconv hY_comp t GProp GUpd f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
  have hhm (k : ℕ) (hk : k ≤ N) : Measurable (barZ k) := by
    obtain ⟨g, hmg, heq⟩ := hfac k hk
    exact (show barZ k = g ∘ zoegPreMap m t k from funext heq) ▸
      hmg.comp (measurable_zoegPreMap m t k)
  have hm_zHat (k : ℕ) : Measurable (fun ω ↦ zHat ω k) :=
    (measurable_genZoegStates Y hne hcomp hconv t hmProp hmUpd (fun _ ↦ h1) (fun _ ↦ h2) z0 k).snd
  have hint_k (k : ℕ) (hk : k ≤ N) :
      Integrable (fun ω ↦ lovaszDualityGap Y (f k) (zHat ω k)) P := by
    have hlov := continuous_lovaszKernel (hcont k)
    obtain ⟨M, hM⟩ := ((isCompact_unitHypercube n).prod hY_comp).exists_bound_of_continuousOn
      hlov.continuousOn
    have hm_fst : Measurable (fun z : ZSp n m ↦ z.fst) :=
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
    have hm_snd : Measurable (fun z : ZSp n m ↦ z.snd) :=
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
    have heq_k : (fun ω ↦ lovaszDualityGap Y (f k) (zHat ω k)) = fun ω ↦
        lovaszKernel (f k) (zHat ω k).fst (barZ k ω).snd -
          lovaszKernel (f k) (barZ k ω).fst (zHat ω k).snd := funext fun ω ↦
      lovaszDualityGap_eq_genOnlineBestResponse Y hne hcomp hconv hY_comp t GProp GUpd f hcont
        (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
    rw [heq_k]
    refine integrable_bounded_of_measurable_g (C := M + M)
      ((hlov.measurable.comp ((hm_fst.comp (hm_zHat k)).prodMk (hm_snd.comp (hhm k hk)))).sub
        (hlov.measurable.comp ((hm_fst.comp (hhm k hk)).prodMk (hm_snd.comp (hm_zHat k)))))
      fun ω ↦ by
      have hzH := genZoegStates_snd_mem Y hne hcomp hconv t GProp GUpd (fun _ ↦ h1) (fun _ ↦ h2)
        z0 ω k
      rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · simpa [Real.norm_eq_abs] using hM ((zHat ω k).fst, (barZ k ω).snd) ⟨hzH.1, (hmem k hk ω).2⟩
      · simpa [Real.norm_eq_abs] using hM ((barZ k ω).fst, (zHat ω k).snd) ⟨(hmem k hk ω).1, hzH.2⟩
  have hsum_eq : ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P =
      ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel (f k) (zHat ω k).fst (barZ k ω).snd -
          lovaszKernel (f k) (barZ k ω).fst (zHat ω k).snd) ∂P := by
    simp_rw [lovaszOnlineDualityGap_def]
    rw [integral_finset_sum_g (Finset.range (N + 1)) fun k hk ↦
      hint_k k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦
      lovaszDualityGap_eq_genOnlineBestResponse Y hne hcomp hconv hY_comp t GProp GUpd f hcont
        (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω)
  have hnonneg : 0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P := by
    refine mul_nonneg (by positivity) (integral_nonneg fun ω ↦ ?_)
    rw [lovaszOnlineDualityGap_def]
    exact Finset.sum_nonneg fun k _ ↦ lovaszDualityGap_nonneg_of_mem hY_comp (hcont k)
      (genZoegStates_snd_mem Y hne hcomp hconv t GProp GUpd (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k)
  have hbd := gen_sum_one_step_expected_lovaszGap_le hne hcomp hconv hY_comp N t hmProp hmUpd
    hcont hh1 hh2 hDy hz0 hfac hmem FRef hmF hSU_nn hunbiased hF_bd MUpdSq hmUpdSq
    hUpd_pt hUpd_sq MProp hmProp_int hProp_pt hProp_mean hgap_le
  dsimp only at hbd
  rw [← hsum_eq] at hbd
  have htau : (fun ω ↦ tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
      (fun k ↦ (zHat ω k).snd) N) = fun ω ↦ lovaszOnlineDualityGap Y f (zHat ω) N :=
    funext fun ω ↦ tauOnlineDualityGap_eq_lovaszOnlineDualityGap f (fun k ↦
      (mem_prodSetLp_iff.mp (genZoegStates_snd_mem Y hne hcomp hconv t GProp GUpd
        (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k)).1) N
  rw [htau]
  exact ⟨hnonneg, hbd, hnonneg, hbd⟩

end Papers.arxiv_2601_21243
