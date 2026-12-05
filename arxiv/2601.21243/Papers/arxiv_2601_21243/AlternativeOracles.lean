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

public import Papers.arxiv_2601_21243.GeneralizedZOEG

import Papers.arxiv_2601_21243.NemirovskiAux
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Alternative Offline Gradient Oracles (`\label{app:rem}`, `mm_subm_conc.tex:1304–1311`)

Formalizes Appendix C.1 Remark 2 (`\label{app:rem}`, `mm_subm_conc.tex:1304–1311`) of
`arXiv:2601.21243v5` under standard Lean axioms:

* `altZoegOracle`, `altZoegStates`: `ZO-EG` driven by an arbitrary `y`-gradient estimator `est`.
* `alt_th_off_weakDualityGap_pointwise`, `alt_th_off_weakDualityGap`, `alt_th_off_restrictedGap`,
  `alt_th_off_ergodicAvg_mem`, `alt_th_off_ergodicAvg_dualityGap`,
  `alt_th_off_ergodicAvg_eps_saddle`: general offline restricted, weak, and ergodic-average
  `ε`-saddle guarantees matching `\label{th:off}` (`mm_subm_conc.tex:573-594` via
  `NemirovskiAux`).
* `continuous_gaussianBackwardEst_lovaszKernel`, `norm_gaussianBackwardEst_lovaszKernel_le`,
  `continuous_gaussianTwoPointEst_lovaszKernel`, `norm_gaussianTwoPointEst_lovaszKernel_le`,
  concrete specializations `th_off_backward_restrictedGap`, `th_off_backward_ergodicAvg_eps_saddle`,
  `th_off_central_restrictedGap`, `th_off_central_ergodicAvg_eps_saddle`, and joint-hypothesis
  witness `exists_alt_off_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open NonsmoothOptimization (gaussianSmoothedFun gaussianTwoPointEst integrable_pow_norm_stdGaussian)
open Optimization (prodSetLp ergodicAvg mem_prodSetLp_iff convex_prodSetLp
  isClosed_prodSetLp nonempty_prodSetLp isComplete_prodSetLp)
open scoped BigOperators InnerProductSpace NNReal Papers.arxiv_2601_21243

namespace Papers.arxiv_2601_21243

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ZSp (n m : ℕ) := WithLp 2 (Vec n × Vec m)
private abbrev ProdZ {n m : ℕ} (Y : Set (Vec m)) := prodSetLp (unitHypercube n) Y
private abbrev SFun (n m : ℕ) := Finset (Fin n) → Vec m → ℝ
private noncomputable abbrev gaussPi (m t : ℕ) := Measure.pi fun _ : Fin t ↦ stdGaussian (Vec m)

private lemma integrable_finset_sum_a {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_a {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (by simp)) (integrable_finset_sum_a s fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_integral_of_map_a {Ω Ω' F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    (hmφ : Measurable φ) (hmap : P.map φ = Q) {g : Ω' → F} (hg : Integrable g Q) :
    Integrable (fun ω ↦ g (φ ω)) P ∧ ∫ ω, g (φ ω) ∂P = ∫ q, g q ∂Q :=
  have hsm : AEStronglyMeasurable g (P.map φ) := hmap ▸ hg.aestronglyMeasurable
  ⟨(integrable_map_measure hsm hmφ.aemeasurable).mp (hmap ▸ hg),
    by rw [← hmap]; exact (integral_map hmφ.aemeasurable hsm).symm⟩

private lemma integrable_integral_eval_pi_a {t : ℕ} {E F : Type*} [MeasurableSpace E]
    {γ : Measure E} [IsProbabilityMeasure γ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Integrable g γ) (i : Fin t) :
    Integrable (fun u : Fin t → E ↦ g (u i)) (Measure.pi fun _ : Fin t ↦ γ) ∧
      ∫ u : Fin t → E, g (u i) ∂(Measure.pi fun _ : Fin t ↦ γ) = ∫ v, g v ∂γ :=
  integrable_integral_of_map_a (measurable_pi_apply i)
    (measurePreserving_eval (fun _ : Fin t ↦ γ) i).map_eq hg

private lemma integrable_bounded_of_measurable_a {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {g : Ω → E} (hm : Measurable g) {C : ℝ}
    (hbd : ∀ ω, ‖g ω‖ ≤ C) : Integrable g P :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hbd ω))] using hbd ω)

private lemma prodSetLp_bounded_norm_a {n m : ℕ} {Y : Set (Vec m)} (hbd : Bornology.IsBounded Y) :
    ∃ R : ℝ, ∀ z ∈ ProdZ (n := n) Y, ‖z‖ ≤ R := by
  obtain ⟨rY, hrY⟩ := hbd.subset_closedBall 0
  obtain ⟨rX, hrX⟩ := (isCompact_unitHypercube n).isBounded.subset_closedBall 0
  refine ⟨Real.sqrt (max rX 0 ^ 2 + max rY 0 ^ 2), fun z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [mem_prodSetLp_iff] at hz; rw [WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((by
    simpa [dist_zero_right] using hrX hz.1 : ‖z.fst‖ ≤ rX).trans (le_max_left _ _)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((by
      simpa [dist_zero_right] using hrY hz.2 : ‖z.snd‖ ≤ rY).trans (le_max_left _ _)) 2)

/-! ### 1. Alternative-Oracle `ZO-EG` Trajectory and Moments -/

/-- Generic offline/online zeroth-order oracle using an arbitrary `y`-gradient estimator `est`
(`gaussianBackwardEst`, `NonsmoothOptimization.gaussianTwoPointEst`, etc.). -/
noncomputable def altZoegOracle {n m : ℕ}
    (est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2
    (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst,
      -((t : ℝ)⁻¹ • ∑ i : Fin t, est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)))

theorem altZoegOracle_def {n m : ℕ}
    (est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    altZoegOracle est f μ z u = WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst,
      -((t : ℝ)⁻¹ • ∑ i : Fin t, est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))) := (rfl)

@[simp]
theorem altZoegOracle_fst {n m : ℕ}
    (est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (altZoegOracle est f μ z u).fst = canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst := (rfl)

@[simp]
theorem altZoegOracle_snd {n m : ℕ}
    (est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (altZoegOracle est f μ z u).snd =
      -((t : ℝ)⁻¹ • ∑ i : Fin t, est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)) := (rfl)

/-- Offline `ZO-EG` trajectory driven by an alternative `y`-gradient estimator `est`. -/
noncomputable def altZoegStates {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ _k : ℕ, ZoegStepSample m t) (k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  genZoegStates Y hne hcomp hconv (fun _ ↦ t) (fun _ ↦ altZoegOracle est f μ)
    (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k

theorem altZoegStates_def {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ _k : ℕ, ZoegStepSample m t) (k : ℕ) :
    altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k =
      genZoegStates Y hne hcomp hconv (fun _ ↦ t) (fun _ ↦ altZoegOracle est f μ)
        (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k := (rfl)

private lemma altZoegStates_eq_nemirovskiTraj {n m : ℕ} (Y : Set (Vec m)) (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (est : (Vec m → ℝ) → ℝ → Vec m → Vec m → Vec m) (f : SFun n m) (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : ZSp n m) (ω : ℕ → ZoegStepSample m t) (k : ℕ) :
    altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k =
      nemirovskiTraj Y hne hcomp hconv (altZoegOracle est f μ) (altZoegOracle est f μ)
        h1 h2 z0 ω k := by
  induction k with
  | zero =>
    apply Prod.ext
    · rw [altZoegStates_def, genZoegStates_zero_fst, nemirovskiTraj_zero_fst]
    · rw [altZoegStates_def, genZoegStates_zero_snd, nemirovskiTraj_zero_snd]
  | succ k ih =>
    have hfst : (altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω (k + 1)).1 =
        (nemirovskiTraj Y hne hcomp hconv (altZoegOracle est f μ) (altZoegOracle est f μ)
          h1 h2 z0 ω (k + 1)).1 := by
      have ih1 : (genZoegStates Y hne hcomp hconv (fun _ ↦ t) (fun _ ↦ altZoegOracle est f μ)
          (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k).1 =
          (nemirovskiTraj Y hne hcomp hconv (altZoegOracle est f μ) (altZoegOracle est f μ)
            h1 h2 z0 ω k).1 := congrArg Prod.fst ih
      have ih2 : (genZoegStates Y hne hcomp hconv (fun _ ↦ t) (fun _ ↦ altZoegOracle est f μ)
          (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k).2 =
          (nemirovskiTraj Y hne hcomp hconv (altZoegOracle est f μ) (altZoegOracle est f μ)
            h1 h2 z0 ω k).2 := congrArg Prod.snd ih
      rw [altZoegStates_def, genZoegStates_succ_fst, nemirovskiTraj_succ_fst, ih1, ih2]
    refine Prod.ext hfst ?_
    rw [altZoegStates_def, genZoegStates_succ_snd, nemirovskiTraj_succ_snd]
    have hfst' : (genZoegStates Y hne hcomp hconv (fun _ ↦ t) (fun _ ↦ altZoegOracle est f μ)
        (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω (k + 1)).1 =
        (nemirovskiTraj Y hne hcomp hconv (altZoegOracle est f μ) (altZoegOracle est f μ)
          h1 h2 z0 ω (k + 1)).1 := hfst
    rw [hfst']

private lemma measurable_altZoegOracle {n m t : ℕ}
    {est : (Vec m → ℝ) → ℝ → Vec m → Vec m → Vec m} {f : SFun n m}
    (hcont : ∀ S, Continuous (fun y ↦ f S y)) (μ : ℝ)
    (hm_est : Measurable (fun p : ZSp n m × Vec m ↦
      est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2)) :
    Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ altZoegOracle est f μ p.1 p.2) := by
  let D := ZSp n m × (Fin t → Vec m)
  have hm1 := (measurable_canonicalGreedySubgrad_uncurry hcont).comp
    (measurable_fst : Measurable (Prod.fst : D → _))
  have hm2 := ((Finset.measurable_sum Finset.univ fun i _ ↦ hm_est.comp
    ((measurable_fst : Measurable (Prod.fst : D → _)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : D → _))))).const_smul
    (t : ℝ)⁻¹).neg
  rw [show (fun p : D ↦ altZoegOracle est f μ p.1 p.2) = fun p ↦ WithLp.toLp 2
      (canonicalGreedySubgrad (fun S ↦ f S p.1.snd) p.1.fst,
        -((t : ℝ)⁻¹ • ∑ i : Fin t, est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd (p.2 i)))
    from funext fun p ↦ altZoegOracle_def est f μ p.1 p.2]
  exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hm1.prodMk hm2)

private lemma altZoegOracle_moments {n m t : ℕ} {Y : Set (Vec m)}
    {est : (Vec m → ℝ) → ℝ → Vec m → Vec m → Vec m} {f : SFun n m} {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : IsLipschitzInSecond f L0y)
    (hgreedy : ∀ z ∈ ProdZ (n := n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {μ : ℝ} (ht : 1 ≤ t)
    (hm_est : Measurable (fun p : ZSp n m × Vec m ↦
      est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    {M : Vec m → ℝ} (hM_int : Integrable (fun u ↦ (M u) ^ 2) (stdGaussian (Vec m)))
    (hM_pt : ∀ z ∈ ProdZ (n := n) Y, ∀ u : Vec m,
      ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ≤ M u)
    (hunb : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Vec m, est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u
      ∂stdGaussian (Vec m) = gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y))
      z.snd)
    (hsq : ∀ z ∈ ProdZ (n := n) Y, ∫ u : Vec m, ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ^ 2
      ∂stdGaussian (Vec m) ≤ ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2) :
    (∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, altZoegOracle est f μ z u ∂gaussPi m t =
        zoegSmoothField f μ z) ∧
      Integrable (fun u : Fin t → Vec m ↦ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, (M (u i)) ^ 2)
        (gaussPi m t) ∧
      (∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m,
        ‖altZoegOracle est f μ z u‖ ^ 2 ≤ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, (M (u i)) ^ 2) ∧
      (∀ z ∈ ProdZ (n := n) Y,
        ∫ u : Fin t → Vec m, ‖altZoegOracle est f μ z u‖ ^ 2 ∂gaussPi m t ≤
          L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) ∧
      Integrable (fun u : Fin t → Vec m ↦ 1 + (L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, (M (u i)) ^ 2))
        (gaussPi m t) ∧
      (∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m,
        ‖altZoegOracle est f μ z u‖ ≤ 1 + (L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, (M (u i)) ^ 2)) ∧
      (∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, ‖altZoegOracle est f μ z u‖ ∂gaussPi m t ≤
        Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)) := by
  let SndCLM : Vec m →L[ℝ] ZSp n m :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Vec n) (Vec m)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (Vec n) (Vec m))
  have hadd (z : ZSp n m) (u : Fin t → Vec m) :
      altZoegOracle est f μ z u = WithLp.toLp 2 (canonicalGreedySubgrad
        (fun S ↦ f S z.snd) z.fst, 0) + SndCLM (-((t : ℝ)⁻¹ • ∑ i : Fin t,
          est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))) := by
    apply WithLp.ofLp_injective 2; ext <;> simp [altZoegOracle_def, SndCLM]
  have hm_z (z : ZSp n m) : Measurable (fun v : Vec m ↦
      est (fun y ↦ lovaszKernel f z.fst y) μ z.snd v) :=
    hm_est.comp (measurable_const.prodMk measurable_id)
  have hint_v (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) :
      Integrable (fun v : Vec m ↦ est (fun y ↦ lovaszKernel f z.fst y) μ z.snd v)
        (stdGaussian (Vec m)) :=
    ((integrable_const (1 : ℝ)).add hM_int).mono' (hm_z z).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        dsimp only [Pi.add_apply]
        exact (by nlinarith [sq_nonneg (‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd v‖ - 1)] :
          ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd v‖ ≤
            1 + ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd v‖ ^ 2).trans
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hM_pt z hz v) 2)))
  have hint_v2 (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) :
      Integrable (fun v : Vec m ↦ ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd v‖ ^ 2)
        (stdGaussian (Vec m)) :=
    hM_int.mono' (((hm_z z).norm.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM_pt z hz v) 2)
  have hMi (i : Fin t) := (integrable_integral_eval_pi_a (t := t) hM_int i).1
  have hMsq_int : Integrable (fun u : Fin t → Vec m ↦
      L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, (M (u i)) ^ 2) (gaussPi m t) :=
    (integrable_const _).add ((integrable_finset_sum_a Finset.univ fun i _ ↦ hMi i).const_mul _)
  have hpt_sq (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) (u : Fin t → Vec m) :
      ‖altZoegOracle est f μ z u‖ ^ 2 ≤ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, (M (u i)) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, altZoegOracle_fst, altZoegOracle_snd, norm_neg]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hgreedy z hz) 2) ?_
    have havg := norm_finset_avg_sq_le Finset.univ (fun i : Fin t ↦
      est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))
    simp only [Finset.card_univ, Fintype.card_fin] at havg
    exact havg.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hM_pt z hz (u i)) 2) (by positivity))
  have hunb_pi (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) :
      ∫ u : Fin t → Vec m, altZoegOracle est f μ z u ∂gaussPi m t = zoegSmoothField f μ z := by
    have hint_i (i : Fin t) := (integrable_integral_eval_pi_a (t := t) (hint_v z hz) i).1
    have hint_sum : Integrable (fun u : Fin t → Vec m ↦ -((t : ℝ)⁻¹ • ∑ i : Fin t,
        est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))) (gaussPi m t) :=
      ((integrable_finset_sum_a Finset.univ fun i _ ↦ hint_i i).smul (t : ℝ)⁻¹).neg
    have hsum_eq : ∫ u, -((t : ℝ)⁻¹ • ∑ i : Fin t, est (fun y ↦ lovaszKernel f z.fst y) μ z.snd
        (u i)) ∂gaussPi m t = -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y))
        z.snd) := by
      rw [integral_neg, integral_smul, integral_finset_sum_a Finset.univ fun i _ ↦ hint_i i]
      have hev (i : Fin t) : ∫ u, est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i) ∂gaussPi m t =
          gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd := by
        rw [(integrable_integral_eval_pi_a (hint_v z hz) i).2, hunb z hz]
      rw [Finset.sum_congr rfl fun i _ ↦ hev i, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        one_smul]
    simp_rw [hadd]
    rw [integral_add (integrable_const _) (SndCLM.integrable_comp hint_sum), integral_const,
      probReal_univ, one_smul, SndCLM.integral_comp_comm hint_sum, hsum_eq]
    apply WithLp.ofLp_injective 2; ext <;> simp [zoegSmoothField_def, SndCLM]
  have hint_alt_sq (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) :
      Integrable (fun u : Fin t → Vec m ↦ ‖altZoegOracle est f μ z u‖ ^ 2) (gaussPi m t) :=
    have hm_alt := measurable_altZoegOracle (t := t)
      (fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) μ hm_est
    hMsq_int.mono' (((hm_alt.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2)
      ).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_sq z hz u)
  have hsq_pi (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) :
      ∫ u : Fin t → Vec m, ‖altZoegOracle est f μ z u‖ ^ 2 ∂gaussPi m t ≤
        L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 := by
    have hint_i2 (i : Fin t) := (integrable_integral_eval_pi_a (t := t) (hint_v2 z hz) i).1
    have hpt2 (u : Fin t → Vec m) : ‖altZoegOracle est f μ z u‖ ^ 2 ≤ L0 ^ 2 + (t : ℝ)⁻¹ *
        ∑ i : Fin t, ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, altZoegOracle_fst, altZoegOracle_snd, norm_neg]
      refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hgreedy z hz) 2) ?_
      simpa only [Finset.card_univ, Fintype.card_fin] using
        norm_finset_avg_sq_le Finset.univ (fun i : Fin t ↦
          est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))
    calc ∫ u, ‖altZoegOracle est f μ z u‖ ^ 2 ∂gaussPi m t
        ≤ ∫ u, (L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
            ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)‖ ^ 2) ∂gaussPi m t :=
          integral_mono (hint_alt_sq z hz) ((integrable_const _).add
            ((integrable_finset_sum_a Finset.univ fun i _ ↦ hint_i2 i).const_mul _)) hpt2
      _ = L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
            ∫ u, ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)‖ ^ 2 ∂gaussPi m t := by
          rw [integral_add (integrable_const _) ((integrable_finset_sum_a Finset.univ fun i _ ↦
            hint_i2 i).const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_finset_sum_a Finset.univ fun i _ ↦ hint_i2 i]
      _ ≤ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ _i : Fin t, (((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2) := by
          gcongr with i _; rw [(integrable_integral_eval_pi_a (hint_v2 z hz) i).2]; exact hsq z hz
      _ = L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [mul_comm (((m : ℝ) + 4) ^ 2) ((L0y : ℝ) ^ 2), ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hpt1 (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) (u : Fin t → Vec m) :
      ‖altZoegOracle est f μ z u‖ ≤ 1 + (L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, (M (u i)) ^ 2) :=
    (by nlinarith [sq_nonneg (‖altZoegOracle est f μ z u‖ - 1)] :
      ‖altZoegOracle est f μ z u‖ ≤ 1 + ‖altZoegOracle est f μ z u‖ ^ 2).trans
      (add_le_add le_rfl (hpt_sq z hz u))
  have hmean (z : ZSp n m) (hz : z ∈ ProdZ (n := n) Y) :
      ∫ u : Fin t → Vec m, ‖altZoegOracle est f μ z u‖ ∂gaussPi m t ≤
        Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) := by
    have hm_alt := measurable_altZoegOracle (t := t)
      (fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) μ hm_est
    have hint_alt : Integrable (fun u : Fin t → Vec m ↦
        ‖altZoegOracle est f μ z u‖) (gaussPi m t) :=
      ((integrable_const (1 : ℝ)).add (hint_alt_sq z hz)).mono'
        (hm_alt.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (by nlinarith [sq_nonneg (‖altZoegOracle est f μ z u‖ - 1)] :
            ‖altZoegOracle est f μ z u‖ ≤ 1 + ‖altZoegOracle est f μ z u‖ ^ 2))
    exact Real.le_sqrt_of_sq_le (((convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn
      isClosed_Ici (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_alt (hint_alt_sq z hz)).trans
      (hsq_pi z hz))
  exact ⟨hunb_pi, hMsq_int, hpt_sq, hsq_pi, (integrable_const (1 : ℝ)).add hMsq_int, hpt1, hmean⟩

/-! ### 2. Alternative-Oracle Offline Convergence Theorems -/

/-- Remark 2 (`\label{app:rem}`, `mm_subm_conc.tex:1294`): pointwise weak expected-iterate gap for
any unbiased alternative `y`-oracle `est` admitting the `(m + 4)^2 L0y^2` second moment. -/
theorem alt_th_off_weakDualityGap_pointwise {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    (hm_est : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) ↦ est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    {M : EuclideanSpace ℝ (Fin m) → ℝ}
    (hM_int : Integrable (fun u ↦ (M u) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hM_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ∀ u : EuclideanSpace ℝ (Fin m),
      ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ≤ M u)
    (hunb : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd)
    (hsq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) (N : ℕ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun k ω ↦ (altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k).2
    ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd - lovaszKernel f z.fst (zHat k ω).snd) ∂P ≤
      ‖z0 - z‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) + (h2 / 2 + h1) *
        (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) + μ * (L0y : ℝ) * Real.sqrt m := by
  dsimp only; let P := zoegMeasure m (fun _ ↦ t)
  let zHat := fun k ω ↦ (altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k).2
  have hcont : ∀ S, Continuous (fun y ↦ f S y) :=
    fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous
  obtain ⟨hunb_pi, hMsq_int, hpt_sq, hsq_pi, hM1_int, hpt1, hmean⟩ :=
    altZoegOracle_moments hlip hgreedy ht hm_est hM_int hM_pt hunb hsq
  have hm_ora : ∀ _ : ℕ, Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦
      altZoegOracle est f μ p.1 p.2) := fun _ ↦ measurable_altZoegOracle hcont μ hm_est
  let Q : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  let S : ℝ := Real.sqrt Q
  let C : ℝ := (h2 / 2 + h1) * Q + μ * (L0y : ℝ) * Real.sqrt m
  have hS_sq : S * S = Q := Real.mul_self_sqrt (by positivity)
  have hmF := measurable_zoegSmoothField hlip hμ
  have hF_bd : ∀ z' ∈ ProdZ (n := n) Y, ‖zoegSmoothField f μ z'‖ ≤ S := fun z' hz' ↦
    norm_zoegSmoothField_le hlip μ hz'.1 (hgreedy z' hz')
  have hstep (k : ℕ) : 2 * h2 * ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd -
        lovaszKernel f z.fst (zHat k ω).snd) ∂P ≤
      (∫ ω, ‖(altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k).1 - z‖ ^ 2 ∂P -
        ∫ ω, ‖(altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω (k + 1)).1 - z‖ ^ 2 ∂P) +
        2 * h2 * C := by
    have hin := gen_one_step_expected_inner_le hne hcomp hconv hY_comp.isBounded (fun _ ↦ t)
      hm_ora hm_ora k (fun _ ↦ h1) (fun _ ↦ h2) hh1 hh2 hz0
      ⟨fun _ ↦ z, measurable_const, fun _ ↦ rfl⟩ (fun _ ↦ hz) hmF (Real.sqrt_nonneg _)
      hunb_pi hF_bd hMsq_int hpt_sq hsq_pi hM1_int hpt1 hmean
    dsimp only at hin
    simp_rw [← altZoegStates_def] at hin
    have hlov := continuous_lovaszKernel hcont
    obtain ⟨Mbd, hMbd⟩ := ((isCompact_unitHypercube n).prod hY_comp).exists_bound_of_continuousOn
      hlov.continuousOn
    have hm_st := (measurable_genZoegStates Y hne hcomp hconv (fun _ ↦ t) hm_ora hm_ora
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k).snd
    have hm_fst : Measurable (fun z' : ZSp n m ↦ z'.fst) :=
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
    have hm_snd : Measurable (fun z' : ZSp n m ↦ z'.snd) :=
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
    have hzH_mem (ω) : zHat k ω ∈ ProdZ (n := n) Y :=
      genZoegStates_snd_mem Y hne hcomp hconv (fun _ ↦ t) (fun _ ↦ altZoegOracle est f μ)
        (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k
    have hint_gap : Integrable (fun ω ↦ lovaszKernel f (zHat k ω).fst z.snd -
        lovaszKernel f z.fst (zHat k ω).snd) P :=
      integrable_bounded_of_measurable_a (C := Mbd + Mbd)
        ((hlov.measurable.comp ((hm_fst.comp hm_st).prodMk measurable_const)).sub
          (hlov.measurable.comp (measurable_const.prodMk (hm_snd.comp hm_st)))) fun ω ↦ by
        have hzH := hzH_mem ω
        rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · simpa [Real.norm_eq_abs] using hMbd ((zHat k ω).fst, z.snd) ⟨hzH.1, hz.2⟩
        · simpa [Real.norm_eq_abs] using hMbd (z.fst, (zHat k ω).snd) ⟨hz.1, hzH.2⟩
    obtain ⟨R, hR⟩ := prodSetLp_bounded_norm_a (n := n) hY_comp.isBounded
    have hint_in : Integrable (fun ω ↦ ⟪zoegSmoothField f μ (zHat k ω), zHat k ω - z⟫_ℝ) P :=
      integrable_bounded_of_measurable_a (C := S * (2 * R))
        (continuous_inner.measurable.comp ((hmF.comp hm_st).prodMk (hm_st.sub measurable_const)))
        fun ω ↦ by
        have hzH := hzH_mem ω
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
          (hF_bd _ hzH) ((norm_sub_le _ _).trans (by linarith [hR _ hzH, hR _ hz]))
          (norm_nonneg _) (Real.sqrt_nonneg _))
    have hE_gap : ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd -
        lovaszKernel f z.fst (zHat k ω).snd) ∂P ≤
        (∫ ω, ⟪zoegSmoothField f μ (zHat k ω), zHat k ω - z⟫_ℝ ∂P) +
          μ * (L0y : ℝ) * Real.sqrt m := by
      have hle := integral_mono hint_gap (hint_in.add (integrable_const _)) fun ω ↦
        lovaszKernel_sub_le_inner_zoegSmoothField hf hlip hμ (hzH_mem ω).1 z
      change _ ≤ ∫ ω, ⟪zoegSmoothField f μ (zHat k ω), zHat k ω - z⟫_ℝ +
        μ * (L0y : ℝ) * Real.sqrt m ∂P at hle
      rwa [integral_add hint_in (integrable_const _), integral_const, probReal_univ, one_smul]
        at hle
    have hC_eq : h2 ^ 2 * Q + 2 * h2 * h1 * (S * S) + 2 * h2 * (μ * (L0y : ℝ) * Real.sqrt m) =
        2 * h2 * C := by rw [hS_sq]; dsimp only [C]; ring
    linarith [mul_le_mul_of_nonneg_left hE_gap (by positivity : 0 ≤ 2 * h2)]
  have hsum : 2 * h2 * ∑ k ∈ Finset.range (N + 1), ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd -
      lovaszKernel f z.fst (zHat k ω).snd) ∂P ≤ ‖z0 - z‖ ^ 2 + (N + 1 : ℝ) * (2 * h2 * C) := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖(altZoegStates Y hne hcomp
      hconv est f h1 h2 μ t z0 ω k).1 - z‖ ^ 2 ∂P) (N + 1), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have h0 : ∫ ω, ‖(altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω 0).1 - z‖ ^ 2 ∂P =
        ‖z0 - z‖ ^ 2 := by
      simp_rw [altZoegStates_def, genZoegStates_zero_fst, integral_const, probReal_univ, one_smul]
    have hnn : 0 ≤ ∫ ω, ‖(altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω (N + 1)).1 - z‖ ^ 2
        ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [C]; push_cast; linarith
  have hne0 : (N + 1 : ℝ) ≠ 0 := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 2 * h2 * (N + 1 : ℝ))
  rw [show (2 * h2 * ∑ k ∈ Finset.range (N + 1), ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd -
      lovaszKernel f z.fst (zHat k ω).snd) ∂P) / (2 * h2 * (N + 1 : ℝ)) = ((N + 1 : ℝ)⁻¹) *
      ∑ k ∈ Finset.range (N + 1), ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd - lovaszKernel f
        z.fst (zHat k ω).snd) ∂P by field_simp [hh2.ne', hne0],
    show (‖z0 - z‖ ^ 2 + (N + 1 : ℝ) * (2 * h2 * C)) / (2 * h2 * (N + 1 : ℝ)) =
      ‖z0 - z‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) + C by field_simp [hh2.ne', hne0]] at hdiv
  simpa only [C, Q, add_assoc] using hdiv

/-- Remark 2 (`\label{app:rem}`, `mm_subm_conc.tex:1294`): uniform weak expected-iterate
duality-gap bound for any unbiased alternative `y`-oracle `est`. -/
theorem alt_th_off_weakDualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    (hm_est : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) ↦ est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    {M : EuclideanSpace ℝ (Fin m) → ℝ}
    (hM_int : Integrable (fun u ↦ (M u) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hM_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ∀ u : EuclideanSpace ℝ (Fin m),
      ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ≤ M u)
    (hunb : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd)
    (hsq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {barR0 : ℝ} (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun k ω ↦ (altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k).2
    ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel f (zHat k ω).fst z.snd - lovaszKernel f z.fst (zHat k ω).snd) ∂P ≤
      barR0 ^ 2 / (2 * h2 * (N + 1 : ℝ)) + (h2 / 2 + h1) *
        (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) + μ * (L0y : ℝ) * Real.sqrt m := fun z hz ↦ by
  have hpt := alt_th_off_weakDualityGap_pointwise hne hcomp hconv hY_comp hf hlip hgreedy hh1 hh2 hμ
    ht hm_est hM_int hM_pt hunb hsq hz0 N hz
  linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbarR0 z hz) 2)
    (by positivity : 0 ≤ 2 * h2 * (N + 1 : ℝ))]

/-- Remark 2: expected restricted Lovász gap for any unbiased alternative
`y`-oracle `est` with `(m + 4)^2 L0y^2` second moment. -/
theorem alt_th_off_restrictedGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    (hm_est : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) ↦ est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    {M : EuclideanSpace ℝ (Fin m) → ℝ}
    (hM_int : Integrable (fun u ↦ (M u) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hM_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ∀ u : EuclideanSpace ℝ (Fin m),
      ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ≤ M u)
    (hunb : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd)
    (hsq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2)
    {z0 zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hzStar : zStar ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hsaddle : IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) zStar.fst zStar.snd) (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun k ω ↦ (altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k).2
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, lovaszRestrictedGap f zStar (zHat k ω) ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
          ∫ ω, lovaszRestrictedGap f zStar (zHat k ω) ∂P ≤
        ‖z0 - zStar‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) + (h2 / 2 + h1) *
          (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) + μ * (L0y : ℝ) * Real.sqrt m := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ ?_), ?_⟩
  · have hzH := genZoegStates_snd_mem Y hne hcomp hconv (fun _ ↦ t)
      (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ altZoegOracle est f μ)
      (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k
    rw [lovaszRestrictedGap_def]; exact sub_nonneg.mpr (hsaddle _ hzH.1 _ hzH.2)
  · simpa only [← lovaszRestrictedGap_def] using alt_th_off_weakDualityGap_pointwise hne hcomp hconv
      hY_comp hf hlip hgreedy hh1 hh2 hμ ht hm_est hM_int hM_pt hunb hsq hz0 N hzStar

private lemma measurable_integrable_altErgodicAvg {n m : ℕ} {Y : Set (Vec m)}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {est : (Vec m → ℝ) → ℝ → Vec m → Vec m → Vec m} {f : SFun n m}
    (hcont : ∀ S, Continuous (fun y ↦ f S y)) (h1 h2 μ : ℝ) (t : ℕ)
    (hm_est : Measurable (fun p : ZSp n m × Vec m ↦
      est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    (z0 : ZSp n m) (N : ℕ) :
    let zErg := fun ω ↦ ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv est f
      h1 h2 μ t z0 ω k).2) (N + 1)
    Measurable zErg ∧ Integrable zErg (zoegMeasure m (fun _ ↦ t)) := by
  have hm_ora : ∀ _ : ℕ, Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦
      altZoegOracle est f μ p.1 p.2) := fun _ ↦ measurable_altZoegOracle hcont μ hm_est
  have hm : Measurable (fun ω ↦ ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv est f
      h1 h2 μ t z0 ω k).2) (N + 1)) := by
    simp_rw [Optimization.ergodicAvg_def]
    exact (Finset.measurable_sum _ fun k _ ↦ (measurable_genZoegStates Y hne hcomp hconv
      (fun _ ↦ t) hm_ora hm_ora (fun _ ↦ h1) (fun _ ↦ h2) z0 k).snd).const_smul
      (((N + 1 : ℕ) : ℝ)⁻¹)
  obtain ⟨R, hR⟩ := prodSetLp_bounded_norm_a (n := n) hY_comp.isBounded
  refine ⟨hm, integrable_bounded_of_measurable_a (C := R) hm fun ω ↦ hR _
    (Optimization.ergodicAvg_mem_convex (convex_prodSetLp (convex_unitHypercube n) hconv)
      (Nat.succ_le_succ (Nat.zero_le N)) fun k _ ↦ genZoegStates_snd_mem Y hne hcomp hconv
        (fun _ ↦ t) (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ altZoegOracle est f μ)
        (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k)⟩

/-- Remark 2: feasibility of the expected ergodic-average iterate. -/
theorem alt_th_off_ergodicAvg_mem {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S, Continuous (fun y ↦ f S y)) (h1 h2 μ : ℝ) (t : ℕ)
    (hm_est : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) ↦ est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (N : ℕ) :
    (∫ ω, Optimization.ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv est f
      h1 h2 μ t z0 ω k).2) (N + 1) ∂zoegMeasure m (fun _ ↦ t)) ∈
      Optimization.prodSetLp (unitHypercube n) Y :=
  (convex_prodSetLp (convex_unitHypercube n) hconv).integral_mem
    (isClosed_prodSetLp (isClosed_unitHypercube n) hY_comp.isClosed)
    (Eventually.of_forall fun ω ↦ Optimization.ergodicAvg_mem_convex
      (convex_prodSetLp (convex_unitHypercube n) hconv) (Nat.succ_le_succ (Nat.zero_le N))
      fun k _ ↦ genZoegStates_snd_mem Y hne hcomp hconv (fun _ ↦ t)
        (fun _ ↦ altZoegOracle est f μ) (fun _ ↦ altZoegOracle est f μ)
        (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k)
    (measurable_integrable_altErgodicAvg hne hcomp hconv hY_comp hcont h1 h2 μ t hm_est z0 N).2

/-- Remark 2: expected ergodic-average Lovász duality gap (`\label{eq:eqoff1}`,
`mm_subm_conc.tex:573-580`, `arXiv:2601.21243v5`) for alternative `y`-oracles `est` via
Nemirovski's auxiliary sequence. -/
theorem alt_th_off_ergodicAvg_dualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    (hm_est : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) ↦ est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    {M : EuclideanSpace ℝ (Fin m) → ℝ}
    (hM_int : Integrable (fun u ↦ (M u) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hM_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ∀ u : EuclideanSpace ℝ (Fin m),
      ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ≤ M u)
    (hunb : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd)
    (hsq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {barR0 : ℝ} (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (N : ℕ) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv est f
      h1 h2 μ t z0 ω k).2) (N + 1)
    0 ≤ ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤ barR0 ^ 2 / (h2 * ((N : ℝ) + 1)) +
        (h2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
        μ * (L0y : ℝ) * Real.sqrt m := by
  dsimp only
  have hcont : ∀ S, Continuous (fun y ↦ f S y) :=
    fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous
  obtain ⟨hunb_pi, hMsq_int, hpt_sq, hsq_pi, _⟩ :=
    altZoegOracle_moments hlip hgreedy ht hm_est hM_int hM_pt hunb hsq
  have hm_G := measurable_altZoegOracle (t := t) hcont μ hm_est
  have hmF := measurable_zoegSmoothField hlip hμ
  let Q : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  have hres := nemirovski_ergodicAvg_dualityGap_le hne hcomp hconv hY_comp hf hcont hm_G hm_G hmF
    (Real.sqrt_nonneg Q) (by positivity : 0 ≤ Q)
    (fun z hz ↦ norm_zoegSmoothField_le hlip μ hz.1 (hgreedy z hz))
    hunb_pi hMsq_int hpt_sq hsq_pi hMsq_int hpt_sq hsq_pi
    (fun z hz w _ ↦ lovaszKernel_sub_le_inner_zoegSmoothField hf hlip hμ hz.1 w)
    hh1 hh2 hz0 hbarR0 N
  have hzAv (ω : ℕ → ZoegStepSample m t) :
      ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k).2) (N + 1) =
      ergodicAvg (fun k ↦ (nemirovskiTraj Y hne hcomp hconv (altZoegOracle est f μ)
        (altZoegOracle est f μ) h1 h2 z0 ω k).2) (N + 1) :=
    congrArg (fun seq ↦ ergodicAvg seq (N + 1)) (funext fun k ↦ congrArg Prod.snd
      (altZoegStates_eq_nemirovskiTraj Y hne hcomp hconv est f h1 h2 μ t z0 ω k))
  simp_rw [hzAv]
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- Remark 2: expected ergodic-average `ε`-saddle guarantee
(`\label{eq:eqoff2}`, `mm_subm_conc.tex:581-594`, `arXiv:2601.21243v5`) for any unbiased
alternative `y`-oracle `est` admitting the `(m + 4)^2 L0y^2` bound. -/
theorem alt_th_off_ergodicAvg_eps_saddle {n m : ℕ} (hm : 0 < m)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {est : (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hL0y : (0 : ℝ) < L0y) (hlip : IsLipschitzInSecond f L0y)
    (hgreedy : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) {t : ℕ} (ht : 1 ≤ t)
    {μ : ℝ} (hμ_pos : 0 < μ)
    (hm_est : Measurable (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) ↦ est (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2))
    {M : EuclideanSpace ℝ (Fin m) → ℝ}
    (hM_int : Integrable (fun u ↦ (M u) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hM_pt : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ∀ u : EuclideanSpace ℝ (Fin m),
      ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ≤ M u)
    (hunb : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
        gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f z.fst y)) z.snd)
    (hsq : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ∫ u : EuclideanSpace ℝ (Fin m), ‖est (fun y ↦ lovaszKernel f z.fst y) μ z.snd u‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ ((m : ℝ) + 4) ^ 2 * (L0y : ℝ) ^ 2)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {barR0 : ℝ}
    (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (hbarR0_pos : 0 < barR0) {ε h1 h2 : ℝ} (hε : 0 < ε) (N : ℕ)
    (hμ_le : μ ≤ ε / (2 * (L0y : ℝ) * Real.sqrt m)) (hh1_pos : 0 < h1)
    (hh1_le : h1 ≤ 1 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hh2_eq : h2 = barR0 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hN : Nat.ceil (4 * (2 * barR0 + 1) ^ 2 * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) /
      ε ^ 2 - 1) ≤ N) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv est f
      h1 h2 μ t z0 ω k).2) (N + 1)
    (∀ ω, zAv ω ∈ Optimization.prodSetLp (unitHypercube n) Y) ∧
      (∫ ω, zAv ω ∂P) ∈ Optimization.prodSetLp (unitHypercube n) Y ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤ ε ∧
      ∫ ω, tauDualityGap Y f (levelSet (zAv ω).fst) (zAv ω).snd ∂P ≤ ε := by
  dsimp only
  have hcont : ∀ S, Continuous (fun y ↦ f S y) :=
    fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous
  obtain ⟨hunb_pi, hMsq_int, hpt_sq, hsq_pi, _⟩ :=
    altZoegOracle_moments hlip hgreedy ht hm_est hM_int hM_pt hunb hsq
  have hm_G := measurable_altZoegOracle (t := t) hcont μ hm_est
  have hmF := measurable_zoegSmoothField hlip hμ_pos
  let Q : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hres := nemirovski_ergodicAvg_eps_saddle hm hne hcomp hconv hY_comp hf hcont hm_G hm_G hmF
    (Real.sqrt_nonneg Q) hQ_pos
    (fun z hz ↦ norm_zoegSmoothField_le hlip μ hz.1 (hgreedy z hz))
    hunb_pi hMsq_int hpt_sq hsq_pi hMsq_int hpt_sq hsq_pi hL0y hε hμ_pos hμ_le
    (fun z hz w _ ↦ lovaszKernel_sub_le_inner_zoegSmoothField hf hlip hμ_pos hz.1 w)
    hh1_pos hz0 hbarR0 hbarR0_pos N hh1_le hh2_eq hN
  have hzAv (ω : ℕ → ZoegStepSample m t) :
      ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv est f h1 h2 μ t z0 ω k).2) (N + 1) =
      ergodicAvg (fun k ↦ (nemirovskiTraj Y hne hcomp hconv (altZoegOracle est f μ)
        (altZoegOracle est f μ) h1 h2 z0 ω k).2) (N + 1) :=
    congrArg (fun seq ↦ ergodicAvg seq (N + 1)) (funext fun k ↦ congrArg Prod.snd
      (altZoegStates_eq_nemirovskiTraj Y hne hcomp hconv est f h1 h2 μ t z0 ω k))
  simp_rw [hzAv]
  exact hres

/-! ### 3. Concrete Backward-Difference and Central-Difference Bounds & Corollaries -/

/-- Joint continuity of the backward-difference oracle on `lovaszKernel f`. -/
theorem continuous_gaussianBackwardEst_lovaszKernel {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) (μ : ℝ) :
    Continuous (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin m) ↦
      gaussianBackwardEst (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2) := by
  have hf : Continuous (fun p : ZSp n m × Vec m ↦ p.1.fst) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hs : Continuous (fun p : ZSp n m × Vec m ↦ p.1.snd) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  simp_rw [gaussianBackwardEst_def]
  exact (((continuous_lovaszKernel hcont).comp (hf.prodMk hs)).sub
    ((continuous_lovaszKernel hcont).comp (hf.prodMk (hs.sub (continuous_snd.const_smul
      μ))))).smul continuous_snd |>.const_smul μ⁻¹

/-- Pointwise quadratic growth bound `‖gaussianBackwardEst ...‖ ≤ L0y * ‖u‖^2`. -/
theorem norm_gaussianBackwardEst_lovaszKernel_le {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n)
    {μ : ℝ} (hμ : 0 < μ) (y u : EuclideanSpace ℝ (Fin m)) :
    ‖gaussianBackwardEst (fun y' ↦ lovaszKernel f x y') μ y u‖ ≤ (L0y : ℝ) * ‖u‖ ^ 2 := by
  have hd := (lipschitzWith_lovaszKernel_snd hlip hx).dist_le_mul y (y - μ • u)
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hμ] at hd
  rw [gaussianBackwardEst_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_of_pos hμ]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (inv_nonneg.mpr hμ.le)).trans_eq (by field_simp [hμ.ne'])

/-- Joint continuity of the central-difference oracle on `lovaszKernel f`. -/
theorem continuous_gaussianTwoPointEst_lovaszKernel {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S : Finset (Fin n), Continuous (fun y ↦ f S y)) (μ : ℝ) :
    Continuous (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin m) ↦
      NonsmoothOptimization.gaussianTwoPointEst
        (fun y ↦ lovaszKernel f p.1.fst y) μ p.1.snd p.2) := by
  have hf : Continuous (fun p : ZSp n m × Vec m ↦ p.1.fst) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hs : Continuous (fun p : ZSp n m × Vec m ↦ p.1.snd) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  simp_rw [NonsmoothOptimization.gaussianTwoPointEst_def]
  exact (((continuous_lovaszKernel hcont).comp (hf.prodMk (hs.add (continuous_snd.const_smul
    μ)))).sub ((continuous_lovaszKernel hcont).comp (hf.prodMk (hs.sub (continuous_snd.const_smul
      μ))))).smul continuous_snd |>.const_smul (2 * μ)⁻¹

/-- Pointwise quadratic growth bound `‖gaussianTwoPointEst ...‖ ≤ L0y * ‖u‖^2`. -/
theorem norm_gaussianTwoPointEst_lovaszKernel_le {n m : ℕ}
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n)
    {μ : ℝ} (hμ : 0 < μ) (y u : EuclideanSpace ℝ (Fin m)) :
    ‖NonsmoothOptimization.gaussianTwoPointEst (fun y' ↦ lovaszKernel f x y') μ y u‖ ≤
      (L0y : ℝ) * ‖u‖ ^ 2 := by
  have hd := (lipschitzWith_lovaszKernel_snd hlip hx).dist_le_mul (y + μ • u) (y - μ • u)
  have hdiff : (y + μ • u) - (y - μ • u) = (2 * μ) • u := by module
  rw [Real.dist_eq, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * μ)] at hd
  rw [NonsmoothOptimization.gaussianTwoPointEst_apply, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 2 * μ)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (inv_nonneg.mpr (by positivity : 0 ≤ 2 * μ))).trans_eq (by field_simp [hμ.ne'])

private lemma integrable_quad_norm_stdGaussian {m : ℕ} (L0y : ℝ≥0) :
    Integrable (fun u : Vec m ↦ ((L0y : ℝ) * ‖u‖ ^ 2) ^ 2) (stdGaussian (Vec m)) := by
  simpa only [mul_pow, show (2 : ℕ) * 2 = 4 from rfl, ← pow_mul] using
    (integrable_pow_norm_stdGaussian (E := Vec m) 4).const_mul ((L0y : ℝ) ^ 2)

/-- Remark 2: expected restricted gap for the backward-difference oracle. -/
theorem th_off_backward_restrictedGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {z0 zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hzStar : zStar ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hsaddle : IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) zStar.fst zStar.snd) (N : ℕ) :
    let avgGap := ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
      ∫ ω, lovaszRestrictedGap f zStar (altZoegStates Y hne hcomp hconv gaussianBackwardEst f
        h1 h2 μ t z0 ω k).2 ∂zoegMeasure m (fun _ ↦ t)
    0 ≤ avgGap ∧ avgGap ≤ ‖z0 - zStar‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) +
      (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
      μ * (L0y : ℝ) * Real.sqrt m :=
  alt_th_off_restrictedGap hne hcomp hconv hY_comp hf hlip hgreedy hh1 hh2 hμ ht
    (continuous_gaussianBackwardEst_lovaszKernel
      (fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) μ).measurable
    (integrable_quad_norm_stdGaussian L0y)
    (fun z hz u ↦ norm_gaussianBackwardEst_lovaszKernel_le hlip hz.1 hμ z.snd u)
    (fun z hz ↦ integral_gaussianBackwardEst_eq_gradient
      (lipschitzWith_lovaszKernel_snd hlip hz.1) hμ z.snd)
    (fun z hz ↦ (integral_norm_altGaussianEst_lovaszKernel_sq_le hlip hz.1 hμ z.snd).1)
    hz0 hzStar hsaddle N

/-- Remark 2: `ε`-saddle guarantee for the backward-difference oracle. -/
theorem th_off_backward_ergodicAvg_eps_saddle {n m : ℕ} (hm : 0 < m)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hL0y : (0 : ℝ) < L0y) (hlip : IsLipschitzInSecond f L0y)
    (hgreedy : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) {t : ℕ} (ht : 1 ≤ t)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {barR0 : ℝ}
    (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (hbarR0_pos : 0 < barR0) {ε μ h1 h2 : ℝ} (hε : 0 < ε) (N : ℕ) (hμ_pos : 0 < μ)
    (hμ_le : μ ≤ ε / (2 * (L0y : ℝ) * Real.sqrt m)) (hh1_pos : 0 < h1)
    (hh1_le : h1 ≤ 1 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hh2_eq : h2 = barR0 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hN : Nat.ceil (4 * (2 * barR0 + 1) ^ 2 * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) /
      ε ^ 2 - 1) ≤ N) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv
      gaussianBackwardEst f h1 h2 μ t z0 ω k).2) (N + 1)
    (∀ ω, zAv ω ∈ Optimization.prodSetLp (unitHypercube n) Y) ∧
      (∫ ω, zAv ω ∂P) ∈ Optimization.prodSetLp (unitHypercube n) Y ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤ ε ∧
      ∫ ω, tauDualityGap Y f (levelSet (zAv ω).fst) (zAv ω).snd ∂P ≤ ε :=
  alt_th_off_ergodicAvg_eps_saddle hm hne hcomp hconv hY_comp hf hL0y hlip hgreedy ht hμ_pos
    (continuous_gaussianBackwardEst_lovaszKernel
      (fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) μ).measurable
    (integrable_quad_norm_stdGaussian L0y)
    (fun z hz u ↦ norm_gaussianBackwardEst_lovaszKernel_le hlip hz.1 hμ_pos z.snd u)
    (fun z hz ↦ integral_gaussianBackwardEst_eq_gradient
      (lipschitzWith_lovaszKernel_snd hlip hz.1) hμ_pos z.snd)
    (fun z hz ↦ (integral_norm_altGaussianEst_lovaszKernel_sq_le hlip hz.1 hμ_pos z.snd).1)
    hz0 hbarR0 hbarR0_pos hε N hμ_le hh1_pos hh1_le hh2_eq hN

/-- Remark 2: expected restricted gap for the central-difference oracle. -/
theorem th_off_central_restrictedGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hlip : IsLipschitzInSecond f L0y) (hgreedy : ∀ z ∈ Optimization.prodSetLp
      (unitHypercube n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {z0 zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hzStar : zStar ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hsaddle : IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) zStar.fst zStar.snd) (N : ℕ) :
    let gap := ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
      ∫ ω, lovaszRestrictedGap f zStar (altZoegStates Y hne hcomp hconv
        NonsmoothOptimization.gaussianTwoPointEst f h1 h2 μ t z0 ω k).2
        ∂zoegMeasure m (fun _ ↦ t)
    0 ≤ gap ∧ gap ≤ ‖z0 - zStar‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) +
      (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
      μ * (L0y : ℝ) * Real.sqrt m :=
  alt_th_off_restrictedGap hne hcomp hconv hY_comp hf hlip hgreedy hh1 hh2 hμ ht
    (continuous_gaussianTwoPointEst_lovaszKernel
      (fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) μ).measurable
    (integrable_quad_norm_stdGaussian L0y)
    (fun z hz u ↦ norm_gaussianTwoPointEst_lovaszKernel_le hlip hz.1 hμ z.snd u)
    (fun z hz ↦ integral_gaussianTwoPointEst_eq_gradient
      (lipschitzWith_lovaszKernel_snd hlip hz.1) hμ z.snd)
    (fun z hz ↦ (integral_norm_altGaussianEst_lovaszKernel_sq_le hlip hz.1 hμ z.snd).2)
    hz0 hzStar hsaddle N

/-- Remark 2: `ε`-saddle guarantee for the central-difference oracle. -/
theorem th_off_central_ergodicAvg_eps_saddle {n m : ℕ} (hm : 0 < m)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} (hf : IsSubmodularConcave f) {L0y : ℝ≥0}
    {L0 : ℝ} (hL0y : (0 : ℝ) < L0y) (hlip : IsLipschitzInSecond f L0y)
    (hgreedy : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) {t : ℕ} (ht : 1 ≤ t)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {barR0 : ℝ}
    (hbarR0 : ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y, ‖z0 - z‖ ≤ barR0)
    (hbarR0_pos : 0 < barR0) {ε μ h1 h2 : ℝ} (hε : 0 < ε) (N : ℕ) (hμ_pos : 0 < μ)
    (hμ_le : μ ≤ ε / (2 * (L0y : ℝ) * Real.sqrt m)) (hh1_pos : 0 < h1)
    (hh1_le : h1 ≤ 1 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hh2_eq : h2 = barR0 / (Real.sqrt ((N : ℝ) + 1) *
      Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)))
    (hN : Nat.ceil (4 * (2 * barR0 + 1) ^ 2 * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) /
      ε ^ 2 - 1) ≤ N) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zAv := fun ω ↦ Optimization.ergodicAvg (fun k ↦ (altZoegStates Y hne hcomp hconv
      NonsmoothOptimization.gaussianTwoPointEst f h1 h2 μ t z0 ω k).2) (N + 1)
    (∀ ω, zAv ω ∈ Optimization.prodSetLp (unitHypercube n) Y) ∧
      (∫ ω, zAv ω ∂P) ∈ Optimization.prodSetLp (unitHypercube n) Y ∧
      ∫ ω, lovaszDualityGap Y f (zAv ω) ∂P ≤ ε ∧
      ∫ ω, tauDualityGap Y f (levelSet (zAv ω).fst) (zAv ω).snd ∂P ≤ ε :=
  alt_th_off_ergodicAvg_eps_saddle hm hne hcomp hconv hY_comp hf hL0y hlip hgreedy ht hμ_pos
    (continuous_gaussianTwoPointEst_lovaszKernel
      (fun S ↦ (isLipschitzInSecond_iff.mp hlip S).continuous) μ).measurable
    (integrable_quad_norm_stdGaussian L0y)
    (fun z hz u ↦ norm_gaussianTwoPointEst_lovaszKernel_le hlip hz.1 hμ_pos z.snd u)
    (fun z hz ↦ integral_gaussianTwoPointEst_eq_gradient
      (lipschitzWith_lovaszKernel_snd hlip hz.1) hμ_pos z.snd)
    (fun z hz ↦ (integral_norm_altGaussianEst_lovaszKernel_sq_le hlip hz.1 hμ_pos z.snd).2)
    hz0 hbarR0 hbarR0_pos hε N hμ_le hh1_pos hh1_le hh2_eq hN

/-- Joint-hypothesis non-degenerate (`n = 2`, `m = 2`, `t = 2`) witness instantiating all
standing hypotheses and concluding `th_off_backward_restrictedGap`,
`th_off_central_restrictedGap`, `th_off_backward_ergodicAvg_eps_saddle`, and
`th_off_central_ergodicAvg_eps_saddle`. -/
theorem exists_alt_off_witness :
    ∃ (n m t N : ℕ) (Y : Set (EuclideanSpace ℝ (Fin m))) (hne : Y.Nonempty)
      (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
      (f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (L0y : ℝ≥0)
      (L0 h1 h2 μ barR0 ε : ℝ)
      (z0 zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))),
      let Z := Optimization.prodSetLp (unitHypercube n) Y
      let Q := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
      let P := zoegMeasure m (fun _ ↦ t)
      let zHatBwd := fun k ω ↦ (altZoegStates Y hne hcomp hconv gaussianBackwardEst f
        h1 h2 μ t z0 ω k).2
      let zHatCtr := fun k ω ↦ (altZoegStates Y hne hcomp hconv
        NonsmoothOptimization.gaussianTwoPointEst f h1 h2 μ t z0 ω k).2
      let zAvBwd := fun ω ↦ Optimization.ergodicAvg (fun k ↦ zHatBwd k ω) (N + 1)
      let zAvCtr := fun ω ↦ Optimization.ergodicAvg (fun k ↦ zHatCtr k ω) (N + 1)
      let rgapBwd := ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, lovaszRestrictedGap f zStar (zHatBwd k ω) ∂P
      let rgapCtr := ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, lovaszRestrictedGap f zStar (zHatCtr k ω) ∂P
      2 ≤ n ∧ 2 ≤ m ∧ 1 ≤ t ∧ IsCompact Y ∧ IsSubmodularConcave f ∧ (0 : ℝ) < L0y ∧
        IsLipschitzInSecond f L0y ∧
        (∀ z ∈ Z, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0) ∧
        0 < h1 ∧ 0 < h2 ∧ 0 < μ ∧ 0 < barR0 ∧ 0 < ε ∧ z0 ∈ Z ∧ zStar ∈ Z ∧
        IsSaddlePointOn (unitHypercube n) Y (lovaszKernel f) zStar.fst zStar.snd ∧
        (∀ z ∈ Z, ‖z0 - z‖ ≤ barR0) ∧ μ ≤ ε / (2 * (L0y : ℝ) * Real.sqrt m) ∧
        h1 ≤ 1 / (Real.sqrt ((N : ℝ) + 1) * Real.sqrt Q) ∧
        h2 = barR0 / (Real.sqrt ((N : ℝ) + 1) * Real.sqrt Q) ∧
        Nat.ceil (4 * (2 * barR0 + 1) ^ 2 * Q / ε ^ 2 - 1) ≤ N ∧
        (0 ≤ rgapBwd ∧ rgapBwd ≤ ‖z0 - zStar‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) +
          (h2 / 2 + h1) * Q + μ * (L0y : ℝ) * Real.sqrt m) ∧
        (0 ≤ rgapCtr ∧ rgapCtr ≤ ‖z0 - zStar‖ ^ 2 / (2 * h2 * (N + 1 : ℝ)) +
          (h2 / 2 + h1) * Q + μ * (L0y : ℝ) * Real.sqrt m) ∧
        ((∀ ω, zAvBwd ω ∈ Z) ∧ (∫ ω, zAvBwd ω ∂P) ∈ Z ∧
          ∫ ω, lovaszDualityGap Y f (zAvBwd ω) ∂P ≤ ε ∧
          ∫ ω, tauDualityGap Y f (levelSet (zAvBwd ω).fst) (zAvBwd ω).snd ∂P ≤ ε) ∧
        ((∀ ω, zAvCtr ω ∈ Z) ∧ (∫ ω, zAvCtr ω ∂P) ∈ Z ∧
          ∫ ω, lovaszDualityGap Y f (zAvCtr ω) ∂P ≤ ε ∧
          ∫ ω, tauDualityGap Y f (levelSet (zAvCtr ω).fst) (zAvCtr ω).snd ∂P ≤ ε) := by
  let Y : Set (Vec 2) := Metric.closedBall 0 1
  have hne : Y.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcomp : IsComplete Y := Metric.isClosed_closedBall.isComplete
  have hconv : Convex ℝ Y := convex_closedBall 0 1
  have hY_comp : IsCompact Y := isCompact_closedBall 0 1
  let f : SFun 2 2 := fun S y ↦
    (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) - 2 * ‖y‖
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 30000 := ⟨30000, rfl⟩
  let μ : ℝ := 1 / 8
  let denom : ℝ := Real.sqrt ((N : ℝ) + 1) *
    Real.sqrt ((3 : ℝ) ^ 2 + ((2 : ℝ≥0) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 4) ^ 2)
  let h1 : ℝ := 1 / denom; let h2 : ℝ := 3 / denom
  have hf : IsSubmodularConcave f := isSubmodularConcave_iff.mpr ⟨fun y ↦ by
    rw [TauCeti.isSubmodular_def]; intro S T
    have hif (e : Fin 2) (c : ℝ) : (if e ∈ S ∪ T then c else 0) + (if e ∈ S ∩ T then c else 0) =
        (if e ∈ S then c else 0) + (if e ∈ T then c else 0) := by
      by_cases ha : e ∈ S <;> by_cases hb : e ∈ T <;> simp [ha, hb]
    dsimp only [f]; linarith [hif 0 1, hif 1 2],
    fun S ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      have htr := (norm_add_le (a • y₁) (b • y₂)).trans
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      let c := (if (0 : Fin 2) ∈ S then (1 : ℝ) else 0) + (if (1 : Fin 2) ∈ S then 2 else 0)
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      dsimp only [f]; simp only [smul_eq_mul]; linarith⟩⟩
  have hlip : IsLipschitzInSecond f 2 := isLipschitzInSecond_iff.mpr fun S ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      have h2 := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y₂ y₁) (by norm_num : (0 : ℝ) ≤ 2)
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev]; dsimp only [f]
      simpa [sub_sub_sub_cancel_left, ← mul_sub, abs_mul] using h2
  have hgreedy : ∀ z ∈ ProdZ (n := 2) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ 3 := fun z _ ↦ by
    have hval (e : Fin 2) :
        canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst e = if e = 0 then 1 else 2 := by
      rw [canonicalGreedySubgrad_apply, greedyVec_apply, marginalReturn_def]
      fin_cases e <;> dsimp only [f] <;> simp [Finset.mem_insert]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hval 0, hval 1]; norm_num
  have hz0 : (0 : ZSp 2 2) ∈ ProdZ (n := 2) Y :=
    ⟨zero_mem_unitHypercube 2, Metric.mem_closedBall_self zero_le_one⟩
  have hsaddle : IsSaddlePointOn (unitHypercube 2) Y (lovaszKernel f) (0 : ZSp 2 2).fst
      (0 : ZSp 2 2).snd := fun x hx y _ ↦ by
    change lovaszKernel f 0 y ≤ lovaszKernel f x 0; rw [lovaszKernel_zero_left]
    have hmin : IsMinOn (fun S ↦ f S 0) Set.univ ∅ := fun S _ ↦ by
      dsimp only [f]; simp; split_ifs <;> norm_num
    exact (by dsimp only [f]; simp : f ∅ y ≤ f ∅ 0).trans
      (by rw [lovaszKernel_def]; exact map_le_setFnLovasz_of_isMinOn hmin hx)
  have hbarR0 : ∀ z ∈ ProdZ (n := 2) Y, ‖(0 : ZSp 2 2) - z‖ ≤ 3 := fun z hz ↦ by
    rw [mem_prodSetLp_iff] at hz; refine le_of_sq_le_sq ?_ (by norm_num)
    rw [zero_sub, norm_neg, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hc (i : Fin 2) : (z.fst i) ^ 2 ≤ 1 := by
      have hi := mem_unitHypercube_iff.mp hz.1 i; nlinarith [hi.1, hi.2]
    have hy : ‖z.snd‖ ≤ 1 := by simpa [Y, Metric.mem_closedBall, dist_zero_right] using hz.2
    linarith [hc 0, hc 1, (pow_le_one₀ (norm_nonneg z.snd) hy : ‖z.snd‖ ^ 2 ≤ 1)]
  have hμ_le : μ ≤ 1 / (2 * (2 : ℝ) * Real.sqrt 2) := by
    rw [one_div_le_one_div (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hN : Nat.ceil (4 * (2 * (3 : ℝ) + 1) ^ 2 *
      ((3 : ℝ) ^ 2 + ((2 : ℝ≥0) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 4) ^ 2) / (1 : ℝ) ^ 2 - 1) ≤ N :=
    hN_eq ▸ Nat.ceil_le.mpr (by norm_num)
  refine ⟨2, 2, 2, N, Y, hne, hcomp, hconv, f, 2, 3, h1, h2, μ, 3, 1, 0, 0, ?_⟩
  exact ⟨le_rfl, le_rfl, by omega, hY_comp, hf, by norm_num, hlip, hgreedy, by positivity,
    by positivity, by norm_num [μ], by norm_num, by norm_num, hz0, hz0, hsaddle, hbarR0, hμ_le,
    (le_rfl : h1 ≤ 1 / denom), (rfl : h2 = 3 / denom), hN,
    th_off_backward_restrictedGap hne hcomp hconv hY_comp hf hlip hgreedy (h1 := h1) (h2 := h2)
      (μ := μ) (by positivity) (by positivity) (by norm_num [μ]) (t := 2) (by decide) hz0 hz0
      hsaddle N,
    th_off_central_restrictedGap hne hcomp hconv hY_comp hf hlip hgreedy (h1 := h1) (h2 := h2)
      (μ := μ) (by positivity) (by positivity) (by norm_num [μ]) (t := 2) (by decide) hz0 hz0
      hsaddle N,
    th_off_backward_ergodicAvg_eps_saddle (m := 2) (by decide) hne hcomp hconv hY_comp hf
      (by norm_num) hlip hgreedy (t := 2) (by decide) hz0 hbarR0 (by norm_num) (ε := 1)
      (by norm_num) N (μ := μ) (by norm_num [μ]) hμ_le (h1 := h1) (by positivity)
      (le_rfl : h1 ≤ 1 / denom) (h2 := h2) (rfl : h2 = 3 / denom) hN,
    th_off_central_ergodicAvg_eps_saddle (m := 2) (by decide) hne hcomp hconv hY_comp hf
      (by norm_num) hlip hgreedy (t := 2) (by decide) hz0 hbarR0 (by norm_num) (ε := 1)
      (by norm_num) N (μ := μ) (by norm_num [μ]) hμ_le (h1 := h1) (by positivity)
      (le_rfl : h1 ≤ 1 / denom) (h2 := h2) (rfl : h2 = 3 / denom) hN⟩

end Papers.arxiv_2601_21243
