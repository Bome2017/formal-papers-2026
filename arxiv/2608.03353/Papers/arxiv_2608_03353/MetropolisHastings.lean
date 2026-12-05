module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_03353.AtomDensityMH
public import Papers.arxiv_2608_03353.PositiveDensity

/-!
# Metropolis–Hastings Convergence, Sharpness, and the Jump Chain

This module formalizes the Metropolis–Hastings algorithm on the canonical
`ProbabilityTheory.mhKernel` and `ProbabilityTheory.mhAcceptProb` carriers, its total-variation
convergence and uniqueness under general proposal support conditions as well as everywhere-positive
and symmetric specializations, the punctured Gaussian sharpness counterexample showing hypothesis
`(ii)` cannot be omitted, and the jump chain construction.

## Main declarations

* `Papers.arxiv_2608_03353.mhOffDiagDensity` and
  `Papers.arxiv_2608_03353.mhKernel_apply_measurable`: accepted proposal density built from
  `ProbabilityTheory.mhAcceptProb` and setwise evaluation of `ProbabilityTheory.mhKernel`.
* `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_mhKernel`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_mhKernel_of_forall_pos`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_mhKernel_of_symm`: reversibility,
  invariance, total-variation convergence, and uniqueness for `ProbabilityTheory.mhKernel`.
* `Papers.arxiv_2608_03353.stdNormalDensity`, `Papers.arxiv_2608_03353.puncturedProposal`, and
  `Papers.arxiv_2608_03353.puncturedProposal_sharpness`: sharpness counterexample on `ℝ` where
  `(i)` holds a.e. while `0` is absorbing and convergence fails from `δ 0`.
* `Papers.arxiv_2608_03353.jumpMean`, `Papers.arxiv_2608_03353.jumpTarget`,
  `Papers.arxiv_2608_03353.jumpKernel`, `Papers.arxiv_2608_03353.jumpDensity`, and
  `Papers.arxiv_2608_03353.jumpKernel_properties`: jump chain conditioning on accepted moves.

## Source correspondence

* `\label{cor:mh}` and `\label{thm:mhintro}` — `mhOffDiagDensity`, `mhKernel_apply_measurable`,
  `tendsto_supTVDist_and_unique_mhKernel`, `tendsto_supTVDist_and_unique_mhKernel_of_forall_pos`,
  and `tendsto_supTVDist_and_unique_mhKernel_of_symm` on `ProbabilityTheory.mhKernel` and
  `ProbabilityTheory.mhAcceptProb`.
* `\label{rem:mhsharp}` — `stdNormalDensity`, `puncturedProposal`, `ae_pos_puncturedProposal`,
  and `puncturedProposal_sharpness`.
* `\label{rem:jumpchain}` — `jumpMean`, `jumpTarget`, `jumpKernel`, `jumpDensity`, and
  `jumpKernel_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Metropolis–Hastings Algorithm -/

section MetropolisHastings

section MHDefs

variable {𝓧 : Type*}

/-- Accepted proposal density `κ_MH(x, y) = q x y * α_MH(x, y)`, defined from
`ProbabilityTheory.mhAcceptProb`. -/
noncomputable def mhOffDiagDensity (p : 𝓧 → ℝ≥0) (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) : ℝ≥0 :=
  q x y * (ProbabilityTheory.mhAcceptProb (fun z ↦ (p z : ℝ≥0∞))
    (fun z w ↦ (q z w : ℝ≥0∞)) x y).toNNReal

theorem mhOffDiagDensity_def (p : 𝓧 → ℝ≥0) (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    mhOffDiagDensity p q x y =
      q x y * (ProbabilityTheory.mhAcceptProb (fun z ↦ (p z : ℝ≥0∞))
        (fun z w ↦ (q z w : ℝ≥0∞)) x y).toNNReal := rfl

theorem coe_mhOffDiagDensity (p : 𝓧 → ℝ≥0) (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    (mhOffDiagDensity p q x y : ℝ≥0∞) =
      (q x y : ℝ≥0∞) * ProbabilityTheory.mhAcceptProb (fun z ↦ (p z : ℝ≥0∞))
        (fun z w ↦ (q z w : ℝ≥0∞)) x y := by
  rw [mhOffDiagDensity_def, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (ProbabilityTheory.mhAcceptProb_ne_top _ _ x y)]

theorem mhOffDiagDensity_le_proposal (p : 𝓧 → ℝ≥0) (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    mhOffDiagDensity p q x y ≤ q x y := by
  rw [← ENNReal.coe_le_coe, coe_mhOffDiagDensity]
  exact mul_le_of_le_one_right' (ProbabilityTheory.mhAcceptProb_le_one _ _ x y)

/-- Explicit formula `p x * mhOffDiagDensity p q x y = min (p x * q x y) (p y * q y x)`. -/
theorem mul_mhOffDiagDensity_eq_min (p : 𝓧 → ℝ≥0) (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    p x * mhOffDiagDensity p q x y = min (p x * q x y) (p y * q y x) := by
  apply ENNReal.coe_injective
  rw [ENNReal.coe_mul, coe_mhOffDiagDensity, ← mul_assoc,
    ProbabilityTheory.mul_mhAcceptProb_eq_min (π := fun z ↦ (p z : ℝ≥0∞))
      (q := fun z w ↦ (q z w : ℝ≥0∞)) (θ := x) (θ' := y)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
    ENNReal.coe_min, ENNReal.coe_mul, ENNReal.coe_mul]

/-- Detailed balance holds identically everywhere for `mhOffDiagDensity p q`. -/
theorem mul_mhOffDiagDensity_comm (p : 𝓧 → ℝ≥0) (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    p x * mhOffDiagDensity p q x y = p y * mhOffDiagDensity p q y x := by
  rw [mul_mhOffDiagDensity_eq_min, mul_mhOffDiagDensity_eq_min, min_comm]

theorem mhOffDiagDensity_eq_min_div {p : 𝓧 → ℝ≥0} (hp_pos : ∀ x : 𝓧, 0 < p x)
    (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    mhOffDiagDensity p q x y = min (p x * q x y) (p y * q y x) / p x := by
  rw [← mul_mhOffDiagDensity_eq_min, mul_comm (p x), mul_div_cancel_right₀ _ (hp_pos x).ne']

theorem mhOffDiagDensity_pos_iff {p : 𝓧 → ℝ≥0} (hp_pos : ∀ x : 𝓧, 0 < p x)
    (q : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    0 < mhOffDiagDensity p q x y ↔ 0 < q x y ∧ 0 < q y x := by
  rw [mhOffDiagDensity_eq_min_div hp_pos, div_pos_iff_of_pos_right (hp_pos x)]
  simp only [lt_min_iff, mul_pos_iff_of_pos_left (hp_pos x),
    mul_pos_iff_of_pos_left (hp_pos y)]

end MHDefs

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

@[fun_prop]
theorem measurable_mhOffDiagDensity {p : 𝓧 → ℝ≥0} (hp : Measurable p) {q : 𝓧 → 𝓧 → ℝ≥0}
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (mhOffDiagDensity p q)) :=
  hq.mul (ProbabilityTheory.measurable_uncurry_mhAcceptProb
    hp.coe_nnreal_ennreal (measurable_uncurry_coe_nnreal_ennreal hq)).ennreal_toNNReal

theorem movingProb_mhOffDiagDensity_le_one {lam : Measure 𝓧} {p : 𝓧 → ℝ≥0}
    {q : 𝓧 → 𝓧 → ℝ≥0} (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1) (x : 𝓧) :
    movingProb lam (mhOffDiagDensity p q) x ≤ 1 := by
  calc
    movingProb lam (mhOffDiagDensity p q) x =
        ∫⁻ y, (mhOffDiagDensity p q x y : ℝ≥0∞) ∂lam := rfl
    _ ≤ ∫⁻ y, (q x y : ℝ≥0∞) ∂lam :=
      lintegral_mono fun y ↦ ENNReal.coe_le_coe.mpr (mhOffDiagDensity_le_proposal p q x y)
    _ = 1 := hq_int x

/-- Setwise evaluation of `ProbabilityTheory.mhKernel` in the `atomRefKernel` density-plus-atom
form `∫_A κ_MH(x, y) dλ(y) + (1 - θ(x)) 1_A(x)`. -/
theorem mhKernel_apply_measurable (lam : Measure 𝓧) [SFinite lam] {p : 𝓧 → ℝ≥0}
    (hp : Measurable p) {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1) (x : 𝓧) {A : Set 𝓧}
    (hA : MeasurableSet A) :
    ProbabilityTheory.mhKernel lam (fun z ↦ (p z : ℝ≥0∞)) (fun z w ↦ (q z w : ℝ≥0∞)) x A =
      (∫⁻ y in A, (mhOffDiagDensity p q x y : ℝ≥0∞) ∂lam) +
        ENNReal.ofReal (holdingProb lam (mhOffDiagDensity p q) x) * A.indicator 1 x := by
  let p' : 𝓧 → ℝ≥0∞ := fun z ↦ (p z : ℝ≥0∞)
  let q' : 𝓧 → 𝓧 → ℝ≥0∞ := fun z w ↦ (q z w : ℝ≥0∞)
  have hp' : Measurable p' := hp.coe_nnreal_ennreal
  have hq' : Measurable (Function.uncurry q') := measurable_uncurry_coe_nnreal_ennreal hq
  have hα : Measurable (Function.uncurry (ProbabilityTheory.mhAcceptProb p' q')) :=
    ProbabilityTheory.measurable_uncurry_mhAcceptProb hp' hq'
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam q') :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam hq' hq_int
  rw [ProbabilityTheory.mhKernel_apply lam hp' hq' (fun _ _ ↦ ENNReal.coe_ne_top) x,
    add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' x hA, withDensity_apply _ hA,
    setLIntegral_withDensity_eq_setLIntegral_mul lam hq'.of_uncurry_left hα.of_uncurry_left hA]
  congr 1
  · refine lintegral_congr fun y ↦ ?_
    exact (coe_mhOffDiagDensity p q x y).symm
  · congr 1
    rw [ProbabilityTheory.acceptRejectRejectionProb_eq_one_sub _ hα x
        (ProbabilityTheory.mhAcceptProb_le_one p' q' x),
      ProbabilityTheory.proposalDensityKernel_apply lam hq' x,
      lintegral_withDensity_eq_lintegral_mul lam hq'.of_uncurry_left hα.of_uncurry_left]
    have hint_eq : (∫⁻ y, (q' x * ProbabilityTheory.mhAcceptProb p' q' x) y ∂lam) =
        movingProb lam (mhOffDiagDensity p q) x :=
      lintegral_congr fun y ↦ (coe_mhOffDiagDensity p q x y).symm
    rw [hint_eq, (ennreal_ofReal_holdingProb_eq (movingProb_mhOffDiagDensity_le_one hq_int x)).symm]

/-- **Convergence of the Metropolis–Hastings algorithm**: under `(i)` `0 < q z.1 z.2`
`(lam.prod lam)`-a.e. and `(ii)` `0 < lam {y | 0 < q x y ∧ 0 < q y x}` for every `x`,
`ProbabilityTheory.mhKernel` is reversible with respect to `lam.withDensity p`,
`lam.withDensity p` is its unique invariant probability measure, and
`(ProbabilityTheory.mhKernel ^ n) ∘ₘ μ` converges in total variation to `lam.withDensity p` for
every initial probability measure `μ`. -/
theorem tendsto_supTVDist_and_unique_mhKernel {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1)
    (hi : ∀ᵐ z ∂(lam.prod lam), 0 < q z.1 z.2)
    (hii : ∀ x : 𝓧, 0 < lam {y : 𝓧 | 0 < q x y ∧ 0 < q y x}) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))).IsReversible (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))).Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
            (fun x y ↦ (q x y : ℝ≥0∞))) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
        (fun x y ↦ (q x y : ℝ≥0∞))).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))) :=
    ProbabilityTheory.isMarkovKernel_mhKernel lam hp.coe_nnreal_ennreal
      (measurable_uncurry_coe_nnreal_ennreal hq) hq_int
  have hrev := ProbabilityTheory.isReversible_mhKernel lam hp.coe_nnreal_ennreal
    (measurable_uncurry_coe_nnreal_ennreal hq)
    (fun _ ↦ ENNReal.coe_ne_top) (fun _ _ ↦ ENNReal.coe_ne_top)
  have hκ_meas := measurable_mhOffDiagDensity hp hq
  have hκ_θ : ∀ x : 𝓧, movingProb lam (mhOffDiagDensity p q) x ≤ 1 :=
    movingProb_mhOffDiagDensity_le_one hq_int
  have hκ_pos_i : ∀ x : 𝓧, 0 < movingProb lam (mhOffDiagDensity p q) x := fun x ↦ by
    have hkx : Measurable fun y ↦ (mhOffDiagDensity p q x y : ℝ≥0∞) :=
      (hκ_meas.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
    rw [movingProb_def, lintegral_pos_iff_support hkx]
    have hsupp : Function.support (fun y ↦ (mhOffDiagDensity p q x y : ℝ≥0∞)) =
        {y : 𝓧 | 0 < q x y ∧ 0 < q y x} := by
      ext y
      simp only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero, ← pos_iff_ne_zero,
        mhOffDiagDensity_pos_iff hp_pos q x y, Set.mem_ofPred_eq]
    rw [hsupp]
    exact hii x
  have hκ_ii : ∀ᵐ y ∂lam,
      ∫⁻ x, (mhOffDiagDensity p q x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam =
        movingProb lam (mhOffDiagDensity p q) y * (p y : ℝ≥0∞) := by
    refine ae_lintegral_mul_eq_of_detailed_balance hp hκ_meas ?_
    exact Eventually.of_forall fun z ↦ by
      simpa only [← ENNReal.coe_mul] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
        (mul_mhOffDiagDensity_comm p q z.1 z.2)
  have hκ_iv : ∀ᵐ z ∂(lam.prod lam), 0 < mhOffDiagDensity p q z.1 z.2 := by
    have hi_swap : ∀ᵐ z ∂(lam.prod lam), 0 < q z.2 z.1 := by
      have hswap : (lam.prod lam).map Prod.swap = lam.prod lam := Measure.prod_swap
      have hq_meas : MeasurableSet {z : 𝓧 × 𝓧 | 0 < q z.2 z.1} :=
        measurableSet_lt measurable_const (hq.comp measurable_swap)
      rw [← hswap, ae_map_iff (measurable_swap.aemeasurable) hq_meas]
      exact hi
    filter_upwards [hi, hi_swap] with z hz1 hz2
    exact (mhOffDiagDensity_pos_iff hp_pos q z.1 z.2).mpr ⟨hz1, hz2⟩
  obtain ⟨hprob, hinv, hconv, huniq⟩ :=
    tendsto_supTVDist_and_unique_of_ae_pos_atomRefDensity hp (ae_of_all _ hp_pos) hp_int
      hκ_meas hκ_θ (fun x _ hA ↦ mhKernel_apply_measurable lam hp hq hq_int x hA)
      hκ_pos_i hκ_ii hκ_iv
  exact ⟨hprob, hrev, hinv, hconv, huniq⟩

/-- **Everywhere positive Metropolis–Hastings convergence**: if `q x y > 0` for all `x, y`, then
`ProbabilityTheory.mhKernel` is reversible with respect to `lam.withDensity p`, `lam.withDensity p`
is its unique invariant probability measure, and the chain converges in total variation from every
initial probability measure. -/
theorem tendsto_supTVDist_and_unique_mhKernel_of_forall_pos {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1)
    (hq_pos : ∀ x y : 𝓧, 0 < q x y) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))).IsReversible (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))).Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
            (fun x y ↦ (q x y : ℝ≥0∞))) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
        (fun x y ↦ (q x y : ℝ≥0∞))).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  have hlam_pos : 0 < lam Set.univ := by
    by_contra! h0
    have hlam0 : lam Set.univ = 0 := le_antisymm h0 bot_le
    have hp0 : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 0 := by
      rw [← Measure.restrict_univ (μ := lam), Measure.restrict_eq_zero.mpr hlam0,
        lintegral_zero_measure]
    rw [hp_int] at hp0
    exact one_ne_zero hp0
  have hii : ∀ x : 𝓧, 0 < lam {y : 𝓧 | 0 < q x y ∧ 0 < q y x} := fun x ↦ by
    have heq : {y : 𝓧 | 0 < q x y ∧ 0 < q y x} = Set.univ := by
      ext y; simp [hq_pos x y, hq_pos y x]
    rwa [heq]
  exact tendsto_supTVDist_and_unique_mhKernel hp hp_pos hp_int hq hq_int
    (ae_of_all _ fun z ↦ hq_pos z.1 z.2) hii

/-- **Symmetric proposal Metropolis–Hastings convergence**: if `q x y = q y x` for all `x, y` and
`0 < q z.1 z.2` `(lam.prod lam)`-a.e., then `ProbabilityTheory.mhKernel` is reversible with respect
to `lam.withDensity p`, `lam.withDensity p` is its unique invariant probability measure, and the
chain converges in total variation from every initial probability measure. -/
theorem tendsto_supTVDist_and_unique_mhKernel_of_symm {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x : 𝓧, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {q : 𝓧 → 𝓧 → ℝ≥0} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ x : 𝓧, ∫⁻ y, (q x y : ℝ≥0∞) ∂lam = 1)
    (hq_symm : ∀ x y : 𝓧, q x y = q y x)
    (hi : ∀ᵐ z ∂(lam.prod lam), 0 < q z.1 z.2) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))).IsReversible (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
      (fun x y ↦ (q x y : ℝ≥0∞))).Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
            (fun x y ↦ (q x y : ℝ≥0∞))) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.mhKernel lam (fun x ↦ (p x : ℝ≥0∞))
        (fun x y ↦ (q x y : ℝ≥0∞))).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  have hii : ∀ x : 𝓧, 0 < lam {y : 𝓧 | 0 < q x y ∧ 0 < q y x} := fun x ↦ by
    have heq : {y : 𝓧 | 0 < q x y ∧ 0 < q y x} = Function.support (fun y ↦ (q x y : ℝ≥0∞)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Function.mem_support, ne_eq, ENNReal.coe_eq_zero,
        ← pos_iff_ne_zero, hq_symm y x, and_self]
    have hqx : Measurable fun y ↦ (q x y : ℝ≥0∞) :=
      (hq.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
    rw [heq, ← lintegral_pos_iff_support hqx, hq_int x]
    exact zero_lt_one
  exact tendsto_supTVDist_and_unique_mhKernel hp hp_pos hp_int hq hq_int hi hii

end MetropolisHastings

/-! ### Sharpness Counterexample and the Jump Chain -/

section SharpnessAndJumpChain

/-- The standard normal density `φ(x) = gaussianPDFReal 0 1 x` as an `ℝ≥0`-valued function. -/
noncomputable def stdNormalDensity (x : ℝ) : ℝ≥0 :=
  ⟨gaussianPDFReal 0 1 x, gaussianPDFReal_nonneg 0 1 x⟩

theorem stdNormalDensity_def (x : ℝ) :
    (stdNormalDensity x : ℝ) = gaussianPDFReal 0 1 x := rfl

theorem stdNormalDensity_pos (x : ℝ) : 0 < stdNormalDensity x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

@[fun_prop]
theorem measurable_stdNormalDensity : Measurable stdNormalDensity :=
  (measurable_gaussianPDFReal 0 1).subtype_mk

theorem lintegral_stdNormalDensity : ∫⁻ x : ℝ, (stdNormalDensity x : ℝ≥0∞) = 1 := by
  have h := lintegral_gaussianPDFReal_eq_one 0 (one_ne_zero (α := ℝ≥0))
  refine (lintegral_congr fun x ↦ ?_).trans h
  dsimp [stdNormalDensity]
  rw [ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 x)]
  rfl

/-- Punctured Gaussian random-walk proposal `q(x, y) = φ(y - x) * 1_{y ≠ 0}` on `ℝ`. -/
noncomputable def puncturedProposal (x y : ℝ) : ℝ≥0 :=
  if y = 0 then 0 else stdNormalDensity (y - x)

theorem puncturedProposal_def (x y : ℝ) :
    puncturedProposal x y = if y = 0 then 0 else stdNormalDensity (y - x) := rfl

@[simp]
theorem puncturedProposal_zero_right (x : ℝ) : puncturedProposal x 0 = 0 := by
  simp [puncturedProposal]

theorem puncturedProposal_of_ne_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    puncturedProposal x y = stdNormalDensity (y - x) :=
  ite_eq_right hy

@[fun_prop]
theorem measurable_puncturedProposal : Measurable (Function.uncurry puncturedProposal) :=
  Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
    (measurable_stdNormalDensity.comp (measurable_snd.sub measurable_fst))

theorem lintegral_puncturedProposal (x : ℝ) :
    ∫⁻ y : ℝ, (puncturedProposal x y : ℝ≥0∞) = 1 := by
  have hae : (fun y : ℝ ↦ (puncturedProposal x y : ℝ≥0∞)) =ᵐ[volume]
      fun y : ℝ ↦ (stdNormalDensity (y - x) : ℝ≥0∞) := by
    have hzero : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) := by
      simp [mem_ae_iff]
    filter_upwards [hzero] with y hy
    have hy0 : y ≠ 0 := hy
    rw [puncturedProposal_of_ne_zero x hy0]
  rw [lintegral_congr_ae hae]
  have hsub := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ (stdNormalDensity y : ℝ≥0∞)) x
  exact hsub.trans lintegral_stdNormalDensity

/-- Condition `(i)` of Metropolis–Hastings holds for `puncturedProposal` with respect to
`(volume.prod volume)`. -/
theorem ae_pos_puncturedProposal :
    ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), 0 < puncturedProposal z.1 z.2 := by
  have hnull : (volume.prod volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ)) = 0 := by
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae : {z : ℝ × ℝ | z.2 ≠ 0} ∈ ae (volume.prod volume : Measure (ℝ × ℝ)) := by
    rw [mem_ae_iff]
    convert hnull using 2
    ext z
    simp
  filter_upwards [hae] with z hz
  rw [puncturedProposal_of_ne_zero z.1 hz]
  exact stdNormalDensity_pos _

/-- Sharpness witness for Metropolis–Hastings condition `(ii)`: for `stdNormalDensity` and
`puncturedProposal` on `ℝ`, condition `(i)` holds a.e., yet from `x = 0` every proposal has
`mhOffDiagDensity = 0`, so `movingProb = 0`, `holdingProb = 1`,
`ProbabilityTheory.mhKernel ... 0 = Measure.dirac 0`, `Measure.dirac 0` is a second invariant
probability measure distinct from `volume.withDensity stdNormalDensity`, and the `n`-step
total-variation distance from `dirac 0` stays `1` for all `n`. -/
theorem puncturedProposal_sharpness :
    let π : Measure ℝ := volume.withDensity fun x ↦ (stdNormalDensity x : ℝ≥0∞)
    let T := ProbabilityTheory.mhKernel (volume : Measure ℝ)
      (fun x ↦ (stdNormalDensity x : ℝ≥0∞)) (fun x y ↦ (puncturedProposal x y : ℝ≥0∞))
    IsProbabilityMeasure π ∧
    T.Invariant π ∧
    T.Invariant (Measure.dirac (0 : ℝ)) ∧
    Measure.dirac (0 : ℝ) ≠ π ∧
    (∀ n : ℕ, (T ^ n : Kernel ℝ ℝ) ∘ₘ Measure.dirac (0 : ℝ) = Measure.dirac (0 : ℝ)) ∧
    (∀ n : ℕ, supTVDist (((T ^ n : Kernel ℝ ℝ) ∘ₘ Measure.dirac (0 : ℝ))) π = 1) ∧
    ¬ Tendsto (fun n : ℕ ↦ supTVDist (((T ^ n : Kernel ℝ ℝ) ∘ₘ Measure.dirac (0 : ℝ))) π)
      atTop (𝓝 0) := by
  intro π T
  let _ : IsMarkovKernel T := ProbabilityTheory.isMarkovKernel_mhKernel volume
    measurable_stdNormalDensity.coe_nnreal_ennreal
    (measurable_uncurry_coe_nnreal_ennreal measurable_puncturedProposal) lintegral_puncturedProposal
  have hπ_prob : IsProbabilityMeasure π :=
    isProbabilityMeasure_withDensity lintegral_stdNormalDensity
  have hπ_inv : T.Invariant π := ProbabilityTheory.invariant_mhKernel volume
    measurable_stdNormalDensity.coe_nnreal_ennreal
    (measurable_uncurry_coe_nnreal_ennreal measurable_puncturedProposal)
    (fun _ ↦ ENNReal.coe_ne_top) (fun _ _ ↦ ENNReal.coe_ne_top) lintegral_puncturedProposal
  have hκ0 : ∀ y : ℝ, mhOffDiagDensity stdNormalDensity puncturedProposal 0 y = 0 := fun y ↦ by
    rw [← mul_eq_zero_iff_left (stdNormalDensity_pos 0).ne', mul_mhOffDiagDensity_eq_min,
      puncturedProposal_zero_right, mul_zero]
    simp
  have hr0 : holdingProb volume (mhOffDiagDensity stdNormalDensity puncturedProposal) 0 = 1 := by
    simp [holdingProb_def, hκ0]
  have hT0 : T 0 = Measure.dirac (0 : ℝ) := by
    ext A hA
    rw [mhKernel_apply_measurable volume measurable_stdNormalDensity
      measurable_puncturedProposal lintegral_puncturedProposal 0 hA]
    simp [hκ0, hr0, Measure.dirac_apply' _ hA]
  have hdir_inv : T.Invariant (Measure.dirac (0 : ℝ)) := by
    change T ∘ₘ Measure.dirac (0 : ℝ) = Measure.dirac (0 : ℝ)
    rw [Measure.dirac_bind T.measurable 0, hT0]
  have hdir_pow : ∀ n : ℕ,
      (T ^ n : Kernel ℝ ℝ) ∘ₘ Measure.dirac (0 : ℝ) = Measure.dirac (0 : ℝ) := fun n ↦ by
    rw [hdir_inv.pow_comp n]
  have hne : Measure.dirac (0 : ℝ) ≠ π := fun heq ↦ by
    have h0 : π {0} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, lintegral_zero_measure]
    have h1 : (Measure.dirac (0 : ℝ)) {0} = 1 := by simp
    rw [heq, h0] at h1
    exact zero_ne_one h1
  have htv : ∀ n : ℕ,
      supTVDist (((T ^ n : Kernel ℝ ℝ) ∘ₘ Measure.dirac (0 : ℝ))) π = 1 := fun n ↦ by
    rw [hdir_pow n]
    refine le_antisymm (supTVDist_le_one _ _) ?_
    have h0 : π.real {0} = 0 := by
      simp only [π, Measure.real]
      rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, lintegral_zero_measure, ENNReal.toReal_zero]
    have hge := abs_measureReal_sub_le_supTVDist (Measure.dirac (0 : ℝ)) π
      (measurableSet_singleton 0)
    simpa [Measure.real, h0] using hge
  refine ⟨hπ_prob, hπ_inv, hdir_inv, hne, hdir_pow, htv, fun hc ↦ ?_⟩
  simp_rw [htv] at hc
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hc)

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Mean moving probability `θ̄ = ∫⁻ x, movingProb π k x ∂π` for the jump-chain reweighting. -/
noncomputable def jumpMean (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) : ℝ≥0 :=
  (∫⁻ x, movingProb π k x ∂π).toNNReal

theorem jumpMean_def (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) :
    jumpMean π k = (∫⁻ x, movingProb π k x ∂π).toNNReal := rfl

private theorem jumpMean_pos_of_hasAtomPlusDensityWith {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    [IsProbabilityMeasure π] {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k) :
    0 < jumpMean π k ∧ ((jumpMean π k : ℝ≥0∞) = ∫⁻ x, movingProb π k x ∂π) ∧
      jumpMean π k ≤ 1 := by
  have hθ_meas : Measurable (movingProb π k) := measurable_movingProb hM.measurable
  have hle : ∫⁻ x, movingProb π k x ∂π ≤ 1 := by
    calc
      ∫⁻ x, movingProb π k x ∂π ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂π :=
        lintegral_mono hM.movingProb_le_one
      _ = 1 := by simp
  have hne_top : ∫⁻ x, movingProb π k x ∂π ≠ ⊤ := (hle.trans_lt ENNReal.one_lt_top).ne
  have hpos_int : 0 < ∫⁻ x, movingProb π k x ∂π := by
    rw [lintegral_pos_iff_support hθ_meas]
    have hsupp : Function.support (movingProb π k) = Set.univ := by
      ext x
      simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
      exact (hM.movingProb_pos x).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  refine ⟨ENNReal.toNNReal_pos hpos_int.ne' hne_top, ENNReal.coe_toNNReal hne_top, ?_⟩
  rw [← ENNReal.coe_le_coe, jumpMean_def, ENNReal.coe_toNNReal hne_top, ENNReal.coe_one]
  exact hle

/-- Reweighted target law `π̃(A) = θ̄⁻¹ ∫_A θ(x) dπ(x)` of the jump chain. -/
noncomputable def jumpTarget (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) : Measure 𝓧 :=
  ((jumpMean π k : ℝ≥0∞)⁻¹) • π.withDensity (movingProb π k)

theorem jumpTarget_def (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) :
    jumpTarget π k = ((jumpMean π k : ℝ≥0∞)⁻¹) • π.withDensity (movingProb π k) := rfl

theorem jumpTarget_apply (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) {A : Set 𝓧} (hA : MeasurableSet A) :
    jumpTarget π k A = ((jumpMean π k : ℝ≥0∞)⁻¹) * ∫⁻ x in A, movingProb π k x ∂π := by
  rw [jumpTarget_def, smul_apply, smul_eq_mul, withDensity_apply _ hA]

/-- The jump kernel `T̃(A | x) = θ(x)⁻¹ ∫_A k(x, y) dπ(y)` conditioning on a move being made. -/
noncomputable def jumpKernel (π : Measure 𝓧) [SFinite π] (k : 𝓧 → 𝓧 → ℝ≥0)
    (hk : Measurable (Function.uncurry k)) : Kernel 𝓧 𝓧 where
  toFun x := (movingProb π k x)⁻¹ • π.withDensity (fun y ↦ (k x y : ℝ≥0∞))
  measurable' := by
    rw [Measure.measurable_measure]
    intro A hA
    simp only [smul_apply, smul_eq_mul, withDensity_apply _ hA]
    exact (measurable_movingProb hk).inv.mul (hk.coe_nnreal_ennreal.lintegral_prod_right)

theorem jumpKernel_def (π : Measure 𝓧) [SFinite π] (k : 𝓧 → 𝓧 → ℝ≥0)
    (hk : Measurable (Function.uncurry k)) (x : 𝓧) :
    jumpKernel π k hk x =
      (movingProb π k x)⁻¹ • π.withDensity (fun y ↦ (k x y : ℝ≥0∞)) := rfl

theorem jumpKernel_apply_measurable (π : Measure 𝓧) [SFinite π] (k : 𝓧 → 𝓧 → ℝ≥0)
    (hk : Measurable (Function.uncurry k)) (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    jumpKernel π k hk x A = (movingProb π k x)⁻¹ * ∫⁻ y in A, (k x y : ℝ≥0∞) ∂π := by
  rw [jumpKernel_def, smul_apply, smul_eq_mul, withDensity_apply _ hA]

theorem isProbabilityMeasure_jumpTarget {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    [IsProbabilityMeasure π] {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k) :
    IsProbabilityMeasure (jumpTarget π k) := by
  obtain ⟨hpos, hcoe, _⟩ := jumpMean_pos_of_hasAtomPlusDensityWith hM
  refine ⟨?_⟩
  rw [jumpTarget_apply π k MeasurableSet.univ, Measure.restrict_univ, ← hcoe]
  exact ENNReal.inv_mul_cancel (ENNReal.coe_pos.mpr hpos).ne' ENNReal.coe_ne_top

theorem isMarkovKernel_jumpKernel {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} [IsProbabilityMeasure π]
    {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k) :
    IsMarkovKernel (jumpKernel π k hM.measurable) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [jumpKernel_apply_measurable π k hM.measurable x MeasurableSet.univ, Measure.restrict_univ]
  have hpos : movingProb π k x ≠ 0 := (hM.movingProb_pos x).ne'
  have htop : movingProb π k x ≠ ⊤ := ((hM.movingProb_le_one x).trans_lt ENNReal.one_lt_top).ne
  exact ENNReal.inv_mul_cancel hpos htop

/-- The jump kernel density `t̃(x, y) = θ̄ * k(x, y) / (θ(x) * θ(y))` with respect to
`jumpTarget π k`. -/
noncomputable def jumpDensity (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) : ℝ≥0 :=
  jumpMean π k * k x y / ((movingProb π k x).toNNReal * (movingProb π k y).toNNReal)

theorem jumpDensity_def (π : Measure 𝓧) (k : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    jumpDensity π k x y =
      jumpMean π k * k x y / ((movingProb π k x).toNNReal * (movingProb π k y).toNNReal) := rfl

@[fun_prop]
theorem measurable_jumpDensity {π : Measure 𝓧} [SFinite π] {k : 𝓧 → 𝓧 → ℝ≥0}
    (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (jumpDensity π k)) := by
  have hθ_nn : Measurable fun x ↦ (movingProb π k x).toNNReal :=
    (measurable_movingProb hk).ennreal_toNNReal
  exact measurable_nnreal_div (measurable_const.mul hk)
    ((hθ_nn.comp measurable_fst).mul (hθ_nn.comp measurable_snd))

/-- Reversibility, invariance, equivalence `π̃ ~ π`, `HasAEPositiveDensity`, and TV convergence of
the jump kernel `(jumpKernel, jumpTarget)` under `(M)` and symmetry of `k`. -/
theorem jumpKernel_properties {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} [IsProbabilityMeasure π]
    {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k)
    (hsymm : ∀ x y : 𝓧, k x y = k y x) :
    IsProbabilityMeasure (jumpTarget π k) ∧
    IsMarkovKernel (jumpKernel π k hM.measurable) ∧
    (jumpKernel π k hM.measurable).IsReversible (jumpTarget π k) ∧
    (jumpKernel π k hM.measurable).Invariant (jumpTarget π k) ∧
    jumpTarget π k ≪ π ∧
    π ≪ jumpTarget π k ∧
    HasAEPositiveDensity (jumpKernel π k hM.measurable) (jumpTarget π k) ∧
    (∀ ν : Measure 𝓧, IsProbabilityMeasure ν →
      Tendsto (fun n : ℕ ↦
        supTVDist (((jumpKernel π k hM.measurable) ^ n : Kernel 𝓧 𝓧) ∘ₘ ν)
          (jumpTarget π k)) atTop (𝓝 0)) := by
  let _ : IsProbabilityMeasure (jumpTarget π k) := isProbabilityMeasure_jumpTarget hM
  let _ : IsMarkovKernel (jumpKernel π k hM.measurable) := isMarkovKernel_jumpKernel hM
  obtain ⟨hmean_pos, _, _⟩ := jumpMean_pos_of_hasAtomPlusDensityWith hM
  have hk_enn : Measurable fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞) :=
    hM.measurable.coe_nnreal_ennreal
  have hθ_meas : Measurable (movingProb π k) := measurable_movingProb hM.measurable
  have hθ_ne_zero : ∀ x : 𝓧, movingProb π k x ≠ 0 := fun x ↦ (hM.movingProb_pos x).ne'
  have hθ_ne_top : ∀ x : 𝓧, movingProb π k x ≠ ⊤ := fun x ↦
    ((hM.movingProb_le_one x).trans_lt ENNReal.one_lt_top).ne
  have hθ_nn_pos : ∀ x : 𝓧, 0 < (movingProb π k x).toNNReal := fun x ↦
    ENNReal.toNNReal_pos (hθ_ne_zero x) (hθ_ne_top x)
  have hθ_coe : ∀ x : 𝓧, ((movingProb π k x).toNNReal : ℝ≥0∞) = movingProb π k x := fun x ↦
    ENNReal.coe_toNNReal (hθ_ne_top x)
  have hrev : (jumpKernel π k hM.measurable).IsReversible (jumpTarget π k) := by
    intro A B hA hB
    have hinner : ∀ (S U : Set 𝓧), MeasurableSet S → MeasurableSet U →
        ∫⁻ x in S, jumpKernel π k hM.measurable x U ∂(jumpTarget π k) =
          (jumpMean π k : ℝ≥0∞)⁻¹ * ∫⁻ q in S ×ˢ U, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) := by
      intro S U hS hU
      have hmeas_int : Measurable fun x ↦ (movingProb π k x)⁻¹ * ∫⁻ y in U, (k x y : ℝ≥0∞) ∂π :=
        hθ_meas.inv.mul hk_enn.lintegral_prod_right
      calc
        ∫⁻ x in S, jumpKernel π k hM.measurable x U ∂(jumpTarget π k) =
            (jumpMean π k : ℝ≥0∞)⁻¹ *
              ∫⁻ x in S, jumpKernel π k hM.measurable x U ∂(π.withDensity (movingProb π k)) := by
          rw [jumpTarget_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
        _ = (jumpMean π k : ℝ≥0∞)⁻¹ *
              ∫⁻ x in S, movingProb π k x *
                ((movingProb π k x)⁻¹ * ∫⁻ y in U, (k x y : ℝ≥0∞) ∂π) ∂π := by
          congr 1
          have heq_f : (fun x ↦ jumpKernel π k hM.measurable x U) =
              fun x ↦ (movingProb π k x)⁻¹ * ∫⁻ y in U, (k x y : ℝ≥0∞) ∂π := by
            ext x; exact jumpKernel_apply_measurable π k hM.measurable x hU
          rw [heq_f, setLIntegral_withDensity_eq_setLIntegral_mul _ hθ_meas hmeas_int hS]
          rfl
        _ = (jumpMean π k : ℝ≥0∞)⁻¹ *
              ∫⁻ x in S, (∫⁻ y in U, (k x y : ℝ≥0∞) ∂π) ∂π := by
          congr 1
          refine setLIntegral_congr_fun hS fun x _ ↦ ?_
          rw [← mul_assoc, ENNReal.mul_inv_cancel (hθ_ne_zero x) (hθ_ne_top x), one_mul]
        _ = (jumpMean π k : ℝ≥0∞)⁻¹ *
              ∫⁻ q in S ×ˢ U, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) := by
          congr 1
          exact (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞))
            hk_enn.aemeasurable).symm
    have hswap_int : ∫⁻ q in A ×ˢ B, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) =
        ∫⁻ q in B ×ˢ A, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) := by
      have hk_swap_enn : Measurable fun q : 𝓧 × 𝓧 ↦ (k q.2 q.1 : ℝ≥0∞) :=
        (hM.measurable.comp measurable_swap).coe_nnreal_ennreal
      calc
        ∫⁻ q in A ×ˢ B, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) =
            ∫⁻ q in A ×ˢ B, (k q.2 q.1 : ℝ≥0∞) ∂(π.prod π) :=
          setLIntegral_congr_fun (hA.prod hB) fun q _ ↦
            congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hsymm q.1 q.2)
        _ = ∫⁻ y in B, (∫⁻ x in A, (k y x : ℝ≥0∞) ∂π) ∂π :=
          setLIntegral_prod_symm (fun q : 𝓧 × 𝓧 ↦ (k q.2 q.1 : ℝ≥0∞)) hk_swap_enn.aemeasurable
        _ = ∫⁻ q in B ×ˢ A, (k q.1 q.2 : ℝ≥0∞) ∂(π.prod π) :=
          (setLIntegral_prod (fun q : 𝓧 × 𝓧 ↦ (k q.1 q.2 : ℝ≥0∞)) hk_enn.aemeasurable).symm
    rw [hinner A B hA hB, hinner B A hB hA, hswap_int]
  have hinv : (jumpKernel π k hM.measurable).Invariant (jumpTarget π k) := hrev.invariant
  have hac1 : jumpTarget π k ≪ π :=
    (withDensity_absolutelyContinuous π (movingProb π k)).smul_left _
  have hac2 : π ≪ jumpTarget π k := by
    have h1 : π ≪ π.withDensity (movingProb π k) :=
      withDensity_absolutelyContinuous' hθ_meas.aemeasurable (ae_of_all _ hθ_ne_zero)
    exact h1.smul_right (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
  have hker_dens : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      jumpKernel π k hM.measurable x A =
        ∫⁻ y in A, (jumpDensity π k x y : ℝ≥0∞) ∂(jumpTarget π k) :=
    fun x A hA ↦ by
      rw [jumpKernel_apply_measurable π k hM.measurable x hA,
        jumpTarget_def, setLIntegral_smul_measure]
      have hdx : Measurable fun y ↦ (jumpDensity π k x y : ℝ≥0∞) :=
        ((measurable_jumpDensity hM.measurable).comp
          (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hθ_meas hdx hA]
      have hmain : (movingProb π k x)⁻¹ * ∫⁻ y in A, (k x y : ℝ≥0∞) ∂π =
          (jumpMean π k : ℝ≥0∞)⁻¹ *
            ∫⁻ y in A, (movingProb π k * fun y ↦ (jumpDensity π k x y : ℝ≥0∞)) y ∂π := by
        calc
          (movingProb π k x)⁻¹ * ∫⁻ y in A, (k x y : ℝ≥0∞) ∂π =
              (jumpMean π k : ℝ≥0∞)⁻¹ * ((jumpMean π k : ℝ≥0∞) *
                ((movingProb π k x)⁻¹ * ∫⁻ y in A, (k x y : ℝ≥0∞) ∂π)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_pos.mpr hmean_pos).ne'
              ENNReal.coe_ne_top, one_mul]
          _ = (jumpMean π k : ℝ≥0∞)⁻¹ *
                ∫⁻ y in A, (jumpMean π k : ℝ≥0∞) *
                  ((movingProb π k x)⁻¹ * (k x y : ℝ≥0∞)) ∂π := by
            congr 1
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
            congr 1
            exact (lintegral_const_mul' _ _
              (ENNReal.inv_ne_top.mpr (hθ_ne_zero x))).symm
          _ = (jumpMean π k : ℝ≥0∞)⁻¹ *
                ∫⁻ y in A, (movingProb π k * fun y ↦ (jumpDensity π k x y : ℝ≥0∞)) y ∂π := by
            congr 1
            refine setLIntegral_congr_fun hA fun y _ ↦ ?_
            simp only [Pi.mul_apply, jumpDensity_def]
            rw [ENNReal.coe_div ((mul_pos (hθ_nn_pos x) (hθ_nn_pos y)).ne'),
              ENNReal.coe_mul, ENNReal.coe_mul, hθ_coe x, hθ_coe y, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (hθ_ne_zero x)) (Or.inl (hθ_ne_top x)),
              ← mul_assoc (movingProb π k y) ((movingProb π k x)⁻¹ * (movingProb π k y)⁻¹) _,
              mul_left_comm (movingProb π k y) (movingProb π k x)⁻¹ (movingProb π k y)⁻¹,
              ENNReal.mul_inv_cancel (hθ_ne_zero y) (hθ_ne_top y), mul_one]
            ring
      exact hmain
  have hD_ae_pos : ∀ᵐ q ∂((jumpTarget π k).prod (jumpTarget π k)),
      0 < jumpDensity π k q.1 q.2 := by
    have hprod_ac : (jumpTarget π k).prod (jumpTarget π k) ≪ π.prod π := hac1.prod hac1
    filter_upwards [hprod_ac.ae_le hM.ae_pos] with q hq
    rw [jumpDensity_def, div_pos_iff_of_pos_right (mul_pos (hθ_nn_pos q.1) (hθ_nn_pos q.2))]
    exact mul_pos hmean_pos hq
  have hD : HasAEPositiveDensity (jumpKernel π k hM.measurable) (jumpTarget π k) :=
    ⟨jumpDensity π k, measurable_jumpDensity hM.measurable, hD_ae_pos,
      fun x _ hA ↦ hker_dens x _ hA⟩
  have hconv := (tendsto_supTVDist_and_unique_of_hasAEPositiveDensity hinv hD).1
  exact ⟨inferInstance, inferInstance, hrev, hinv, hac1, hac2, hD, hconv⟩

end SharpnessAndJumpChain

end Papers.arxiv_2608_03353
