module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Spencer Hill, "Singular
   Relative Entropy Coding with Bits-Back Rejection Sampling", arXiv:2604.06055 (v1),
   https://arxiv.org/abs/2604.06055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_06055.BitsBackCoding
public import Papers.arxiv_2604_06055.Defs
public import Papers.arxiv_2604_06055.RejectionSampling
public import Papers.arxiv_2604_06055.SingularChannel

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic Quantizer Entropy (Lemma 2) and Improved PFR Coding (Appendix B)

This module formalizes two independent results from Gergely Flamich and Spencer Hill,
*Singular Relative Entropy Coding with Bits-Back Rejection Sampling* (`arXiv:2604.06055v1`),
directly on genuine `MeasureTheory.Measure`, `iidProductJoint`, and `PMF` carriers under
standard Lean axioms:

1. **Section III-A, Lemma 2 (`iidQuantizedFoldIdx`, `lemma_gamma_asymp_entropy`,
   `lemma_gamma_asymp_entropy_pmf`)**:
   For $n$ i.i.d. copies $(X^n, Y^n) \sim \rho^{\otimes n}$ with finite second moment of the
   log-density ratio, the discrete Shannon entropy of the $\Delta$-quantized log-density ratio
   satisfies $H_2(\Gamma_n) \le \frac{1}{2} \log_2 n + C$, proved from scratch via product
   Radon–Nikodym factorization, variance additivity (`ProbabilityTheory.variance_sum_pi`),
   Cauchy–Schwarz, signed-integer folding, and geometric maximum entropy.
2. **Appendix B (Improved Poisson Functional Representation coding scheme)**:
   Genuine measure-theoretic proofs of the Appendix B pointwise and expectation cross-entropy
   bounds directly on $\rho : \mathrm{Measure}\ (X \times Y)$, eliminating external mean-ratio
   assumptions, together with the asymptotic $1/2$-logarithmic redundancy bounds on
   `iidProductJoint n ρ` (`pfr_asymptotic_half_log_redundancy`,
   `pfr_asymptotic_half_log_redundancy_of_twoPart`) and the fully constructive end-to-end
   two-part theorem `pfr_twoPart_explicit_half_log_redundancy` combining prefix-free Stage-1
   `dyadicGolombCode` coding of `iidQuantizedFoldIdx` with Stage-2 `geometricMeasure` ideal
   cross-entropy coding without abstract rate parameters.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2604_06055

/-! ### Part 1: Product Radon–Nikodym Identity and Genuine Lemma 2 -/

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩

private lemma iidProductJoint_isProb (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (iidProductJoint n ρ) := by
  rw [iidProductJoint_def]; exact isProb_map (piSplitEquiv n X Y).measurable

private lemma memLp_finset_sum_aux {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma piSplitEquiv_apply_def (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : Fin n → X × Y) : piSplitEquiv n X Y f = (fun i ↦ (f i).1, fun i ↦ (f i).2) := rfl

private lemma measurePreserving_iid_coord (n : ℕ) {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → X) × (Fin n → Y) ↦ (p.1 i, p.2 i))
      (iidProductJoint n ρ) ρ := by
  have hmp_split : MeasurePreserving (piSplitEquiv n X Y)
      (Measure.pi fun _ : Fin n ↦ ρ) (iidProductJoint n ρ) :=
    ⟨(piSplitEquiv n X Y).measurable, rfl⟩
  have h1 : (fun p : (Fin n → X) × (Fin n → Y) ↦ (p.1 i, p.2 i)) =
      (Function.eval i) ∘ (piSplitEquiv n X Y).symm := by ext p <;> rfl
  rw [h1]
  exact (measurePreserving_eval (fun _ : Fin n ↦ ρ) i).comp hmp_split.symm

private def piFiniteSpanningAux {α : Type*} [MeasurableSpace α] (n : ℕ) (ρ : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (ρ i)] : (Measure.pi ρ).FiniteSpanningSetsIn
      (Set.univ.pi '' Set.univ.pi fun _ : Fin n ↦ {s : Set α | MeasurableSet s}) :=
  ⟨fun _ ↦ univ, fun _ ↦ ⟨fun _ ↦ univ, fun _ _ ↦ .univ, by simp⟩,
    fun _ ↦ measure_lt_top _ _, Set.iUnion_const _⟩

private lemma pi_prod_map_piSplitEquiv_aux (n : ℕ) {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin n → Measure X) (ν : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi fun i ↦ (μ i).prod (ν i)).map (piSplitEquiv n X Y) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  symm
  refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi
    isPiSystem_pi (piFiniteSpanningAux n μ) (piFiniteSpanningAux n ν)
    fun _ ⟨s, _, hs⟩ _ ⟨t, _, ht⟩ ↦ ?_
  subst hs; subst ht
  have hpre : piSplitEquiv n X Y ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi fun i ↦ s i ×ˢ t i := by
    ext f; simp [piSplitEquiv_apply_def, Set.mem_pi, forall_and]
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp_rw [Measure.prod_prod, Finset.prod_mul_distrib]

private lemma lintegral_pi_fin_prod {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) (ν : Fin n → Measure α) [∀ i, SigmaFinite (ν i)] (g : Fin n → α → ℝ≥0∞),
      (∀ i, Measurable (g i)) →
      (∫⁻ f : Fin n → α, ∏ i : Fin n, g i (f i) ∂Measure.pi ν) =
        ∏ i : Fin n, ∫⁻ x : α, g i x ∂ν i
  | 0, ν, _, g, _ => by simp
  | n + 1, ν, _, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) (0 : Fin (n + 1))
    have hmp := measurePreserving_piFinSuccAbove ν (0 : Fin (n + 1))
    let G : α × (Fin n → α) → ℝ≥0∞ := fun p ↦ g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)
    have hprod_eq : (fun f : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), g i (f i)) = fun f ↦ G (e f) := by
      ext f
      simp [G, e, Fin.prod_univ_succ, Fin.tail]
    rw [hprod_eq, hmp.lintegral_comp_emb e.measurableEmbedding G]
    dsimp only [G]
    rw [lintegral_prod_mul (f := g 0) (g := fun x : Fin n → α ↦ ∏ j : Fin n, g j.succ (x j))
      (hg 0).aemeasurable
      (Finset.measurable_prod _ fun j _ ↦ (hg j.succ).comp (measurable_pi_apply j)).aemeasurable]
    simp only [Fin.succAbove_zero]
    rw [lintegral_pi_fin_prod n (fun j ↦ ν j.succ) (fun j ↦ g j.succ) (fun j ↦ hg j.succ)]
    rw [Fin.prod_univ_succ]

private lemma pi_withDensity_prod {α : Type*} [MeasurableSpace α] (n : ℕ)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : μ ≪ ν) :
    Measure.pi (fun _ : Fin n ↦ μ) =
      (Measure.pi fun _ : Fin n ↦ ν).withDensity (fun f ↦ ∏ i : Fin n, μ.rnDeriv ν (f i)) := by
  refine (Measure.pi_eq fun s hs ↦ ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun f : Fin n → α ↦ ∏ i : Fin n, μ.rnDeriv ν (f i)) =
      fun f ↦ ∏ i : Fin n, (s i).indicator (μ.rnDeriv ν) (f i) := by
    ext f
    by_cases hf : f ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hf]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hf i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hf]
      simp only [Set.mem_univ_pi, not_forall] at hf
      obtain ⟨j, hj⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  rw [hind, lintegral_pi_fin_prod n (fun _ ↦ ν) (fun i ↦ (s i).indicator (μ.rnDeriv ν))
    (fun i ↦ (μ.measurable_rnDeriv ν).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i),
    Measure.withDensity_rnDeriv_eq μ ν hAC]

private lemma map_withDensity_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (e : A ≃ᵐ B) {F : B → ℝ≥0∞} (hF : Measurable F) :
    (ν.withDensity (F ∘ e)).map e = (ν.map e).withDensity F := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs hF e.measurable]
  rfl

private lemma iidProductJoint_eq_withDensity (n : ℕ) {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    iidProductJoint n ρ =
      ((iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd).withDensity
        (fun p ↦ ∏ i : Fin n, ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i)) := by
  let r := ρ.rnDeriv (ρ.fst.prod ρ.snd)
  let F : (Fin n → X) × (Fin n → Y) → ℝ≥0∞ := fun p ↦ ∏ i : Fin n, r (p.1 i, p.2 i)
  have hF_meas : Measurable F := Finset.measurable_prod _ fun i _ ↦
    (ρ.measurable_rnDeriv _).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hF_comp : F ∘ piSplitEquiv n X Y = fun f ↦ ∏ i : Fin n, r (f i) := by ext f; rfl
  have h1 : iidProductJoint n ρ =
      ((Measure.pi fun _ : Fin n ↦ ρ.fst).prod
        (Measure.pi fun _ : Fin n ↦ ρ.snd)).withDensity F := by
    rw [iidProductJoint_def, pi_withDensity_prod n ρ (ρ.fst.prod ρ.snd) hAC, ← hF_comp,
      map_withDensity_measurableEquiv _ (piSplitEquiv n X Y) hF_meas,
      pi_prod_map_piSplitEquiv_aux n (fun _ ↦ ρ.fst) (fun _ ↦ ρ.snd)]
  rw [fst_iidProductJoint, snd_iidProductJoint]
  exact h1

/-- Product Radon–Nikodym factorization for the $n$-fold i.i.d. joint measure `iidProductJoint n ρ`:
absolute continuity with respect to the product of marginals and a.e. factorization of the
Radon–Nikodym derivative into the product of coordinate derivatives. -/
theorem iidProductJoint_rnDeriv_ae (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    iidProductJoint n ρ ≪ (iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd ∧
      (iidProductJoint n ρ).rnDeriv
          ((iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd) =ᵐ[iidProductJoint n ρ]
        fun p ↦ ∏ i : Fin n, ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i) := by
  have _ : IsProbabilityMeasure (iidProductJoint n ρ) := iidProductJoint_isProb n ρ
  let νn := (iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd
  let F : (Fin n → X) × (Fin n → Y) → ℝ≥0∞ :=
    fun p ↦ ∏ i : Fin n, ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i)
  have hF_meas : Measurable F := Finset.measurable_prod _ fun i _ ↦
    (ρ.measurable_rnDeriv _).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hwd : iidProductJoint n ρ = νn.withDensity F := iidProductJoint_eq_withDensity n ρ hAC
  have hAC_n : iidProductJoint n ρ ≪ νn := hwd ▸ withDensity_absolutelyContinuous νn F
  have h_ae_ν : (iidProductJoint n ρ).rnDeriv νn =ᵐ[νn] F := by
    rw [hwd]
    exact Measure.rnDeriv_withDensity νn hF_meas
  exact ⟨hAC_n, hAC_n.ae_eq h_ae_ν⟩

private lemma rnDeriv_toReal_pos_ae {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hAC : μ ≪ ν) :
    ∀ᵐ x ∂μ, 0 < (μ.rnDeriv ν x).toReal := by
  filter_upwards [Measure.rnDeriv_pos hAC, hAC.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hpos hlt
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma iidProductJoint_binaryLog_rnDeriv_ae (n : ℕ) {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    (fun p ↦ binaryLog ((iidProductJoint n ρ).rnDeriv
        ((iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd) p).toReal)
      =ᵐ[iidProductJoint n ρ]
      fun p ↦ ∑ i : Fin n, binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i)).toReal := by
  have hρ_ae : ∀ᵐ q ∂ρ,
      ρ.rnDeriv (ρ.fst.prod ρ.snd) q ≠ 0 ∧ ρ.rnDeriv (ρ.fst.prod ρ.snd) q ≠ ∞ := by
    filter_upwards [Measure.rnDeriv_pos hAC,
      hAC.ae_le (Measure.rnDeriv_lt_top ρ (ρ.fst.prod ρ.snd))] with q hpos hlt
    exact ⟨hpos.ne', hlt.ne⟩
  have hall : ∀ᵐ p ∂iidProductJoint n ρ, ∀ i : Fin n,
      ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i) ≠ 0 ∧
        ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i) ≠ ∞ :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_iid_coord n ρ i).quasiMeasurePreserving.ae hρ_ae
  filter_upwards [(iidProductJoint_rnDeriv_ae n ρ hAC).2, hall] with p hp hfin
  rw [hp, ENNReal.toReal_prod]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i)).toReal ≠ 0 := fun i _ ↦
    (ENNReal.toReal_pos (hfin i).1 (hfin i).2).ne'
  rw [binaryLog_eq_log_div_log_two, Real.log_prod hne, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ (binaryLog_eq_log_div_log_two _).symm

/-- The $\Delta$-quantized log-density ratio
$\Gamma_n = Q_\Delta(\log_2 \frac{dP_{Y^n|X^n}}{dP_Y^n})$ on `iidProductJoint n ρ`. -/
def iidQuantizedLogRatio (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (Δ : ℝ) (p : (Fin n → X) × (Fin n → Y)) : ℝ :=
  deltaQuantizer Δ
    (binaryLog ((iidProductJoint n ρ).rnDeriv
      ((iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd) p).toReal)

/-- Definitional unfolding of `iidQuantizedLogRatio`. -/
lemma iidQuantizedLogRatio_def (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (Δ : ℝ) (p : (Fin n → X) × (Fin n → Y)) :
    iidQuantizedLogRatio n ρ Δ p =
      deltaQuantizer Δ
        (binaryLog ((iidProductJoint n ρ).rnDeriv
          ((iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd) p).toReal) := by
  rfl

/-- Bijection folding $\mathbb{Z}$ onto $\mathbb{N}$ via $z \ge 0 \mapsto 2 z$ and
$z < 0 \mapsto 2 (-z) - 1$. -/
def intFoldNat : ℤ ≃ ℕ where
  toFun z := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1
  invFun k := if k % 2 = 0 then (k / 2 : ℤ) else -((k / 2 + 1 : ℕ) : ℤ)
  left_inv z := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
      have hmod : (2 * z.toNat) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]; omega
    · simp only [hz, ↓reduceIte]
      have hmod : (2 * (-z).toNat - 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]; omega
  right_inv k := by
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      have hnn : (0 : ℤ) ≤ (k / 2 : ℤ) := by omega
      simp only [hnn, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]
      have hneg : ¬ (0 : ℤ) ≤ -((k / 2 + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte]; omega

/-- Explicit formula for `intFoldNat` on nonnegative integers. -/
@[simp]
lemma intFoldNat_of_nonneg {z : ℤ} (hz : 0 ≤ z) : intFoldNat z = 2 * z.toNat := by
  change (if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1) = 2 * z.toNat
  simp [hz]

/-- Explicit formula for `intFoldNat` on negative integers. -/
@[simp]
lemma intFoldNat_of_neg {z : ℤ} (hz : z < 0) : intFoldNat z = 2 * (-z).toNat - 1 := by
  change (if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1) = 2 * (-z).toNat - 1
  simp [not_le.mpr hz]

/-- Linear growth bound `(intFoldNat z : ℝ) ≤ 2 * |(z : ℝ)|`. -/
theorem intFoldNat_coe_le (z : ℤ) : (intFoldNat z : ℝ) ≤ 2 * |(z : ℝ)| := by
  by_cases hz : 0 ≤ z
  · rw [intFoldNat_of_nonneg hz]
    have hzn : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    have hzr : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [Nat.cast_mul, Nat.cast_ofNat, hzn, abs_of_nonneg hzr]
  · have hlt : z < 0 := not_le.mp hz
    rw [intFoldNat_of_neg hlt]
    have hsub : ((2 * (-z).toNat - 1 : ℕ) : ℝ) = 2 * ((-z).toNat : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * (-z).toNat), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hzn : ((-z).toNat : ℝ) = -(z : ℝ) := by
      have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hzr : (z : ℝ) < 0 := by exact_mod_cast hlt
    rw [hsub, hzn, abs_of_neg hzr]; linarith

/-- Centered nonnegative integer index of the $\Delta$-quantized log-density ratio $\Gamma_n$ on
`iidProductJoint n ρ`, folding $\lfloor S_n / \Delta \rfloor - \lfloor n \mu / \Delta \rfloor$
onto $\mathbb{N}$ via `intFoldNat`. -/
def iidQuantizedFoldIdx (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (Δ : ℝ) (p : (Fin n → X) × (Fin n → Y)) : ℕ :=
  let μ := ∫ q, binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) q).toReal ∂ρ
  let Pn := iidProductJoint n ρ
  let Sn := binaryLog (Pn.rnDeriv (Pn.fst.prod Pn.snd) p).toReal
  intFoldNat (⌊Sn / Δ⌋ - ⌊((n : ℝ) * μ) / Δ⌋)

/-- Definitional unfolding of `iidQuantizedFoldIdx`. -/
lemma iidQuantizedFoldIdx_def (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (Δ : ℝ) (p : (Fin n → X) × (Fin n → Y)) :
    iidQuantizedFoldIdx n ρ Δ p =
      intFoldNat
        (⌊binaryLog ((iidProductJoint n ρ).rnDeriv
            ((iidProductJoint n ρ).fst.prod (iidProductJoint n ρ).snd) p).toReal / Δ⌋ -
          ⌊((n : ℝ) * ∫ q, binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) q).toReal ∂ρ) / Δ⌋) := by
  rfl

private lemma toReal_tsum_ofReal_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    (∑' k : ℕ, ENNReal.ofReal (f k)).toReal = ∑' k : ℕ, f k := by
  by_cases hsum : Summable f
  · rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  · rw [tsum_eq_zero_of_not_summable hsum]
    have htop : (∑' k : ℕ, ENNReal.ofReal (f k)) = ∞ := by
      by_contra hne
      have hs : Summable fun k : ℕ ↦ (ENNReal.ofReal (f k)).toReal := ENNReal.summable_toReal hne
      have heq : (fun k : ℕ ↦ (ENNReal.ofReal (f k)).toReal) = f := by
        ext k; exact ENNReal.toReal_ofReal (hf k)
      exact hsum (heq ▸ hs)
    rw [htop, ENNReal.toReal_top]

/-- Discrete Shannon entropy in bits of a pushforward along `e ∘ f` with injective measurable
`e : ℕ → β` equals the `ℝ`-valued series `∑' k, Real.negMulLog (q k) / Real.log 2`. -/
theorem shannonEntropyBits_map_comp_eq_tsum_negMulLog
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℕ} (hf : Measurable f)
    {e : ℕ → β} (he_inj : Function.Injective e) (he_meas : Measurable e) :
    shannonEntropyBits (μ.map (e ∘ f)) =
      ∑' k : ℕ, Real.negMulLog (μ.real (f ⁻¹' {k})) / Real.log 2 := by
  rw [shannonEntropyBits_def, InformationTheory.shannonEntropy_def]
  let F : β → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.negMulLog ((μ.map (e ∘ f)).real {x}))
  have htsum_eq : (∑' x : β, F x) =
      ∑' k : ℕ, ENNReal.ofReal (Real.negMulLog (μ.real (f ⁻¹' {k}))) := by
    have h1 : (∑' k : ℕ, F (e k)) = ∑' x : β, F x := by
      refine he_inj.tsum_eq (f := F) fun x hx ↦ ?_
      by_contra hnot
      have hempty : (e ∘ f) ⁻¹' {x} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        intro h; exact hnot ⟨f ω, h⟩
      apply hx
      simp only [F, Measure.real, Measure.map_apply (he_meas.comp hf) (.singleton x), hempty,
        measure_empty, ENNReal.toReal_zero, Real.negMulLog_zero, ENNReal.ofReal_zero]
    rw [← h1]
    refine tsum_congr fun k ↦ ?_
    have hpre : (e ∘ f) ⁻¹' {e k} = f ⁻¹' {k} := by ext ω; simp [he_inj.eq_iff]
    simp only [F, Measure.real, Measure.map_apply (he_meas.comp hf) (.singleton (e k)), hpre]
  have hle1 : ∀ k : ℕ, μ.real (f ⁻¹' {k}) ≤ 1 := fun k ↦ by
    have h := measureReal_mono (μ := μ) (Set.subset_univ (f ⁻¹' {k}))
    rwa [probReal_univ] at h
  rw [show (∑' x : β, ENNReal.ofReal (Real.negMulLog ((μ.map (e ∘ f)).real {x}))) =
      ∑' x : β, F x from rfl, htsum_eq,
    toReal_tsum_ofReal_nonneg (fun k ↦ Real.negMulLog_nonneg measureReal_nonneg (hle1 k)),
    ← tsum_div_const]

/-- Discrete Shannon entropy in bits of a pushforward along a measurable `f : Ω → ℕ` equals
`∑' k, Real.negMulLog (μ.real (f ⁻¹' {k})) / Real.log 2`. -/
theorem shannonEntropyBits_map_eq_tsum_negMulLog
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℕ} (hf : Measurable f) :
    shannonEntropyBits (μ.map f) =
      ∑' k : ℕ, Real.negMulLog (μ.real (f ⁻¹' {k})) / Real.log 2 := by
  have h := shannonEntropyBits_map_comp_eq_tsum_negMulLog μ hf Function.injective_id measurable_id
  rwa [Function.id_comp] at h

private lemma integral_sq_nonneg_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (∫ ω, |g ω| ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  have habs_int : Integrable (fun ω ↦ |g ω|) P := (hg.integrable one_le_two).abs
  have hsq_int : Integrable (fun ω ↦ g ω ^ 2) P := hg.integrable_sq
  set t := ∫ ω, |g ω| ∂P
  have hnonneg : 0 ≤ ∫ ω, (|g ω| - t) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (|g ω| - t) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * t * |g ω|) + t ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  have hsub_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * t * |g ω|) P :=
    hsq_int.sub (habs_int.const_mul (2 * t))
  rw [hexp, integral_add hsub_int (integrable_const (t ^ 2)),
    integral_sub hsq_int (habs_int.const_mul (2 * t)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnonneg
  nlinarith

/-- $L^1$ deviation bound for a sum of $n$ i.i.d. square-integrable random variables:
$\mathbb{E}[|\sum_{i=1}^n \ell(Z_i) - n \mu|] \le \sigma \sqrt{n}$ where $\mu = \mathbb{E}[\ell]$
and $\sigma = \sqrt{\mathrm{Var}(\ell)}$. -/
theorem l1_deviation_sum_pi_le_sqrt {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (ℓ : α → ℝ) (hℓ : MemLp ℓ 2 ρ) (n : ℕ) :
    let μ := ∫ x, ℓ x ∂ρ
    let σ := Real.sqrt (∫ x, (ℓ x - μ) ^ 2 ∂ρ)
    (∫ f : Fin n → α, |(∑ i : Fin n, ℓ (f i)) - (n : ℝ) * μ| ∂(Measure.pi fun _ : Fin n ↦ ρ)) ≤
      σ * Real.sqrt n := by
  intro μ σ
  let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ ρ
  let S : (Fin n → α) → ℝ := fun f ↦ ∑ i : Fin n, ℓ (f i)
  have hcoord_memLp : ∀ i : Fin n, MemLp (fun f : Fin n → α ↦ ℓ (f i)) 2 P := fun i ↦
    hℓ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ρ) i)
  have hS_memLp : MemLp S 2 P :=
    memLp_finset_sum_aux fun i _ ↦ hcoord_memLp i
  have hg_memLp : MemLp (fun f ↦ S f - (n : ℝ) * μ) 2 P :=
    hS_memLp.sub (memLp_const ((n : ℝ) * μ))
  have hS_mean : (∫ f, S f ∂P) = (n : ℝ) * μ := by
    calc (∫ f, ∑ i : Fin n, ℓ (f i) ∂P)
        = ∑ i : Fin n, ∫ f, ℓ (f i) ∂P :=
          integral_finset_sum_aux fun i _ ↦ (hcoord_memLp i).integrable one_le_two
      _ = ∑ _i : Fin n, μ := Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [P, μ]
          have hmap := (measurePreserving_eval (fun _ : Fin n ↦ ρ) i).map_eq
          have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ ρ)
            (measurable_pi_apply i).aemeasurable (hmap.symm ▸ hℓ.aestronglyMeasurable)
          simpa [hmap] using h.symm
      _ = (n : ℝ) * μ := by simp
  have hvar_eq : (∫ f, (S f - (n : ℝ) * μ) ^ 2 ∂P) = (n : ℝ) * ∫ x, (ℓ x - μ) ^ 2 ∂ρ := by
    have hvarS : variance S P = ∫ f, (S f - (n : ℝ) * μ) ^ 2 ∂P := by
      rw [variance_eq_integral hS_memLp.aemeasurable, hS_mean]
    have hvarℓ : variance ℓ ρ = ∫ x, (ℓ x - μ) ^ 2 ∂ρ := variance_eq_integral hℓ.aemeasurable
    have hsum_var : variance S P = ∑ _i : Fin n, variance ℓ ρ := by
      have hS_eq : S = ∑ i : Fin n, fun f : Fin n → α ↦ ℓ (f i) := by ext f; simp [S]
      rw [hS_eq]
      exact ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n ↦ ρ)
        (X := fun _ : Fin n ↦ ℓ) (fun _ ↦ hℓ)
    rw [← hvarS, hsum_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hvarℓ]
  have hcs : (∫ f, |S f - (n : ℝ) * μ| ∂P) ^ 2 ≤ (σ * Real.sqrt n) ^ 2 := by
    calc (∫ f, |S f - (n : ℝ) * μ| ∂P) ^ 2
        ≤ ∫ f, (S f - (n : ℝ) * μ) ^ 2 ∂P := integral_sq_nonneg_sub_sq P hg_memLp
      _ = (n : ℝ) * ∫ x, (ℓ x - μ) ^ 2 ∂ρ := hvar_eq
      _ = (σ * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _),
            Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
  have hrhs_nn : 0 ≤ σ * Real.sqrt n := by positivity
  have hlhs_nn : 0 ≤ ∫ f, |S f - (n : ℝ) * μ| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  nlinarith

/-- Algebraic logarithmic growth bound: for $\alpha > 0$, $\beta \ge 0$, and $n \ge 1$,
$\log_2(\alpha \sqrt{n} + \beta + 1) \le \frac{1}{2} \log_2 n + \log_2(\alpha + \beta + 1)$. -/
theorem binaryLog_sqrt_linear_le {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    binaryLog (α * Real.sqrt n + β + 1) ≤
      (1 / 2 : ℝ) * binaryLog n + binaryLog (α + β + 1) := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_real
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrt_ge_one
  have hlin_le : α * Real.sqrt n + β + 1 ≤ (α + β + 1) * Real.sqrt n := by nlinarith
  have hlog_sqrt : binaryLog (Real.sqrt n) = (1 / 2 : ℝ) * binaryLog n := by
    rw [Real.sqrt_eq_rpow, binaryLog_eq_log_div_log_two, binaryLog_eq_log_div_log_two,
      Real.log_rpow (by linarith)]
    ring
  calc binaryLog (α * Real.sqrt n + β + 1)
      ≤ binaryLog ((α + β + 1) * Real.sqrt n) :=
        binaryLog_le_binaryLog (by positivity) hlin_le
    _ = binaryLog (α + β + 1) + binaryLog (Real.sqrt n) :=
        binaryLog_mul (by positivity) hsqrt_pos.ne'
    _ = (1 / 2 : ℝ) * binaryLog n + binaryLog (α + β + 1) := by rw [hlog_sqrt]; ring

private lemma abs_floor_sub_floor_le (a b : ℝ) : |(⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)| ≤ |a - b| + 1 := by
  have ha1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have ha2 : a - 1 < (⌊a⌋ : ℝ) := by linarith [Int.lt_floor_add_one a]
  have hb1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hb2 : b - 1 < (⌊b⌋ : ℝ) := by linarith [Int.lt_floor_add_one b]
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (a - b)], by linarith [le_abs_self (a - b)]⟩

private lemma nat_pushforward_pmf_props {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {k : Ω → ℕ} (hk : Measurable k)
    (hint : Integrable (fun ω ↦ (k ω : ℝ)) P) :
    (∀ j, 0 ≤ P.real (k ⁻¹' {j})) ∧ HasSum (fun j : ℕ ↦ P.real (k ⁻¹' {j})) 1 ∧
      Summable (fun j : ℕ ↦ (j : ℝ) * P.real (k ⁻¹' {j})) ∧
      (∑' j : ℕ, (j : ℝ) * P.real (k ⁻¹' {j})) = ∫ ω, (k ω : ℝ) ∂P := by
  have hnn : ∀ j, 0 ≤ P.real (k ⁻¹' {j}) := fun _ ↦ measureReal_nonneg
  let ν : Measure ℕ := P.map k
  have _ : IsProbabilityMeasure ν := isProb_map hk
  have hq_eq : ∀ j : ℕ, P.real (k ⁻¹' {j}) = (ν {j}).toReal := fun j ↦ by
    rw [Measure.real, Measure.map_apply hk (.singleton j)]
  have hsum_enn : ∑' j : ℕ, ν {j} = 1 := by
    simpa [one_mul, lintegral_const, measure_univ] using
      (lintegral_countable' (μ := ν) (fun _ : ℕ ↦ (1 : ℝ≥0∞))).symm
  have hhasSum : HasSum (fun j : ℕ ↦ P.real (k ⁻¹' {j})) 1 := by
    have hs := ENNReal.summable_toReal (hsum_enn.symm ▸ ENNReal.one_ne_top)
    have hts : (∑' j : ℕ, (ν {j}).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun j ↦ measure_ne_top ν {j}), hsum_enn, ENNReal.toReal_one]
    simpa [hq_eq, hts] using hs.hasSum
  have hlint_eq : (∑' j : ℕ, (j : ℝ≥0∞) * ν {j}) = ∫⁻ ω, ENNReal.ofReal (k ω : ℝ) ∂P := by
    rw [← lintegral_countable' (μ := ν) (fun j : ℕ ↦ (j : ℝ≥0∞)),
      lintegral_map (μ := P) (f := fun j : ℕ ↦ (j : ℝ≥0∞)) Measurable.of_discrete hk]
    exact lintegral_congr fun ω ↦ (ENNReal.ofReal_natCast (k ω)).symm
  have hlint_lt : (∫⁻ ω, ENNReal.ofReal (k ω : ℝ) ∂P) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)).mp hint.2
  have hterm_eq : ∀ j : ℕ, ENNReal.ofReal ((j : ℝ) * P.real (k ⁻¹' {j})) = (j : ℝ≥0∞) * ν {j} :=
    fun j ↦ by
      rw [hq_eq, ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top ν {j})]
  have hmean_summable : Summable (fun j : ℕ ↦ (j : ℝ) * P.real (k ⁻¹' {j})) := by
    have htsum_ne_top : (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * P.real (k ⁻¹' {j}))) ≠ ∞ := by
      simp_rw [hterm_eq]; rw [hlint_eq]; exact hlint_lt.ne
    simpa [Measure.real, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (hnn _))] using
      ENNReal.summable_toReal htsum_ne_top
  refine ⟨hnn, hhasSum, hmean_summable, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
    (Measurable.aestronglyMeasurable (measurable_from_top.comp hk)),
    ← hlint_eq, ← toReal_tsum_ofReal_nonneg (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (hnn j))]
  simp_rw [hterm_eq]

private lemma integrable_iid_sum_binaryLog (n : ℕ) {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hL2 : MemLp (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) 2 ρ) :
    Integrable (fun p : (Fin n → X) × (Fin n → Y) ↦
      ∑ i : Fin n, binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1 i, p.2 i)).toReal)
      (iidProductJoint n ρ) := by
  have _ : IsProbabilityMeasure (iidProductJoint n ρ) := iidProductJoint_isProb n ρ
  exact integrable_finset_sum_aux fun i _ ↦
    (hL2.comp_measurePreserving (measurePreserving_iid_coord n ρ i)).integrable one_le_two

private lemma iidQuantizedFoldIdx_props {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hL2 : MemLp (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) 2 ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    let ℓ : X × Y → ℝ := fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
    let μ := ∫ p, ℓ p ∂ρ
    let σ := Real.sqrt (∫ p, (ℓ p - μ) ^ 2 ∂ρ)
    let α : ℝ := 2 * σ / Δ + 1
    let Pn := iidProductJoint n ρ
    let kn := iidQuantizedFoldIdx n ρ Δ
    Measurable kn ∧ (∀ k, 0 ≤ Pn.real (kn ⁻¹' {k})) ∧
      HasSum (fun k : ℕ ↦ Pn.real (kn ⁻¹' {k})) 1 ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * Pn.real (kn ⁻¹' {k})) ∧
      (∑' k : ℕ, (k : ℝ) * Pn.real (kn ⁻¹' {k})) ≤ α * Real.sqrt n + 2 := by
  intro ℓ μ σ α Pn kn
  have _ : IsProbabilityMeasure Pn := iidProductJoint_isProb n ρ
  let Sn : (Fin n → X) × (Fin n → Y) → ℝ := fun p ↦
    binaryLog (Pn.rnDeriv (Pn.fst.prod Pn.snd) p).toReal
  have hSn_meas : Measurable Sn := by
    have h2 : Sn = fun p ↦ Real.log (Pn.rnDeriv (Pn.fst.prod Pn.snd) p).toReal / Real.log 2 := by
      ext p; exact binaryLog_eq_log_div_log_two _
    rw [h2]; exact (Real.measurable_log.comp (Pn.measurable_rnDeriv _).ennreal_toReal).div_const _
  let z₀ : ℤ := ⌊((n : ℝ) * μ) / Δ⌋
  have hkn_eq : kn = fun p ↦ intFoldNat (⌊Sn p / Δ⌋ - z₀) := by ext p; rfl
  have hkn_meas : Measurable kn := by
    rw [hkn_eq]
    exact Measurable.of_discrete.comp ((Measurable.floor (hSn_meas.div_const Δ)).sub_const z₀)
  have hkn_le : ∀ p, (kn p : ℝ) ≤ (2 / Δ) * |Sn p - (n : ℝ) * μ| + 2 := fun p ↦ by
    have h2 : (kn p : ℝ) ≤ 2 * |(⌊Sn p / Δ⌋ : ℝ) - (⌊((n : ℝ) * μ) / Δ⌋ : ℝ)| := by
      rw [hkn_eq]; simpa [z₀, Int.cast_sub] using intFoldNat_coe_le (⌊Sn p / Δ⌋ - z₀)
    have h3 := abs_floor_sub_floor_le (Sn p / Δ) (((n : ℝ) * μ) / Δ)
    have h4 : |Sn p / Δ - ((n : ℝ) * μ) / Δ| = |Sn p - (n : ℝ) * μ| / Δ := by
      rw [← sub_div, abs_div, abs_of_pos hΔ]
    have h5 : 2 * (|Sn p - (n : ℝ) * μ| / Δ + 1) = (2 / Δ) * |Sn p - (n : ℝ) * μ| + 2 := by ring
    linarith
  have hSn_ae : Sn =ᵐ[Pn] fun p ↦ ∑ i : Fin n, ℓ (p.1 i, p.2 i) :=
    iidProductJoint_binaryLog_rnDeriv_ae n ρ hAC
  have hSn_abs_int : Integrable (fun p ↦ |Sn p - (n : ℝ) * μ|) Pn :=
    (((integrable_iid_sum_binaryLog n ρ hL2).sub (integrable_const ((n : ℝ) * μ))).abs).congr
      (hSn_ae.symm.mono fun p hp ↦ by dsimp only [Pi.sub_apply] at hp ⊢; rw [hp])
  have hkn_int : Integrable (fun p ↦ (kn p : ℝ)) Pn :=
    Integrable.mono' ((hSn_abs_int.const_mul (2 / Δ)).add (integrable_const 2))
      (Measurable.aestronglyMeasurable (measurable_from_top.comp hkn_meas))
      (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hkn_le p)
  obtain ⟨hq_nn, hq_sum, hq_ms, hq_mean_eq⟩ := nat_pushforward_pmf_props Pn hkn_meas hkn_int
  have hmp_split : MeasurePreserving (piSplitEquiv n X Y) (Measure.pi fun _ : Fin n ↦ ρ) Pn :=
    ⟨(piSplitEquiv n X Y).measurable, rfl⟩
  have hdev_eq : (∫ p, |Sn p - (n : ℝ) * μ| ∂Pn) =
      ∫ f : Fin n → X × Y, |(∑ i : Fin n, ℓ (f i)) - (n : ℝ) * μ|
        ∂(Measure.pi fun _ : Fin n ↦ ρ) :=
    (integral_congr_ae (hSn_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])).trans
      (hmp_split.integral_comp'
        (g := fun p ↦ |∑ i : Fin n, ℓ (p.1 i, p.2 i) - (n : ℝ) * μ|)).symm
  have hdev_le : (∫ p, |Sn p - (n : ℝ) * μ| ∂Pn) ≤ σ * Real.sqrt n :=
    hdev_eq ▸ l1_deviation_sum_pi_le_sqrt ρ ℓ hL2 n
  refine ⟨hkn_meas, hq_nn, hq_sum, hq_ms, ?_⟩
  rw [hq_mean_eq]
  have hstep1 : (∫ p, (kn p : ℝ) ∂Pn) ≤ ∫ p, ((2 / Δ) * |Sn p - (n : ℝ) * μ| + 2) ∂Pn :=
    integral_mono hkn_int ((hSn_abs_int.const_mul (2 / Δ)).add (integrable_const 2)) hkn_le
  rw [integral_add (hSn_abs_int.const_mul (2 / Δ)) (integrable_const 2),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hstep1
  have hstep2 := mul_le_mul_of_nonneg_left hdev_le (by positivity : 0 ≤ 2 / Δ)
  have hstep3 : (2 / Δ) * (σ * Real.sqrt n) ≤ α * Real.sqrt n := by
    rw [show (2 / Δ) * (σ * Real.sqrt n) = (2 * σ / Δ) * Real.sqrt n by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (Real.sqrt_nonneg n)
  linarith

/-- **Section III-A, Lemma 2**: For any joint probability measure $\rho$ on $X \times Y$ with
$\rho \ll \rho_1 \otimes \rho_2$, square-integrable log-density ratio
$\log_2 \frac{d\rho}{d(\rho_1 \otimes \rho_2)} \in L^2(\rho)$, and quantizer step $\Delta > 0$,
there exists a constant $C > 0$ depending only on $(\rho, \Delta)$ such that for every $n \ge 1$,
$$H_2(\Gamma_n) \le \frac{1}{2} \log_2 n + C.$$ -/
theorem lemma_gamma_asymp_entropy {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hL2 : MemLp (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) 2 ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      shannonEntropyBits ((iidProductJoint n ρ).map (iidQuantizedLogRatio n ρ Δ)) ≤
        (1 / 2 : ℝ) * binaryLog n + C := by
  let ℓ : X × Y → ℝ := fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
  let μ := ∫ p, ℓ p ∂ρ
  let α : ℝ := 2 * Real.sqrt (∫ p, (ℓ p - μ) ^ 2 ∂ρ) / Δ + 1
  have hα_pos : 0 < α := by positivity
  refine ⟨binaryLog (α + 2 + 1) + binaryLog (Real.exp 1),
    add_pos (binaryLog_pos (by linarith))
      (binaryLog_pos (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])),
    fun n hn ↦ ?_⟩
  let Pn := iidProductJoint n ρ
  have _ : IsProbabilityMeasure Pn := iidProductJoint_isProb n ρ
  let z₀ : ℤ := ⌊((n : ℝ) * μ) / Δ⌋
  let en : ℕ → ℝ := fun k ↦ Δ * ((intFoldNat.symm k + z₀ : ℤ) : ℝ)
  obtain ⟨hkn_meas, hq_nn, hq_sum, hq_ms, hmean_le⟩ := iidQuantizedFoldIdx_props ρ hAC hL2 hΔ n
  have hen_inj : Function.Injective en := fun k₁ k₂ h ↦
    intFoldNat.symm.injective (add_right_cancel (by exact_mod_cast mul_left_cancel₀ hΔ.ne' h))
  have hfactor : iidQuantizedLogRatio n ρ Δ = en ∘ iidQuantizedFoldIdx n ρ Δ := by
    ext p
    simp only [Function.comp_apply, en, iidQuantizedLogRatio_def, iidQuantizedFoldIdx_def,
      deltaQuantizer_def, z₀, μ, ℓ]
    rw [intFoldNat.symm_apply_apply, sub_add_cancel]
  rw [hfactor, shannonEntropyBits_map_comp_eq_tsum_negMulLog Pn hkn_meas hen_inj
    Measurable.of_discrete]
  have hgibbs := tsum_negMulLog_div_log_two_le_logb_add_logb_exp hq_nn hq_sum hq_ms
    (by positivity : 0 ≤ α * Real.sqrt n + 2) hmean_le
  rw [← binaryLog_def, ← binaryLog_def] at hgibbs
  linarith [binaryLog_sqrt_linear_le hα_pos (by norm_num : (0 : ℝ) ≤ 2) hn]

private lemma ac_fst_prod_snd_of_finite {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) : ρ ≪ ρ.fst.prod ρ.snd := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  let t : Finset (X × Y) := s.toFinite.toFinset
  have hs_sub : s ⊆ ⋃ p ∈ t, ({p} : Set (X × Y)) := fun p hp ↦
    Set.mem_biUnion (s.toFinite.mem_toFinset.mpr hp) (Set.mem_singleton p)
  have hle : ρ s ≤ ∑ p ∈ t, ρ {p} :=
    (measure_mono hs_sub).trans (measure_biUnion_finset_le t fun p ↦ {p})
  have hzero : ∀ p ∈ t, ρ {p} = 0 := fun p hp ↦ by
    have hps : p ∈ s := s.toFinite.mem_toFinset.mp hp
    have hprod0 : (ρ.fst.prod ρ.snd) {p} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hps)).trans_eq hs) zero_le
    have hsing : ({p} : Set (X × Y)) = {p.1} ×ˢ {p.2} := by ext q; simp [Prod.ext_iff]
    rw [hsing, Measure.prod_prod, mul_eq_zero] at hprod0
    rcases hprod0 with h1 | h2
    · refine le_antisymm ?_ zero_le
      calc ρ {p} ≤ ρ (Prod.fst ⁻¹' {p.1}) := measure_mono (by rintro q rfl; rfl)
        _ = ρ.fst {p.1} := (Measure.fst_apply (.singleton p.1)).symm
        _ = 0 := h1
    · refine le_antisymm ?_ zero_le
      calc ρ {p} ≤ ρ (Prod.snd ⁻¹' {p.2}) := measure_mono (by rintro q rfl; rfl)
        _ = ρ.snd {p.2} := (Measure.snd_apply (.singleton p.2)).symm
        _ = 0 := h2
  rw [Finset.sum_eq_zero hzero] at hle
  exact le_antisymm hle zero_le

/-- Finite-alphabet specialization of Lemma 2: for any finite input distribution `pX : PMF X` and
channel `pYGivenX : X → PMF Y`, both absolute continuity and the $L^2$ moment condition hold
automatically. -/
theorem lemma_gamma_asymp_entropy_pmf {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (pYGivenX : X → PMF Y) {Δ : ℝ} (hΔ : 0 < Δ) :
    let ρ : Measure (X × Y) := (pX.bind fun x ↦ (pYGivenX x).map fun y ↦ (x, y)).toMeasure
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      shannonEntropyBits ((iidProductJoint n ρ).map (iidQuantizedLogRatio n ρ Δ)) ≤
        (1 / 2 : ℝ) * binaryLog n + C := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  intro ρ
  have hAC : ρ ≪ ρ.fst.prod ρ.snd := ac_fst_prod_snd_of_finite ρ
  let f : X × Y → ℝ := fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
  have hL2 : MemLp f 2 ρ := by
    let B : ℝ := ∑ p : X × Y, ‖f p‖
    refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite f)) B
      (Eventually.of_forall fun p ↦ ?_)
    exact Finset.single_le_sum (f := fun q ↦ ‖f q‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p)
  exact lemma_gamma_asymp_entropy ρ hAC hL2 hΔ

/-! ### Part 2: Genuine Measure-Theoretic Appendix B (Improved PFR Coding Scheme) -/

/-- Quantized log-density ratio $\Gamma_x = Q_\Delta(\log_2 R_x)$ in the Improved PFR scheme
(Appendix B). -/
def pfrQuantizedLogRatio (Δ r : ℝ) : ℝ :=
  deltaQuantizer Δ (binaryLog r)

/-- Definitional unfolding of `pfrQuantizedLogRatio`. -/
lemma pfrQuantizedLogRatio_def (Δ r : ℝ) :
    pfrQuantizedLogRatio Δ r = deltaQuantizer Δ (binaryLog r) := by rfl

/-- Geometric coding envelope $M(\Gamma_x) = 2^{\Gamma_x + \Delta} + 1$ in the Improved PFR
scheme (Appendix B). -/
def pfrEnvelopeM (Δ γ : ℝ) : ℝ :=
  (2 : ℝ) ^ (γ + Δ) + 1

/-- Definitional unfolding of `pfrEnvelopeM`. -/
lemma pfrEnvelopeM_def (Δ γ : ℝ) :
    pfrEnvelopeM Δ γ = (2 : ℝ) ^ (γ + Δ) + 1 := by rfl

/-- The PFR geometric coding envelope strictly exceeds $1$. -/
theorem one_lt_pfrEnvelopeM (Δ γ : ℝ) : 1 < pfrEnvelopeM Δ γ := by
  rw [pfrEnvelopeM_def]
  have h : (0 : ℝ) < (2 : ℝ) ^ (γ + Δ) := by positivity
  linarith

/-- Conditional geometric mean
$M'(R_x) = \mathbb{E}_{Z \sim P_Y}[\max\{r(Z), R_x\}]$ of the PFR index (Appendix B). -/
def pfrMeanMPrime {Y : Type*} [MeasurableSpace Y]
    (P_Y : Measure Y) (r_fn : Y → ℝ) (R_x : ℝ) : ℝ :=
  ∫ z, max (r_fn z) R_x ∂P_Y

/-- Definitional unfolding of `pfrMeanMPrime`. -/
lemma pfrMeanMPrime_def {Y : Type*} [MeasurableSpace Y]
    (P_Y : Measure Y) (r_fn : Y → ℝ) (R_x : ℝ) :
    pfrMeanMPrime P_Y r_fn R_x = ∫ z, max (r_fn z) R_x ∂P_Y := by rfl

/-- Appendix B first-term pointwise inequality chain for $\Delta > 0$ and $r > 0$. -/
theorem pfr_first_term_pointwise_chain {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    let γ := pfrQuantizedLogRatio Δ r
    pfrEnvelopeM Δ γ ≤ r * (2 : ℝ) ^ Δ + 1 ∧
      binaryLog (pfrEnvelopeM Δ γ) ≤ binaryLog (r * (2 : ℝ) ^ Δ + 1) ∧
      binaryLog (r * (2 : ℝ) ^ Δ + 1) = binaryLog r + binaryLog ((2 : ℝ) ^ Δ + 1 / r) ∧
      binaryLog ((2 : ℝ) ^ Δ + 1 / r) ≤ binaryLog ((2 : ℝ) ^ Δ * Real.exp (1 / r)) ∧
      binaryLog ((2 : ℝ) ^ Δ * Real.exp (1 / r)) = Δ + binaryLog (Real.exp 1) * (1 / r) ∧
      binaryLog (pfrEnvelopeM Δ γ) ≤
        binaryLog r + Δ + binaryLog (Real.exp 1) * (1 / r) := by
  intro γ
  have hγ_le : γ ≤ binaryLog r := deltaQuantizer_le hΔ (binaryLog r)
  have hpow_le : (2 : ℝ) ^ (γ + Δ) ≤ r * (2 : ℝ) ^ Δ := by
    calc (2 : ℝ) ^ (γ + Δ)
        ≤ (2 : ℝ) ^ (binaryLog r + Δ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (binaryLog r) * (2 : ℝ) ^ Δ :=
          Real.rpow_add (by norm_num) (binaryLog r) Δ
      _ = r * (2 : ℝ) ^ Δ := by rw [rpow_two_binaryLog hr]
  have h1 : pfrEnvelopeM Δ γ ≤ r * (2 : ℝ) ^ Δ + 1 := by rw [pfrEnvelopeM_def]; linarith
  have hM_pos : 0 < pfrEnvelopeM Δ γ := zero_lt_one.trans (one_lt_pfrEnvelopeM Δ γ)
  have h2 : binaryLog (pfrEnvelopeM Δ γ) ≤ binaryLog (r * (2 : ℝ) ^ Δ + 1) :=
    binaryLog_le_binaryLog hM_pos h1
  have h_fac : r * (2 : ℝ) ^ Δ + 1 = r * ((2 : ℝ) ^ Δ + 1 / r) := by field_simp [hr.ne']
  have h2Δ_pos : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have h3 : binaryLog (r * (2 : ℝ) ^ Δ + 1) = binaryLog r + binaryLog ((2 : ℝ) ^ Δ + 1 / r) := by
    rw [h_fac, binaryLog_mul hr.ne' (by positivity)]
  have h2Δ_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ Δ := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ Δ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ.le
  have hexp_ge : 1 + 1 / r ≤ Real.exp (1 / r) := by linarith [Real.add_one_le_exp (1 / r)]
  have h_exp_prod : (2 : ℝ) ^ Δ + 1 / r ≤ (2 : ℝ) ^ Δ * Real.exp (1 / r) := by
    have h_step : (2 : ℝ) ^ Δ + 1 / r ≤ (2 : ℝ) ^ Δ * (1 + 1 / r) := by
      have : 1 / r ≤ (2 : ℝ) ^ Δ * (1 / r) := le_mul_of_one_le_left (by positivity) h2Δ_ge_one
      linarith
    exact h_step.trans (mul_le_mul_of_nonneg_left hexp_ge h2Δ_pos.le)
  have h4 : binaryLog ((2 : ℝ) ^ Δ + 1 / r) ≤ binaryLog ((2 : ℝ) ^ Δ * Real.exp (1 / r)) :=
    binaryLog_le_binaryLog (by positivity) h_exp_prod
  have h5 : binaryLog ((2 : ℝ) ^ Δ * Real.exp (1 / r)) = Δ + binaryLog (Real.exp 1) * (1 / r) := by
    rw [binaryLog_mul h2Δ_pos.ne' (Real.exp_pos _).ne', binaryLog_rpow_two, binaryLog_exp]; ring
  exact ⟨h1, h2, h3, h4, h5, by linarith⟩

/-- Appendix B upper bound $M'(R_x) = \int \max\{r(z), R_x\} \, dP_Y(z) \le R_x + 1$. -/
theorem pfrMeanMPrime_le_add_one {Y : Type*} [MeasurableSpace Y]
    (P_Y : Measure Y) [IsProbabilityMeasure P_Y] (r_fn : Y → ℝ) {R_x : ℝ}
    (hr_nonneg : ∀ z, 0 ≤ r_fn z) (hRx_nonneg : 0 ≤ R_x)
    (hr_int : Integrable r_fn P_Y)
    (hmax_int : Integrable (fun z ↦ max (r_fn z) R_x) P_Y)
    (hr_mean : (∫ z, r_fn z ∂P_Y) = 1) :
    pfrMeanMPrime P_Y r_fn R_x ≤ R_x + 1 := by
  rw [pfrMeanMPrime_def]
  have hmono : (∫ z, max (r_fn z) R_x ∂P_Y) ≤ ∫ z, (r_fn z + R_x) ∂P_Y :=
    integral_mono hmax_int (hr_int.add (integrable_const R_x)) fun z ↦
      max_le (by linarith) (by linarith [hr_nonneg z])
  rw [integral_add hr_int (integrable_const R_x), hr_mean, integral_const, probReal_univ,
    one_smul] at hmono
  linarith

/-- For $\Delta > 0$ and $r > 0$, $r + 1 \le M(Q_\Delta(\log_2 r))$. -/
theorem r_add_one_le_pfrEnvelopeM {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    r + 1 ≤ pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r) := by
  rw [pfrEnvelopeM_def, pfrQuantizedLogRatio_def]
  have hlt := (bbrs_stage3_density_ratio_le hΔ hr zero_lt_one rfl).1
  rw [bbrsUpperBoundGamma_def] at hlt; linarith

/-- Monotonicity of $-\log_2(1 - 1 / M(\Gamma_x))$ in the Appendix B second term. -/
theorem pfr_neg_binaryLog_one_sub_inv_le {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    -binaryLog (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r)) ≤
      -binaryLog (1 - 1 / (r + 1)) := by
  have hle := r_add_one_le_pfrEnvelopeM hΔ hr
  have hr1_pos : 0 < r + 1 := by linarith
  have hinv_le : 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r) ≤ 1 / (r + 1) :=
    one_div_le_one_div_of_le hr1_pos hle
  have h1_lt : 1 / (r + 1) < 1 := (div_lt_one hr1_pos).mpr (by linarith)
  have hlog := binaryLog_le_binaryLog (by linarith) (by linarith :
    1 - 1 / (r + 1) ≤ 1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r))
  linarith

/-- Appendix B second-term upper bound: for $\Delta > 0$, $r > 0$, and $M' \le r + 1$,
$-(M' - 1) \log_2(1 - 1 / M(\Gamma_x)) \le -r \log_2(1 - 1 / (r + 1)) \le \log_2 e$. -/
theorem pfr_second_term_le_logb_exp {Δ r M' : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hM'_le : M' ≤ r + 1) :
    -(M' - 1) * binaryLog (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r)) ≤
        -r * binaryLog (1 - 1 / (r + 1)) ∧
      -r * binaryLog (1 - 1 / (r + 1)) ≤ binaryLog (Real.exp 1) ∧
      -(M' - 1) * binaryLog (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r)) ≤
        binaryLog (Real.exp 1) := by
  have hM_gt : 1 < pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r) :=
    one_lt_pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r)
  have hM_pos : 0 < pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r) := zero_lt_one.trans hM_gt
  have hinv_pos : 0 < 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r) := one_div_pos.mpr hM_pos
  have hinv_lt : 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r) < 1 := (div_lt_one hM_pos).mpr hM_gt
  have hneg_log_nonneg :
      0 ≤ -binaryLog (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r)) := by
    rw [binaryLog_eq_log_div_log_two, ← neg_div]
    refine div_nonneg (neg_nonneg.mpr ?_) (Real.log_pos (by norm_num)).le
    exact Real.log_nonpos (by linarith) (by linarith)
  have h24 := pfr_neg_binaryLog_one_sub_inv_le hΔ hr
  have hstep1 :
      (M' - 1) * (-binaryLog (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r))) ≤
        r * (-binaryLog (1 - 1 / (r + 1))) :=
    mul_le_mul (by linarith) h24 hneg_log_nonneg hr.le
  have h1 : -(M' - 1) * binaryLog (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r)) ≤
      -r * binaryLog (1 - 1 / (r + 1)) := by linarith
  have h2 : -r * binaryLog (1 - 1 / (r + 1)) ≤ binaryLog (Real.exp 1) := by
    rw [binaryLog_def, binaryLog_def]
    exact neg_mul_logb_one_sub_inv_add_one_le hr
  exact ⟨h1, h2, h1.trans h2⟩

/-- Appendix B pointwise cross-entropy bound:
$\mathrm{geomCrossEntropyBits}(M', M(\Gamma_x)) \le \log_2 r + \Delta + (\log_2 e)(1 / r + 1)$. -/
theorem pfr_geomCrossEntropyBits_pointwise_le {Δ r M' : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hM'_le : M' ≤ r + 1) :
    geomCrossEntropyBits M' (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ r)) ≤
      binaryLog r + Δ + binaryLog (Real.exp 1) * (1 / r) + binaryLog (Real.exp 1) := by
  rw [geomCrossEntropyBits_def, ← binaryLog_def, ← binaryLog_def]
  have hfirst := (pfr_first_term_pointwise_chain hΔ hr).2.2.2.2.2
  have hsecond := (pfr_second_term_le_logb_exp hΔ hr hM'_le).2.2
  linarith

/-- Genuine measure-theoretic identity: for a joint probability measure
$\rho \ll \rho_1 \otimes \rho_2$, the expectation of the base-2 log Radon–Nikodym derivative
equals `mutualInfoBits ρ`. -/
theorem integral_binaryLog_rnDeriv_eq_mutualInfoBits {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    (∫ p, binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal ∂ρ) = mutualInfoBits ρ := by
  rw [mutualInfoBits_def, InformationTheory.mutualInfo_def,
    InformationTheory.toReal_klDiv_of_measure_eq hAC (by simp), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [binaryLog_eq_log_div_log_two, MeasureTheory.llr]

private lemma lintegral_inv_rnDeriv_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    (∫⁻ p, ENNReal.ofReal (1 / (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ∂ρ) =
      (ρ.fst.prod ρ.snd) {p | ρ.rnDeriv (ρ.fst.prod ρ.snd) p ≠ 0} := by
  let ν := ρ.fst.prod ρ.snd
  let r := ρ.rnDeriv ν
  have hmeas_inv : Measurable fun p ↦ ENNReal.ofReal (1 / (r p).toReal) :=
    ENNReal.measurable_ofReal.comp ((measurable_const).div (ρ.measurable_rnDeriv ν).ennreal_toReal)
  have h1 : (∫⁻ p, ENNReal.ofReal (1 / (r p).toReal) ∂ρ) =
      ∫⁻ p, r p * ENNReal.ofReal (1 / (r p).toReal) ∂ν := by
    have hwd : ρ = ν.withDensity r := (Measure.withDensity_rnDeriv_eq ρ ν hAC).symm
    conv_lhs => arg 1; rw [hwd]
    exact lintegral_withDensity_eq_lintegral_mul ν (ρ.measurable_rnDeriv ν) hmeas_inv
  rw [h1]
  have hset : MeasurableSet {p : X × Y | r p ≠ 0} :=
    (ρ.measurable_rnDeriv ν) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hae : (fun p ↦ r p * ENNReal.ofReal (1 / (r p).toReal)) =ᵐ[ν]
      ({p : X × Y | r p ≠ 0}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [Measure.rnDeriv_lt_top ρ ν] with p hlt
    have hlt' : r p < ∞ := hlt
    by_cases h0 : r p = 0
    · simp [h0]
    · have hpos : 0 < (r p).toReal := ENNReal.toReal_pos h0 hlt'.ne
      rw [Set.indicator_of_mem h0]
      conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal hlt'.ne]
      rw [← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel hpos.ne', ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_indicator hset, lintegral_const, one_mul,
    Measure.restrict_apply_univ]

/-- Genuine measure-theoretic reciprocal-density bound: for $\rho \ll \rho_1 \otimes \rho_2$, the
reciprocal Radon–Nikodym derivative is $\rho$-integrable with expectation at most $1$. -/
theorem integral_inv_rnDeriv_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    Integrable (fun p ↦ 1 / (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ρ ∧
      (∫ p, 1 / (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal ∂ρ) ≤ 1 := by
  let r := ρ.rnDeriv (ρ.fst.prod ρ.snd)
  have hmeas : Measurable fun p ↦ 1 / (r p).toReal :=
    measurable_const.div (ρ.measurable_rnDeriv _).ennreal_toReal
  have hlint_le : (∫⁻ p, ENNReal.ofReal (1 / (r p).toReal) ∂ρ) ≤ 1 := by
    rw [lintegral_inv_rnDeriv_eq ρ hAC]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hint : Integrable (fun p ↦ 1 / (r p).toReal) ρ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p ↦ by positivity)]
    exact hlint_le.trans_lt ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦ by positivity)
    hmeas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hlint_le).trans_eq ENNReal.toReal_one

/-- Under mutual absolute continuity $\rho \ll \rho_1 \otimes \rho_2 \ll \rho$, the reciprocal
Radon–Nikodym derivative has expectation exactly $1$. -/
theorem integral_inv_rnDeriv_eq_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd) (hAC' : ρ.fst.prod ρ.snd ≪ ρ) :
    (∫ p, 1 / (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal ∂ρ) = 1 := by
  let ν := ρ.fst.prod ρ.snd
  let r := ρ.rnDeriv ν
  have hmeas : Measurable fun p ↦ 1 / (r p).toReal :=
    measurable_const.div (ρ.measurable_rnDeriv _).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦ by positivity)
    hmeas.aestronglyMeasurable, lintegral_inv_rnDeriv_eq ρ hAC]
  have hnull_ρ : ρ {p | r p = 0} = 0 := by
    have hpos := Measure.rnDeriv_pos hAC
    rw [ae_iff] at hpos
    refine measure_mono_null (fun p hp ↦ ?_) hpos
    simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hp ⊢
    exact hp
  have hmeas_zero : MeasurableSet {p : X × Y | r p = 0} :=
    (ρ.measurable_rnDeriv ν) (measurableSet_singleton (0 : ℝ≥0∞))
  have hcompl : {p : X × Y | r p ≠ 0} = {p : X × Y | r p = 0}ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hmeas_zero, hAC' hnull_ρ, tsub_zero, ENNReal.toReal_one]

private lemma measurable_pfrEnvelopeM_rnDeriv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (Δ : ℝ) :
    Measurable fun p ↦
      pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) := by
  have hR : Measurable fun p ↦ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal :=
    (ρ.measurable_rnDeriv _).ennreal_toReal
  have hlogR : Measurable fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal := by
    have : (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) =
        fun p ↦ Real.log (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal / Real.log 2 := by
      ext p; exact binaryLog_eq_log_div_log_two _
    rw [this]; exact (Real.measurable_log.comp hR).div_const _
  have hγ : Measurable fun p ↦ pfrQuantizedLogRatio Δ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal := by
    have : (fun p ↦ pfrQuantizedLogRatio Δ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) =
        fun p ↦ Δ * ((⌊binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal / Δ⌋ : ℤ) : ℝ) := by
      ext p; rw [pfrQuantizedLogRatio_def, deltaQuantizer_def]
    rw [this]
    exact measurable_const.mul (measurable_from_top.comp (Measurable.floor (hlogR.div_const Δ)))
  have hM : (fun p ↦
        pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal)) =
      fun p ↦ (2 : ℝ) ^
        (pfrQuantizedLogRatio Δ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal + Δ) + 1 := by
    ext p; exact pfrEnvelopeM_def _ _
  rw [hM]
  exact (measurable_const.pow (hγ.add_const Δ)).add_const 1

private lemma integral_pfr_first_rhs_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hlog_int : Integrable (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ρ)
    (Δ : ℝ) :
    let R := fun p ↦ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
    (∫ p, (binaryLog (R p) + Δ + binaryLog (Real.exp 1) * (1 / R p)) ∂ρ) ≤
      mutualInfoBits ρ + Δ + binaryLog (Real.exp 1) := by
  intro R
  obtain ⟨hinv_int, hinv_le⟩ := integral_inv_rnDeriv_le_one ρ hAC
  have h1 : Integrable (fun p ↦ binaryLog (R p) + Δ) ρ := hlog_int.add (integrable_const Δ)
  have h2 : Integrable (fun p ↦ binaryLog (Real.exp 1) * (1 / R p)) ρ :=
    hinv_int.const_mul (binaryLog (Real.exp 1))
  rw [integral_add h1 h2, integral_add hlog_int (integrable_const Δ),
    integral_binaryLog_rnDeriv_eq_mutualInfoBits ρ hAC, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  have hexp_pos : 0 ≤ binaryLog (Real.exp 1) :=
    binaryLog_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hmul : binaryLog (Real.exp 1) * (∫ p, 1 / R p ∂ρ) ≤ binaryLog (Real.exp 1) :=
    (mul_le_mul_of_nonneg_left hinv_le hexp_pos).trans_eq (mul_one _)
  linarith

/-- Genuine measure-theoretic Appendix B first-term expectation bound directly on
$\rho : \mathrm{Measure}\ (X \times Y)$, with no external mean-ratio hypotheses. -/
theorem pfr_first_term_expectation_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hlog_int : Integrable (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    let R := fun p ↦ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
    (∫ p, binaryLog (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) ∂ρ) ≤
      mutualInfoBits ρ + Δ + binaryLog (Real.exp 1) := by
  intro R
  obtain ⟨hinv_int, _⟩ := integral_inv_rnDeriv_le_one ρ hAC
  have hM_meas : Measurable fun p ↦ binaryLog (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) := by
    have : (fun p ↦ binaryLog (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)))) =
        fun p ↦ Real.log (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) / Real.log 2 := by
      ext p; exact binaryLog_eq_log_div_log_two _
    rw [this]; exact (Real.measurable_log.comp (measurable_pfrEnvelopeM_rnDeriv ρ Δ)).div_const _
  have hrhs_int : Integrable
      (fun p ↦ binaryLog (R p) + Δ + binaryLog (Real.exp 1) * (1 / R p)) ρ :=
    (hlog_int.add (integrable_const Δ)).add (hinv_int.const_mul (binaryLog (Real.exp 1)))
  have hM_int : Integrable
      (fun p ↦ binaryLog (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)))) ρ := by
    refine Integrable.mono' hrhs_int hM_meas.aestronglyMeasurable ?_
    filter_upwards [rnDeriv_toReal_pos_ae ρ (ρ.fst.prod ρ.snd) hAC] with p hp
    rw [Real.norm_of_nonneg (binaryLog_nonneg (one_lt_pfrEnvelopeM Δ _).le)]
    exact (pfr_first_term_pointwise_chain hΔ hp).2.2.2.2.2
  have hmono : (∫ p, binaryLog (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) ∂ρ) ≤
      ∫ p, (binaryLog (R p) + Δ + binaryLog (Real.exp 1) * (1 / R p)) ∂ρ := by
    refine integral_mono_ae hM_int hrhs_int ?_
    filter_upwards [rnDeriv_toReal_pos_ae ρ (ρ.fst.prod ρ.snd) hAC] with p hp
    exact (pfr_first_term_pointwise_chain hΔ hp).2.2.2.2.2
  exact hmono.trans (integral_pfr_first_rhs_le ρ hAC hlog_int Δ)

/-- Genuine measure-theoretic Appendix B expected cross-entropy bound directly on
$\rho : \mathrm{Measure}\ (X \times Y)$ for any measurable conditional mean $M' \le R + 1$ a.e. -/
theorem pfr_expected_geomCrossEntropyBits_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hlog_int : Integrable (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ρ)
    (M' : X × Y → ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hM'_le : ∀ᵐ p ∂ρ, M' p ≤ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal + 1)
    (hce_int : Integrable
      (fun p ↦ geomCrossEntropyBits (M' p)
        (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal))) ρ) :
    let R := fun p ↦ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
    (∫ p, geomCrossEntropyBits (M' p) (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) ∂ρ) ≤
      mutualInfoBits ρ + Δ + 2 * binaryLog (Real.exp 1) := by
  intro R
  obtain ⟨hinv_int, _⟩ := integral_inv_rnDeriv_le_one ρ hAC
  have hbase_int : Integrable
      (fun p ↦ binaryLog (R p) + Δ + binaryLog (Real.exp 1) * (1 / R p)) ρ :=
    (hlog_int.add (integrable_const Δ)).add (hinv_int.const_mul (binaryLog (Real.exp 1)))
  have hmono :
      (∫ p, geomCrossEntropyBits (M' p) (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) ∂ρ) ≤
        ∫ p, ((binaryLog (R p) + Δ + binaryLog (Real.exp 1) * (1 / R p)) +
          binaryLog (Real.exp 1)) ∂ρ := by
    refine integral_mono_ae hce_int (hbase_int.add (integrable_const _)) ?_
    filter_upwards [rnDeriv_toReal_pos_ae ρ (ρ.fst.prod ρ.snd) hAC, hM'_le] with p hp hle
    exact pfr_geomCrossEntropyBits_pointwise_le hΔ hp hle
  rw [integral_add hbase_int (integrable_const _), integral_const, probReal_univ, one_smul] at hmono
  linarith [integral_pfr_first_rhs_le ρ hAC hlog_int Δ]

private lemma ae_lintegral_rnDeriv_snd_eq_one {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (hAC : ρ ≪ ρ.fst.prod ρ.snd) :
    ∀ᵐ x ∂ρ.fst, (∫⁻ z : Y, ρ.rnDeriv (ρ.fst.prod ρ.snd) (x, z) ∂ρ.snd) = 1 := by
  let r := ρ.rnDeriv (ρ.fst.prod ρ.snd)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Measurable.lintegral_prod_right' (ρ.measurable_rnDeriv _)) measurable_const
    fun s hs _ ↦ ?_
  rw [setLIntegral_const, one_mul]
  have h1 : (∫⁻ x in s, ∫⁻ z : Y, r (x, z) ∂ρ.snd ∂ρ.fst) =
      ∫⁻ p in s ×ˢ (Set.univ : Set Y), r p ∂(ρ.fst.prod ρ.snd) := by
    rw [← Measure.restrict_prod_eq_prod_univ,
      ← lintegral_prod r (ρ.measurable_rnDeriv _).aemeasurable]
  have hpre : s ×ˢ (Set.univ : Set Y) = Prod.fst ⁻¹' s := by ext ⟨x, y⟩; simp
  rw [h1, ← withDensity_apply _ (hs.prod .univ),
    Measure.withDensity_rnDeriv_eq ρ (ρ.fst.prod ρ.snd) hAC, hpre, Measure.fst_apply hs]

private lemma pfr_geomCrossEntropyBits_meanMPrime_props {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hlog_int : Integrable (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    let R := fun p ↦ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
    let M' := fun p : X × Y ↦ pfrMeanMPrime ρ.snd (fun z ↦ R (p.1, z)) (R p)
    (∀ᵐ p ∂ρ, 1 ≤ M' p ∧ M' p ≤ R p + 1) ∧
      Integrable (fun p ↦ geomCrossEntropyBits (M' p)
        (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)))) ρ := by
  intro R M'
  have hR_meas : Measurable R := (ρ.measurable_rnDeriv _).ennreal_toReal
  have hM'_sm : StronglyMeasurable M' := by
    have hjoint : StronglyMeasurable (fun q : (X × Y) × Y ↦ max (R (q.1.1, q.2)) (R q.1)) :=
      ((hR_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).max
        (hR_meas.comp measurable_fst)).stronglyMeasurable
    simpa [M', pfrMeanMPrime_def] using hjoint.integral_prod_right' (ν := ρ.snd)
  have h_ae_fiber : ∀ᵐ p ∂ρ, (∫⁻ z : Y, ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1, z) ∂ρ.snd) = 1 :=
    (⟨measurable_fst, rfl⟩ : MeasurePreserving Prod.fst ρ ρ.fst).quasiMeasurePreserving.ae
      (ae_lintegral_rnDeriv_snd_eq_one ρ hAC)
  have hM'_bounds : ∀ᵐ p ∂ρ, 1 ≤ M' p ∧ M' p ≤ R p + 1 := by
    filter_upwards [h_ae_fiber] with p hp
    have hr_meas : Measurable fun z : Y ↦ R (p.1, z) :=
      hR_meas.comp (measurable_const.prodMk measurable_id)
    have hr_lt_top : ∀ᵐ z ∂ρ.snd, ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1, z) < ∞ :=
      ae_lt_top (ρ.measurable_rnDeriv _ |>.comp (measurable_const.prodMk measurable_id))
        (by rw [hp]; exact ENNReal.one_ne_top)
    have hr_lint : (∫⁻ z : Y, ENNReal.ofReal (R (p.1, z)) ∂ρ.snd) = 1 :=
      (lintegral_congr_ae (hr_lt_top.mono fun z hz ↦ ENNReal.ofReal_toReal hz.ne)).trans hp
    have hr_int : Integrable (fun z : Y ↦ R (p.1, z)) ρ.snd :=
      ⟨hr_meas.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
          hr_lint]; exact ENNReal.one_lt_top⟩
    have hr_mean : (∫ z : Y, R (p.1, z) ∂ρ.snd) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hr_meas.aestronglyMeasurable, hr_lint, ENNReal.toReal_one]
    have hmax_int : Integrable (fun z : Y ↦ max (R (p.1, z)) (R p)) ρ.snd := by
      refine Integrable.mono' (hr_int.add (integrable_const (R p)))
        (hr_meas.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_of_le_right ENNReal.toReal_nonneg)]; dsimp only [Pi.add_apply]
      exact max_le (by linarith [ENNReal.toReal_nonneg (a := ρ.rnDeriv (ρ.fst.prod ρ.snd) p)])
        (by linarith [ENNReal.toReal_nonneg (a := ρ.rnDeriv (ρ.fst.prod ρ.snd) (p.1, z))])
    exact ⟨hr_mean ▸ integral_mono hr_int hmax_int fun z ↦ le_max_left _ _,
      pfrMeanMPrime_le_add_one ρ.snd (fun z ↦ R (p.1, z))
        (fun _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg hr_int hmax_int hr_mean⟩
  obtain ⟨hinv_int, _⟩ := integral_inv_rnDeriv_le_one ρ hAC
  have hrhs_int : Integrable
      (fun p ↦ binaryLog (R p) + Δ + binaryLog (Real.exp 1) * (1 / R p) +
        binaryLog (Real.exp 1)) ρ :=
    ((hlog_int.add (integrable_const Δ)).add
      (hinv_int.const_mul (binaryLog (Real.exp 1)))).add (integrable_const _)
  have hce_meas : Measurable
      (fun p ↦ geomCrossEntropyBits (M' p) (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)))) := by
    have hM := measurable_pfrEnvelopeM_rnDeriv ρ Δ
    have hce_eq : (fun p ↦ geomCrossEntropyBits (M' p)
          (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)))) =
        fun p ↦ Real.log (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) / Real.log 2 -
          (M' p - 1) * (Real.log (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) /
            Real.log 2) := by ext p; simp [geomCrossEntropyBits_def, Real.logb]
    rw [hce_eq]
    exact ((Real.measurable_log.comp hM).div_const _).sub ((hM'_sm.measurable.sub_const 1).mul
      ((Real.measurable_log.comp (measurable_const.sub (measurable_const.div hM))).div_const _))
  refine ⟨hM'_bounds, Integrable.mono' hrhs_int hce_meas.aestronglyMeasurable ?_⟩
  filter_upwards [rnDeriv_toReal_pos_ae ρ (ρ.fst.prod ρ.snd) hAC, hM'_bounds] with p hp ⟨h1, hle⟩
  have hM_gt : 1 < pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)) := one_lt_pfrEnvelopeM _ _
  have hM_pos : 0 < pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)) := zero_lt_one.trans hM_gt
  have hinv_lt : 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p)) < 1 :=
    (div_lt_one hM_pos).mpr hM_gt
  have hce_nn : 0 ≤ geomCrossEntropyBits (M' p)
      (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) := by
    rw [geomCrossEntropyBits_def, ← binaryLog_def, ← binaryLog_def]
    have h1_nn : 0 ≤ binaryLog (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) :=
      binaryLog_nonneg hM_gt.le
    have h2_np : binaryLog (1 - 1 / pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) ≤ 0 := by
      rw [binaryLog_eq_log_div_log_two]
      exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (by linarith) (by linarith [one_div_pos.mpr hM_pos]))
        (Real.log_pos (by norm_num)).le
    nlinarith
  rw [Real.norm_of_nonneg hce_nn]
  exact pfr_geomCrossEntropyBits_pointwise_le hΔ hp hle

/-- Genuine Appendix B expected cross-entropy bound instantiated directly with `pfrMeanMPrime`
on $\rho : \mathrm{Measure}\ (X \times Y)$, with all integrability and mean-ratio properties
derived internally. -/
theorem pfr_expected_geomCrossEntropyBits_meanMPrime_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hlog_int : Integrable (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    let R := fun p ↦ (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
    let M' := fun p : X × Y ↦ pfrMeanMPrime ρ.snd (fun z ↦ R (p.1, z)) (R p)
    (∫ p, geomCrossEntropyBits (M' p) (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (R p))) ∂ρ) ≤
      mutualInfoBits ρ + Δ + 2 * binaryLog (Real.exp 1) := by
  intro R M'
  obtain ⟨hM'_bounds, hce_int⟩ := pfr_geomCrossEntropyBits_meanMPrime_props ρ hAC hlog_int hΔ
  exact pfr_expected_geomCrossEntropyBits_le ρ hAC hlog_int M' hΔ
    (hM'_bounds.mono fun _ h ↦ h.2) hce_int

/-- Appendix B two-part Improved PFR total rate bound:
$R_{\mathrm{total}} \le I(X; Y) + H_2(\Gamma_X) + \Delta + 2 \log_2 e + 1$. -/
private theorem pfr_twoPart_rate_le {R_total R_Gamma R_K I_XY H_Gamma Δ : ℝ}
    (h_sum : R_total ≤ R_Gamma + R_K)
    (h_Gamma : R_Gamma ≤ H_Gamma + 1)
    (h_K : R_K ≤ I_XY + Δ + 2 * binaryLog (Real.exp 1)) :
    R_total ≤ I_XY + H_Gamma + Δ + 2 * binaryLog (Real.exp 1) + 1 := by
  linarith

private lemma tendsto_binaryLog_nat_atTop :
    Tendsto (fun n : ℕ ↦ binaryLog n) atTop atTop := by
  simp_rw [binaryLog_eq_log_div_log_two, div_eq_mul_inv]
  exact Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos (by norm_num)))
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Appendix B Asymptotic $1/2$-Logarithmic Redundancy of Improved PFR**:
On `iidProductJoint n ρ` with $\rho \ll \rho_1 \otimes \rho_2$ and $L^2$ log-density ratio,
any two-part Improved PFR codelength sequence $L_n$ satisfying the one-shot Appendix B bound
has logarithmic redundancy bounded by $\frac{1}{2} + O(1 / \log_2 n) \to \frac{1}{2}$. -/
theorem pfr_asymptotic_half_log_redundancy {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hL2 : MemLp (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) 2 ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) {L : ℕ → ℝ}
    (hhi : ∀ n : ℕ, 2 ≤ n →
      L n ≤ mutualInfoBits (iidProductJoint n ρ) +
        shannonEntropyBits ((iidProductJoint n ρ).map (iidQuantizedLogRatio n ρ Δ)) +
        Δ + 2 * binaryLog (Real.exp 1) + 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, 2 ≤ n →
        (L n - (n : ℝ) * mutualInfoBits ρ) / binaryLog n ≤
          (1 / 2 : ℝ) + (C + Δ + 2 * binaryLog (Real.exp 1) + 1) / binaryLog n) ∧
      Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) + (C + Δ + 2 * binaryLog (Real.exp 1) + 1) / binaryLog n)
        atTop (nhds (1 / 2)) := by
  obtain ⟨C, hC_pos, hH⟩ := lemma_gamma_asymp_entropy ρ hAC hL2 hΔ
  refine ⟨C, hC_pos, fun n hn ↦ ?_, ?_⟩
  · have hlog_pos : 0 < binaryLog n := binaryLog_pos (by exact_mod_cast (by omega : 1 < n))
    have hLn := hhi n hn; rw [mutualInfoBits_pi_const n ρ] at hLn
    rw [add_div' _ _ _ hlog_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith [hH n (by omega)]) hlog_pos.le
  · have h_rem : Tendsto (fun n : ℕ ↦ (C + Δ + 2 * binaryLog (Real.exp 1) + 1) / binaryLog n)
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_binaryLog_nat_atTop.inv_tendsto_atTop.const_mul
          (C + Δ + 2 * binaryLog (Real.exp 1) + 1)
    simpa using tendsto_const_nhds.add h_rem

/-- End-to-end Improved PFR asymptotic $1/2$-logarithmic redundancy directly combining
`pfr_expected_geomCrossEntropyBits_meanMPrime_le`, `mutualInfoBits_pi_const`, and
`lemma_gamma_asymp_entropy` on `iidProductJoint n ρ`. -/
theorem pfr_asymptotic_half_log_redundancy_of_twoPart {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hL2 : MemLp (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) 2 ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) {L R_Gamma R_K : ℕ → ℝ}
    (h_sum : ∀ n : ℕ, 2 ≤ n → L n ≤ R_Gamma n + R_K n)
    (h_Gamma : ∀ n : ℕ, 2 ≤ n →
      R_Gamma n ≤ shannonEntropyBits ((iidProductJoint n ρ).map (iidQuantizedLogRatio n ρ Δ)) + 1)
    (h_K : ∀ n : ℕ, 2 ≤ n →
      let Pn := iidProductJoint n ρ
      let Rn := fun p ↦ (Pn.rnDeriv (Pn.fst.prod Pn.snd) p).toReal
      let M'n := fun p ↦ pfrMeanMPrime Pn.snd (fun z ↦ Rn (p.1, z)) (Rn p)
      R_K n ≤ ∫ p, geomCrossEntropyBits (M'n p)
        (pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (Rn p))) ∂Pn) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, 2 ≤ n →
        (L n - (n : ℝ) * mutualInfoBits ρ) / binaryLog n ≤
          (1 / 2 : ℝ) + (C + Δ + 2 * binaryLog (Real.exp 1) + 1) / binaryLog n) ∧
      Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) + (C + Δ + 2 * binaryLog (Real.exp 1) + 1) / binaryLog n)
        atTop (nhds (1 / 2)) := by
  refine pfr_asymptotic_half_log_redundancy ρ hAC hL2 hΔ (L := L) fun n hn ↦ ?_
  let Pn := iidProductJoint n ρ
  have _ : IsProbabilityMeasure Pn := iidProductJoint_isProb n ρ
  have hACn : Pn ≪ Pn.fst.prod Pn.snd := (iidProductJoint_rnDeriv_ae n ρ hAC).1
  have hlog_int_n : Integrable (fun p ↦ binaryLog (Pn.rnDeriv (Pn.fst.prod Pn.snd) p).toReal) Pn :=
    (integrable_iid_sum_binaryLog n ρ hL2).congr (iidProductJoint_binaryLog_rnDeriv_ae n ρ hAC).symm
  exact pfr_twoPart_rate_le (h_sum n hn) (h_Gamma n hn)
    ((h_K n hn).trans (pfr_expected_geomCrossEntropyBits_meanMPrime_le Pn hACn hlog_int_n hΔ))

private lemma tsum_natLog_mul_le_binaryLog {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1) (hmean : Summable (fun k : ℕ ↦ (k : ℝ) * p k)) :
    Summable (fun k : ℕ ↦ (Nat.log 2 (k + 1) : ℝ) * p k) ∧
      (∑' k : ℕ, (Nat.log 2 (k + 1) : ℝ) * p k) ≤ binaryLog ((∑' k : ℕ, (k : ℝ) * p k) + 1) := by
  have hsumm : Summable (fun k : ℕ ↦ (Nat.log 2 (k + 1) : ℝ) * p k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hp k)) (fun k ↦ by
      have h1 : Nat.log 2 (k + 1) < 2 ^ Nat.log 2 (k + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ Nat.log 2 (k + 1) ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Nat.log 2 (k + 1) ≤ k))
        (hp k)) hmean
  refine ⟨hsumm, ?_⟩
  set M : ℝ := (∑' k : ℕ, (k : ℝ) * p k) + 1
  have hsum_nn : 0 ≤ ∑' k : ℕ, (k : ℝ) * p k :=
    tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp k)
  have hM_pos : 0 < M := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g1 : ℕ → ℝ := fun k ↦ (binaryLog M + (1 / M - 1) / Real.log 2) * p k
  let g2 : ℕ → ℝ := fun k ↦ (1 / (M * Real.log 2)) * ((k : ℝ) * p k)
  have hpt : ∀ k : ℕ, (Nat.log 2 (k + 1) : ℝ) * p k ≤ g1 k + g2 k := fun k ↦ by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (k + 1) : ℝ) ≤ (k : ℝ) + 1 := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
    have hnat_le : (Nat.log 2 (k + 1) : ℝ) ≤ binaryLog ((k : ℝ) + 1) :=
      (binaryLog_rpow_two _).symm.trans_le (binaryLog_le_binaryLog (by positivity) hpow)
    have hjen := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hM_pos)
    rw [Real.log_div (by positivity) hM_pos.ne'] at hjen
    have hjen2 : binaryLog ((k : ℝ) + 1) - binaryLog M ≤ (((k : ℝ) + 1) / M - 1) / Real.log 2 := by
      rw [binaryLog_eq_log_div_log_two, binaryLog_eq_log_div_log_two, ← sub_div]
      exact div_le_div_of_nonneg_right hjen hlog2.le
    have hlin : binaryLog ((k : ℝ) + 1) ≤
        (binaryLog M + (1 / M - 1) / Real.log 2) + (1 / (M * Real.log 2)) * (k : ℝ) := by
      have : (((k : ℝ) + 1) / M - 1) / Real.log 2 =
          (1 / M - 1) / Real.log 2 + (1 / (M * Real.log 2)) * (k : ℝ) := by
        field_simp [hM_pos.ne', hlog2.ne']; ring
      linarith
    calc (Nat.log 2 (k + 1) : ℝ) * p k
        ≤ ((binaryLog M + (1 / M - 1) / Real.log 2) + (1 / (M * Real.log 2)) * (k : ℝ)) * p k :=
          mul_le_mul_of_nonneg_right (hnat_le.trans hlin) (hp k)
      _ = g1 k + g2 k := by simp only [g1, g2]; ring
  have h1 : Summable g1 := hsum.summable.mul_left _
  have h2 : Summable g2 := hmean.mul_left _
  have hle := hsumm.tsum_le_tsum hpt (h1.add h2)
  rw [h1.tsum_add h2, tsum_mul_left, tsum_mul_left, hsum.tsum_eq, mul_one] at hle
  have hcancel : (1 / M - 1) / Real.log 2 +
      (1 / (M * Real.log 2)) * (∑' k : ℕ, (k : ℝ) * p k) = 0 := by
    have : (∑' k : ℕ, (k : ℝ) * p k) = M - 1 := by dsimp [M]; ring
    rw [this]; field_simp [hM_pos.ne', hlog2.ne']; ring
  linarith

private lemma tendsto_binaryLog_linear_div_self {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun x : ℝ ↦ binaryLog (a * x + b) / x) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun t ↦ ⟨(max t 0) ^ 2, fun x hx ↦ (le_max_left t 0).trans <| by
      rw [← Real.sqrt_sq (le_max_right t 0)]; exact Real.sqrt_le_sqrt hx⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hsqrt_atTop.inv_tendsto_atTop.const_mul (2 * Real.sqrt (a + b) / Real.log 2))
    (Filter.eventually_atTop.mpr ⟨max 1 (1 / a), fun x hx ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
  · have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hax : 1 ≤ a * x :=
      ((div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)).trans_eq (mul_comm x a)
    exact div_nonneg (binaryLog_nonneg (by linarith)) (by linarith)
  · have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hy_pos : 0 < a * x + b := by nlinarith
    have hlog_le : Real.log (a * x + b) ≤ 2 * Real.sqrt (a * x + b) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
      rw [Real.log_sqrt hy_pos.le] at h1; linarith
    have hsq_le : Real.sqrt (a * x + b) ≤ Real.sqrt (a + b) * Real.sqrt x := by
      rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [binaryLog_eq_log_div_log_two, div_div]
    calc Real.log (a * x + b) / (Real.log 2 * x)
        ≤ (2 * (Real.sqrt (a + b) * Real.sqrt x)) / (Real.log 2 * x) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * Real.sqrt (a + b) / Real.log 2) * (Real.sqrt x)⁻¹ := by
          have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
          field_simp [hlog2.ne', hsne, hx_pos.ne']; exact Real.sq_sqrt hx_pos.le

/-- **Constructive End-to-End Two-Part Improved PFR Asymptotic $1/2$-Logarithmic Redundancy**:
Eliminating abstract rate parameters on `iidProductJoint n ρ` under $\rho \ll \rho_1 \otimes \rho_2$
and $L^2$ log-density ratio, there exist explicit prefix-free dyadic Golomb–Rice codes
`dyadicGolombCode (b n)` for Stage 1 (encoding `iidQuantizedFoldIdx`) paired with the Stage-2
`geometricMeasure` ideal cross-entropy against `pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (Rn p))`
whose total expected codelength achieves logarithmic redundancy bounded by `U n → 1 / 2`. -/
theorem pfr_twoPart_explicit_half_log_redundancy {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (hAC : ρ ≪ ρ.fst.prod ρ.snd)
    (hL2 : MemLp (fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal) 2 ρ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ b : ℕ → ℕ, ∃ U : ℕ → ℝ,
      (∀ n : ℕ, InformationTheory.IsPrefixFreeCode (dyadicGolombCode (b n))) ∧
      (∀ n : ℕ, 2 ≤ n →
        let Pn := iidProductJoint n ρ
        let Rn : (Fin n → X) × (Fin n → Y) → ℝ :=
          fun p ↦ (Pn.rnDeriv (Pn.fst.prod Pn.snd) p).toReal
        let kn := iidQuantizedFoldIdx n ρ Δ
        let p_kn : ℕ → ℝ := fun k ↦ Pn.real (kn ⁻¹' {k})
        let M'n : (Fin n → X) × (Fin n → Y) → ℝ :=
          fun p ↦ max 1 (pfrMeanMPrime Pn.snd (fun z ↦ Rn (p.1, z)) (Rn p))
        let M_Gn : (Fin n → X) × (Fin n → Y) → ℝ :=
          fun p ↦ pfrEnvelopeM Δ (pfrQuantizedLogRatio Δ (Rn p))
        let stage2Cost : (Fin n → X) × (Fin n → Y) → ℝ :=
          fun p ↦ ∫ k : ℕ, -Real.logb 2 ((1 - 1 / M_Gn p) ^ k * (1 / M_Gn p))
            ∂geometricMeasure (geomSuccessProb (M'n p) (le_max_left 1 _))
        let L_explicit : ℝ :=
          (∑' k : ℕ, p_kn k * ((dyadicGolombCode (b n) k).length : ℝ)) + ∫ p, stage2Cost p ∂Pn
        Summable (fun k : ℕ ↦ p_kn k * ((dyadicGolombCode (b n) k).length : ℝ)) ∧
          Integrable stage2Cost Pn ∧
          (L_explicit - (n : ℝ) * mutualInfoBits ρ) / binaryLog n ≤ U n) ∧
      Tendsto U atTop (nhds (1 / 2)) := by
  let ℓ : X × Y → ℝ := fun p ↦ binaryLog (ρ.rnDeriv (ρ.fst.prod ρ.snd) p).toReal
  let α : ℝ := 2 * Real.sqrt (∫ p, (ℓ p - ∫ q, ℓ q ∂ρ) ^ 2 ∂ρ) / Δ + 1
  have hα_pos : 0 < α := by positivity
  let C₁ : ℝ := binaryLog (α + 2 + 1)
  have hC₁_pos : 0 < C₁ := binaryLog_pos (by linarith)
  have hex_b : ∀ n : ℕ, ∃ bn : ℕ, 1 ≤ n →
      let p_kn : ℕ → ℝ := fun k ↦ (iidProductJoint n ρ).real (iidQuantizedFoldIdx n ρ Δ ⁻¹' {k})
      Summable (fun k : ℕ ↦ p_kn k * ((dyadicGolombCode bn k).length : ℝ)) ∧
        (∑' k : ℕ, p_kn k * ((dyadicGolombCode bn k).length : ℝ)) ≤
          (1 / 2 : ℝ) * binaryLog n + C₁ + binaryLog ((1 / 2 : ℝ) * binaryLog n + C₁ + 1) + 3 := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨_, hq_nn, hq_sum, hq_ms, hmean_le⟩ := iidQuantizedFoldIdx_props ρ hAC hL2 hΔ n
      obtain ⟨hlog_sum, hlog_le⟩ := tsum_natLog_mul_le_binaryLog hq_nn hq_sum hq_ms
      have hsum_nn : 0 ≤ ∑' k : ℕ, (k : ℝ) *
          (iidProductJoint n ρ).real (iidQuantizedFoldIdx n ρ Δ ⁻¹' {k}) :=
        tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hq_nn k)
      have hlog_bound := hlog_le.trans <| (binaryLog_le_binaryLog (by linarith)
        (by linarith)).trans <| binaryLog_sqrt_linear_le hα_pos (by norm_num : (0 : ℝ) ≤ 2) hn
      obtain ⟨bn, hsumm, hlen⟩ := exists_dyadicGolombCode_expectedLength_le _ hq_nn hq_sum hlog_sum
        (by linarith [binaryLog_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]) hlog_bound
      exact ⟨bn, fun _ ↦ ⟨hsumm, by rwa [← binaryLog_def] at hlen⟩⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose b hb using hex_b
  let K : ℝ := C₁ + 3 + Δ + 2 * binaryLog (Real.exp 1)
  let U : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) + (binaryLog ((1 / 2 : ℝ) * binaryLog n + C₁ + 1) + K) / binaryLog n
  refine ⟨b, U, fun n ↦ isPrefixFreeCode_dyadicGolombCode (b n), fun n hn ↦ ?_, ?_⟩
  · intro Pn Rn kn p_kn M'n M_Gn stage2Cost L_explicit
    have _ : IsProbabilityMeasure Pn := iidProductJoint_isProb n ρ
    have hACn : Pn ≪ Pn.fst.prod Pn.snd := (iidProductJoint_rnDeriv_ae n ρ hAC).1
    have hlog_int_n : Integrable (fun p ↦ binaryLog (Rn p)) Pn :=
      (integrable_iid_sum_binaryLog n ρ hL2).congr
        (iidProductJoint_binaryLog_rnDeriv_ae n ρ hAC).symm
    obtain ⟨hsumm_n, hstage1⟩ := hb n (by omega)
    obtain ⟨hM'_bounds, hce_int⟩ := pfr_geomCrossEntropyBits_meanMPrime_props Pn hACn hlog_int_n hΔ
    have hstage2_ae : stage2Cost =ᵐ[Pn]
        fun p ↦ geomCrossEntropyBits (pfrMeanMPrime Pn.snd (fun z ↦ Rn (p.1, z)) (Rn p))
          (M_Gn p) := by
      filter_upwards [hM'_bounds] with p ⟨h1, _⟩
      dsimp only [stage2Cost]
      rw [integral_geometricMeasure_neg_logb_eq_geomCrossEntropyBits (le_max_left 1 _)
        (one_lt_pfrEnvelopeM _ _), max_eq_right h1]
    have hstage2_le : (∫ p, stage2Cost p ∂Pn) ≤
        (n : ℝ) * mutualInfoBits ρ + Δ + 2 * binaryLog (Real.exp 1) := by
      rw [integral_congr_ae hstage2_ae, ← mutualInfoBits_pi_const n ρ]
      exact pfr_expected_geomCrossEntropyBits_meanMPrime_le Pn hACn hlog_int_n hΔ
    have hlog_pos : 0 < binaryLog n := binaryLog_pos (by exact_mod_cast (by omega : 1 < n))
    refine ⟨hsumm_n, hce_int.congr hstage2_ae.symm, ?_⟩
    dsimp only [U]; rw [add_div' _ _ _ hlog_pos.ne']
    exact div_le_div_of_nonneg_right (by dsimp only [L_explicit, K]; linarith) hlog_pos.le
  · have h1 : Tendsto (fun n : ℕ ↦ binaryLog ((1 / 2 : ℝ) * binaryLog n + C₁ + 1) / binaryLog n)
        atTop (nhds 0) := by
      simpa [Function.comp_def, add_assoc] using (tendsto_binaryLog_linear_div_self
        (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (0 : ℝ) ≤ C₁ + 1)).comp
        tendsto_binaryLog_nat_atTop
    have h2 : Tendsto (fun n : ℕ ↦ K / binaryLog n) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_binaryLog_nat_atTop.inv_tendsto_atTop.const_mul K
    simpa [U, add_div] using tendsto_const_nhds.add (h1.add h2)

end Papers.arxiv_2604_06055
