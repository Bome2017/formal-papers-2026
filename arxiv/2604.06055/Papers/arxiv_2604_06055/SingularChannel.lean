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

public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2604_06055.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Singular Channels, Stochastic Codes, and Bits-Back Rejection Sampling Bounds

Product mutual information additivity, the two-stage stochastic codelength lower bound (prefix-free
only), optimal channel simulation rate and asymptotic logarithmic redundancy bounds, singular
channel properties and examples (BEC, genuine AUC via `TauCeti.Probability.uniformMeasure`, and
non-singular BSC), and Appendix A discrete-`PMF` and measure-theoretic stage-3 rejection bounds
from Sections I, II-A, III, and Appendix A of Flamich and Hill (`arXiv:2604.06055v1`), under
standard Lean axioms. `PaperLib.InformationTheory.ChannelCapacity.{BinaryErasure,Defs}` was
avoided because its upstream dependency `PaperLib.InformationTheory.Coding.CoveringRate` fails
to compile on current `HEAD`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2604_06055

private lemma one_lt_two_real : (1 : ℝ) < 2 := by norm_num
private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two_real

/-! ### Section I: Product Mutual Information Additivity -/

private lemma piSplitEquiv_apply_eq (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : Fin n → X × Y) : piSplitEquiv n X Y f = (fun i ↦ (f i).1, fun i ↦ (f i).2) := rfl
private lemma klDiv_map_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) <| by
    have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
    rwa [e.map_symm_map, e.map_symm_map] at h
private def piFiniteSpanning {α : Type*} [MeasurableSpace α] (n : ℕ) (ρ : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (ρ i)] : (Measure.pi ρ).FiniteSpanningSetsIn
      (Set.univ.pi '' Set.univ.pi fun _ : Fin n ↦ {s : Set α | MeasurableSet s}) :=
  ⟨fun _ ↦ univ, fun _ ↦ ⟨fun _ ↦ univ, fun _ _ ↦ .univ, by simp⟩,
    fun _ ↦ measure_lt_top _ _, Set.iUnion_const _⟩
private lemma pi_prod_map_piSplitEquiv (n : ℕ) {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin n → Measure X) (ν : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi fun i ↦ (μ i).prod (ν i)).map (piSplitEquiv n X Y) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  symm; refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi
    isPiSystem_pi (piFiniteSpanning n μ) (piFiniteSpanning n ν) fun _ ⟨s, _, hs⟩ _ ⟨t, _, ht⟩ ↦ ?_
  subst hs; subst ht
  rw [MeasurableEquiv.map_apply, show piSplitEquiv n X Y ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi fun i ↦ s i ×ˢ t i by ext f; simp [piSplitEquiv_apply_eq, Set.mem_pi, forall_and],
    Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp_rw [Measure.prod_prod, Finset.prod_mul_distrib]

/-- Relative entropy between two finite product probability measures equals the coordinate sum. -/
theorem klDiv_pi_eq_sum {A : Type*} [MeasurableSpace A] (n : ℕ) (μ ν : Fin n → Measure A)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin n, klDiv (μ i) (ν i) := by
  rw [InformationTheory.klDiv_pi_eq_multiInfo_add_sum (Measure.pi μ) ν,
    InformationTheory.multiInfo_pi μ, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(measurePreserving_eval μ i).map_eq]
/-- The first marginal of `iidProductJoint n ρ` is the $n$-fold product of `ρ.fst`. -/
theorem fst_iidProductJoint (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    (iidProductJoint n ρ).fst = Measure.pi fun _ : Fin n ↦ ρ.fst := by
  simp only [Measure.fst, iidProductJoint_def,
    Measure.map_map measurable_fst (piSplitEquiv n X Y).measurable]
  exact Measure.pi_map_pi (f := fun _ : Fin n ↦ Prod.fst) fun _ ↦ measurable_fst.aemeasurable
/-- The second marginal of `iidProductJoint n ρ` is the $n$-fold product of `ρ.snd`. -/
theorem snd_iidProductJoint (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    (iidProductJoint n ρ).snd = Measure.pi fun _ : Fin n ↦ ρ.snd := by
  simp only [Measure.snd, iidProductJoint_def,
    Measure.map_map measurable_snd (piSplitEquiv n X Y).measurable]
  exact Measure.pi_map_pi (f := fun _ : Fin n ↦ Prod.snd) fun _ ↦ measurable_snd.aemeasurable
/-- Additivity of canonical mutual information in nats: $I(X^n; Y^n) = n I(X; Y)$. -/
theorem mutualInfo_pi_const (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    InformationTheory.mutualInfo (iidProductJoint n ρ) =
      (n : ℝ≥0∞) * InformationTheory.mutualInfo ρ := by
  rw [InformationTheory.mutualInfo_def, fst_iidProductJoint, snd_iidProductJoint,
    ← pi_prod_map_piSplitEquiv n (fun _ : Fin n ↦ ρ.fst) (fun _ : Fin n ↦ ρ.snd),
    iidProductJoint_def, klDiv_map_measurableEquiv _ _ (piSplitEquiv n X Y),
    klDiv_pi_eq_sum n (fun _ : Fin n ↦ ρ) (fun _ : Fin n ↦ ρ.fst.prod ρ.snd), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← InformationTheory.mutualInfo_def]
/-- Additivity of base-2 mutual information in bits (Section I, line 98). -/
theorem mutualInfoBits_pi_const (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    mutualInfoBits (iidProductJoint n ρ) = (n : ℝ) * mutualInfoBits ρ := by
  rw [mutualInfoBits_def, mutualInfo_pi_const, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    mul_div_assoc, ← mutualInfoBits_def]

/-! ### Section I: Stochastic Code Codelength Lower Bound (eq. (2)) -/

private lemma fiberOutputPMF_eq {X Y Z : Type*} [MeasurableSpace Z] (C : StochasticCode X Y Z)
    (pX : PMF X) (z : Z) : C.fiberOutputPMF pX z = pX.map (fun x ↦ C.simMap x z) := rfl
private lemma jointOutputPMF_eq {X Y Z : Type*} [MeasurableSpace Z] (C : StochasticCode X Y Z)
    (pX : PMF X) (pZ : PMF Z) :
    C.jointOutputPMF pX pZ = pX.bind fun x ↦ pZ.map (fun z ↦ (x, C.simMap x z)) := rfl

/-- `C.expectedLength pX.toMeasure` equals `C.pmfExpectedLength pX pZ` on finite spaces. -/
theorem StochasticCode.expectedLength_toMeasure_eq {X Y Z : Type*} [Fintype X] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z)
    (hZ : C.commonRandomness = pZ.toMeasure) :
    C.expectedLength pX.toMeasure = C.pmfExpectedLength pX pZ := by
  rw [StochasticCode.expectedLength_def, hZ, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type_right, StochasticCode.pmfExpectedLength_def]
  refine Finset.sum_congr rfl fun z _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      pX.toMeasure_apply_singleton x (.singleton x),
      pZ.toMeasure_apply_singleton z (.singleton z), ENNReal.toReal_mul]; ring

private lemma fiberOutputEntropyBits_le_expectedLength {X Y Z : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace Z] (C : StochasticCode X Y Z) (pX : PMF X) (z : Z)
    (hpf : InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) :
    pmfEntropyBase 2 (C.fiberOutputPMF pX z) ≤
      ∑ x : X, (pX x).toReal * ((C.enc x z).length : ℝ) := by
  classical
  let S : Finset (List Bool) := Finset.univ.image fun x ↦ C.enc x z
  let f : X → S := fun x ↦ ⟨C.enc x z, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let pW : PMF S := pX.map f
  have hmap_le : pmfEntropyBase 2 (C.fiberOutputPMF pX z) ≤ pmfEntropyBase 2 pW := by
    rw [show C.fiberOutputPMF pX z = pW.map fun w : S ↦ C.dec w.1 z by
        rw [fiberOutputPMF_eq, PMF.map_comp]; rfl, pmfEntropyBase_def, pmfEntropyBase_def]
    exact div_le_div_of_nonneg_right
      (pmfShannonEntropyReal_map_le pW fun w : S ↦ C.dec w.1 z) (by simp [log_two_pos.le])
  have hKraft : ∑ w : S, (1 / ((2 : ℕ) : ℝ)) ^ w.1.length ≤ 1 := by
    have h := (show InformationTheory.IsPrefixFree (S : Set (List Bool)) by
      simpa [S] using hpf).finsetSum_one_div_card_pow_length_le_one
    rw [Fintype.card_bool] at h
    exact (Finset.sum_coe_sort S fun w : List Bool ↦ (1 / ((2 : ℕ) : ℝ)) ^ w.length).trans_le h
  refine hmap_le.trans
    ((pmfEntropyBase_le_expectedCodeLength (D := 2) (by omega) pW hKraft).trans_eq ?_)
  rw [expectedCodeLength_def]
  refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans
    (Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _) _)
  have hpW : (pW w).toReal = ∑ x ∈ Finset.univ.filter (fun x ↦ f x = w), (pX x).toReal := by
    rw [PMF.map_apply, tsum_fintype, ← ENNReal.toReal_sum fun x _ ↦ pX.apply_ne_top x]; congr 1
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases h : f x = w <;> simp [h, Ne.symm]
  rw [hpW, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [← congrArg Subtype.val (Finset.mem_filter.mp hx).2]

/-- Second stage of eq. (2) (line 81): prefix-freeness per fiber implies
$H_2(Y \mid Z) \le \mathbb{E}[|\mathrm{enc}(X, Z)|]$ (no injectivity assumed). -/
theorem StochasticCode.condOutputEntropyBits_le_pmfExpectedLength {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace Z] (C : StochasticCode X Y Z)
    (pX : PMF X) (pZ : PMF Z)
    (hpf : ∀ z : Z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) :
    C.condOutputEntropyBits pX pZ ≤ C.pmfExpectedLength pX pZ := by
  rw [StochasticCode.condOutputEntropyBits_def, StochasticCode.pmfExpectedLength_def]
  exact Finset.sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left (fiberOutputEntropyBits_le_expectedLength C pX z (hpf z))
      ENNReal.toReal_nonneg
/-- First stage of eq. (2) (line 81): $I(X; Y) \le H_2(Y \mid Z)$. -/
theorem StochasticCode.mutualInfoBits_jointOutputPMF_le_condOutputEntropyBits {X Y Z : Type*}
    [Finite X] [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z) :
    mutualInfoBits (C.jointOutputPMF pX pZ).toMeasure ≤ C.condOutputEntropyBits pX pZ := by
  classical
  cases nonempty_fintype X
  let P : Measure (X × Z) := pX.toMeasure.prod pZ.toMeasure
  let pXZ : PMF (X × Z) := pX.bind fun x ↦ pZ.map fun z ↦ (x, z)
  let V : X × Z → Y := fun p ↦ C.simMap p.1 p.2
  have hP_eq : P = pXZ.toMeasure := Measure.ext_of_singleton fun ⟨x, z⟩ ↦ by
    rw [pXZ.toMeasure_apply_singleton _ (.singleton _), ← Set.singleton_prod_singleton,
      Measure.prod_prod, pX.toMeasure_apply_singleton x (.singleton x),
      pZ.toMeasure_apply_singleton z (.singleton z), PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single x (fun _ _ h ↦ by simp [PMF.map_apply, tsum_fintype, h.symm])
        (by simp), PMF.map_apply, tsum_fintype, Finset.sum_eq_single z] <;>
      simp +contextual [Ne.symm]
  have hdp : InformationTheory.mutualInfo (C.jointOutputPMF pX pZ).toMeasure ≤
      mutualInfoRV Prod.fst (fun ω ↦ (V ω, ω.2)) P := by
    rw [show (C.jointOutputPMF pX pZ).toMeasure =
        (P.map fun ω ↦ (ω.1, (V ω, ω.2))).map (Prod.map id Prod.fst) by
        rw [Measure.map_map (measurable_id.prodMap measurable_fst) (measurable_of_finite _), hP_eq,
          PMF.toMeasure_map _ _ (measurable_of_finite _)]; congr 1; rw [jointOutputPMF_eq]
        simp [pXZ, V, PMF.map_bind, PMF.map_comp, Function.comp_def], mutualInfoRV_def]
    exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id measurable_fst
  have hmi_le : (mutualInfoRV Prod.fst (fun ω ↦ (V ω, ω.2)) P).toReal ≤
      condEntropyRVReal V Prod.snd P := by
    have h3 : shannonEntropyReal P ≤ shannonEntropyRVReal (fun ω ↦ (ω.1, (V ω, ω.2))) P := by
      have hm := shannonEntropyReal_map_le (P.map fun ω ↦ (ω.1, (V ω, ω.2)))
        (f := fun t : X × Y × Z ↦ (t.1, t.2.2)) (measurable_of_finite _)
      rwa [Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
        show ((fun t : X × Y × Z ↦ (t.1, t.2.2)) ∘ fun ω ↦ (ω.1, (V ω, ω.2))) = id from
          funext fun ⟨_, _⟩ ↦ rfl, Measure.map_id] at hm
    have h4 : shannonEntropyReal P =
        shannonEntropyRVReal Prod.snd P + shannonEntropyRVReal Prod.fst P := by
      rw [shannonEntropyReal_eq_snd_add_condEntropyReal P, condEntropyReal_prod,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def]; simp [P, Measure.snd]
    linarith [toReal_mutualInfoRV_eq_add_sub_joint (U := Prod.fst) (V := fun ω ↦ (V ω, ω.2))
      (P := P) (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable,
      shannonEntropyRVReal_prod_eq_right (U := V) (V := Prod.snd) (P := P)
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable]
  have hcond : condEntropyRVReal V Prod.snd P =
      ∑ z : Z, (pZ z).toReal * ∑ y : Y, Real.negMulLog (C.fiberOutputPMF pX z y).toReal := by
    rw [condEntropyRVReal_def, condEntropyReal_def]
    have hVW_snd : (P.map (fun ω ↦ (V ω, ω.2))).snd = pZ.toMeasure := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _)]
      exact Measure.snd_prod
    have hVW_sing : ∀ y z, P.map (fun ω ↦ (V ω, ω.2)) {(y, z)} = pZ z * C.fiberOutputPMF pX z y :=
      fun y z ↦ by
        rw [hP_eq, PMF.toMeasure_map _ _ (measurable_of_finite _),
          (pXZ.map _).toMeasure_apply_singleton _ (.singleton _), PMF.map_bind, PMF.bind_apply,
          tsum_fintype, fiberOutputPMF_eq, PMF.map_apply, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
          Finset.sum_eq_single z (fun _ _ h ↦ by simp [h.symm]) (by simp)]
        by_cases h : C.simMap x z = y <;> [simp [V, h, mul_comm]; simp [V, Ne.symm h]]
    refine Finset.sum_congr rfl fun z _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Measure.real, Measure.real, hVW_snd, hVW_sing y z,
        pZ.toMeasure_apply_singleton z (.singleton z), ENNReal.toReal_mul, Real.negMulLog_def]
      by_cases hz : (pZ z).toReal = 0; · simp [hz]
      · by_cases hf : (C.fiberOutputPMF pX z y).toReal = 0; · simp [hf]
        · rw [show (pZ z).toReal / ((pZ z).toReal * (C.fiberOutputPMF pX z y).toReal) =
            ((C.fiberOutputPMF pX z y).toReal)⁻¹ by field_simp [hz, hf], Real.log_inv]; ring
  rw [mutualInfoBits_def, StochasticCode.condOutputEntropyBits_def]
  simp_rw [pmfEntropyBase_def, Nat.cast_ofNat, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    ((ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype Prod.fst (fun ω ↦ (V ω, ω.2)) P)
      hdp).trans (hmi_le.trans_eq hcond)) log_two_pos.le
/-- **Two-stage stochastic codelength lower bound** (eq. (2), line 81). -/
theorem stochastic_code_length_lower_bound {X Y Z : Type*} [Finite X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z) (hZ : C.commonRandomness = pZ.toMeasure)
    (hpf : ∀ z : Z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) :
    mutualInfoBits (C.jointOutputPMF pX pZ).toMeasure ≤ C.condOutputEntropyBits pX pZ ∧
      C.condOutputEntropyBits pX pZ ≤ C.expectedLength pX.toMeasure := by
  cases nonempty_fintype X
  exact ⟨C.mutualInfoBits_jointOutputPMF_le_condOutputEntropyBits pX pZ,
    (C.expectedLength_toMeasure_eq pX pZ hZ).symm ▸
      C.condOutputEntropyBits_le_pmfExpectedLength pX pZ hpf⟩

/-- Exact channel simulation specialization of `stochastic_code_length_lower_bound` (eq. (2)):
when `C.commonRandomness = pZ.toMeasure` and `C.simLaw x = (pYGivenX x).toMeasure` for all
`x : X`, prefix-freeness per fiber implies
$I(X; Y) \le H_2(Y \mid Z) \le \mathbb{E}[|\mathrm{enc}(X, Z)|]$. -/
theorem stochastic_code_length_lower_bound_of_exact {X Y Z : Type*} [Finite X] [Fintype Y]
    [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : StochasticCode X Y Z) (pX : PMF X) (pYGivenX : X → PMF Y) (pZ : PMF Z)
    (hZ : C.commonRandomness = pZ.toMeasure)
    (hsim : ∀ x : X, C.simLaw x = (pYGivenX x).toMeasure)
    (hpf : ∀ z : Z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    channelMutualInfoBits pX.toMeasure κ ≤ C.condOutputEntropyBits pX pZ ∧
      C.condOutputEntropyBits pX pZ ≤ C.expectedLength pX.toMeasure := by
  classical
  cases nonempty_fintype X
  let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
  have _ : IsMarkovKernel κ :=
    ⟨fun x ↦ by change IsProbabilityMeasure (pYGivenX x).toMeasure; infer_instance⟩
  have hjoint : (C.jointOutputPMF pX pZ).toMeasure = pX.toMeasure ⊗ₘ κ := by
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (.singleton _), Measure.compProd_apply (.singleton _),
      lintegral_fintype, jointOutputPMF_eq, PMF.bind_apply, tsum_fintype]
    have hprod_eq : ∀ a : X, (pX a * (pZ.map fun z ↦ (a, C.simMap a z)) (x, y)) =
        if a = x then pX x * (pYGivenX x y) else 0 := fun a ↦ by
      by_cases hax : a = x
      · subst hax; simp only [↓reduceIte]; congr 1
        have hlaw : (pZ.map (C.simMap a)).toMeasure = (pYGivenX a).toMeasure := by
          rw [← PMF.toMeasure_map _ _ (measurable_of_finite _), ← hZ]; exact hsim a
        have hsing := congrArg (fun m : Measure Y ↦ m {y}) hlaw
        rw [(pZ.map (C.simMap a)).toMeasure_apply_singleton y (.singleton y),
          (pYGivenX a).toMeasure_apply_singleton y (.singleton y)] at hsing
        rw [← hsing, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z ↦ by
          by_cases h : C.simMap a z = y <;> simp [h]
      · simp [hax, Ne.symm hax, PMF.map_apply]
    have hcomp_eq : ∀ a : X, κ a (Prod.mk a ⁻¹' {(x, y)}) * pX.toMeasure {a} =
        if a = x then pX x * (pYGivenX x y) else 0 := fun a ↦ by
      by_cases hax : a = x
      · subst hax
        have hpre : Prod.mk a ⁻¹' ({(a, y)} : Set (X × Y)) = {y} := by ext b; simp
        simp only [↓reduceIte]
        rw [hpre, pX.toMeasure_apply_singleton a (.singleton a), mul_comm]
        congr 1
        exact (pYGivenX a).toMeasure_apply_singleton y (.singleton y)
      · have hpre : Prod.mk a ⁻¹' ({(x, y)} : Set (X × Y)) = ∅ := by
          ext b; simp [hax]
        simp [hax, hpre]
    simp_rw [hprod_eq, hcomp_eq]
  have h := stochastic_code_length_lower_bound C pX pZ hZ hpf
  rw [hjoint, ← channelMutualInfoBits_def] at h
  exact h

/-! ### Section I: Optimal Rate and Asymptotic Logarithmic Redundancy (eqs. (4)–(5)) -/

/-- Optimal per-symbol channel simulation rate $R_n$ (eq. (4), line 96). -/
def optimalChannelSimRate.{u, v, w} {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (κ : Kernel X Y) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * sInf { L : ℝ | ∃ (Z : Type w) (_ : MeasurableSpace Z)
    (C : StochasticCode (Fin n → X) (Fin n → Y) Z), IsProbabilityMeasure C.commonRandomness ∧
    (∀ x : Fin n → X, Measurable (C.simMap x)) ∧
    (∀ x : Fin n → X, C.simLaw x = Measure.pi fun i ↦ κ (x i)) ∧
    (∀ z : Z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) ∧
    Integrable (fun p : (Fin n → X) × Z ↦ ((C.enc p.1 p.2).length : ℝ))
      ((Measure.pi fun _ : Fin n ↦ μ).prod C.commonRandomness) ∧
    L = C.expectedLength (Measure.pi fun _ : Fin n ↦ μ) }
/-- The optimal channel simulation rate $R_n$ is always nonnegative. -/
theorem optimalChannelSimRate_nonneg.{u, v, w} {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (κ : Kernel X Y) (n : ℕ) :
    0 ≤ optimalChannelSimRate.{u, v, w} μ κ n :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) <| Real.sInf_nonneg fun _ ⟨_, _, C, _, _, _, _,
    _, h⟩ ↦ h ▸ C.expectedLength_nonneg _
/-- Any exact prefix-free stochastic code for the $n$-fold product channel upper-bounds $R_n$. -/
theorem optimalChannelSimRate_le.{u, v, w} {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) (κ : Kernel X Y)
    (n : ℕ) (C : StochasticCode (Fin n → X) (Fin n → Y) Z) [IsProbabilityMeasure C.commonRandomness]
    (hm : ∀ x : Fin n → X, Measurable (C.simMap x))
    (hex : ∀ x : Fin n → X, C.simLaw x = Measure.pi fun i ↦ κ (x i))
    (hpf : ∀ z : Z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z))
    (hint : Integrable (fun p : (Fin n → X) × Z ↦ ((C.enc p.1 p.2).length : ℝ))
      ((Measure.pi fun _ : Fin n ↦ μ).prod C.commonRandomness)) :
    optimalChannelSimRate.{u, v, w} μ κ n ≤
      (n : ℝ)⁻¹ * C.expectedLength (Measure.pi fun _ : Fin n ↦ μ) :=
  mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ ⟨_, _, C', _, _, _, _, _, h⟩ ↦
    h ▸ C'.expectedLength_nonneg _⟩ ⟨Z, inferInstance, C, inferInstance, hm, hex, hpf, hint, rfl⟩)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma pmf_pi_toMeasure {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [(PMF.pi p).toMeasure_apply_singleton f (.singleton f), PMF.pi_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    ((p i).toMeasure_apply_singleton (f i) (.singleton (f i))).symm

private def oneHotCode {α : Type*} [Fintype α] (x : α) : List Bool :=
  let e := Fintype.equivFin α
  List.ofFn fun j : Fin (Fintype.card α) ↦ decide (j = e x)

private lemma oneHotCode_length {α : Type*} [Fintype α] (x : α) :
    (oneHotCode x).length = Fintype.card α := by
  simp [oneHotCode]

private lemma oneHotCode_injective {α : Type*} [Fintype α] :
    Function.Injective (oneHotCode (α := α)) := fun x₁ x₂ h ↦ by
  have hval := congrFun (List.ofFn_injective h) (Fintype.equivFin α x₁)
  exact (Fintype.equivFin α).injective (by simpa using hval)

private lemma oneHotCode_isPrefixFree {α : Type*} [Fintype α] :
    InformationTheory.IsPrefixFree (Set.range (oneHotCode (α := α))) := by
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hpre
  exact hpre.eq_of_length (by rw [oneHotCode_length, oneHotCode_length])

/-- Converse lower bound $I(X; Y) \le R_n$ on the optimal $n$-shot channel simulation rate for
finite alphabets. -/
theorem channelMutualInfoBits_le_optimalChannelSimRate.{u, v}
    {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (pYGivenX : X → PMF Y) {n : ℕ} (hn : 1 ≤ n) :
    let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
    channelMutualInfoBits pX.toMeasure κ ≤
      optimalChannelSimRate.{u, v, max u v} pX.toMeasure κ n := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  dsimp only
  let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
  have _ : IsMarkovKernel κ :=
    ⟨fun x ↦ by change IsProbabilityMeasure (pYGivenX x).toMeasure; infer_instance⟩
  have hneX : Nonempty X := ⟨pX.support_nonempty.choose⟩
  have _ : Nonempty (Fin n → X) := ⟨fun _ ↦ Classical.arbitrary X⟩
  let pXn : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ pX
  have hpXn : pXn.toMeasure = Measure.pi fun _ : Fin n ↦ pX.toMeasure := pmf_pi_toMeasure _
  let F : Type (max u v) := (Fin n → X) → (Fin n → Y)
  let dec0 : List Bool → (Fin n → X) := Function.invFun oneHotCode
  have hdec_enc : ∀ x : Fin n → X, dec0 (oneHotCode x) = x :=
    Function.leftInverse_invFun oneHotCode_injective
  let S : Set ℝ := { L : ℝ | ∃ (Z : Type (max u v)) (_ : MeasurableSpace Z)
    (C : StochasticCode (Fin n → X) (Fin n → Y) Z), IsProbabilityMeasure C.commonRandomness ∧
    (∀ x : Fin n → X, Measurable (C.simMap x)) ∧
    (∀ x : Fin n → X, C.simLaw x = Measure.pi fun i ↦ κ (x i)) ∧
    (∀ z : Z, InformationTheory.IsPrefixFree (Set.range fun x ↦ C.enc x z)) ∧
    Integrable (fun p : (Fin n → X) × Z ↦ ((C.enc p.1 p.2).length : ℝ))
      ((Measure.pi fun _ : Fin n ↦ pX.toMeasure).prod C.commonRandomness) ∧
    L = C.expectedLength (Measure.pi fun _ : Fin n ↦ pX.toMeasure) }
  have hS_ne : S.Nonempty := by
    let pZ : PMF F := PMF.pi fun x : Fin n → X ↦ PMF.pi fun i : Fin n ↦ pYGivenX (x i)
    let C₀ : StochasticCode (Fin n → X) (Fin n → Y) F :=
      { commonRandomness := pZ.toMeasure
        enc := fun x _ ↦ oneHotCode x
        dec := fun s f ↦ f (dec0 s) }
    have hsim0 : ∀ x : Fin n → X, C₀.simMap x = Function.eval x := fun x ↦
      funext fun f ↦ by simp [C₀, StochasticCode.simMap_def, hdec_enc]
    refine ⟨C₀.expectedLength (Measure.pi fun _ : Fin n ↦ pX.toMeasure),
      F, inferInstance, C₀, inferInstance,
      fun x ↦ by rw [hsim0 x]; exact measurable_pi_apply x,
      fun x ↦ ?_, fun _ ↦ oneHotCode_isPrefixFree, Integrable.of_finite, rfl⟩
    rw [StochasticCode.simLaw_def, hsim0 x]
    change pZ.toMeasure.map (Function.eval x) = Measure.pi fun i ↦ (pYGivenX (x i)).toMeasure
    rw [pmf_pi_toMeasure, (measurePreserving_eval _ x).map_eq, pmf_pi_toMeasure]
  have hS_lb : ∀ L ∈ S, (n : ℝ) * channelMutualInfoBits pX.toMeasure κ ≤ L := by
    rintro L ⟨Z, mZ, C, hprob, hm, hex, hpf, hint, rfl⟩
    let φ : Z → F := fun z x ↦ C.simMap x z
    have hφ : Measurable φ := measurable_pi_iff.mpr hm
    let μF : Measure F := C.commonRandomness.map φ
    have hμF_sum : ∑ f : F, μF {f} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, Measure.map_apply hφ .univ, preimage_univ,
        measure_univ]
    let pF : PMF F := PMF.ofFintype (fun f ↦ μF {f}) hμF_sum
    have hpF : pF.toMeasure = μF := Measure.ext_of_singleton fun f ↦ by
      rw [pF.toMeasure_apply_singleton f (.singleton f), PMF.ofFintype_apply]
    let C' : StochasticCode (Fin n → X) (Fin n → Y) F :=
      { commonRandomness := pF.toMeasure
        enc := fun x _ ↦ oneHotCode x
        dec := fun s f ↦ f (dec0 s) }
    have hsim' : ∀ (x : Fin n → X) (f : F), C'.simMap x f = f x := fun x f ↦ by
      simp [C', StochasticCode.simMap_def, hdec_enc]
    have hjoint : (C'.jointOutputPMF pXn pF).toMeasure =
        iidProductJoint n (pX.toMeasure ⊗ₘ κ) := by
      refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
      have heval : (pF.map fun f : F ↦ f x).toMeasure = Measure.pi fun i ↦ κ (x i) := by
        rw [← PMF.toMeasure_map _ _ (measurable_of_finite _), hpF,
          Measure.map_map (measurable_pi_apply x) hφ]
        exact hex x
      have hlhs : (C'.jointOutputPMF pXn pF).toMeasure {(x, y)} =
          ∏ i : Fin n, pX (x i) * pYGivenX (x i) (y i) := by
        rw [PMF.toMeasure_apply_singleton _ _ (.singleton _), jointOutputPMF_eq, PMF.bind_apply,
          tsum_fintype, Finset.sum_eq_single x
            (fun a _ hax ↦ by simp [PMF.map_apply, tsum_fintype, hax.symm]) (by simp)]
        have hmap_eq : (pF.map fun f ↦ (x, C'.simMap x f)) (x, y) = (pF.map fun f ↦ f x) y := by
          rw [PMF.map_apply, PMF.map_apply]
          exact tsum_congr fun f ↦ by simp [hsim']
        rw [hmap_eq, ← (pF.map fun f ↦ f x).toMeasure_apply_singleton y (.singleton y), heval,
          Measure.pi_singleton, PMF.pi_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          congr 1; exact (pYGivenX (x i)).toMeasure_apply_singleton (y i) (.singleton (y i))
      have hrhs : iidProductJoint n (pX.toMeasure ⊗ₘ κ) {(x, y)} =
          ∏ i : Fin n, pX (x i) * pYGivenX (x i) (y i) := by
        rw [iidProductJoint_def, Measure.map_apply (piSplitEquiv n X Y).measurable (.singleton _),
          show piSplitEquiv n X Y ⁻¹' {(x, y)} = {fun i ↦ (x i, y i)} by
            ext g; simp [piSplitEquiv_apply_eq, funext_iff, Prod.ext_iff, forall_and],
          Measure.pi_singleton]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Measure.compProd_apply (.singleton _), lintegral_fintype,
          Finset.sum_eq_single (x i) (fun a _ hax ↦ by
            have hpre : Prod.mk a ⁻¹' ({(x i, y i)} : Set (X × Y)) = ∅ := by ext b; simp [hax]
            simp [hpre]) (by simp)]
        have hpre : Prod.mk (x i) ⁻¹' ({(x i, y i)} : Set (X × Y)) = {y i} := by ext b; simp
        rw [hpre, pX.toMeasure_apply_singleton (x i) (.singleton (x i)), mul_comm]
        congr 1; exact (pYGivenX (x i)).toMeasure_apply_singleton (y i) (.singleton (y i))
      exact hlhs.trans hrhs.symm
    have hstep1 : (n : ℝ) * channelMutualInfoBits pX.toMeasure κ ≤
        C'.condOutputEntropyBits pXn pF := by
      rw [channelMutualInfoBits_def, ← mutualInfoBits_pi_const n (pX.toMeasure ⊗ₘ κ), ← hjoint]
      exact C'.mutualInfoBits_jointOutputPMF_le_condOutputEntropyBits pXn pF
    have hfib_eq : ∀ z : Z, C'.fiberOutputPMF pXn (φ z) = C.fiberOutputPMF pXn z := fun z ↦ by
      simp only [fiberOutputPMF_eq]; congr 1; funext x; exact hsim' x (φ z)
    have hstep2 : C'.condOutputEntropyBits pXn pF =
        ∫ z, pmfEntropyBase 2 (C.fiberOutputPMF pXn z) ∂C.commonRandomness := by
      rw [StochasticCode.condOutputEntropyBits_def]
      have hintF : ∫ f : F, pmfEntropyBase 2 (C'.fiberOutputPMF pXn f) ∂pF.toMeasure =
          ∑ f : F, (pF f).toReal * pmfEntropyBase 2 (C'.fiberOutputPMF pXn f) := by
        rw [integral_fintype Integrable.of_finite]
        exact Finset.sum_congr rfl fun f _ ↦ by
          rw [smul_eq_mul, Measure.real, pF.toMeasure_apply_singleton f (.singleton f)]
      rw [← hintF, hpF, integral_map hφ.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun z ↦ congrArg (pmfEntropyBase 2) (hfib_eq z))
    have hint_lhs : Integrable (fun z ↦ pmfEntropyBase 2 (C.fiberOutputPMF pXn z))
        C.commonRandomness := by
      have h1 : Integrable ((fun f : F ↦ pmfEntropyBase 2 (C'.fiberOutputPMF pXn f)) ∘ φ)
          C.commonRandomness :=
        (integrable_map_measure (measurable_of_finite _).aestronglyMeasurable hφ.aemeasurable).mp
          Integrable.of_finite
      exact h1.congr (Filter.Eventually.of_forall fun z ↦ by simp [hfib_eq z])
    have hint' : Integrable (fun p : (Fin n → X) × Z ↦ ((C.enc p.1 p.2).length : ℝ))
        (pXn.toMeasure.prod C.commonRandomness) := hpXn.symm ▸ hint
    have hstep3 : ∫ z, pmfEntropyBase 2 (C.fiberOutputPMF pXn z) ∂C.commonRandomness ≤
        C.expectedLength (Measure.pi fun _ : Fin n ↦ pX.toMeasure) := by
      rw [StochasticCode.expectedLength_def, ← hpXn, integral_prod_symm _ hint']
      refine integral_mono hint_lhs hint'.integral_prod_right fun z ↦ ?_
      refine (fiberOutputEntropyBits_le_expectedLength C pXn z (hpf z)).trans_eq ?_
      rw [integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [smul_eq_mul, Measure.real, pXn.toMeasure_apply_singleton x (.singleton x)]
    exact hstep1.trans (hstep2.symm ▸ hstep3)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) * channelMutualInfoBits pX.toMeasure κ ≤ sInf S := le_csInf hS_ne hS_lb
  change channelMutualInfoBits pX.toMeasure κ ≤ (n : ℝ)⁻¹ * sInf S
  rw [← inv_mul_cancel_left₀ hn_pos.ne' (channelMutualInfoBits pX.toMeasure κ)]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)

/-- If $I \le R_n$ and $1 \le n$, then `0 ≤ logRedundancySeq I R n`. -/
theorem logRedundancySeq_nonneg {I : ℝ} {R : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hlo : I ≤ R n) :
    0 ≤ logRedundancySeq I R n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hlo))
    (binaryLog_nonneg (by exact_mod_cast hn))
/-- Upper bound on `logRedundancySeq I R n` from $n R_n \le n I + \log_2(n I + 1) + c$. -/
theorem logRedundancySeq_le_upper {I c : ℝ} {R : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hhi : (n : ℝ) * R n ≤ (n : ℝ) * I + binaryLog ((n : ℝ) * I + 1) + c) :
    logRedundancySeq I R n ≤ (binaryLog ((n : ℝ) * I + 1) + c) / binaryLog n :=
  div_le_div_of_nonneg_right (by linarith) (binaryLog_pos (by exact_mod_cast (by omega : 1 < n))).le
/-- Upper bound separating the leading unit coefficient of $\log_2(n I + 1) / \log_2 n$. -/
theorem upper_logRedundancy_le_one_add {I c : ℝ} (hI : 0 ≤ I) {n : ℕ} (hn : 2 ≤ n) :
    (binaryLog ((n : ℝ) * I + 1) + c) / binaryLog n ≤
      1 + (binaryLog (I + 1) + c) / binaryLog n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < binaryLog n := binaryLog_pos hn1
  have hlog_le : binaryLog ((n : ℝ) * I + 1) ≤ binaryLog n + binaryLog (I + 1) :=
    (binaryLog_le_binaryLog (by positivity) (by nlinarith)).trans_eq
      (binaryLog_mul (by linarith) (by linarith))
  rw [one_add_div hlog.ne']; exact div_le_div_of_nonneg_right (by linarith) hlog.le
/-- General bounds $0 \le R^{\log} \le 1$ on asymptotic logarithmic redundancy (Section I). -/
theorem asymptoticLogRedundancy_bounds_zero_one {I c L : ℝ} {R : ℕ → ℝ} (hI : 0 ≤ I)
    (hlo : ∀ n : ℕ, 2 ≤ n → I ≤ R n)
    (hhi : ∀ n : ℕ, 2 ≤ n → (n : ℝ) * R n ≤ (n : ℝ) * I + binaryLog ((n : ℝ) * I + 1) + c)
    (hlim : asymptoticLogRedundancy I R L) : 0 ≤ L ∧ L ≤ 1 := by
  refine ⟨ge_of_tendsto hlim <| eventually_atTop.mpr ⟨2, fun n hn ↦
    logRedundancySeq_nonneg (by omega) (hlo n hn)⟩, ?_⟩
  have h0 : Tendsto (fun n : ℕ ↦ (binaryLog (I + 1) + c) / binaryLog n) atTop (nhds 0) := by
    simp_rw [binaryLog_eq_log_div_log_two, div_eq_mul_inv]
    simpa using (Tendsto.inv_tendsto_atTop <| Tendsto.atTop_mul_const (inv_pos.mpr log_two_pos)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
        (Real.log (I + 1) * (Real.log 2)⁻¹ + c)
  exact le_of_tendsto_of_tendsto hlim (by simpa using tendsto_const_nhds.add h0) <|
    eventually_atTop.mpr ⟨2, fun n hn ↦
      (logRedundancySeq_le_upper hn (hhi n hn)).trans (upper_logRedundancy_le_one_add hI hn)⟩

/-- Asymptotic convergence $R_n \to I$ from a logarithmic redundancy sandwich. -/
theorem tendsto_rate_of_log_sandwich {I c : ℝ} {R : ℕ → ℝ} (hI : 0 ≤ I)
    (hlo : ∀ n : ℕ, 2 ≤ n → I ≤ R n)
    (hhi : ∀ n : ℕ, 2 ≤ n → (n : ℝ) * R n ≤ (n : ℝ) * I + binaryLog ((n : ℝ) * I + 1) + c) :
    Tendsto R atTop (nhds I) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hconst_div : Tendsto (fun n : ℕ ↦ (binaryLog (I + 1) + c) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ ↦ I + (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2 +
      (binaryLog (I + 1) + c) / (n : ℝ)) atTop (nhds I) := by
    simpa using (tendsto_const_nhds.add (hlog_div.div_const (Real.log 2))).add hconst_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_atTop.mpr ⟨2, fun n hn ↦ hlo n hn⟩) (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_le : binaryLog ((n : ℝ) * I + 1) ≤ binaryLog n + binaryLog (I + 1) :=
    (binaryLog_le_binaryLog (by positivity) (by nlinarith)).trans_eq
      (binaryLog_mul (by linarith) (by linarith))
  have h1 : R n ≤ I + (binaryLog ((n : ℝ) * I + 1) + c) / (n : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hn0, mul_add, mul_div_cancel₀ _ hn0.ne']
    linarith [hhi n hn]
  have h2 : (binaryLog ((n : ℝ) * I + 1) + c) / (n : ℝ) ≤
      (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2 + (binaryLog (I + 1) + c) / (n : ℝ) := by
    have hrew : (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2 + (binaryLog (I + 1) + c) / (n : ℝ) =
        (binaryLog n + binaryLog (I + 1) + c) / (n : ℝ) := by
      simp_rw [binaryLog_eq_log_div_log_two]; field_simp [hn0.ne', log_two_pos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  linarith

/-! ### Section II-A: Singular Channels and Canonical Examples -/

private lemma pmf_bind_ne_zero_of_mul {X Y : Type*} {pX : PMF X} {pYGivenX : X → PMF Y}
    {x : X} {y : Y} (hpx : pX x ≠ 0) (hpy : pYGivenX x y ≠ 0) : (pX.bind pYGivenX) y ≠ 0 :=
  fun h0 ↦ mul_ne_zero hpx hpy <| le_antisymm
    (((by rw [PMF.bind_apply]; exact le_tsum (f := fun a ↦ pX a * pYGivenX a y) x :
      pX x * pYGivenX x y ≤ (pX.bind pYGivenX) y)).trans_eq h0) zero_le

private lemma compProd_rnDeriv_eq_kernel_rnDeriv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) (κ : Kernel X Y) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hAC : (μ ⊗ₘ κ) ≪ (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd) :
    (μ ⊗ₘ κ).rnDeriv ((μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd) =ᵐ[μ ⊗ₘ κ]
      (fun p ↦ κ.rnDeriv (Kernel.const X (μ ⊗ₘ κ).snd) p.1 p.2) ∧
    (∀ᵐ x ∂μ, κ x ≪ (μ ⊗ₘ κ).snd) := by
  let ρ := μ ⊗ₘ κ; let η := Kernel.const X ρ.snd
  have hprod : ρ.fst.prod ρ.snd = μ ⊗ₘ η := by
    rw [Measure.fst_compProd μ κ, Measure.compProd_const]
  have hAC' : μ ⊗ₘ κ ≪ μ ⊗ₘ η := hprod ▸ hAC
  refine ⟨?_, hAC'.kernel_of_compProd⟩
  change ρ.rnDeriv (ρ.fst.prod ρ.snd) =ᵐ[ρ] fun p ↦ κ.rnDeriv η p.1 p.2
  rw [hprod]
  exact hAC'.ae_eq (ProbabilityTheory.rnDeriv_measure_compProd_right μ κ η)

/-- General equivalence between fiberwise-a.e. singularity and `IsSingularJointMeasureWith`. -/
theorem ae_rnDeriv_iff_isSingularJointMeasureWith {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) (κ : Kernel X Y) (g : Y → ℝ≥0∞)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hAC : (μ ⊗ₘ κ) ≪ (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd) :
    (Measurable g ∧ ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (κ x).rnDeriv (μ ⊗ₘ κ).snd y = g y) ↔
      IsSingularJointMeasureWith (μ ⊗ₘ κ) g := by
  let ρ := μ ⊗ₘ κ; let η := Kernel.const X ρ.snd
  obtain ⟨hrn_comp, hk_ac⟩ := compProd_rnDeriv_eq_kernel_rnDeriv μ κ hAC
  refine and_congr_right fun hg ↦ ?_
  have hkern : (∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (κ x).rnDeriv ρ.snd y = g y) ↔
      (∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), κ.rnDeriv η x y = g y) :=
    ⟨fun h ↦ by
      filter_upwards [h, hk_ac] with x hx hx_ac
      filter_upwards [hx, hx_ac.ae_eq (κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x))]
        with _ hy heq; exact heq.trans hy,
     fun h ↦ by
      filter_upwards [h, hk_ac] with x hx hx_ac
      filter_upwards [hx, hx_ac.ae_eq (κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x))]
        with _ hy heq; exact heq.symm.trans hy⟩
  have hae : (∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), κ.rnDeriv η x y = g y) ↔
      ∀ᵐ p ∂ρ, κ.rnDeriv η p.1 p.2 = g p.2 :=
    (Measure.ae_compProd_iff (p := fun p : X × Y ↦ κ.rnDeriv η p.1 p.2 = g p.2)
      (measurableSet_eq_fun (Kernel.measurable_rnDeriv κ η) (hg.comp measurable_snd))).symm
  rw [hkern, hae]
  exact ⟨fun h ↦ by filter_upwards [h, hrn_comp] with _ hp hr; exact hr.trans hp,
    fun h ↦ by filter_upwards [h, hrn_comp] with _ hp hr; exact hr.symm.trans hp⟩

/-- Forward implication from `IsSingularChannelWith` to `IsSingularJointMeasureWith`. -/
theorem isSingularJointMeasureWith_of_isSingularChannelWith {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) (κ : Kernel X Y) (g : Y → ℝ≥0∞)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hAC : (μ ⊗ₘ κ) ≪ (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd)
    (hsing : IsSingularChannelWith μ κ g) :
    IsSingularJointMeasureWith (μ ⊗ₘ κ) g :=
  (ae_rnDeriv_iff_isSingularJointMeasureWith μ κ g hAC).mp hsing

/-- Equivalence between `IsSingularChannelWith` and `IsSingularJointMeasureWith` on any
countably generated product space (including all Polish spaces). -/
theorem isSingularChannelWith_iff_jointMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) (κ : Kernel X Y) (g : Y → ℝ≥0∞)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hAC : (μ ⊗ₘ κ) ≪ (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd) :
    IsSingularChannelWith μ κ g ↔ IsSingularJointMeasureWith (μ ⊗ₘ κ) g :=
  ae_rnDeriv_iff_isSingularJointMeasureWith μ κ g hAC

/-- For any singular discrete channel on a finite input alphabet, $g(y) \ge 1$ and $g(y) > 0$. -/
theorem one_le_singular_witness_pmf {X Y : Type*} [Finite X] {pX : PMF X} {pYGivenX : X → PMF Y}
    {g : Y → ℝ} (hsing : IsSingularPMFChannelWith pX pYGivenX g) {y : Y}
    (hy : (pX.bind pYGivenX) y ≠ 0) : 1 ≤ g y ∧ 0 < g y := by
  cases nonempty_fintype X; let pY := pX.bind pYGivenX
  have hpY_pos : 0 < (pY y).toReal := ENNReal.toReal_pos hy (pY.apply_ne_top y)
  have ⟨x₀, hx₀, hy₀⟩ : ∃ x₀ : X, pX x₀ ≠ 0 ∧ pYGivenX x₀ y ≠ 0 := by
    by_contra hall; push Not at hall; refine hy ?_; rw [PMF.bind_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : pX x = 0 <;> simp [hx, hall x]
  have hg_pos : 0 < g y := hsing x₀ y hx₀ hy₀ ▸
    div_pos (ENNReal.toReal_pos hy₀ ((pYGivenX x₀).apply_ne_top y)) hpY_pos
  have hle : (pY y).toReal ≤ g y * (pY y).toReal := calc
    (pY y).toReal = ∑ x : X, (pX x).toReal * (pYGivenX x y).toReal := by
      change ((pX.bind pYGivenX) y).toReal = _
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦
        ENNReal.mul_ne_top (pX.apply_ne_top x) ((pYGivenX x).apply_ne_top y)]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    _ ≤ ∑ x : X, (pX x).toReal * (g y * (pY y).toReal) := Finset.sum_le_sum fun x _ ↦ by
      by_cases hx : pX x = 0; · simp [hx]
      · by_cases hxy : pYGivenX x y = 0
        · simp only [hxy, ENNReal.toReal_zero, mul_zero]; positivity
        · rw [(div_eq_iff hpY_pos.ne').mp (hsing x y hx hxy)]
    _ = g y * (pY y).toReal := by rw [← Finset.sum_mul, pX.sum_toReal_eq_one, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩
/-- Bridge from discrete `IsSingularPMFChannelWith` to measure-theoretic `IsSingularChannelWith`. -/
theorem isSingularChannelWith_of_isSingularPMFChannelWith {X Y : Type*}
    [Finite X] [Finite Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {pX : PMF X} {pYGivenX : X → PMF Y} {g : Y → ℝ}
    (hsing : IsSingularPMFChannelWith pX pYGivenX g) :
    IsSingularChannelWith pX.toMeasure (Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure)
      (fun y ↦ ENNReal.ofReal (g y)) := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  let κ : Kernel X Y := Kernel.ofFunOfCountable fun x ↦ (pYGivenX x).toMeasure
  have _ : IsMarkovKernel κ :=
    ⟨fun x ↦ by change IsProbabilityMeasure (pYGivenX x).toMeasure; infer_instance⟩
  have hsnd : (pX.toMeasure ⊗ₘ κ).snd = (pX.bind pYGivenX).toMeasure := by
    ext s hs; rw [Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs),
      pX.toMeasure_bind_apply pYGivenX s hs, lintegral_fintype, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [pX.toMeasure_apply_singleton x (.singleton x), mul_comm]; rfl
  refine ⟨measurable_of_finite _, ?_⟩
  have hx_ae : ∀ᵐ x ∂pX.toMeasure, pX x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using
      (by rw [PMF.toMeasure_apply_fintype]
          exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : pX x =
            0 <;> simp [Set.indicator, hx] :
        pX.toMeasure {x : X | pX x = 0} = 0)
  filter_upwards [hx_ae] with x hpx
  have hy_ae : ∀ᵐ y ∂(κ x), pYGivenX x y ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using
      (by change (pYGivenX x).toMeasure {y : Y | pYGivenX x y = 0} = 0
          rw [PMF.toMeasure_apply_fintype]
          exact Finset.sum_eq_zero fun y _ ↦ by
            by_cases hy : pYGivenX x y = 0 <;> simp [Set.indicator, hy] :
        (κ x) {y : Y | pYGivenX x y = 0} = 0)
  filter_upwards [hy_ae] with y hpy
  have hac : (pYGivenX x).toMeasure ≪ (pX.bind pYGivenX).toMeasure :=
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [pX.toMeasure_bind_apply pYGivenX s hs, tsum_fintype, Finset.sum_eq_zero_iff] at h0
      exact (mul_eq_zero.mp (h0 x (Finset.mem_univ x))).resolve_left hpx
  have hpY_ne := pmf_bind_ne_zero_of_mul hpx hpy
  have hlint := Measure.setLIntegral_rnDeriv hac (s := {y})
  rw [lintegral_singleton, (pYGivenX x).toMeasure_apply_singleton y (.singleton y),
    (pX.bind pYGivenX).toMeasure_apply_singleton y (.singleton y)] at hlint
  rw [hsnd]
  change (pYGivenX x).toMeasure.rnDeriv (pX.bind pYGivenX).toMeasure y = ENNReal.ofReal (g y)
  have hrn_eq :
      (pYGivenX x).toMeasure.rnDeriv (pX.bind pYGivenX).toMeasure y =
        (pYGivenX x) y / (pX.bind pYGivenX) y :=
    (ENNReal.eq_div_iff hpY_ne ((pX.bind pYGivenX).apply_ne_top y)).mpr
      (by simpa [mul_comm] using hlint)
  rw [hrn_eq, ← hsing x y hpx hpy,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hpY_ne ((pX.bind pYGivenX).apply_ne_top y)),
    ENNReal.ofReal_toReal ((pYGivenX x).apply_ne_top y),
    ENNReal.ofReal_toReal ((pX.bind pYGivenX).apply_ne_top y)]
private lemma nnreal_bernoulli_apply_true (p : ℝ≥0) (hp : p ≤ 1) :
    (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩).toPMF true =
      (p : ℝ≥0∞) := by
  rw [Measure.toPMF_apply, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem
    (⟨(p : ℝ), p.2, hp⟩ : unitInterval) (measurableSet_singleton true) rfl (by decide)]; rfl
private lemma nnreal_bernoulli_apply_false (p : ℝ≥0) (hp : p ≤ 1) :
    (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩).toPMF false =
      ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.toPMF_apply, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem
    (⟨(p : ℝ), p.2, hp⟩ : unitInterval) (measurableSet_singleton false) (by decide) rfl]
  congr 1; ext; exact (NNReal.coe_sub hp).symm
private lemma nnreal_bernoulli_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩).toPMF b =
      if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  cases b <;> [exact nnreal_bernoulli_apply_false p hp; exact nnreal_bernoulli_apply_true p hp]
/-- Transition `PMF` of the Binary Erasure Channel (BEC) on `Option Bool`. -/
def becChannelPMF (ε : ℝ≥0) (x : Bool) : PMF (Option Bool) :=
  (ProbabilityTheory.bernoulliMeasure true false
    ⟨((1 - ε : ℝ≥0) : ℝ), NNReal.coe_nonneg _, mod_cast (tsub_le_self : 1 - ε ≤ 1)⟩).toPMF.map
    (fun b : Bool ↦ if b then some x else none)
@[simp] lemma becChannelPMF_apply_some_self (ε : ℝ≥0) (x : Bool) :
    becChannelPMF ε x (some x) = ((1 - ε : ℝ≥0) : ℝ≥0∞) := by
  simp [becChannelPMF, PMF.map_apply, tsum_fintype, nnreal_bernoulli_apply]
@[simp] lemma becChannelPMF_apply_some_not (ε : ℝ≥0) (x : Bool) :
    becChannelPMF ε x (some (!x)) = 0 := by
  cases x <;> simp [becChannelPMF, PMF.map_apply, tsum_fintype]
@[simp] lemma becChannelPMF_apply_none (ε : ℝ≥0) (hε : ε ≤ 1) (x : Bool) :
    becChannelPMF ε x none = (ε : ℝ≥0∞) := by
  simp [becChannelPMF, PMF.map_apply, tsum_fintype, nnreal_bernoulli_apply,
    tsub_tsub_cancel_of_le hε]
/-- Explicit singularity witness for the Binary Erasure Channel with input bias $p$. -/
def becSingularityWitness (p : ℝ≥0) : Option Bool → ℝ
  | some true => 1 / (p : ℝ) | some false => 1 / ((1 - p : ℝ≥0) : ℝ) | none => 1
/-- **The Binary Erasure Channel is singular** (Section II-A, line 165): discrete `PMF` form. -/
theorem isSingularChannel_bec (p ε : ℝ≥0) (hp : p ≤ 1) (hε : ε ≤ 1) :
    IsSingularPMFChannelWith
      (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩).toPMF
      (becChannelPMF ε) (becSingularityWitness p) ∧
    IsSingularPMFChannel
      (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩).toPMF
      (becChannelPMF ε) := by
  have hw : IsSingularPMFChannelWith
      (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩).toPMF
      (becChannelPMF ε) (becSingularityWitness p) := fun x y _ hpy ↦ by
    cases y with
    | none =>
      have hε_r : (ε : ℝ) ≠ 0 := fun h0 ↦
        hpy (by rw [becChannelPMF_apply_none ε hε]; exact_mod_cast h0)
      have hmarg : (ProbabilityTheory.bernoulliMeasure true false
          ⟨(p : ℝ), p.2, hp⟩).toPMF.bind (becChannelPMF ε) none = (ε : ℝ≥0∞) := by
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, nnreal_bernoulli_apply_true p hp,
          nnreal_bernoulli_apply_false p hp, becChannelPMF_apply_none ε hε,
          becChannelPMF_apply_none ε hε, ← add_mul, ← ENNReal.coe_add,
          add_tsub_cancel_of_le hp, ENNReal.coe_one, one_mul]
      rw [becChannelPMF_apply_none ε hε, hmarg, ENNReal.coe_toReal, div_self hε_r,
        becSingularityWitness]
    | some b =>
      by_cases hbx : b = x
      · subst hbx
        have h1ε : ((1 - ε : ℝ≥0) : ℝ) ≠ 0 := fun h0 ↦
          hpy (by rw [becChannelPMF_apply_some_self]; exact_mod_cast h0)
        rw [becChannelPMF_apply_some_self, show (ProbabilityTheory.bernoulliMeasure true false
            ⟨(p : ℝ), p.2, hp⟩).toPMF.bind (becChannelPMF ε) (some b) =
            (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩).toPMF b *
              ((1 - ε : ℝ≥0) : ℝ≥0∞) by
            rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
            cases b <;> simp [becChannelPMF, PMF.map_apply, tsum_fintype, nnreal_bernoulli_apply],
          ENNReal.toReal_mul, ENNReal.coe_toReal, mul_comm _ ((1 - ε : ℝ≥0) : ℝ),
          div_mul_eq_div_div, div_self h1ε]
        cases b
        · rw [nnreal_bernoulli_apply_false p hp, ENNReal.coe_toReal, becSingularityWitness]
        · rw [nnreal_bernoulli_apply_true p hp, ENNReal.coe_toReal, becSingularityWitness]
      · exact (hpy ((by cases b <;> cases x <;> simp_all : b = !x) ▸
          becChannelPMF_apply_some_not ε x)).elim
  exact ⟨hw, ⟨_, hw⟩⟩
/-- Discrete measurable space on `Option Bool` for the Binary Erasure Channel. -/
scoped instance instMeasurableSpaceOptionBool : MeasurableSpace (Option Bool) := ⊤
/-- Singleton measurability for `Option Bool` under `instMeasurableSpaceOptionBool`. -/
scoped instance instMeasurableSingletonClassOptionBool :
    MeasurableSingletonClass (Option Bool) := ⟨fun _ ↦ trivial⟩
/-- Measure-theoretic Markov kernel for the Binary Erasure Channel on `Bool → Option Bool`. -/
def becKernel (ε : ℝ≥0) : Kernel Bool (Option Bool) :=
  Kernel.ofFunOfCountable fun x ↦ (becChannelPMF ε x).toMeasure
/-- **Measure-theoretic singularity of the Binary Erasure Channel** (Section II-A, line 165). -/
theorem isSingularChannel_bec_measure (p ε : ℝ≥0) (hp : p ≤ 1) (hε : ε ≤ 1) :
    IsSingularChannelWith
      (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩) (becKernel ε)
      (fun y ↦ ENNReal.ofReal (becSingularityWitness p y)) ∧
    IsSingularChannel
      (ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, hp⟩) (becKernel ε) :=
  have hw := Measure.toPMF_toMeasure (μ := ProbabilityTheory.bernoulliMeasure true false
    ⟨(p : ℝ), p.2, hp⟩) ▸
    isSingularChannelWith_of_isSingularPMFChannelWith (isSingularChannel_bec p ε hp hε).1
  ⟨hw, ⟨_, hw⟩⟩

/-! #### Genuine Measure-Theoretic Additive Uniform Channel ($Y = X + U$) -/

/-- Conditional Lebesgue density $\frac{1}{2} \mathbf{1}_{(x-1, x+1]}(y)$ of $Y = X + U$. -/
def additiveUniformCondDensity (x y : ℝ) : ℝ :=
  TauCeti.Probability.uniformPDFReal (x - 1) (x + 1) y
/-- Genuine Markov kernel $\kappa(x) = \mathrm{Unif}(x - 1, x + 1)$ of $Y = X + U$. -/
def additiveUniformKernel : Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦ TauCeti.Probability.uniformMeasure (x - 1) (x + 1))
    (TauCeti.Probability.measurable_uniformMeasure.comp
      ((measurable_id.sub_const 1).prodMk (measurable_id.add_const 1)))
instance instIsMarkovKernelAdditiveUniformKernel : IsMarkovKernel additiveUniformKernel :=
  ⟨fun x ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)⟩
/-- Marginal output Lebesgue density $f_Y(y) = \int f_{Y \mid X}(y \mid x) \, d\mu(x)$. -/
def additiveUniformMarginalDensity (μ : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ x, additiveUniformCondDensity x y ∂μ
/-- Singularity witness $g(y) = \frac{1/2}{f_Y(y)} \in [0, \infty]$ for the AUC. -/
def additiveUniformSingularityWitness (μ : Measure ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2 : ℝ) / ENNReal.ofReal (additiveUniformMarginalDensity μ y)

/-- `additiveUniformKernel x` equals `(uniformMeasure (-1) 1).map (fun u ↦ x + u)`. -/
theorem additiveUniformKernel_apply_eq_map (x : ℝ) :
    additiveUniformKernel x = (TauCeti.Probability.uniformMeasure (-1) 1).map (fun u ↦ x + u) := by
  ext s hs; rw [Measure.map_apply (measurable_const_add x) hs]
  change TauCeti.Probability.uniformMeasure (x - 1) (x + 1) s = _
  rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
    show (x + 1) - (x - 1) = (1 : ℝ) - (-1) by ring]; congr 1
  rw [show (fun u ↦ x + u) ⁻¹' s ∩ Set.Ioc (-1) 1 =
        (fun u ↦ x + u) ⁻¹' (s ∩ Set.Ioc (x - 1) (x + 1)) by
      ext u; simp only [mem_preimage, mem_inter_iff, mem_Ioc]; constructor <;>
        exact fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩,
    ← Measure.map_apply (measurable_const_add x) (hs.inter measurableSet_Ioc),
    (measurePreserving_add_left volume x).map_eq]
/-- `additiveUniformKernel x` is `volume` with density `additiveUniformCondDensity x`. -/
theorem additiveUniformKernel_apply_eq_withDensity (x : ℝ) :
    additiveUniformKernel x =
      volume.withDensity fun y ↦ ENNReal.ofReal (additiveUniformCondDensity x y) := by
  change TauCeti.Probability.uniformMeasure (x - 1) (x + 1) = _
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  exact congrArg _ (funext TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal)

private lemma measurable_uncurry_auc :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (additiveUniformCondDensity p.1 p.2) :=
  (show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (additiveUniformCondDensity p.1 p.2)) =
    fun p ↦ pdf.uniformPDF (Set.Ioc (p.1 - 1) (p.1 + 1)) p.2 volume from
    funext fun ⟨_, y⟩ ↦ (TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal y).symm) ▸
    TauCeti.Probability.measurable_uncurry_uniformPDF.comp
      (((measurable_fst.sub_const 1).prodMk (measurable_fst.add_const 1)).prodMk measurable_snd)
private lemma ofReal_aucMarginal (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    ENNReal.ofReal (additiveUniformMarginalDensity μ y) =
      ∫⁻ x, ENNReal.ofReal (additiveUniformCondDensity x y) ∂μ := by
  have hbd : ∀ x, 0 ≤ additiveUniformCondDensity x y ∧ additiveUniformCondDensity x y ≤ 1 / 2 :=
    fun x ↦ by dsimp [additiveUniformCondDensity]; by_cases h : y ∈ Set.Ioc (x - 1) (x + 1) <;>
      [rw [TauCeti.Probability.uniformPDFReal_of_mem h];
       rw [TauCeti.Probability.uniformPDFReal_of_notMem h]] <;> norm_num
  have hmeas : Measurable fun x : ℝ ↦ additiveUniformCondDensity x y :=
    (show (fun x ↦ additiveUniformCondDensity x y) = fun x ↦
      (ENNReal.ofReal (additiveUniformCondDensity x y)).toReal from
      funext fun x ↦ (ENNReal.toReal_ofReal (hbd x).1).symm) ▸
      ENNReal.measurable_toReal.comp
        (measurable_uncurry_auc.comp (measurable_id.prodMk (measurable_const (a := y))))
  exact ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hmeas.aestronglyMeasurable
    (1 / 2) <| .of_forall fun x ↦ by rw [Real.norm_of_nonneg (hbd x).1]; exact (hbd x).2)
    (.of_forall fun x ↦ (hbd x).1)
private lemma measurable_ofReal_aucMarginal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable fun y ↦ ENNReal.ofReal (additiveUniformMarginalDensity μ y) := by
  simp_rw [ofReal_aucMarginal]; exact measurable_uncurry_auc.lintegral_prod_left'
private lemma ac_withDensity {α : Type*} [MeasurableSpace α] {ν₁ ν₂ : Measure α} {f : α → ℝ≥0∞}
    (hf : Measurable f) (h12 : ν₁ ≪ ν₂) (h0 : ν₁ {a | f a = 0} = 0) : ν₁ ≪ ν₂.withDensity f :=
  Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ by
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hf.aemeasurable] at hzero
    refine measure_mono_null (fun a ha ↦ ?_) (measure_union_null h0 (h12 (ae_iff.mp hzero)))
    by_cases h : f a = 0; exacts [Or.inl h, Or.inr fun imp ↦ h (imp ha)]
/-- Marginal output law of the additive uniform channel under any probability measure $\mu$. -/
theorem snd_compProd_additiveUniformKernel (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ ⊗ₘ additiveUniformKernel).snd =
      volume.withDensity fun y ↦ ENNReal.ofReal (additiveUniformMarginalDensity μ y) := by
  ext s hs
  rw [Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs), withDensity_apply _ hs]
  simp_rw [show ∀ x, Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s from fun _ ↦ rfl,
    additiveUniformKernel_apply_eq_withDensity, withDensity_apply _ hs, ofReal_aucMarginal]
  exact lintegral_lintegral_swap measurable_uncurry_auc.aemeasurable

/-- **Genuine measure-theoretic singularity of the Additive Uniform Channel** (Section II-A,
line 165): holds for any probability measure $\mu$ on $\mathbb{R}$ as `IsSingularChannelWith`,
`IsSingularChannel`, `IsSingularJointMeasureWith`, `IsSingularJointMeasure`, and jointly measurable
`Kernel.rnDeriv`. -/
theorem isSingularChannel_additiveUniform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsSingularChannelWith μ additiveUniformKernel (additiveUniformSingularityWitness μ) ∧
    IsSingularChannel μ additiveUniformKernel ∧
    IsSingularJointMeasureWith (μ ⊗ₘ additiveUniformKernel)
      (additiveUniformSingularityWitness μ) ∧
    IsSingularJointMeasure (μ ⊗ₘ additiveUniformKernel) ∧
    (∀ᵐ p ∂(μ ⊗ₘ additiveUniformKernel),
      additiveUniformKernel.rnDeriv (Kernel.const ℝ (μ ⊗ₘ additiveUniformKernel).snd) p.1 p.2 =
      additiveUniformSingularityWitness μ p.2) := by
  let κ := additiveUniformKernel; let ρ := μ ⊗ₘ κ; let P_Y := ρ.snd
  let g := additiveUniformSingularityWitness μ; have hmf := measurable_ofReal_aucMarginal μ
  have hmf2 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (additiveUniformMarginalDensity μ p.2) :=
    hmf.comp measurable_snd
  have hP_Y : P_Y = volume.withDensity fun y ↦
      ENNReal.ofReal (additiveUniformMarginalDensity μ y) := snd_compProd_additiveUniformKernel μ
  have hwd : ∀ (M : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ≥0∞), Measurable f →
      (∀ s, MeasurableSet s → M s = ∫⁻ x, ∫⁻ y in Prod.mk x ⁻¹' s, f (x, y) ∂volume ∂μ) →
      M = (μ.prod volume).withDensity f := fun M f hf hM ↦ by
    ext s hs; rw [hM s hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ (hf.indicator hs).aemeasurable]
    refine lintegral_congr fun x ↦ by
      rw [← lintegral_indicator (hs.preimage measurable_prodMk_left)]
      exact lintegral_congr fun y ↦ by by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
  have hρ_wd : ρ = (μ.prod volume).withDensity fun p ↦
      ENNReal.ofReal (additiveUniformCondDensity p.1 p.2) := hwd _ _ measurable_uncurry_auc
    fun s hs ↦ (Measure.compProd_apply hs).trans <| lintegral_congr fun x ↦ by
      rw [additiveUniformKernel_apply_eq_withDensity,
        withDensity_apply _ (hs.preimage measurable_prodMk_left)]
  have hprod_wd : ρ.fst.prod P_Y = (μ.prod volume).withDensity fun p ↦
      ENNReal.ofReal (additiveUniformMarginalDensity μ p.2) := hwd _ _ hmf2 fun s hs ↦ by
    rw [Measure.fst_compProd μ κ, hP_Y, Measure.prod_apply hs]
    exact lintegral_congr fun x ↦ withDensity_apply _ (hs.preimage measurable_prodMk_left)
  have hρ_ac : ρ ≪ μ.prod volume := hρ_wd ▸ withDensity_absolutelyContinuous _ _
  have hprod_ac : ρ.fst.prod P_Y ≪ μ.prod volume := hprod_wd ▸ withDensity_absolutelyContinuous _ _
  let S0 : Set ℝ := {y | ENNReal.ofReal (additiveUniformMarginalDensity μ y) = 0}
  have hS0 : MeasurableSet S0 := hmf (.singleton 0)
  have hρS0 : ρ (Prod.snd ⁻¹' S0) = 0 := (Measure.snd_apply hS0).symm.trans <|
    (by rw [hP_Y, withDensity_apply _ hS0] : P_Y S0 = _) ▸ setLIntegral_eq_zero hS0 fun _ hy ↦ hy
  have hρ_ac_prod : ρ ≪ ρ.fst.prod P_Y := by rw [hprod_wd]; exact ac_withDensity hmf2 hρ_ac hρS0
  have hmem_ae : ∀ᵐ p ∂ρ, p.2 ∈ Set.Ioc (p.1 - 1) (p.1 + 1) := by
    have hms : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (p.1 - 1) (p.1 + 1)} :=
      (measurableSet_lt (measurable_fst.sub_const 1) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const 1))
    rw [Measure.ae_compProd_iff hms]
    exact Filter.Eventually.of_forall fun _ ↦ TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hjoint_ae : ∀ᵐ p ∂ρ, ρ.rnDeriv (ρ.fst.prod P_Y) p = g p.2 := by
    filter_upwards [hρ_ac_prod.ae_eq (Measure.rnDeriv_eq_div hρ_ac hprod_ac),
      hρ_ac.ae_eq (hρ_wd.symm ▸ Measure.rnDeriv_withDensity (μ.prod volume) measurable_uncurry_auc),
      hρ_ac.ae_eq (hprod_wd.symm ▸ Measure.rnDeriv_withDensity (μ.prod volume) hmf2), hmem_ae]
      with p hd hn hde hm
    rw [hd, hn, hde, show additiveUniformCondDensity p.1 p.2 = 1 / 2 by
      dsimp [additiveUniformCondDensity]
      rw [TauCeti.Probability.uniformPDFReal_of_mem hm]; norm_num]; rfl
  have hkrn_ae : ∀ᵐ p ∂ρ, κ.rnDeriv (Kernel.const ℝ P_Y) p.1 p.2 = g p.2 := by
    filter_upwards [hjoint_ae, hρ_ac_prod.ae_eq ((show ρ.fst.prod P_Y = μ ⊗ₘ Kernel.const ℝ P_Y by
      rw [Measure.fst_compProd μ κ, Measure.compProd_const]) ▸
      ProbabilityTheory.rnDeriv_measure_compProd_right μ κ (Kernel.const ℝ P_Y))]
      with _ hj hc; exact hc.symm.trans hj
  have hfib_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (κ x).rnDeriv P_Y y = g y := by
    have h0 : ∀ᵐ x ∂μ, κ x S0 = 0 := (lintegral_eq_zero_iff (κ.measurable_coe hS0)).mp <|
      (Measure.compProd_apply (measurable_snd hS0)).symm.trans hρS0
    filter_upwards [Measure.ae_ae_of_ae_compProd hkrn_ae, h0] with x hx hx0
    have hAC : κ x ≪ P_Y := by
      rw [hP_Y]; exact ac_withDensity hmf
        ((additiveUniformKernel_apply_eq_withDensity x) ▸ withDensity_absolutelyContinuous _ _) hx0
    filter_upwards [hx, hAC.ae_eq (κ.rnDeriv_eq_rnDeriv_measure (η := Kernel.const ℝ P_Y) (a := x))]
      with _ hy heq; exact heq.symm.trans hy
  exact ⟨⟨measurable_const.div hmf, hfib_ae⟩, ⟨g, measurable_const.div hmf, hfib_ae⟩,
    ⟨measurable_const.div hmf, hjoint_ae⟩, ⟨g, measurable_const.div hmf, hjoint_ae⟩, hkrn_ae⟩
/-- Transition `PMF` of the Binary Symmetric Channel (BSC) on `Bool`. -/
def bscChannelPMF (ε : ℝ≥0) (hε : ε ≤ 1) (x : Bool) : PMF Bool :=
  (ProbabilityTheory.bernoulliMeasure true false ⟨(ε : ℝ), ε.2, hε⟩).toPMF.map
    (fun e : Bool ↦ xor x e)
/-- **The Binary Symmetric Channel is non-singular** for $\varepsilon \in (0, 1) \setminus \{1/2\}$
under uniform input $X \sim \mathrm{Bern}(1/2)$. -/
theorem not_isSingularChannel_bsc (ε : ℝ≥0) (hε : ε ≤ 1)
    (hε_pos : 0 < (ε : ℝ)) (hε_lt : (ε : ℝ) < 1) (hε_ne : (ε : ℝ) ≠ 1 / 2) :
    ¬IsSingularPMFChannel
      (ProbabilityTheory.bernoulliMeasure true false
        ⟨((1 / 2 : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by norm_num⟩).toPMF
      (bscChannelPMF ε hε) := by
  rintro ⟨g, hg⟩
  have htt : bscChannelPMF ε hε true true = ((1 - ε : ℝ≥0) : ℝ≥0∞) := by
    simp [bscChannelPMF, PMF.map_apply, tsum_fintype, nnreal_bernoulli_apply ε hε]
  have hft : bscChannelPMF ε hε false true = (ε : ℝ≥0∞) := by
    simp [bscChannelPMF, PMF.map_apply, tsum_fintype, nnreal_bernoulli_apply ε hε]
  have hmarg : (ProbabilityTheory.bernoulliMeasure true false
      ⟨((1 / 2 : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by norm_num⟩).toPMF.bind
      (bscChannelPMF ε hε) true = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      nnreal_bernoulli_apply_true (1 / 2 : ℝ≥0) (by norm_num),
      nnreal_bernoulli_apply_false (1 / 2 : ℝ≥0) (by norm_num), htt, hft,
      show (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = 1 / 2 by ext; push_cast; norm_num, ← mul_add,
      ← ENNReal.coe_add, tsub_add_cancel_of_le hε, ENNReal.coe_one, mul_one]
  have h1 := hg true true (by
    rw [nnreal_bernoulli_apply_true (1 / 2 : ℝ≥0) (by norm_num)]
    exact ENNReal.coe_ne_zero.mpr (by norm_num)) (by
    rw [htt]; exact_mod_cast (by
      rw [NNReal.coe_sub hε, NNReal.coe_one]; linarith : ((1 - ε : ℝ≥0) : ℝ) ≠ 0))
  have h2 := hg false true (by
    rw [nnreal_bernoulli_apply_false (1 / 2 : ℝ≥0) (by norm_num),
      show (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = 1 / 2 by ext; push_cast; norm_num]
    exact ENNReal.coe_ne_zero.mpr (by norm_num))
    (by rw [hft]; exact_mod_cast hε_pos.ne')
  rw [htt, hmarg, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hε, NNReal.coe_one] at h1
  rw [hft, hmarg, ENNReal.coe_toReal, ENNReal.coe_toReal] at h2
  have heq : 1 - (ε : ℝ) = (ε : ℝ) :=
    (div_left_inj₀ (show ((1 / 2 : ℝ≥0) : ℝ) ≠ 0 by norm_num)).mp (h1.trans h2.symm)
  exact hε_ne (by linarith)

/-! ### Section III & Appendix A: Genuine Stage-3 Rejection Sampling Bounds (eqs. (19)–(22)) -/

/-- **Stage-3 Rejection Sampling Upper Bound** (Appendix A, lines 464–466). -/
theorem bbrs_stage3_density_ratio_le {Δ r γ rX : ℝ}
    (hΔ : 0 < Δ) (hr : 0 < r) (hrX : 0 < rX) (hγ : γ = deltaQuantizer Δ (binaryLog r)) :
    r < bbrsUpperBoundGamma Δ γ ∧ r / rX < bbrsUpperBound Δ γ rX ∧
      r / rX ≤ bbrsUpperBound Δ γ rX := by
  have hr_lt : r < bbrsUpperBoundGamma Δ γ := by
    rw [← rpow_two_binaryLog hr, bbrsUpperBoundGamma_def, hγ]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two_real (lt_deltaQuantizer_add hΔ (binaryLog r))
  have hdiv := bbrsUpperBound_def Δ γ rX ▸ div_lt_div_of_pos_right hr_lt hrX
  exact ⟨hr_lt, hdiv, hdiv.le⟩
/-- Quantized log-density ratio map $\Gamma(y) = Q_\Delta(\log_2 g(y))$ (Section III, line 333). -/
def bbrsGammaFn {Y : Type*} (Δ : ℝ) (g : Y → ℝ) (y : Y) : ℝ := deltaQuantizer Δ (binaryLog (g y))

/-- **Appendix A Stage-3 Conditional PMF Ratio Identity** (eqs. (19)–(21), lines 457–460). -/
theorem bbrs_pmf_stage3_ratio_eq {X Y : Type*} {pX : PMF X} {pYGivenX : X → PMF Y} {g : Y → ℝ}
    (hsing : IsSingularPMFChannelWith pX pYGivenX g) (Δ : ℝ) {x : X} {y : Y} {γ : ℝ}
    (hpx : pX x ≠ 0) (hpy : pYGivenX x y ≠ 0) (hfib : bbrsGammaFn Δ g y = γ)
    (hγ : ((pX.bind pYGivenX).map (bbrsGammaFn Δ g)) γ ≠ 0)
    (hγx : ((pYGivenX x).map (bbrsGammaFn Δ g)) γ ≠ 0) :
    ((pYGivenX x).fiberCond (bbrsGammaFn Δ g) γ hγx y).toReal /
        ((pX.bind pYGivenX).fiberCond (bbrsGammaFn Δ g) γ hγ y).toReal =
      (((pX.bind pYGivenX).map (bbrsGammaFn Δ g)) γ).toReal /
          (((pYGivenX x).map (bbrsGammaFn Δ g)) γ).toReal *
        ((pYGivenX x y).toReal / ((pX.bind pYGivenX) y).toReal) ∧
    ((pYGivenX x).fiberCond (bbrsGammaFn Δ g) γ hγx y).toReal /
        ((pX.bind pYGivenX).fiberCond (bbrsGammaFn Δ g) γ hγ y).toReal =
      g y / ((((pYGivenX x).map (bbrsGammaFn Δ g)) γ).toReal /
        (((pX.bind pYGivenX).map (bbrsGammaFn Δ g)) γ).toReal) := by
  let pY := pX.bind pYGivenX; let f := bbrsGammaFn Δ g
  have hpY := (ENNReal.toReal_pos (pmf_bind_ne_zero_of_mul hpx hpy) (pY.apply_ne_top y)).ne'
  have hpΓ := (ENNReal.toReal_pos hγ ((pY.map f).apply_ne_top γ)).ne'
  have hpΓx := (ENNReal.toReal_pos hγx (((pYGivenX x).map f).apply_ne_top γ)).ne'
  have hmem : y ∈ f ⁻¹' {γ} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hfib)
  have hr : ((pYGivenX x).fiberCond f γ hγx y).toReal / (pY.fiberCond f γ hγ y).toReal =
      (pY.map f γ).toReal / ((pYGivenX x).map f γ).toReal *
        ((pYGivenX x y).toReal / (pY y).toReal) := by
    rw [PMF.fiberCond_apply, PMF.fiberCond_apply, Set.indicator_of_mem hmem,
      Set.indicator_of_mem hmem, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]; field_simp [hpY, hpΓ, hpΓx]
  exact ⟨hr, by
    dsimp only [pY, f] at hr hpΓ hpΓx
    rw [hr, hsing x y hpx hpy]
    field_simp [hpΓ, hpΓx]⟩
/-- **Appendix A Stage-3 Conditional PMF Ratio Upper Bound** (eq. (22), lines 464–466). -/
theorem bbrs_pmf_stage3_ratio_le {X Y : Type*} {pX : PMF X} {pYGivenX : X → PMF Y} {g : Y → ℝ}
    (hsing : IsSingularPMFChannelWith pX pYGivenX g) {Δ : ℝ} (hΔ : 0 < Δ) {x : X} {y : Y} {γ : ℝ}
    (hpx : pX x ≠ 0) (hpy : pYGivenX x y ≠ 0) (hfib : bbrsGammaFn Δ g y = γ)
    (hγ : ((pX.bind pYGivenX).map (bbrsGammaFn Δ g)) γ ≠ 0)
    (hγx : ((pYGivenX x).map (bbrsGammaFn Δ g)) γ ≠ 0) :
    ((pYGivenX x).fiberCond (bbrsGammaFn Δ g) γ hγx y).toReal /
        ((pX.bind pYGivenX).fiberCond (bbrsGammaFn Δ g) γ hγ y).toReal <
      bbrsUpperBound Δ γ ((((pYGivenX x).map (bbrsGammaFn Δ g)) γ).toReal /
        (((pX.bind pYGivenX).map (bbrsGammaFn Δ g)) γ).toReal) ∧
    ((pYGivenX x).fiberCond (bbrsGammaFn Δ g) γ hγx y).toReal /
        ((pX.bind pYGivenX).fiberCond (bbrsGammaFn Δ g) γ hγ y).toReal ≤
      bbrsUpperBound Δ γ ((((pYGivenX x).map (bbrsGammaFn Δ g)) γ).toReal /
        (((pX.bind pYGivenX).map (bbrsGammaFn Δ g)) γ).toReal) := by
  have hgy : 0 < g y := hsing x y hpx hpy ▸
    div_pos (ENNReal.toReal_pos hpy ((pYGivenX x).apply_ne_top y))
      (ENNReal.toReal_pos (pmf_bind_ne_zero_of_mul hpx hpy) ((pX.bind pYGivenX).apply_ne_top y))
  have hbd := bbrs_stage3_density_ratio_le hΔ hgy
    (div_pos (ENNReal.toReal_pos hγx (((pYGivenX x).map _).apply_ne_top γ))
      (ENNReal.toReal_pos hγ (((pX.bind pYGivenX).map _).apply_ne_top γ))) hfib.symm
  rw [(bbrs_pmf_stage3_ratio_eq hsing Δ hpx hpy hfib hγ hγx).2]; exact ⟨hbd.2.1, hbd.2.2⟩
/-- Measurable fiber $E_\gamma = \{y \in Y \mid Q_\Delta(\log_2 g(y)) = \gamma\}$. -/
def bbrsGammaFiber {Y : Type*} (Δ : ℝ) (g : Y → ℝ≥0∞) (γ : ℝ) : Set Y :=
  {y : Y | deltaQuantizer Δ (binaryLog (g y).toReal) = γ}
/-- The fiber $E_\gamma$ is measurable whenever $g : Y \to [0, \infty]$ is measurable. -/
theorem measurableSet_bbrsGammaFiber {Y : Type*} [MeasurableSpace Y]
    {g : Y → ℝ≥0∞} (hg : Measurable g) (Δ γ : ℝ) : MeasurableSet (bbrsGammaFiber Δ g γ) :=
  (show Measurable fun y ↦ deltaQuantizer Δ (binaryLog (g y).toReal) by
    simp_rw [deltaQuantizer_def, binaryLog_eq_log_div_log_two]
    exact measurable_const.mul ((measurable_from_top.comp Int.measurable_floor).comp
      (((Real.measurable_log.comp (ENNReal.measurable_toReal.comp hg)).div_const _).div_const Δ)))
    (.singleton γ)

private lemma cond_ac_restrict {α : Type*} [MeasurableSpace α] (ν : Measure α) (E : Set α) :
    ν[|E] ≪ ν.restrict E :=
  Measure.AbsolutelyContinuous.mk fun _ _ h0 ↦ by simp [ProbabilityTheory.cond, h0]
private lemma rnDeriv_restrict_restrict {α : Type*} [MeasurableSpace α]
    (ν₁ ν₂ : Measure α) [SigmaFinite ν₁] [SigmaFinite ν₂] {E : Set α} (hE : MeasurableSet E) :
    (ν₁.restrict E).rnDeriv (ν₂.restrict E) =ᵐ[ν₂.restrict E] ν₁.rnDeriv ν₂ := by
  have h1 : ν₁ ≪ ν₁ + ν₂ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have h2 : ν₂ ≪ ν₁ + ν₂ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hre : ∀ ν : Measure α, ν.restrict E ≪ ν := fun _ ↦
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hr2 := (hre ν₂).trans h2
  filter_upwards [Measure.rnDeriv_eq_div (ξ := ν₁ + ν₂) ((hre ν₁).trans h1) hr2,
    (hre ν₂).ae_eq (Measure.rnDeriv_eq_div (ξ := ν₁ + ν₂) h1 h2),
    hr2.ae_eq (Measure.rnDeriv_restrict ν₁ (ν₁ + ν₂) hE),
    hr2.ae_eq (Measure.rnDeriv_restrict ν₂ (ν₁ + ν₂) hE), ae_restrict_mem hE] with _ d1 d2 a b h
  rw [d1, a, b, Set.indicator_of_mem h, Set.indicator_of_mem h, ← d2]
/-- **Appendix A Stage-3 Conditional Radon–Nikodym Identity** (eqs. (19)–(21), lines 457–460). -/
theorem bbrs_measure_stage3_rnDeriv_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    {g : Y → ℝ≥0∞} (hg : Measurable g) (Δ γ : ℝ) (x : X)
    (hκE : κ x (bbrsGammaFiber Δ g γ) ≠ 0) (hYE : (μ ⊗ₘ κ).snd (bbrsGammaFiber Δ g γ) ≠ 0) :
    ((κ x)[|bbrsGammaFiber Δ g γ]).rnDeriv ((μ ⊗ₘ κ).snd[|bbrsGammaFiber Δ g γ])
      =ᵐ[(μ ⊗ₘ κ).snd[|bbrsGammaFiber Δ g γ]]
    fun y ↦ ((μ ⊗ₘ κ).snd (bbrsGammaFiber Δ g γ) / κ x (bbrsGammaFiber Δ g γ)) *
      (κ x).rnDeriv (μ ⊗ₘ κ).snd y := by
  let E := bbrsGammaFiber Δ g γ; let P_Y := (μ ⊗ₘ κ).snd; have hac := cond_ac_restrict P_Y E
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top' ((κ x).restrict E) (P_Y[|E])
      (ENNReal.inv_ne_top.mpr hκE),
    hac.ae_eq (Measure.rnDeriv_smul_right_of_ne_top' ((κ x).restrict E) (P_Y.restrict E)
      (ENNReal.inv_ne_zero.mpr (measure_ne_top P_Y E)) (ENNReal.inv_ne_top.mpr hYE)),
    hac.ae_eq (rnDeriv_restrict_restrict (κ x) P_Y (measurableSet_bbrsGammaFiber hg Δ γ))]
    with y hyL hyR hyRR
  change (((κ x E)⁻¹ • (κ x).restrict E).rnDeriv (P_Y[|E])) y = _; rw [hyL]
  change (κ x E)⁻¹ * (((κ x).restrict E).rnDeriv ((P_Y E)⁻¹ • P_Y.restrict E)) y = _; rw [hyR]
  change (κ x E)⁻¹ * (((P_Y E)⁻¹)⁻¹ * _) = _; rw [inv_inv, hyRR, div_eq_mul_inv]; ring
/-- **Appendix A Stage-3 Conditional Radon–Nikodym Upper Bound** (eq. (22), lines 464–466). -/
theorem bbrs_measure_stage3_rnDeriv_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    {g : Y → ℝ≥0∞} (hsing : IsSingularChannelWith μ κ g) (hg_fin : ∀ y : Y, g y ≠ ⊤)
    {Δ : ℝ} (hΔ : 0 < Δ) (γ : ℝ) (hYE : (μ ⊗ₘ κ).snd (bbrsGammaFiber Δ g γ) ≠ 0) :
    ∀ᵐ x ∂μ, κ x (bbrsGammaFiber Δ g γ) ≠ 0 →
      ∀ᵐ y ∂((μ ⊗ₘ κ).snd[|bbrsGammaFiber Δ g γ]),
        ((κ x)[|bbrsGammaFiber Δ g γ]).rnDeriv ((μ ⊗ₘ κ).snd[|bbrsGammaFiber Δ g γ]) y ≤
          ENNReal.ofReal (bbrsUpperBound Δ γ ((κ x (bbrsGammaFiber Δ g γ)).toReal /
            ((μ ⊗ₘ κ).snd (bbrsGammaFiber Δ g γ)).toReal)) := by
  let E := bbrsGammaFiber Δ g γ; let P_Y := (μ ⊗ₘ κ).snd; have hac := cond_ac_restrict P_Y E
  have hE : MeasurableSet E := measurableSet_bbrsGammaFiber hsing.1 Δ γ
  have hY_pos : 0 < (P_Y E).toReal := ENNReal.toReal_pos hYE (measure_ne_top _ _)
  filter_upwards [hsing.2] with x hx hκE
  have hle_g : ∀ᵐ y ∂P_Y, (κ x).rnDeriv P_Y y ≤ g y := by
    have hlint : ∫⁻ y in {y | g y < (κ x).rnDeriv P_Y y}, (κ x).rnDeriv P_Y y ∂P_Y = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le _).trans_eq
        (measure_mono_null (fun _ hy ↦ (ne_of_lt hy).symm) (ae_iff.mp hx))) zero_le
    filter_upwards [(setLIntegral_eq_zero_iff' (measurableSet_lt hsing.1 (Measure.measurable_rnDeriv
      _ _)) (Measure.measurable_rnDeriv _ _).aemeasurable).mp hlint] with _ hy
    by_contra hlt; push Not at hlt; simp [hy hlt] at hlt
  have hκ_pos : 0 < (κ x E).toReal := ENNReal.toReal_pos hκE (measure_ne_top _ _)
  filter_upwards [bbrs_measure_stage3_rnDeriv_eq μ κ hsing.1 Δ γ x hκE hYE,
    ae_iff.mpr ((hac.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
      (ae_iff.mp hle_g)), ae_iff.mpr (hac (ae_iff.mp (ae_restrict_mem hE)))] with y hy_eq hy_le hyE
  rw [hy_eq]; refine (mul_le_mul_right hy_le _).trans ?_
  by_cases hgy0 : g y = 0; · simp [hgy0]
  · rw [show P_Y E / κ x E = ENNReal.ofReal ((P_Y E).toReal / (κ x E).toReal) by
        rw [ENNReal.ofReal_div_of_pos hκ_pos, ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)],
      ← ENNReal.ofReal_toReal (hg_fin y), ← ENNReal.ofReal_mul (div_nonneg hY_pos.le hκ_pos.le)]
    exact ENNReal.ofReal_le_ofReal <| (show (P_Y E).toReal / (κ x E).toReal * (g y).toReal =
      (g y).toReal / ((κ x E).toReal / (P_Y E).toReal) by field_simp [hκ_pos.ne', hY_pos.ne']) ▸
      (bbrs_stage3_density_ratio_le hΔ (ENNReal.toReal_pos hgy0 (hg_fin y))
        (div_pos hκ_pos hY_pos) hyE.symm).2.2
private lemma rnDeriv_mul_rnDeriv_toReal_eq_one {X : Type*} [MeasurableSpace X]
    (P_X P_XGivenGamma : Measure X) [IsProbabilityMeasure P_X]
    [IsProbabilityMeasure P_XGivenGamma] (hAC' : P_XGivenGamma ≪ P_X) :
    ∀ᵐ x ∂P_XGivenGamma,
      (P_X.rnDeriv P_XGivenGamma x).toReal * (P_XGivenGamma.rnDeriv P_X x).toReal = 1 := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv hAC', Measure.rnDeriv_self P_XGivenGamma]
    with x hmul hself
  have h1 : P_X.rnDeriv P_XGivenGamma x * P_XGivenGamma.rnDeriv P_X x = 1 := by
    rw [mul_comm]; exact hmul.trans hself
  simpa [ENNReal.toReal_mul] using congrArg ENNReal.toReal h1
/-- Conditional expectation identity $\mathbb{E}[M(\Gamma, X) \mid \Gamma = \gamma] = M(\gamma)$
(measure-theoretic form, Section III-A, line 383). -/
theorem integral_bbrsUpperBound_rnDeriv {X : Type*} [MeasurableSpace X]
    (P_X P_XGivenGamma : Measure X) [IsProbabilityMeasure P_X]
    [IsProbabilityMeasure P_XGivenGamma]
    (hAC : P_X ≪ P_XGivenGamma) (hAC' : P_XGivenGamma ≪ P_X) (Δ γ : ℝ) :
    (∫ x, bbrsUpperBound Δ γ ((P_XGivenGamma.rnDeriv P_X x).toReal) ∂P_XGivenGamma) =
      bbrsUpperBoundGamma Δ γ := by
  simp_rw [bbrsUpperBound_def, div_eq_mul_inv]
  rw [integral_congr_ae (by
      filter_upwards [rnDeriv_mul_rnDeriv_toReal_eq_one P_X P_XGivenGamma hAC'] with x hx
      rw [← eq_inv_of_mul_eq_one_left hx]),
    integral_const_mul, Measure.integral_toReal_rnDeriv hAC, probReal_univ, mul_one]
/-- Conditional expectation inequality $\mathbb{E}[M(\Gamma, X) \mid \Gamma = \gamma] \le M(\gamma)$
under only $P_{X \mid \Gamma = \gamma} \ll P_X$ (Section III-A, line 383). -/
theorem integral_bbrsUpperBound_rnDeriv_le {X : Type*} [MeasurableSpace X]
    (P_X P_XGivenGamma : Measure X) [IsProbabilityMeasure P_X]
    [IsProbabilityMeasure P_XGivenGamma]
    (hAC' : P_XGivenGamma ≪ P_X) (Δ γ : ℝ) :
    (∫ x, bbrsUpperBound Δ γ ((P_XGivenGamma.rnDeriv P_X x).toReal) ∂P_XGivenGamma) ≤
      bbrsUpperBoundGamma Δ γ := by
  simp_rw [bbrsUpperBound_def, div_eq_mul_inv]
  rw [integral_congr_ae (by
      filter_upwards [rnDeriv_mul_rnDeriv_toReal_eq_one P_X P_XGivenGamma hAC'] with x hx
      rw [← eq_inv_of_mul_eq_one_left hx]),
    integral_const_mul]
  have hle : ∫ x, (P_X.rnDeriv P_XGivenGamma x).toReal ∂P_XGivenGamma ≤ P_X.real Set.univ := by
    have h := Measure.setIntegral_toReal_rnDeriv_le (μ := P_X) (ν := P_XGivenGamma)
      (measure_ne_top P_X Set.univ)
    rwa [Measure.restrict_univ] at h
  rw [probReal_univ] at hle
  simpa using mul_le_mul_of_nonneg_left hle (bbrsUpperBoundGamma_pos Δ γ).le
/-- Conditional expectation identity $\mathbb{E}[M(\Gamma, X) \mid \Gamma = \gamma] = M(\gamma)$
(discrete `PMF` form, Section III-A, line 383). -/
theorem sum_pmf_bbrsUpperBound_eq {X : Type*} [Fintype X]
    (pX pXGivenGamma : PMF X) (hsupp : ∀ x : X, pXGivenGamma x ≠ 0) (Δ γ : ℝ) :
    (∑ x : X, (pXGivenGamma x).toReal *
      bbrsUpperBound Δ γ ((pXGivenGamma x).toReal / (pX x).toReal)) =
      bbrsUpperBoundGamma Δ γ := by
  rw [Finset.sum_congr rfl fun x _ ↦ show (pXGivenGamma x).toReal *
      bbrsUpperBound Δ γ ((pXGivenGamma x).toReal / (pX x).toReal) =
      bbrsUpperBoundGamma Δ γ * (pX x).toReal by
        have hne := (ENNReal.toReal_pos (hsupp x) (pXGivenGamma.apply_ne_top x)).ne'
        rw [bbrsUpperBound_def]; field_simp, ← Finset.mul_sum, pX.sum_toReal_eq_one, mul_one]

end Papers.arxiv_2604_06055
