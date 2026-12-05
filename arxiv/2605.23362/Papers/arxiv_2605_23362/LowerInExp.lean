module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.BetaPerturbation
public import Papers.arxiv_2605_23362.KnownUpper

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# In-Expectation Local Minimax Lower Bounds and Bhatia–Davis Counterexample

Formalization of `005Lower.tex` §5.2 and `904Proof-Lower-inexp.tex` (`arXiv:2605.23362v1`):
Assouad's lemma (`assouadMix`, `assouad_lemma`), adaptive KL (`avgPullCount`, `assouad_adaptive`),
sign error (`sign_error_le`), Theorem 5.2 (`lower_bound_exp_{lintegral,integral}`,
`lower_bound_exp_moment_{lintegral,integral}`), and the Bhatia–Davis counterexample
(`bhatia_davis_variance_le`, `lower_bound_exp_bhatia_davis_counterexample`).

## Formalization notes
Theorem 5.2 (`005Lower.tex`) omits `s⋆_k ∈ (0, R)` and `max_j σ_{k,j}^2 ≤ R_k^2 / 2`
(`904Proof-Lower-inexp.tex`); `lower_bound_exp_bhatia_davis_counterexample` violates it.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Assouad's Lemma and Adaptive KL Bound -/

private abbrev coordSlice (K : ℕ) (b : Bool) (k : Fin K) : Finset (Fin K → Bool) :=
  Finset.univ.filter fun v ↦ v k = b
private abbrev flipCoord {K : ℕ} (k : Fin K) (v : Fin K → Bool) : Fin K → Bool :=
  Function.update v k (!v k)
private lemma flipCoord_idem {K : ℕ} (k : Fin K) (v : Fin K → Bool) :
    flipCoord k (flipCoord k v) = v := by ext i; by_cases h : i = k <;> simp [flipCoord, h]
private lemma coordSlice_disjoint {K : ℕ} (k : Fin K) :
    Disjoint (coordSlice K true k) (coordSlice K false k) :=
  Finset.disjoint_filter.mpr fun _ _ ht hf ↦ by simp [ht] at hf
private lemma coordSlice_union {K : ℕ} (k : Fin K) :
    coordSlice K true k ∪ coordSlice K false k = Finset.univ := by
  ext v; simp only [coordSlice, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases v k <;> simp
private lemma inv_pow_two_eq {K : ℕ} (k : Fin K) :
    ((2 ^ K : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) * ((2 ^ (K - 1) : ℕ) : ℝ)⁻¹ := by
  have h : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel k.pos, pow_succ']
  rw [h, Nat.cast_mul, Nat.cast_ofNat, mul_inv]; ring
private lemma card_coordSlice {K : ℕ} (b : Bool) (k : Fin K) :
    (coordSlice K b k).card = 2 ^ (K - 1) := by
  have hbij : (coordSlice K true k).card = (coordSlice K false k).card := Finset.card_bij
    (fun v _ ↦ flipCoord k v) (fun _ hv ↦ by simp_all [coordSlice, flipCoord])
    (fun _ _ _ _ h ↦ by simpa [flipCoord_idem] using congrArg (flipCoord k) h)
    (fun w hw ↦ ⟨flipCoord k w, by simp_all [coordSlice, flipCoord], flipCoord_idem k w⟩)
  have hsum : (coordSlice K true k).card + (coordSlice K false k).card = 2 ^ K := by
    rw [← Finset.card_union_of_disjoint (coordSlice_disjoint k), coordSlice_union k,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel k.pos, pow_succ']
  cases b <;> omega
private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (A : Set Ω) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Coordinate-`b` uniform mixture probability measure `\bar{P}_{b,k}` over `{v : v_k = b}`. -/
noncomputable def assouadMix {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : (Fin K → Bool) → Measure Ω) (b : Bool) (k : Fin K) : Measure Ω :=
  ((2 ^ (K - 1) : ℕ) : ℝ≥0)⁻¹ • ∑ v ∈ Finset.univ.filter (fun v ↦ v k = b), P v
lemma assouadMix_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : (Fin K → Bool) → Measure Ω) (b : Bool) (k : Fin K) : assouadMix P b k =
      ((2 ^ (K - 1) : ℕ) : ℝ≥0)⁻¹ • ∑ v ∈ Finset.univ.filter (fun v ↦ v k = b), P v := by rfl
instance instIsProbabilityMeasureAssouadMix {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : (Fin K → Bool) → Measure Ω) [∀ v, IsProbabilityMeasure (P v)] (b : Bool) (k : Fin K) :
    IsProbabilityMeasure (assouadMix P b k) where
  measure_univ := by
    rw [assouadMix_def, smul_apply, measure_finset_sum_apply, ENNReal.smul_def, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, card_coordSlice, nsmul_eq_mul, mul_one,
      ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_one]; congr 1
    rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_one,
      inv_mul_cancel₀ (by positivity)]

/-- Signed hypercube perturbation `(v ⊙ Δ)_k = +Δ_k` if `v_k = true` and `-Δ_k` otherwise. -/
def hypercubeShift {K : ℕ} (v : Fin K → Bool) (Δ : Fin K → ℝ) (k : Fin K) : ℝ :=
  if v k then Δ k else -(Δ k)
@[simp] lemma hypercubeShift_apply {K : ℕ} (v : Fin K → Bool) (Δ : Fin K → ℝ) (k : Fin K) :
    hypercubeShift v Δ k = if v k then Δ k else -(Δ k) := by rfl
lemma abs_hypercubeShift {K : ℕ} (v : Fin K → Bool) (Δ : Fin K → ℝ) (k : Fin K) :
    |hypercubeShift v Δ k| = |Δ k| := by by_cases hv : v k <;> simp [hv]

/-- **Lemma D.1 (Assouad's Lemma)**: coordinatewise KL lower bound. -/
theorem assouad_lemma {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : (Fin K → Bool) → Measure Ω) [∀ v, IsProbabilityMeasure (P v)]
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k) {vhat : Ω → Fin K → Bool} (hvhat : Measurable vhat)
    (hkl_tf : ∀ k : Fin K, klDiv (assouadMix P true k) (assouadMix P false k) ≠ ⊤)
    (hkl_ft : ∀ k : Fin K, klDiv (assouadMix P false k) (assouadMix P true k) ≠ ⊤) :
    (1 / 4 : ℝ) * ∑ k : Fin K, w k * Real.exp (-min
        (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
        (klDiv (assouadMix P false k) (assouadMix P true k)).toReal) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v : Fin K → Bool,
        ∫ ω, (∑ k : Fin K, if vhat ω k ≠ v k then w k else 0) ∂(P v) := by
  classical
  have hm_eq (k : Fin K) (b : Bool) (A : Set Ω) : (assouadMix P b k).real A =
      ((2 ^ (K - 1) : ℕ) : ℝ)⁻¹ * ∑ v ∈ coordSlice K b k, (P v).real A := by
    rw [assouadMix_def, measureReal_def, smul_apply, measure_finset_sum_apply, ENNReal.smul_def,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      ENNReal.toReal_sum fun v _ ↦ measure_ne_top (P v) A]; rfl
  have hcoord (k : Fin K) : (1 / 4 : ℝ) * (w k * Real.exp (-min
      (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
      (klDiv (assouadMix P false k) (assouadMix P true k)).toReal)) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v : Fin K → Bool, w k * (P v).real {ω | vhat ω k ≠ v k} := by
    let s : Set Ω := {ω | vhat ω k = true}
    have hs : MeasurableSet s := ((measurable_pi_apply k).comp hvhat) (MeasurableSet.singleton true)
    have hsum : (assouadMix P true k).real sᶜ + (assouadMix P false k).real s =
        ((2 ^ (K - 1) : ℕ) : ℝ)⁻¹ * ∑ v, (P v).real {ω | vhat ω k ≠ v k} := by
      rw [hm_eq k true sᶜ, hm_eq k false s, ← mul_add, ← coordSlice_union k,
        Finset.sum_union (coordSlice_disjoint k)]; congr 1
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v hv ↦ by
        have hv' : v k = true := (Finset.mem_filter.mp hv).2
        rw [show sᶜ = {ω | vhat ω k ≠ v k} by ext ω; cases vhat ω k <;> simp [s, hv']])
        (Finset.sum_congr rfl fun v hv ↦ by
          have hv' : v k = false := (Finset.mem_filter.mp hv).2
          rw [show s = {ω | vhat ω k ≠ v k} by ext ω; cases vhat ω k <;> simp [s, hv']])
    have hbh1 := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add (hkl_tf k) hs
    have hbh2 := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add (hkl_ft k) hs.compl
    rw [compl_compl, add_comm ((assouadMix P false k).real s)] at hbh2
    have hmin : (1 / 2 : ℝ) * Real.exp (-min
        (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
        (klDiv (assouadMix P false k) (assouadMix P true k)).toReal) ≤
        ((2 ^ (K - 1) : ℕ) : ℝ)⁻¹ * ∑ v, (P v).real {ω | vhat ω k ≠ v k} := by
      rw [← hsum]; rcases le_total (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
          (klDiv (assouadMix P false k) (assouadMix P true k)).toReal with hle | hle
      · rw [min_eq_left hle]; simpa [one_div] using hbh1
      · rw [min_eq_right hle]; simpa [one_div] using hbh2
    refine ((mul_le_mul_of_nonneg_left hmin (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hw k))).trans_eq' (by ring)).trans_eq ?_
    simp_rw [inv_pow_two_eq k, mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hcoord k).trans_eq ?_
  rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin K → Bool)))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hm (k : Fin K) : MeasurableSet {ω : Ω | vhat ω k = v k} :=
    ((measurable_pi_apply k).comp hvhat) (MeasurableSet.singleton (v k))
  have hfun (k : Fin K) : (fun ω : Ω ↦ if vhat ω k ≠ v k then w k else 0) =
      {ω : Ω | vhat ω k = v k}ᶜ.indicator (fun _ ↦ w k) := funext fun ω ↦ by simp [Set.indicator]
  have hind (k : Fin K) : w k * (P v).real {ω | vhat ω k ≠ v k} =
      ∫ ω, (if vhat ω k ≠ v k then w k else 0) ∂(P v) := by
    rw [hfun k, show {ω : Ω | vhat ω k ≠ v k} = {ω | vhat ω k = v k}ᶜ from rfl,
      integral_indicator_const (w k) (hm k).compl, smul_eq_mul, mul_comm]
  simp_rw [hind]
  rw [← integral_finsetSum _ fun k _ ↦ hfun k ▸ (integrable_const (w k)).indicator (hm k).compl]

/-- Hypercube-averaged expected pull count `\bar{N}_{k,j}`. -/
noncomputable def avgPullCount {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : (Fin K → Bool) → Fin K → Fin J → Measure ℝ) (k : Fin K) (j : Fin J) : ℝ :=
  ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v : Fin K → Bool, ∫ h, (pullCount h k j : ℝ) ∂trajMeasure alg (ν v)
lemma avgPullCount_def {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : (Fin K → Bool) → Fin K → Fin J → Measure ℝ) (k : Fin K) (j : Fin J) :
    avgPullCount alg ν k j = ((2 ^ K : ℕ) : ℝ)⁻¹ *
      ∑ v : Fin K → Bool, ∫ h, (pullCount h k j : ℝ) ∂trajMeasure alg (ν v) := by rfl
lemma avgPullCount_nonneg {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : (Fin K → Bool) → Fin K → Fin J → Measure ℝ) (k : Fin K) (j : Fin J) :
    0 ≤ avgPullCount alg ν k j :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_pullCount_nonneg _ k j)
lemma ae_trajMeasure_totalCost_iff {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] {c : Fin J → ℝ}
    {B : ℝ} : (∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) ↔
      (∀ᵐ h ∂(trajMeasure alg ν), totalCost c h ≤ B) := by
  have hm : MeasurableSet {h : Hist K J T | ¬totalCost c h ≤ B} :=
    (measurableSet_le (measurable_totalCost c) measurable_const).compl
  rw [ae_iff, ae_iff, show {ω : Hist K J T × (Fin K → ℝ) | ¬totalCost c ω.1 ≤ B} =
      Prod.fst ⁻¹' {h : Hist K J T | ¬totalCost c h ≤ B} from rfl,
    ← Measure.fst_apply hm, fst_runMeasure alg ν]

private lemma assouadMix_beta_kl_dir {K J T : ℕ} {R : ℝ} {s₀ Δ : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} (alg : SequentialAlgorithm K J T) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : ∀ k, |Δ k| ≤ betaRadius R s₀ k / 2) (b : Bool) (k : Fin K) :
    let ν := fun v ↦ betaPerturbEnv R s₀ σ (hypercubeShift v Δ)
    let P := fun v ↦ runMeasure alg (ν v)
    have : ∀ v k' j', IsProbabilityMeasure (ν v k' j') := fun v k' j' ↦
      isProbabilityMeasure_betaPerturbEnv (hs₀ k') (hσ_pos k' j') (hσ_le k' j')
        (by rw [abs_hypercubeShift]; exact hΔ k')
    klDiv (assouadMix P b k) (assouadMix P (!b) k) ≠ ⊤ ∧
      (klDiv (assouadMix P b k) (assouadMix P (!b) k)).toReal ≤ betaKLConst2 * ∑ j : Fin J,
        (((2 ^ (K - 1) : ℕ) : ℝ)⁻¹ * ∑ v ∈ coordSlice K b k,
          ∫ h, (pullCount h k j : ℝ) ∂trajMeasure alg (ν v)) * (Δ k) ^ 2 / (σ k j) ^ 2 := by
  intro ν P _; let w : ℝ≥0 := ((2 ^ (K - 1) : ℕ) : ℝ≥0)⁻¹
  have hw_sum : ∑ _v ∈ coordSlice K b k, w = 1 := by
    rw [Finset.sum_const, card_coordSlice, nsmul_eq_mul, ← NNReal.coe_inj, NNReal.coe_mul,
      NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_one, mul_inv_cancel₀ (by positivity)]
  have hmix_neg : assouadMix P (!b) k = ∑ v ∈ coordSlice K b k, w • P (flipCoord k v) := by
    rw [assouadMix_def, Finset.smul_sum]
    exact (Finset.sum_bij (fun v _ ↦ flipCoord k v) (fun _ hv ↦ by simp_all [coordSlice, flipCoord])
      (fun _ _ _ _ h ↦ by simpa [flipCoord_idem] using congrArg (flipCoord k) h)
      (fun u hu ↦ ⟨flipCoord k u, by simp_all [coordSlice, flipCoord], flipCoord_idem k u⟩)
      (fun _ _ ↦ rfl)).symm
  have hkl_conv : klDiv (assouadMix P b k) (assouadMix P (!b) k) ≤
      ∑ v ∈ coordSlice K b k, (w : ℝ≥0∞) * klDiv (P v) (P (flipCoord k v)) := by
    rw [assouadMix_def, Finset.smul_sum, hmix_neg]; exact klDiv_finset_sum_le hw_sum
  have hcf : ∀ v k' j', klDiv (ν v k' j') (ν (flipCoord k v) k' j') ≠ ⊤ := fun v k' j' ↦
    klDiv_betaPerturbEnv_ne_top (hs₀ k') (hσ_pos k' j') (hσ_le k' j')
      (by rw [abs_hypercubeShift]; exact hΔ k') (by rw [abs_hypercubeShift]; exact hΔ k')
  have hPf : ∀ v, klDiv (P v) (P (flipCoord k v)) ≠ ⊤ := fun v ↦ klDiv_runMeasure_ne_top alg (hcf v)
  have hsf : ∑ v ∈ coordSlice K b k, (w : ℝ≥0∞) * klDiv (P v) (P (flipCoord k v)) ≠ ⊤ := ne_of_lt <|
    ENNReal.sum_lt_top.mpr fun v _ ↦ (ENNReal.mul_ne_top ENNReal.coe_ne_top (hPf v)).lt_top
  refine ⟨ne_top_of_le_ne_top hsf hkl_conv, (ENNReal.toReal_mono hsf hkl_conv).trans ?_⟩
  rw [ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hPf v)]
  have hpt : ∀ v ∈ coordSlice K b k, (klDiv (P v) (P (flipCoord k v))).toReal ≤ betaKLConst2 *
      ∑ j : Fin J, (∫ h, (pullCount h k j : ℝ) ∂trajMeasure alg (ν v)) * (Δ k) ^ 2 / (σ k j) ^ 2 :=
    fun v hv ↦ by
      simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [toReal_klDiv_runMeasure_eq_sum alg (hcf v), Finset.sum_eq_single k
        (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [show ν v k' j = ν (flipCoord k v) k' j from
              betaPerturbEnv_congr_coord (by simp [hypercubeShift, flipCoord, hk']) j,
            klDiv_self, ENNReal.toReal_zero, mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hklj : (klDiv (ν v k j) (ν (flipCoord k v) k j)).toReal ≤
          betaKLConst2 * (Δ k) ^ 2 / (σ k j) ^ 2 := by
        dsimp only [ν]
        cases b
        · rw [betaPerturbEnv_congr_coord (Δ₁ := hypercubeShift v Δ) (Δ₂ := -Δ)
              (by simp [hypercubeShift, hv]) j,
            betaPerturbEnv_congr_coord (Δ₁ := hypercubeShift (flipCoord k v) Δ) (Δ₂ := Δ)
              (by simp [hypercubeShift, flipCoord, hv]) j]
          exact toReal_klDiv_betaPerturbEnv_neg_left_le (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k)
        · rw [betaPerturbEnv_congr_coord (Δ₁ := hypercubeShift v Δ) (Δ₂ := Δ)
              (by simp [hypercubeShift, hv]) j,
            betaPerturbEnv_congr_coord (Δ₁ := hypercubeShift (flipCoord k v) Δ) (Δ₂ := -Δ)
              (by simp [hypercubeShift, flipCoord, hv]) j]
          exact toReal_klDiv_betaPerturbEnv_neg_right_le (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k)
      exact (mul_le_mul_of_nonneg_left hklj (integral_pullCount_nonneg _ k j)).trans_eq (by ring)
  calc ∑ v ∈ coordSlice K b k, ((w : ℝ≥0∞) * klDiv (P v) (P (flipCoord k v))).toReal
      ≤ ∑ v ∈ coordSlice K b k, (w : ℝ) * (betaKLConst2 * ∑ j : Fin J,
          (∫ h, (pullCount h k j : ℝ) ∂trajMeasure alg (ν v)) * (Δ k) ^ 2 / (σ k j) ^ 2) :=
        Finset.sum_le_sum fun v hv ↦ by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
          exact mul_le_mul_of_nonneg_left (hpt v hv) w.coe_nonneg
    _ = _ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [w]; push_cast; ring

/-- **Lemma D.2**: adaptive KL and average budget bounds. -/
theorem assouad_adaptive {K J T : ℕ} {R B : ℝ} {s₀ Δ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} (alg : SequentialAlgorithm K J T) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : ∀ k, |Δ k| ≤ betaRadius R s₀ k / 2) (hcost : ∀ v : Fin K → Bool,
      ∀ᵐ h ∂trajMeasure alg (betaPerturbEnv R s₀ σ (hypercubeShift v Δ)), totalCost c h ≤ B) :
    let ν := fun v ↦ betaPerturbEnv R s₀ σ (hypercubeShift v Δ)
    let P := fun v ↦ runMeasure alg (ν v)
    (∀ k : Fin K, min (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
          (klDiv (assouadMix P false k) (assouadMix P true k)).toReal ≤
        betaKLConst2 * ∑ j : Fin J, avgPullCount alg ν k j * (Δ k) ^ 2 / (σ k j) ^ 2) ∧
      ∑ k : Fin K, ∑ j : Fin J, avgPullCount alg ν k j * c j ≤ B := by
  intro ν P
  have : ∀ v k j, IsProbabilityMeasure (ν v k j) := fun v k j ↦
    isProbabilityMeasure_betaPerturbEnv (hs₀ k) (hσ_pos k j) (hσ_le k j)
      (by rw [abs_hypercubeShift]; exact hΔ k)
  refine ⟨fun k ↦ ?_, ?_⟩
  · have ht := (assouadMix_beta_kl_dir alg hs₀ hσ_pos hσ_le hΔ true k).2
    have hf := (assouadMix_beta_kl_dir alg hs₀ hσ_pos hσ_le hΔ false k).2
    have hmin : min (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
        (klDiv (assouadMix P false k) (assouadMix P true k)).toReal ≤
        ((klDiv (assouadMix P true k) (assouadMix P false k)).toReal +
          (klDiv (assouadMix P false k) (assouadMix P true k)).toReal) / 2 := by
      linarith [min_le_left (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
        (klDiv (assouadMix P false k) (assouadMix P true k)).toReal, min_le_right
        (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
        (klDiv (assouadMix P false k) (assouadMix P true k)).toReal]
    refine hmin.trans ((div_le_div_of_nonneg_right (add_le_add ht hf) zero_lt_two.le).trans_eq ?_)
    rw [← mul_add, mul_div_assoc, ← Finset.sum_add_distrib, Finset.sum_div]
    refine congrArg (betaKLConst2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← add_div, ← add_mul, avgPullCount_def, ← mul_add,
      ← Finset.sum_union (coordSlice_disjoint k), coordSlice_union k, inv_pow_two_eq k]; ring
  · have hcost_v (v : Fin K → Bool) := expected_pullCount_cost_pairs_le_of_ae_runMeasure
      ((ae_trajMeasure_totalCost_iff alg (ν v)).mpr (hcost v))
    calc ∑ k, ∑ j, avgPullCount alg ν k j * c j
        = ∑ k, ∑ v, ∑ j, ((2 ^ K : ℕ) : ℝ)⁻¹ *
            (c j * ∫ h, (pullCount h k j : ℝ) ∂trajMeasure alg (ν v)) :=
          Finset.sum_congr rfl fun _ _ ↦ (by
            simp_rw [avgPullCount_def, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v, ∑ k, ∑ j,
            c j * ∫ h, (pullCount h k j : ℝ) ∂trajMeasure alg (ν v) := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      _ ≤ ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ _v : Fin K → Bool, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hcost_v v) (by positivity)
      _ = B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

/-! ### 2. Sign Error Lemma & Theorem 5.2
-/

/-- **Lemma D.3**: coordinatewise sign-error lower bound. -/
theorem sign_error_le {K : ℕ} {s₀ s_hat Δ : Fin K → ℝ} {v : Fin K → Bool} {k : Fin K}
    (hΔ : 0 ≤ Δ k) :
    (|Δ k| * if decide (s₀ k ≤ s_hat k) ≠ v k then (1 : ℝ) else 0) ≤
      |s_hat k - (s₀ k + if v k then Δ k else -Δ k)| := by
  rw [abs_of_nonneg hΔ]; cases hv : v k <;> by_cases hle : s₀ k ≤ s_hat k
  · simp only [hle, decide_true, Bool.true_eq_false, ne_eq, not_false_eq_true, ↓reduceIte,
      mul_one, Bool.false_eq_true]; exact (le_abs_self _).trans' (by linarith)
  · simp [hle]
  · simp [hle]
  · simp only [hle, decide_false, Bool.false_eq_true, ne_eq, not_false_eq_true, ↓reduceIte,
      mul_one]; exact (neg_le_abs _).trans' (by linarith)

/-- Sample-size threshold `B₀` in Theorem 5.2. -/
noncomputable def lowerExpThreshold {K J : ℕ} [NeZero K] [NeZero J] (p : ℝ≥0∞) (R : ℝ)
    (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : ℝ :=
  (∑ k : Fin K, (minCostVar σ c k) ^ (allocExp p)) * Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin K ↦ (minCostVar σ c k) ^ (1 - allocExp p) / (4 * (betaRadius R s₀ k) ^ 2))
lemma lowerExpThreshold_def {K J : ℕ} [NeZero K] [NeZero J] (p : ℝ≥0∞) (R : ℝ) (s₀ : Fin K → ℝ)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : lowerExpThreshold p R s₀ σ c =
      (∑ k : Fin K, (minCostVar σ c k) ^ (allocExp p)) * Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ (minCostVar σ c k) ^ (1 - allocExp p) / (4 * (betaRadius R s₀ k) ^ 2)) := by rfl

/-- Local neighborhood radius `ξ(B) = √(𝒜_p*(σ, c) / (16 B))` in Theorem 5.2. -/
noncomputable def lowerExpRadius {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (B : ℝ)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : ℝ := √(optimalAllocObj p σ c / (16 * B))
lemma lowerExpRadius_def {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (B : ℝ) (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) : lowerExpRadius p B σ c = √(optimalAllocObj p σ c / (16 * B)) := by rfl
lemma lowerExpRadius_nonneg {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (B : ℝ) (σ : Fin K → Fin J → ℝ)
    (c : Fin J → ℝ) : 0 ≤ lowerExpRadius p B σ c := Real.sqrt_nonneg _

/-- Universal constant `C₃ = exp(-betaKLConst2 / 16) / 16 > 0` in Theorem 5.2. -/
noncomputable def C₃ : ℝ := Real.exp (-betaKLConst2 / 16) / 16
lemma C₃_def : C₃ = Real.exp (-betaKLConst2 / 16) / 16 := by rfl
lemma C₃_pos : 0 < C₃ := div_pos (Real.exp_pos _) (by norm_num)

private lemma secant_rpow_le {Smax x r : ℝ} (hSmax : 0 < Smax) (hx0 : 0 ≤ x) (hx : x ≤ Smax)
    (hr : 1 ≤ r) : Smax ^ (1 / r - 1) * x ≤ x ^ (1 / r) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [Real.rpow_nonneg le_rfl]
  · have hpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hx_pos hSmax)
      (div_le_one_of_le₀ hx hSmax.le) (div_le_one_of_le₀ hr (lt_of_lt_of_le zero_lt_one hr).le)
    rw [Real.rpow_one, Real.div_rpow hx_pos.le hSmax.le] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hSmax (1 / r)).le
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hSmax (1 / r)).ne'] at hmul
    exact (le_of_eq (by rw [Real.rpow_sub hSmax, Real.rpow_one]; ring)).trans hmul

private lemma measurable_signVhat {K J T : ℕ} (s₀ : Fin K → ℝ) :
    Measurable fun (ω : Hist K J T × (Fin K → ℝ)) (k : Fin K) ↦ decide (s₀ k ≤ ω.2 k) :=
  measurable_pi_iff.mpr fun k ↦ by
    rw [show (fun ω : Hist K J T × (Fin K → ℝ) ↦ decide (s₀ k ≤ ω.2 k)) =
        fun ω ↦ if s₀ k ≤ ω.2 k then true else false from
      funext fun ω ↦ by by_cases h : s₀ k ≤ ω.2 k <;> simp [h]]
    exact Measurable.ite (measurableSet_le measurable_const
      ((measurable_pi_apply k).comp measurable_snd)) measurable_const measurable_const

section Sec2Private
variable {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} {R B : ℝ}
  {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}

private lemma lowerExpThreshold_pos (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) : 0 < lowerExpThreshold p R s₀ σ c :=
  mul_pos (Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k) _)
    Finset.univ_nonempty) (lt_of_lt_of_le (div_pos
      (Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc 0) _)
      (mul_pos (by norm_num) (sq_pos_of_pos (betaRadius_pos_iff.mpr (hs₀ 0)))))
      (Finset.le_sup' (f := fun k : Fin K ↦
        (minCostVar σ c k) ^ (1 - allocExp p) / (4 * (betaRadius R s₀ k) ^ 2)) (Finset.mem_univ 0)))
private noncomputable def vStar (p : ℝ≥0∞) (B : ℝ) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (k : Fin K) : ℝ :=
  B * (minCostVar σ c k) ^ (allocExp p - 1) / ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
private noncomputable def deltaBase (p : ℝ≥0∞) (B : ℝ) (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (k : Fin K) : ℝ := (4 * √(vStar p B σ c k))⁻¹
private lemma vStar_pos (p : ℝ≥0∞) (hB : 0 < B) (hσ_pos : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (k : Fin K) : 0 < vStar p B σ c k :=
  div_pos (mul_pos hB (Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k) _))
    (Finset.sum_pos (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k') _)
      Finset.univ_nonempty)
private lemma deltaBase_pos (p : ℝ≥0∞) (hB : 0 < B) (hσ_pos : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j) (k : Fin K) : 0 < deltaBase p B σ c k :=
  inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (vStar_pos p hB hσ_pos hc k)))

private lemma deltaBase_sq_eq (p : ℝ≥0∞) (hB : 0 < B) (hσ_pos : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j) (k : Fin K) : (deltaBase p B σ c k) ^ 2 =
      ((∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)) / (16 * B)) *
        (minCostVar σ c k) ^ (1 - allocExp p) := by
  have hm := minCostVar_pos hσ_pos hc k
  have hS : 0 < ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) := Finset.sum_pos
    (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k') _) Finset.univ_nonempty
  dsimp [deltaBase]; rw [inv_pow, mul_pow, Real.sq_sqrt (vStar_pos p hB hσ_pos hc k).le]
  dsimp [vStar]; rw [show allocExp p - 1 = -(1 - allocExp p) by ring, Real.rpow_neg hm.le]
  field_simp [hB.ne', hS.ne', (Real.rpow_pos_of_pos hm _).ne']; norm_num

private lemma deltaBase_scale_le_half_radius {a : ℝ} (ha : 0 < a) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hB : a ^ 2 * lowerExpThreshold p R s₀ σ c ≤ B) (k : Fin K) :
    a * deltaBase p B σ c k ≤ betaRadius R s₀ k / 2 := by
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) (lowerExpThreshold_pos hs₀ hσ_pos hc)) hB
  set S := ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
  have hS_pos : 0 < S := Finset.sum_pos
    (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k') _) Finset.univ_nonempty
  have hrb := betaRadius_pos_iff.mpr (hs₀ k)
  have h2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.le_sup'
    (f := fun k' : Fin K ↦ (minCostVar σ c k') ^ (1 - allocExp p) /
      (4 * (betaRadius R s₀ k') ^ 2)) (Finset.mem_univ k)) hS_pos.le) (sq_nonneg a)).trans
    (lowerExpThreshold_def p R s₀ σ c ▸ hB)
  rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)] at h2
  refine le_of_sq_le_sq ?_ (div_nonneg hrb.le zero_lt_two.le)
  rw [mul_pow, deltaBase_sq_eq p hB_pos hσ_pos hc k,
    show a ^ 2 * (S / (16 * B) * (minCostVar σ c k) ^ (1 - allocExp p)) =
      a ^ 2 * S * (minCostVar σ c k) ^ (1 - allocExp p) / (16 * B) by ring,
    div_le_iff₀ (by positivity)]
  linarith [show (betaRadius R s₀ k / 2) ^ 2 * (16 * B) = 4 * B * (betaRadius R s₀ k) ^ 2 by ring]

private lemma scaled_deltaBase_rpow {a : ℝ} (hp : 1 ≤ p) (htop : p ≠ ⊤) (ha : 0 ≤ a)
    (hB : 0 < B) (hσ_pos : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (k : Fin K) :
    (a * deltaBase p B σ c k) ^ p.toReal = (a * lowerExpRadius p B σ c) ^ p.toReal *
      ((minCostVar σ c k) ^ (allocExp p) / ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)) := by
  have hr0 : p.toReal ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono htop hp)).ne'
  have he := allocExp_of_ne_top htop; set S := ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
  have hS : 0 < S := Finset.sum_pos
    (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k') _) Finset.univ_nonempty
  have hm := minCostVar_pos hσ_pos hc k
  have hrp := congrArg (· ^ (p.toReal / 2)) (show (a * deltaBase p B σ c k) ^ (2 : ℝ) =
      (a ^ 2 * S / (16 * B)) * (minCostVar σ c k) ^ (1 - allocExp p) by
    rw [Real.rpow_two, mul_pow, deltaBase_sq_eq p hB hσ_pos hc k]; ring)
  rw [← Real.rpow_mul (mul_nonneg ha (deltaBase_pos p hB hσ_pos hc k).le),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le,
    show (2 : ℝ) * (p.toReal / 2) = p.toReal by ring,
    show (1 - allocExp p) * (p.toReal / 2) = allocExp p by rw [he]; field_simp [hr0]; ring] at hrp
  have hopt : optimalAllocObj p σ c ^ (p.toReal / 2) = S ^ (p.toReal / 2) * S := by
    rw [optimalAllocObj_def, ← Real.rpow_mul hS.le, ← Real.rpow_add_one hS.ne' (p.toReal / 2)]
    congr 1; rw [he]; field_simp [hr0]
  have hrad :
      (a * lowerExpRadius p B σ c) ^ p.toReal = (a ^ 2 * S / (16 * B)) ^ (p.toReal / 2) * S := by
    rw [Real.mul_rpow ha (lowerExpRadius_nonneg p B σ c), lowerExpRadius_def, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_nonneg (optimalAllocObj_pos p hσ_pos hc).le (by positivity)),
      show (1 / 2 : ℝ) * p.toReal = p.toReal / 2 by ring,
      Real.div_rpow (optimalAllocObj_pos p hσ_pos hc).le (by positivity), hopt,
      Real.div_rpow (mul_nonneg (sq_nonneg a) hS.le) (by positivity),
      Real.mul_rpow (sq_nonneg a) hS.le, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha,
      show (↑(2 : ℕ) : ℝ) * (p.toReal / 2) = p.toReal by ring]; ring
  rw [hrp, hrad, mul_assoc, mul_div_cancel₀ _ hS.ne']

private lemma lower_bound_exp_assouad_core (alg : SequentialAlgorithm K J T) {a W₀ : ℝ}
    (ha : 0 < a) (hW₀ : 0 ≤ W₀) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hc : ∀ j, 0 < c j)
    (hB : a ^ 2 * lowerExpThreshold p R s₀ σ c ≤ B) (hcost : ∀ v : Fin K → Bool, ∀ᵐ ω ∂(runMeasure
      alg (betaPerturbEnv R s₀ σ (hypercubeShift v (fun k ↦ a * deltaBase p B σ c k)))),
      totalCost c ω.1 ≤ B) :
    let Δ := fun k ↦ a * deltaBase p B σ c k
    let ν := fun v ↦ betaPerturbEnv R s₀ σ (hypercubeShift v Δ)
    let q := fun k ↦ (minCostVar σ c k) ^ (allocExp p) /
      ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
    (1 / 4 : ℝ) * W₀ * Real.exp (-betaKLConst2 * a ^ 2 / 16) ≤ ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v,
      ∫ ω, (∑ k : Fin K, if decide (s₀ k ≤ ω.2 k) ≠ v k then W₀ * q k else 0)
        ∂(runMeasure alg (ν v)) := by
  intro Δ ν q
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) (lowerExpThreshold_pos hs₀ hσ_pos hc)) hB
  have hΔ_le (k : Fin K) : |Δ k| ≤ betaRadius R s₀ k / 2 := by
    rw [abs_of_nonneg (mul_nonneg ha.le (deltaBase_pos p hB_pos hσ_pos hc k).le)]
    exact deltaBase_scale_le_half_radius ha hs₀ hσ_pos hc hB k
  have : ∀ v k j, IsProbabilityMeasure (ν v k j) := fun v k j ↦
    isProbabilityMeasure_betaPerturbEnv (hs₀ k) (hσ_pos k j) (hσ_le k j)
      (by rw [abs_hypercubeShift]; exact hΔ_le k)
  let P := fun v ↦ runMeasure alg (ν v)
  have hS_pos : 0 < ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) := Finset.sum_pos
    (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k') _) Finset.univ_nonempty
  have hq_nn (k : Fin K) : 0 ≤ q k :=
    div_nonneg (Real.rpow_nonneg (minCostVar_pos hσ_pos hc k).le _) hS_pos.le
  have hq_sum : ∑ k : Fin K, q k = 1 := by dsimp [q]; rw [← Finset.sum_div, div_self hS_pos.ne']
  have hass := assouad_lemma P (fun k ↦ mul_nonneg hW₀ (hq_nn k)) (measurable_signVhat s₀)
    (fun k ↦ (assouadMix_beta_kl_dir alg hs₀ hσ_pos hσ_le hΔ_le true k).1)
    (fun k ↦ (assouadMix_beta_kl_dir alg hs₀ hσ_pos hσ_le hΔ_le false k).1)
  have hadapt := assouad_adaptive alg hs₀ hσ_pos hσ_le hΔ_le
    (fun v ↦ (ae_trajMeasure_totalCost_iff alg (ν v)).mp (hcost v))
  let V : Fin K → ℝ := fun k ↦ ∑ j : Fin J, avgPullCount alg ν k j / (σ k j) ^ 2
  have hkl_exp (k : Fin K) : Real.exp (-betaKLConst2 * a ^ 2 / 16 * (V k / vStar p B σ c k)) ≤
      Real.exp (-min (klDiv (assouadMix P true k) (assouadMix P false k)).toReal
        (klDiv (assouadMix P false k) (assouadMix P true k)).toReal) := by
    refine Real.exp_le_exp.mpr ?_; have hm_pos := minCostVar_pos hσ_pos hc k
    have hΔV : (Δ k) ^ 2 * vStar p B σ c k = a ^ 2 / 16 := by
      dsimp [Δ, vStar]; rw [mul_pow, deltaBase_sq_eq p hB_pos hσ_pos hc k,
        show allocExp p - 1 = -(1 - allocExp p) by ring, Real.rpow_neg hm_pos.le]
      field_simp [hB_pos.ne', hS_pos.ne', (Real.rpow_pos_of_pos hm_pos _).ne']
    have hV_eq : betaKLConst2 * ∑ j : Fin J, avgPullCount alg ν k j * (Δ k) ^ 2 / (σ k j) ^ 2 =
        betaKLConst2 * a ^ 2 / 16 * (V k / vStar p B σ c k) := by
      calc betaKLConst2 * ∑ j, avgPullCount alg ν k j * (Δ k) ^ 2 / (σ k j) ^ 2
          = betaKLConst2 * ((Δ k) ^ 2 * V k) := by
            congr 1; dsimp [V]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = betaKLConst2 * ((Δ k) ^ 2 * vStar p B σ c k * (V k / vStar p B σ c k)) := by
            field_simp [(vStar_pos p hB_pos hσ_pos hc k).ne']
        _ = betaKLConst2 * a ^ 2 / 16 * (V k / vStar p B σ c k) := by rw [hΔV]; ring
    linarith [hadapt.1 k]
  have hsum_qV : ∑ k : Fin K, q k * (V k / vStar p B σ c k) ≤ 1 := by
    have hqV (k : Fin K) : q k * (V k / vStar p B σ c k) = minCostVar σ c k * V k / B := by
      have hm_pos := minCostVar_pos hσ_pos hc k; dsimp [q, vStar]
      rw [show (minCostVar σ c k ^ allocExp p / ∑ k', minCostVar σ c k' ^ allocExp p) *
          (V k / (B * minCostVar σ c k ^ (allocExp p - 1) / ∑ k', minCostVar σ c k' ^ allocExp p)) =
          (minCostVar σ c k ^ allocExp p / minCostVar σ c k ^ (allocExp p - 1)) * (V k / B) by
        field_simp [hS_pos.ne', hB_pos.ne', (Real.rpow_pos_of_pos hm_pos _).ne'],
        ← Real.rpow_sub hm_pos, sub_sub_cancel, Real.rpow_one]; ring
    simp_rw [hqV, ← Finset.sum_div]
    refine (div_le_one hB_pos).mpr (le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hadapt.2)
    rw [show minCostVar σ c k * V k = ∑ j, avgPullCount alg ν k j * (minCostVar σ c k / (σ k j) ^ 2)
      by dsimp [V]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (sq_pos_of_pos (hσ_pos k j))).mpr (minCostVar_le σ c k j))
      (avgPullCount_nonneg alg ν k j)
  have hexp_ge : Real.exp (-betaKLConst2 * a ^ 2 / 16) ≤
      Real.exp (∑ k : Fin K, q k * (-betaKLConst2 * a ^ 2 / 16 * (V k / vStar p B σ c k))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show ∑ k : Fin K, q k * (-betaKLConst2 * a ^ 2 / 16 * (V k / vStar p B σ c k)) =
        -(betaKLConst2 * a ^ 2 / 16 * ∑ k : Fin K, q k * (V k / vStar p B σ c k)) by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show -betaKLConst2 * a ^ 2 / 16 = -(betaKLConst2 * a ^ 2 / 16) by ring]
    exact neg_le_neg (mul_le_of_le_one_right (by positivity [betaKLConst2_pos]) hsum_qV)
  have hjen : Real.exp (∑ k : Fin K, q k * (-betaKLConst2 * a ^ 2 / 16 * (V k / vStar p B σ c k))) ≤
      ∑ k : Fin K, q k * Real.exp (-betaKLConst2 * a ^ 2 / 16 * (V k / vStar p B σ c k)) := by
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le (fun k _ ↦ hq_nn k) hq_sum
      (fun _ _ ↦ mem_univ _)
  refine le_trans ?_ hass
  calc (1 / 4 : ℝ) * W₀ * Real.exp (-betaKLConst2 * a ^ 2 / 16)
      ≤ (1 / 4 : ℝ) * W₀ * ∑ k : Fin K, q k * Real.exp (-min _ _) :=
        mul_le_mul_of_nonneg_left ((hexp_ge.trans hjen).trans (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hkl_exp k) (hq_nn k))) (by positivity)
    _ = (1 / 4 : ℝ) * ∑ k : Fin K, (W₀ * q k) * Real.exp (-min _ _) := by
        rw [mul_assoc, Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma lower_bound_exp_avg_rpow_ball (alg : SequentialAlgorithm K J T) {a : ℝ}
    (hp : 1 ≤ p) (htop : p ≠ ⊤) (ha : 0 < a) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hc : ∀ j, 0 < c j) (hB : a ^ 2 * lowerExpThreshold p R s₀ σ c ≤ B)
    (hcost : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ a * lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν → ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) :
    ∃ (s : (Fin K → Bool) → Fin K → ℝ) (ν : (Fin K → Bool) → Fin K → Fin J → Measure ℝ)
      (S : (Fin K → Bool) → Hist K J T × (Fin K → ℝ) → ℝ),
      (∀ v, ‖WithLp.toLp p (s v - s₀)‖ ≤ a * lowerExpRadius p B σ c ∧
          IsBoundedScoreEnv R (s v) σ (ν v)) ∧
        (∀ v ω, 0 ≤ S v ω) ∧ (∀ v, Measurable (S v)) ∧
        (∀ v ω, S v ω ≤ (a * lowerExpRadius p B σ c) ^ p.toReal) ∧
        (∀ v ω, S v ω ≤ ‖WithLp.toLp p (ω.2 - s v)‖ ^ p.toReal) ∧
        (1 / 4 : ℝ) * (a * lowerExpRadius p B σ c) ^ p.toReal *
            Real.exp (-betaKLConst2 * a ^ 2 / 16) ≤
          ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v, ∫ ω, S v ω ∂(runMeasure alg (ν v)) := by
  let Δ := fun k ↦ a * deltaBase p B σ c k
  let ν := fun v ↦ betaPerturbEnv R s₀ σ (hypercubeShift v Δ)
  let s := fun v ↦ s₀ + hypercubeShift v Δ
  let S : (Fin K → Bool) → Hist K J T × (Fin K → ℝ) → ℝ := fun v ω ↦
    ∑ k : Fin K, if decide (s₀ k ≤ ω.2 k) ≠ v k then (Δ k) ^ p.toReal else 0
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) (lowerExpThreshold_pos hs₀ hσ_pos hc)) hB
  have hr_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono htop hp)
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ mul_nonneg ha.le (deltaBase_pos p hB_pos hσ_pos hc k).le
  have hW₀_eq : ∀ k : Fin K, (Δ k) ^ p.toReal = (a * lowerExpRadius p B σ c) ^ p.toReal *
      ((minCostVar σ c k) ^ (allocExp p) / ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)) :=
    fun k ↦ scaled_deltaBase_rpow hp htop ha.le hB_pos hσ_pos hc k
  have hsum_Δ : ∑ k : Fin K, (Δ k) ^ p.toReal = (a * lowerExpRadius p B σ c) ^ p.toReal := by
    simp_rw [hW₀_eq, ← Finset.mul_sum]
    have hS : 0 < ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) := Finset.sum_pos
      (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k') _) Finset.univ_nonempty
    rw [← Finset.sum_div, div_self hS.ne', mul_one]
  have hnorm_Δ : ‖WithLp.toLp p Δ‖ = a * lowerExpRadius p B σ c := by
    rw [PiLp.norm_eq_sum hr_pos]; dsimp
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg (hΔ_nn k)], hsum_Δ,
      ← Real.rpow_mul (mul_nonneg ha.le (lowerExpRadius_nonneg p B σ c)),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  have hball : ∀ v, ‖WithLp.toLp p (s v - s₀)‖ ≤ a * lowerExpRadius p B σ c ∧
      IsBoundedScoreEnv R (s v) σ (ν v) := fun v ↦
    ⟨(PiLp.norm_mono (y := WithLp.toLp p Δ) fun k ↦ by
        simp only [Real.norm_eq_abs, s, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left,
          abs_hypercubeShift, le_rfl]).trans hnorm_Δ.le,
      isBoundedScoreEnv_betaPerturbEnv hs₀ hσ_pos hσ_le fun k ↦ by
        rw [abs_hypercubeShift, abs_of_nonneg (hΔ_nn k)]
        exact deltaBase_scale_le_half_radius ha hs₀ hσ_pos hc hB k⟩
  refine ⟨s, ν, S, hball, (fun v ω ↦ Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact Real.rpow_nonneg (hΔ_nn k) _; exact le_rfl]),
    (fun v ↦ Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
      (((measurable_pi_apply k).comp (measurable_signVhat s₀))
        (MeasurableSet.singleton (v k)).compl) measurable_const measurable_const),
    (fun v ω ↦ (Finset.sum_le_sum fun k _ ↦ by
      split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hΔ_nn k) _]).trans_eq hsum_Δ),
    (fun v ω ↦ by
      rw [PiLp.norm_eq_sum hr_pos,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      refine Finset.sum_le_sum fun k _ ↦ ?_; split_ifs with hne
      · have hse := sign_error_le (s₀ := s₀) (s_hat := ω.2) (v := v) (hΔ_nn k)
        simp only [abs_of_nonneg (hΔ_nn k), hne, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
          at hse
        exact Real.rpow_le_rpow (hΔ_nn k)
          (by simpa [Real.norm_eq_abs, s, hypercubeShift] using hse) hr_pos.le
      · exact Real.rpow_nonneg (norm_nonneg _) _), ?_⟩
  refine (lower_bound_exp_assouad_core alg ha (Real.rpow_nonneg (mul_nonneg ha.le
    (lowerExpRadius_nonneg p B σ c)) _) hs₀ hσ_pos hσ_le hc hB
    (fun v ↦ hcost (s v) (hball v).1 (ν v) (hball v).2)).trans_eq ?_
  refine congrArg (((2 ^ K : ℕ) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun v _ ↦
    integral_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun k _ ↦ ?_))
  split_ifs <;> simp [hW₀_eq k]

private lemma lower_bound_exp_pointwise (alg : SequentialAlgorithm K J T) (hp : 1 ≤ p)
    (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hc : ∀ j, 0 < c j) (hB : lowerExpThreshold p R s₀ σ c ≤ B)
    (hcost : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν → ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) :
    ∃ (s : (Fin K → Bool) → Fin K → ℝ) (ν : (Fin K → Bool) → Fin K → Fin J → Measure ℝ)
      (g : (Fin K → Bool) → Hist K J T × (Fin K → ℝ) → ℝ),
      (∀ v, ‖WithLp.toLp p (s v - s₀)‖ ≤ lowerExpRadius p B σ c ∧
          IsBoundedScoreEnv R (s v) σ (ν v)) ∧
        (∀ v ω, 0 ≤ g v ω) ∧ (∀ v, Measurable (g v)) ∧
        (∀ v ω, g v ω ≤ ‖WithLp.toLp p (ω.2 - s v)‖ ^ (1 : ℝ)) ∧
        (∀ v, ∃ C, ∀ ω, g v ω ≤ C) ∧ C₃ * √(optimalAllocObj p σ c / B) ≤
          ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v, ∫ ω, g v ω ∂runMeasure alg (ν v) := by
  have hB1 : (1 : ℝ) ^ 2 * lowerExpThreshold p R s₀ σ c ≤ B := by simpa using hB
  have hB_pos : 0 < B := lt_of_lt_of_le (lowerExpThreshold_pos hs₀ hσ_pos hc) hB
  have hC₃_eq : (1 / 4 : ℝ) * lowerExpRadius p B σ c * Real.exp (-betaKLConst2 * 1 ^ 2 / 16) =
      C₃ * √(optimalAllocObj p σ c / B) := by
    rw [lowerExpRadius_def, C₃_def, show optimalAllocObj p σ c / (16 * B) =
        (1 / 16) * (optimalAllocObj p σ c / B) by ring, Real.sqrt_mul (by norm_num),
      show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (-betaKLConst2 * 1 ^ 2 / 16 : ℝ) = -betaKLConst2 / 16 by ring]; ring
  by_cases htop : p = ⊤
  · subst htop
    let Δ := fun k ↦ 1 * deltaBase ⊤ B σ c k
    let ν := fun v ↦ betaPerturbEnv R s₀ σ (hypercubeShift v Δ)
    let s := fun v ↦ s₀ + hypercubeShift v Δ
    let q := fun k ↦ (minCostVar σ c k) ^ (allocExp ⊤) /
      ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp ⊤)
    have hΔ_eq (k : Fin K) : Δ k = lowerExpRadius ⊤ B σ c := by
      have hv : vStar ⊤ B σ c k = B / optimalAllocObj ⊤ σ c := by simp [vStar, optimalAllocObj_top]
      rw [show Δ k = deltaBase ⊤ B σ c k from one_mul _, deltaBase, hv, lowerExpRadius_def,
        Real.sqrt_div (by positivity), Real.sqrt_div (optimalAllocObj_pos ⊤ hσ_pos hc).le,
        Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; field_simp
    have hball (v : Fin K → Bool) : ‖WithLp.toLp ⊤ (s v - s₀)‖ ≤ lowerExpRadius ⊤ B σ c ∧
        IsBoundedScoreEnv R (s v) σ (ν v) := by
      refine ⟨?_, isBoundedScoreEnv_betaPerturbEnv hs₀ hσ_pos hσ_le fun k ↦ by
        rw [abs_hypercubeShift, abs_of_nonneg (mul_nonneg zero_le_one
          (deltaBase_pos ⊤ hB_pos hσ_pos hc k).le)]
        exact deltaBase_scale_le_half_radius zero_lt_one hs₀ hσ_pos hc hB1 k⟩
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun k ↦ ?_
      simp only [Real.norm_eq_abs, s, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left,
        hypercubeShift_apply, hΔ_eq k]
      cases v k <;> simp [abs_of_nonneg (lowerExpRadius_nonneg ⊤ B σ c)]
    have hcore := lower_bound_exp_assouad_core alg zero_lt_one (lowerExpRadius_nonneg ⊤ B σ c)
      hs₀ hσ_pos hσ_le hc hB1 (fun v ↦ hcost (s v) (hball v).1 (ν v) (hball v).2)
    rw [hC₃_eq] at hcore
    let g : (Fin K → Bool) → Hist K J T × (Fin K → ℝ) → ℝ := fun v ω ↦
      ∑ k : Fin K, if decide (s₀ k ≤ ω.2 k) ≠ v k then lowerExpRadius ⊤ B σ c * q k else 0
    have hS : 0 < ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp ⊤) := Finset.sum_pos
      (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_pos hc k') _) Finset.univ_nonempty
    have hq_nn (k : Fin K) : 0 ≤ q k :=
      div_nonneg (Real.rpow_nonneg (minCostVar_pos hσ_pos hc k).le _) hS.le
    refine ⟨s, ν, g, hball,
      (fun v ω ↦ Finset.sum_nonneg fun k _ ↦ by
        split_ifs <;> [exact mul_nonneg (lowerExpRadius_nonneg ⊤ B σ c) (hq_nn k); exact le_rfl]),
      (fun v ↦ Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
        (((measurable_pi_apply k).comp (measurable_signVhat s₀))
          (MeasurableSet.singleton (v k)).compl) measurable_const measurable_const),
      (fun v ω ↦ by
        rw [Real.rpow_one]; dsimp [g]
        calc ∑ k, (if decide (s₀ k ≤ ω.2 k) ≠ v k then lowerExpRadius ⊤ B σ c * q k else 0)
            ≤ ∑ k, q k * |ω.2 k - s v k| := Finset.sum_le_sum fun k _ ↦ by
              split_ifs with hne
              · have h := sign_error_le (s₀ := s₀) (s_hat := ω.2) (v := v) (k := k)
                  (Δ := fun _ ↦ lowerExpRadius ⊤ B σ c) (lowerExpRadius_nonneg ⊤ B σ c)
                rw [abs_of_nonneg (lowerExpRadius_nonneg ⊤ B σ c)] at h
                simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, mul_one] at h
                have hs_eq : s v k = s₀ k + if v k then lowerExpRadius ⊤ B σ c
                    else -lowerExpRadius ⊤ B σ c := by simp [s, hypercubeShift, hΔ_eq k]
                exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hs_eq ▸ h) (hq_nn k))
              · positivity [hq_nn k]
          _ ≤ ∑ k, q k * ‖WithLp.toLp ⊤ (ω.2 - s v)‖ := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left
                ((PiLp.norm_apply_le (WithLp.toLp ⊤ (ω.2 - s v)) k).trans_eq' rfl) (hq_nn k)
          _ = ‖WithLp.toLp ⊤ (ω.2 - s v)‖ := by
              rw [← Finset.sum_mul, show ∑ k, q k = 1 from by
                dsimp [q]; rw [← Finset.sum_div, div_self hS.ne'], one_mul]),
      (fun _ ↦ ⟨∑ k, lowerExpRadius ⊤ B σ c * q k, fun _ ↦ Finset.sum_le_sum fun k _ ↦ by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (lowerExpRadius_nonneg ⊤ B σ c) (hq_nn k)]⟩),
      hcore⟩
  · have _ : Fact (1 ≤ p) := ⟨hp⟩
    have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    have hr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr1
    have hξ_pos : 0 < lowerExpRadius p B σ c :=
      Real.sqrt_pos.mpr (div_pos (optimalAllocObj_pos p hσ_pos hc) (by positivity))
    obtain ⟨s, ν, S, hball, hS_nn, hS_meas, hS_le_Smax, hS_le_norm, havg⟩ :=
      lower_bound_exp_avg_rpow_ball alg hp htop zero_lt_one hs₀ hσ_pos hσ_le hc hB1
        (fun s' hs' ↦ hcost s' (by simpa using hs'))
    set Smax := (lowerExpRadius p B σ c) ^ p.toReal
    have hSmax_pos : 0 < Smax := Real.rpow_pos_of_pos hξ_pos _
    let g : (Fin K → Bool) → Hist K J T × (Fin K → ℝ) → ℝ := fun v ω ↦
      Smax ^ (1 / p.toReal - 1) * S v ω
    have hL : C₃ * √(optimalAllocObj p σ c / B) ≤
        ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v, ∫ ω, g v ω ∂runMeasure alg (ν v) := by
      have hSpow : Smax ^ (1 / p.toReal - 1) * Smax = lowerExpRadius p B σ c := by
        dsimp [Smax]; rw [Real.rpow_sub hSmax_pos, Real.rpow_one, div_mul_cancel₀ _ hSmax_pos.ne',
          ← Real.rpow_mul hξ_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left havg (Real.rpow_nonneg hSmax_pos.le (1 / p.toReal - 1))
      rw [one_mul, show Smax ^ (1 / p.toReal - 1) * ((1 / 4 : ℝ) * Smax *
          Real.exp (-betaKLConst2 * 1 ^ 2 / 16)) = C₃ * √(optimalAllocObj p σ c / B) by
        rw [← hC₃_eq, ← hSpow]; ring] at hmul
      refine hmul.trans_eq ?_; simp_rw [g, integral_const_mul, ← Finset.mul_sum]; ring
    refine ⟨s, ν, g, (fun v ↦ ⟨by simpa using (hball v).1, (hball v).2⟩),
      (fun v ω ↦ mul_nonneg (Real.rpow_nonneg hSmax_pos.le _) (hS_nn v ω)),
      (fun v ↦ measurable_const.mul (hS_meas v)),
      (fun v ω ↦ by
        rw [Real.rpow_one]
        exact (secant_rpow_le hSmax_pos (hS_nn v ω) (by simpa [Smax] using hS_le_Smax v ω)
          hr1).trans ((Real.rpow_le_rpow (hS_nn v ω) (hS_le_norm v ω) (by positivity)).trans_eq
            (by rw [← Real.rpow_mul (norm_nonneg (WithLp.toLp p (ω.2 - s v))),
              mul_one_div_cancel hr_pos.ne', Real.rpow_one]))),
      (fun _ ↦ ⟨Smax ^ (1 / p.toReal - 1) * Smax, fun _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Smax] using hS_le_Smax _ _)
          (Real.rpow_nonneg hSmax_pos.le _)⟩), hL⟩

omit [NeZero K] in
private lemma moment_lhs_eq (hr_pos : 0 < p.toReal) :
    (4 ^ (1 - 1 / p.toReal) * C₃ * √(p.toReal * optimalAllocObj p σ c / B)) ^ p.toReal =
      (1 / 4 : ℝ) * (√p.toReal * lowerExpRadius p B σ c) ^ p.toReal *
        Real.exp (-betaKLConst2 * (√p.toReal) ^ 2 / 16) := by
  have ha_pos : 0 < √p.toReal := Real.sqrt_pos.mpr hr_pos
  have hrad : √(p.toReal * optimalAllocObj p σ c / B) =
      4 * (√p.toReal * lowerExpRadius p B σ c) := by
    rw [lowerExpRadius_def, ← Real.sqrt_mul hr_pos.le, show p.toReal * (optimalAllocObj p σ c /
        (16 * B)) = (1 / 16) * (p.toReal * optimalAllocObj p σ c / B) by ring,
      Real.sqrt_mul (by norm_num), show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have h4 : (4 : ℝ) ^ (1 - 1 / p.toReal) / 16 * 4 = (4 : ℝ) ^ (-(1 / p.toReal)) := by
    rw [show (4 : ℝ) ^ (1 - 1 / p.toReal) / 16 * 4 =
        (4 : ℝ) ^ (1 - 1 / p.toReal) * (4 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; ring,
      ← Real.rpow_add (by norm_num)]; congr 1; ring
  have hprod_nn := mul_nonneg (Real.exp_pos (-betaKLConst2 / 16)).le
    (mul_nonneg ha_pos.le (lowerExpRadius_nonneg p B σ c))
  rw [C₃_def, hrad, show 4 ^ (1 - 1 / p.toReal) * (Real.exp (-betaKLConst2 / 16) / 16) *
      (4 * (√p.toReal * lowerExpRadius p B σ c)) = (4 ^ (1 - 1 / p.toReal) / 16 * 4) *
        (Real.exp (-betaKLConst2 / 16) * (√p.toReal * lowerExpRadius p B σ c)) by ring,
    h4, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hprod_nn,
    Real.mul_rpow (Real.exp_pos _).le (mul_nonneg ha_pos.le (lowerExpRadius_nonneg p B σ c)),
    ← Real.rpow_mul (by norm_num), ← Real.exp_mul, Real.sq_sqrt hr_pos.le,
    show -(1 / p.toReal) * p.toReal = -1 by field_simp [hr_pos.ne'],
    show (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 by norm_num,
    show -betaKLConst2 / 16 * p.toReal = -betaKLConst2 * p.toReal / 16 by ring]; ring

end Sec2Private

private lemma avg_hypercube_bound {K J T : ℕ} {p : ℝ≥0∞} {R ξ e L : ℝ} {s₀ : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} (alg : SequentialAlgorithm K J T) {s : (Fin K → Bool) → Fin K → ℝ}
    {ν : (Fin K → Bool) → Fin K → Fin J → Measure ℝ}
    (hball : ∀ v, ‖WithLp.toLp p (s v - s₀)‖ ≤ ξ ∧ IsBoundedScoreEnv R (s v) σ (ν v))
    (g : (Fin K → Bool) → Hist K J T × (Fin K → ℝ) → ℝ) (hg_nn : ∀ v ω, 0 ≤ g v ω)
    (hg_meas : ∀ v, Measurable (g v)) (hg_le : ∀ v ω, g v ω ≤ ‖WithLp.toLp p (ω.2 - s v)‖ ^ e)
    (hL : L ≤ ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ v, ∫ ω, g v ω ∂runMeasure alg (ν v))
    (hg_bdd : ∀ v, ∃ C, ∀ ω, g v ω ≤ C) :
    (ENNReal.ofReal L ≤ ⨆ (s' : Fin K → ℝ) (_ : ‖WithLp.toLp p (s' - s₀)‖ ≤ ξ)
        (ν' : Fin K → Fin J → Measure ℝ) (_ : IsBoundedScoreEnv R s' σ ν'),
        ∫⁻ q, ENNReal.ofReal (‖WithLp.toLp p (q.2 - s')‖ ^ e) ∂runMeasure alg ν') ∧
    ((∀ s', ‖WithLp.toLp p (s' - s₀)‖ ≤ ξ → ∀ ν', IsBoundedScoreEnv R s' σ ν' →
        Integrable (fun q ↦ ‖WithLp.toLp p (q.2 - s')‖ ^ e) (runMeasure alg ν')) →
      ∃ s' ν', ‖WithLp.toLp p (s' - s₀)‖ ≤ ξ ∧ IsBoundedScoreEnv R s' σ ν' ∧
        L ≤ ∫ q, ‖WithLp.toLp p (q.2 - s')‖ ^ e ∂runMeasure alg ν') := by
  have : ∀ v k j, IsProbabilityMeasure (ν v k j) := fun v ↦ (hball v).2.isProbabilityMeasure
  have hgv (v : Fin K → Bool) : Integrable (g v) (runMeasure alg (ν v)) :=
    let ⟨Cv, hCv⟩ := hg_bdd v
    Integrable.of_bound (hg_meas v).aestronglyMeasurable Cv (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hg_nn v ω)]; exact hCv ω)
  refine ⟨?_, fun hint ↦ ?_⟩
  · have hterm (v : Fin K → Bool) : ENNReal.ofReal (∫ ω, g v ω ∂runMeasure alg (ν v)) ≤
        ⨆ (s' : Fin K → ℝ) (_ : ‖WithLp.toLp p (s' - s₀)‖ ≤ ξ)
          (ν' : Fin K → Fin J → Measure ℝ) (_ : IsBoundedScoreEnv R s' σ ν'),
          ∫⁻ q, ENNReal.ofReal (‖WithLp.toLp p (q.2 - s')‖ ^ e) ∂runMeasure alg ν' := by
      rw [ofReal_integral_eq_lintegral_ofReal (hgv v) (Eventually.of_forall (hg_nn v))]
      exact (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hg_le v ω)).trans
        (le_iSup₂_of_le (s v) (hball v).1 (le_iSup₂_of_le (ν v) (hball v).2 le_rfl))
    refine (ENNReal.ofReal_le_ofReal hL).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun v _ ↦ integral_nonneg (hg_nn v)]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hterm v)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
      one_mul]
  · have hle_sum : ∑ _v : Fin K → Bool, L ≤
        ∑ v : Fin K → Bool, ∫ q, ‖WithLp.toLp p (q.2 - s v)‖ ^ e ∂runMeasure alg (ν v) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ)⁻¹)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
      exact hL.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
        integral_mono (hgv v) (hint (s v) (hball v).1 (ν v) (hball v).2) (hg_le v)) (by positivity))
    obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle_sum
    exact ⟨s v, ν v, (hball v).1, (hball v).2, hv⟩

/-- **Theorem 5.2 (a) — Unconditional `∫⁻` form**: local minimax
lower bound on `𝔼[‖ŝ - s‖_p]` for `1 ≤ p ≤ ∞` and `B ≥ B₀`. -/
theorem lower_bound_exp_lintegral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} {R B : ℝ}
    {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (alg : SequentialAlgorithm K J T)
    (hp : 1 ≤ p) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hc : ∀ j, 0 < c j)
    (hB : lowerExpThreshold p R s₀ σ c ≤ B)
    (hcost : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν → ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) :
    ENNReal.ofReal (C₃ * √(optimalAllocObj p σ c / B)) ≤
      ⨆ (s) (_ : ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c)
        (ν) (_ : IsBoundedScoreEnv R s σ ν),
        ∫⁻ q, ENNReal.ofReal ‖WithLp.toLp p (q.2 - s)‖ ∂runMeasure alg ν := by
  obtain ⟨_, _, g, hball, hg_nn, hg_meas, hg_le, hg_bdd, hL⟩ :=
    lower_bound_exp_pointwise alg hp hs₀ hσ_pos hσ_le hc hB hcost
  simpa only [Real.rpow_one] using (avg_hypercube_bound alg hball g hg_nn hg_meas hg_le hL hg_bdd).1

/-- **Theorem 5.2 (a) — Bochner `∫` form**: local minimax lower
bound on `𝔼[‖ŝ - s‖_p]` assuming Bochner integrability across the `ξ(B)`-ball. -/
theorem lower_bound_exp_integral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} {R B : ℝ}
    {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (alg : SequentialAlgorithm K J T)
    (hp : 1 ≤ p) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hc : ∀ j, 0 < c j)
    (hB : lowerExpThreshold p R s₀ σ c ≤ B)
    (hcost : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν → ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B)
    (hint : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν →
      Integrable (fun q ↦ ‖WithLp.toLp p (q.2 - s)‖) (runMeasure alg ν)) :
    ∃ s ν, ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c ∧ IsBoundedScoreEnv R s σ ν ∧
      C₃ * √(optimalAllocObj p σ c / B) ≤ ∫ q, ‖WithLp.toLp p (q.2 - s)‖ ∂runMeasure alg ν := by
  obtain ⟨_, _, g, hball, hg_nn, hg_meas, hg_le, hg_bdd, hL⟩ :=
    lower_bound_exp_pointwise alg hp hs₀ hσ_pos hσ_le hc hB hcost
  simpa only [Real.rpow_one] using
    (avg_hypercube_bound alg hball g hg_nn hg_meas hg_le hL hg_bdd).2
      (fun s' hs' ν' hν' ↦ by simpa only [Real.rpow_one] using hint s' hs' ν' hν')

/-- **Theorem 5.2 (b) — Unconditional `∫⁻` form**: local minimax
lower bound on `(𝔼[‖ŝ - s‖_p^p])^{1/p}` for `1 ≤ p < ∞` and `B ≥ p B₀`. -/
theorem lower_bound_exp_moment_lintegral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} {R B : ℝ}
    {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (alg : SequentialAlgorithm K J T)
    (hp : 1 ≤ p) (htop : p ≠ ⊤) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hc : ∀ j, 0 < c j)
    (hB : p.toReal * lowerExpThreshold p R s₀ σ c ≤ B)
    (hcost : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ √p.toReal * lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν → ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) :
    ENNReal.ofReal (4 ^ (1 - 1 / p.toReal) * C₃ * √(p.toReal * optimalAllocObj p σ c / B)) ≤
      (⨆ (s) (_ : ‖WithLp.toLp p (s - s₀)‖ ≤ √p.toReal * lowerExpRadius p B σ c)
          (ν) (_ : IsBoundedScoreEnv R s σ ν),
          ∫⁻ q, ENNReal.ofReal (‖WithLp.toLp p (q.2 - s)‖ ^ p.toReal)
            ∂runMeasure alg ν) ^ (1 / p.toReal) := by
  have hr_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono htop hp)
  obtain ⟨_, _, S, hball, hS_nn, hS_meas, hS_max, hS_norm, havg⟩ :=
    lower_bound_exp_avg_rpow_ball alg hp htop (Real.sqrt_pos.mpr hr_pos) hs₀ hσ_pos hσ_le hc
      (by rwa [Real.sq_sqrt hr_pos.le]) hcost
  have hpow := ENNReal.rpow_le_rpow (avg_hypercube_bound alg hball S hS_nn hS_meas hS_norm
    ((moment_lhs_eq hr_pos).trans_le havg) (fun v ↦ ⟨_, hS_max v⟩)).1
    (one_div_nonneg.mpr hr_pos.le)
  have hL_nn : 0 ≤ 4 ^ (1 - 1 / p.toReal) * C₃ * √(p.toReal * optimalAllocObj p σ c / B) := by
    positivity [C₃_pos]
  rwa [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hL_nn _) (one_div_nonneg.mpr hr_pos.le),
    ← Real.rpow_mul hL_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hpow

/-- **Theorem 5.2 (b) — Bochner `∫` form**: local minimax lower
bound on `(𝔼[‖ŝ - s‖_p^p])^{1/p}` assuming `p`-th moment Bochner integrability. -/
theorem lower_bound_exp_moment_integral {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} {R B : ℝ}
    {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (alg : SequentialAlgorithm K J T)
    (hp : 1 ≤ p) (htop : p ≠ ⊤) (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hc : ∀ j, 0 < c j)
    (hB : p.toReal * lowerExpThreshold p R s₀ σ c ≤ B)
    (hcost : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ √p.toReal * lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν → ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B)
    (hint : ∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ √p.toReal * lowerExpRadius p B σ c →
      ∀ ν, IsBoundedScoreEnv R s σ ν →
      Integrable (fun q ↦ ‖WithLp.toLp p (q.2 - s)‖ ^ p.toReal) (runMeasure alg ν)) :
    ∃ s ν, ‖WithLp.toLp p (s - s₀)‖ ≤ √p.toReal * lowerExpRadius p B σ c ∧
      IsBoundedScoreEnv R s σ ν ∧
      4 ^ (1 - 1 / p.toReal) * C₃ * √(p.toReal * optimalAllocObj p σ c / B) ≤
        (∫ q, ‖WithLp.toLp p (q.2 - s)‖ ^ p.toReal ∂runMeasure alg ν) ^ (1 / p.toReal) := by
  have hr_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono htop hp)
  obtain ⟨_, _, S, hball, hS_nn, hS_meas, hS_max, hS_norm, havg⟩ :=
    lower_bound_exp_avg_rpow_ball alg hp htop (Real.sqrt_pos.mpr hr_pos) hs₀ hσ_pos hσ_le hc
      (by rwa [Real.sq_sqrt hr_pos.le]) hcost
  obtain ⟨s', ν', hs', hν', hpow⟩ := (avg_hypercube_bound alg hball S hS_nn hS_meas hS_norm
    ((moment_lhs_eq hr_pos).trans_le havg) (fun v ↦ ⟨_, hS_max v⟩)).2 hint
  have hL_nn : 0 ≤ 4 ^ (1 - 1 / p.toReal) * C₃ * √(p.toReal * optimalAllocObj p σ c / B) := by
    positivity [C₃_pos]
  refine ⟨s', ν', hs', hν', ?_⟩
  have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hL_nn _) hpow (one_div_nonneg.mpr hr_pos.le)
  rwa [← Real.rpow_mul hL_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hrp

/-! ### 3. Bhatia–Davis Boundary Counterexample for Unqualified Theorem 5.2 -/

/-- **Bhatia–Davis variance inequality**: any probability measure supported a.e. in `[0, R]` with
mean `m` satisfies `variance id μ ≤ m * (R - m)`. -/
theorem bhatia_davis_variance_le {R : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Icc 0 R) : variance id μ ≤ (∫ x, x ∂μ) * (R - ∫ x, x ∂μ) := by
  obtain ⟨_, hx₀⟩ := hsupp.exists
  have hmem : MemLp id 2 μ := MemLp.of_bound aestronglyMeasurable_id R
    (hsupp.mono fun x hx ↦ by dsimp; rw [abs_of_nonneg hx.1]; exact hx.2)
  have h1 : Integrable (fun x : ℝ ↦ x) μ := hmem.integrable one_le_two
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := hmem.integrable_sq
  have hpos : 0 ≤ ∫ x, (R * x - x ^ 2) ∂μ := integral_nonneg_of_ae
    (show (0 : ℝ → ℝ) ≤ᵐ[μ] fun x ↦ R * x - x ^ 2 from
      hsupp.mono fun _ hx ↦ by dsimp; nlinarith [hx.1, hx.2])
  rw [integral_sub (h1.const_mul R) h2, integral_const_mul] at hpos
  have hv := variance_eq_sub hmem; simp only [id_eq, Pi.pow_apply] at hv; linarith

private lemma measurable_bdEst (N : ℕ) : Measurable (fun h : Hist 1 1 N ↦ fun _ : Fin 1 ↦
    1 / 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, (h i).2 * (2 - (h i).2)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_const.add <| measurable_const.mul <|
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_snd.comp (measurable_pi_apply i)).mul
      (measurable_const.sub (measurable_snd.comp (measurable_pi_apply i)))
private noncomputable def bhatiaDavisAlg (N : ℕ) : SequentialAlgorithm 1 1 N where
  policy _ := Kernel.deterministic (fun _ ↦ QueryAct.query 0 0) measurable_const
  isMarkovPolicy _ := inferInstance; estimator := Kernel.deterministic _ (measurable_bdEst N)
  isMarkovEstimator := inferInstance
private lemma trajPrefixMeasure_congr_policy {K J T : ℕ} {alg₁ alg₂ : SequentialAlgorithm K J T}
    (hpol : ∀ t, alg₁.policy t = alg₂.policy t) (ν : Fin K → Fin J → Measure ℝ) :
    ∀ (t : ℕ) (ht : t ≤ T), trajPrefixMeasure alg₁ ν t ht = trajPrefixMeasure alg₂ ν t ht
  | 0, _ => by rw [trajPrefixMeasure_zero, trajPrefixMeasure_zero]
  | t + 1, ht => by simp only [trajPrefixMeasure_succ, stepKernel_def, hpol,
      trajPrefixMeasure_congr_policy hpol ν t (Nat.le_of_succ_le ht)]
private lemma scheduledAction_const_one (N : ℕ) {s : ℕ} (hs : s < N) :
    scheduledAction (fun _ _ : Fin 1 ↦ N) s = QueryAct.query 0 0 := by
  have hlist : scheduleList (fun _ _ : Fin 1 ↦ N) = List.replicate N ((0 : Fin 1), (0 : Fin 1)) :=
    by rw [scheduleList_def, List.finRange_succ, List.finRange_zero]; simp
  simp [scheduledAction_def, hlist, hs]
private lemma runMeasure_bhatiaDavisAlg (N : ℕ) (ν : Fin 1 → Fin 1 → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] :
    runMeasure (bhatiaDavisAlg N) ν = (Measure.pi fun _ : Fin N ↦ ν 0 0).map (fun x : Fin N → ℝ ↦
      (fun i : Fin N ↦ (QueryAct.query 0 0, x i),
        fun _ : Fin 1 ↦ 1 / 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, x i * (2 - x i))) := by
  have hpol : ∀ t : Fin N, (bhatiaDavisAlg N).policy t =
      (ivweAlgorithm (fun _ _ : Fin 1 ↦ N) (fun _ _ ↦ 1) N).policy t := fun t ↦ by
    rw [ivweAlgorithm_policy, scheduledAction_const_one N t.2]; rfl
  have htraj : trajMeasure (bhatiaDavisAlg N) ν =
      (Measure.pi fun _ : Fin N ↦ ν 0 0).map (fun x i ↦ (QueryAct.query 0 0, x i)) := by
    rw [trajMeasure_def, trajPrefixMeasure_congr_policy hpol, ← trajMeasure_def,
      trajMeasure_ivweAlgorithm]
    simp_rw [fun t : Fin N ↦ scheduledAction_const_one N t.2, obsKernel_query]
  rw [runMeasure_def, htraj, show (bhatiaDavisAlg N).estimator = Kernel.deterministic _
      (measurable_bdEst N) from rfl, Measure.compProd_deterministic]
  exact Measure.map_map (measurable_id.prodMk (measurable_bdEst N))
    (measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i))

private lemma bhatia_davis_alg_error_le {N : ℕ} (hN : 0 < N) {ξ : ℝ} (hξ : ξ < 1)
    {s : Fin 1 → ℝ} {ν : Fin 1 → Fin 1 → Measure ℝ}
    (hs : ‖WithLp.toLp 2 (s - fun _ ↦ (1 / 2 : ℝ))‖ ≤ ξ)
    (hν : IsBoundedScoreEnv 2 s (fun _ _ ↦ √3 / 2) ν) :
    (∀ᵐ ω ∂(runMeasure (bhatiaDavisAlg N) ν), totalCost (fun _ ↦ 1) ω.1 ≤ (N : ℝ)) ∧
      Integrable (fun q ↦ ‖WithLp.toLp 2 (q.2 - s)‖) (runMeasure (bhatiaDavisAlg N) ν) ∧
      ∫ q, ‖WithLp.toLp 2 (q.2 - s)‖ ∂runMeasure (bhatiaDavisAlg N) ν ≤ ξ ^ 2 + √(ξ / N) := by
  have _ : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let μ := ν 0 0; let π : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ μ
  have hs_norm : |s 0 - 1 / 2| ≤ ξ := by
    simpa using (PiLp.norm_apply_eq_norm (WithLp.toLp 2 (s - fun _ ↦ (1 / 2 : ℝ))) 0).trans_le hs
  have hs_lt : s 0 < 3 / 2 := by linarith [(abs_le.mp hs_norm).2]
  have hbd : 3 / 4 ≤ s 0 * (2 - s 0) := by
    have hv := bhatia_davis_variance_le μ (hν.ae_mem_Icc 0 0)
    rw [hν.variance_eq 0 0, hν.integral_eq 0 0] at hv
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hδ0 : 0 ≤ s 0 - 1 / 2 := by nlinarith
  set δ : ℝ := s 0 - 1 / 2; have hδ_le : δ ≤ ξ := (le_abs_self δ).trans hs_norm
  let Y : ℝ → ℝ := fun y ↦ y * (2 - y)
  have hY_meas : Measurable Y := measurable_id.mul (measurable_const.sub measurable_id)
  have hY_mem : ∀ᵐ y ∂μ, Y y ∈ Icc (0 : ℝ) 1 := (hν.ae_mem_Icc 0 0).mono fun y hy ↦
    ⟨by nlinarith [hy.1, hy.2], by nlinarith [sq_nonneg (y - 1)]⟩
  have hμ_mem : MemLp id 2 μ := MemLp.of_bound aestronglyMeasurable_id 2
    ((hν.ae_mem_Icc 0 0).mono fun y hy ↦ by dsimp; rw [abs_of_nonneg hy.1]; exact hy.2)
  have h1 : Integrable (fun y : ℝ ↦ y) μ := hμ_mem.integrable one_le_two
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) μ := hμ_mem.integrable_sq
  have hY_mem2 : MemLp Y 2 μ := MemLp.of_bound hY_meas.aestronglyMeasurable 1
    (hY_mem.mono fun y hy ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)
  have hY_int := hY_mem2.integrable one_le_two; set m := ∫ y, Y y ∂μ
  have hm_eq : m = δ - δ ^ 2 := by
    have hv := hν.variance_eq 0 0; rw [variance_eq_sub hμ_mem] at hv
    simp only [id_eq, Pi.pow_apply] at hv; rw [hν.integral_eq 0 0] at hv
    have hsq : ∫ y, y ^ 2 ∂μ = 3 / 4 + (s 0) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hv; linarith
    have hm_c : m = 2 * ∫ y, y ∂μ - ∫ y, y ^ 2 ∂μ := by
      dsimp [m]; rw [show (fun y ↦ Y y) = fun y ↦ 2 * y - y ^ 2 by ext y; dsimp [Y]; ring,
        integral_sub (h1.const_mul 2) h2, integral_const_mul]
    rw [hm_c, hν.integral_eq 0 0, hsq]; dsimp [δ]; ring
  have hvarY_le : variance Y μ ≤ ξ := by
    have hY2_le : ∫ y, (Y y) ^ 2 ∂μ ≤ m := integral_mono_ae hY_mem2.integrable_sq hY_int
      (hY_mem.mono fun y hy ↦ by nlinarith [hy.1, hy.2])
    have hv := variance_eq_sub hY_mem2; simp only [Pi.pow_apply] at hv
    linarith [sq_nonneg m, sq_nonneg δ]
  let f_map : (Fin N → ℝ) → Hist 1 1 N × (Fin 1 → ℝ) := fun x ↦
    (fun i ↦ (QueryAct.query 0 0, x i), fun _ ↦ 1 / 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, Y (x i))
  have hf_meas : Measurable f_map :=
    (measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.add <| measurable_const.mul <|
        Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas.comp (measurable_pi_apply i))
  have hrun : runMeasure (bhatiaDavisAlg N) ν = π.map f_map := runMeasure_bhatiaDavisAlg N ν
  have hnorm_eq : ∀ q : Hist 1 1 N × (Fin 1 → ℝ), ‖WithLp.toLp 2 (q.2 - s)‖ = |q.2 0 - s 0| :=
    fun q ↦ by simpa using (PiLp.norm_apply_eq_norm (WithLp.toLp 2 (q.2 - s)) 0).symm
  have hg_meas : Measurable fun q : Hist 1 1 N × (Fin 1 → ℝ) ↦ ‖WithLp.toLp 2 (q.2 - s)‖ := by
    simp_rw [hnorm_eq]
    exact continuous_abs.measurable.comp (((measurable_pi_apply 0).comp measurable_snd).sub
      measurable_const)
  let u : ℝ → ℝ := fun y ↦ (N : ℝ)⁻¹ * (Y y - m)
  let X : Fin N → (Fin N → ℝ) → ℝ := fun i x ↦ u (x i)
  let Z : (Fin N → ℝ) → ℝ := fun x ↦ ∑ i, X i x
  have hu_meas : Measurable u := measurable_const.mul (hY_meas.sub_const m)
  have hm_mem : m ∈ Icc (0 : ℝ) 1 := ⟨integral_nonneg_of_ae (hY_mem.mono fun _ hy ↦ hy.1),
    (integral_mono_ae hY_int (integrable_const 1) (hY_mem.mono fun _ hy ↦ hy.2)).trans_eq (by simp)⟩
  have hu_bd : ∀ᵐ y ∂μ, |u y| ≤ (N : ℝ)⁻¹ := hY_mem.mono fun y hy ↦ by
    dsimp [u]; rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
      ⟨by linarith [hy.2, hm_mem.1], by linarith [hy.1, hm_mem.2]⟩)
      (by positivity)).trans_eq (mul_one _)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hu_meas.comp (measurable_pi_apply i)
  have hX_bd : ∀ i, ∀ᵐ x ∂π, |X i x| ≤ (N : ℝ)⁻¹ := fun i ↦
    (measurePreserving_eval (fun _ : Fin N ↦ μ) i).quasiMeasurePreserving.ae hu_bd
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  have hZ_bd : ∀ᵐ x ∂π, |Z x| ≤ 1 := (ae_all_iff.mpr hX_bd).mono fun x hx ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hx i).trans_eq <| by
      simp [(Nat.cast_pos.mpr hN).ne']
  have hZ_mem2 : MemLp Z 2 π := MemLp.of_bound hZ_meas.aestronglyMeasurable 1 hZ_bd
  have hdiff_eq : ∀ x : Fin N → ℝ, (f_map x).2 0 - s 0 = -(δ ^ 2) + Z x := fun x ↦ by
    calc (f_map x).2 0 - s 0 = 1 / 2 + (N : ℝ)⁻¹ * ∑ i, Y (x i) - (1 / 2 + δ) := by
          dsimp [f_map, δ]; ring
      _ = -(δ ^ 2) + Z x := by
          dsimp [Z, X, u]; rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, hm_eq]; field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  have hint_run :
      Integrable (fun q ↦ ‖WithLp.toLp 2 (q.2 - s)‖) (runMeasure (bhatiaDavisAlg N) ν) := by
    rw [hrun, integrable_map_measure hg_meas.aestronglyMeasurable hf_meas.aemeasurable]
    simp_rw [Function.comp_def, hnorm_eq, hdiff_eq]
    exact Integrable.of_bound
      (continuous_abs.measurable.comp (measurable_const.add hZ_meas)).aestronglyMeasurable
      (δ ^ 2 + 1) (hZ_bd.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg (sq_nonneg δ)]; linarith))
  refine ⟨?_, hint_run, ?_⟩
  · have hp : MeasurableSet
        {ω : Hist 1 1 N × (Fin 1 → ℝ) | totalCost (fun _ ↦ 1) ω.1 ≤ (N : ℝ)} :=
      measurableSet_le ((measurable_totalCost _).comp measurable_fst) measurable_const
    rw [hrun, ae_map_iff hf_meas.aemeasurable hp]
    exact Eventually.of_forall fun _ ↦ le_of_eq <| by
      rw [totalCost_of_scheduledAction (N := fun _ _ : Fin 1 ↦ N) (T := N) (by simp)
        (fun i ↦ (scheduledAction_const_one N i.2).symm)]; simp
  · have hmean0 (i : Fin N) : ∫ x, X i x ∂π = 0 := by
      have heq := integral_map (μ := π) (φ := Function.eval i) (f := u)
        (measurable_pi_apply i).aemeasurable hu_meas.aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq] at heq
      rw [show (fun x ↦ X i x) = fun x ↦ u (Function.eval i x) from rfl, ← heq]
      dsimp [u]; rw [integral_const_mul, integral_sub hY_int (integrable_const m), integral_const,
        probReal_univ, smul_eq_mul, one_mul]; dsimp [m]; ring
    have hX_mem2 (i : Fin N) : MemLp (X i) 2 π :=
      MemLp.of_bound (hX_meas i).aestronglyMeasurable (N : ℝ)⁻¹ (hX_bd i)
    have hZ_mean : ∫ x, Z x ∂π = 0 := by
      rw [show Z = ∑ i, X i from by ext x; simp [Z]]; simp_rw [Finset.sum_apply,
        integral_finsetSum Finset.univ fun i _ ↦ (hX_mem2 i).integrable one_le_two, hmean0,
        Finset.sum_const_zero]
    have hZ_var : variance Z π = ∫ x, (Z x) ^ 2 ∂π := by
      rw [variance_eq_sub hZ_mem2, hZ_mean]; simp
    have hZ2_le : ∫ x, (Z x) ^ 2 ∂π ≤ ξ / N := by
      have hindep : iIndepFun X π :=
        (iIndepFun_pi (fun _ : Fin N ↦ aemeasurable_id)).comp (fun _ ↦ u) (fun _ ↦ hu_meas)
      have hvarX (i : Fin N) : variance (X i) π = (N : ℝ)⁻¹ ^ 2 * variance Y μ := by
        rw [show X i = u ∘ Function.eval i from rfl, ← variance_map hu_meas.aemeasurable
          (measurable_pi_apply i).aemeasurable,
          (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq]
        dsimp [u]; rw [variance_const_mul, variance_sub_const hY_meas.aestronglyMeasurable]
      rw [← hZ_var, show Z = ∑ i : Fin N, X i from by ext x; simp [Z],
        IndepFun.variance_sum (fun i _ ↦ hX_mem2 i) (fun i _ j _ hij ↦ hindep.indepFun hij)]
      simp_rw [hvarX, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvarY_le (sq_nonneg _))
        (by positivity)).trans_eq (by field_simp [(Nat.cast_pos.mpr hN).ne'])
    have hZ_abs_le : ∫ x, |Z x| ∂π ≤ √(ξ / N) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hZ2_le)
      have hv := variance_nonneg (|Z|) π; rw [variance_eq_sub hZ_mem2.abs] at hv
      have hsq : (fun x ↦ (|Z| ^ 2) x) = fun x ↦ (Z x) ^ 2 := funext fun x ↦ by simp [sq_abs]
      rw [hsq] at hv; simp only [Pi.abs_apply] at hv; linarith
    have hf_int : Integrable (fun x ↦ ‖WithLp.toLp 2 ((f_map x).2 - s)‖) π :=
      (integrable_map_measure hg_meas.aestronglyMeasurable hf_meas.aemeasurable).mp
        (hrun ▸ hint_run)
    have hZ_abs_int : Integrable (fun x ↦ |Z x|) π := hZ_mem2.abs.integrable one_le_two
    have htri : ∫ x, ‖WithLp.toLp 2 ((f_map x).2 - s)‖ ∂π ≤ ξ ^ 2 + √(ξ / N) := by
      refine (integral_mono hf_int ((integrable_const (ξ ^ 2)).add hZ_abs_int) fun x ↦ by
        rw [hnorm_eq, hdiff_eq]
        exact (abs_add_le _ _).trans (add_le_add (by
          rw [abs_neg, abs_of_nonneg (sq_nonneg δ)]; exact pow_le_pow_left₀ hδ0 hδ_le 2)
          le_rfl)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const (ξ ^ 2)) hZ_abs_int, integral_const,
        probReal_univ, smul_eq_mul, one_mul]; linarith
    rwa [hrun, integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable]

/-- **Bhatia–Davis Counterexample to Unqualified Theorem 5.2**: at `K = 1, J = 1, R = 2, p = 2,
c = 1, s⋆ = 1/2, σ = √3/2`, the instance is interior and realizable by `(3/4)•δ₀ + (1/4)•δ₂`,
yet omitting `σ^2 ≤ R_0^2 / 2` allows an `O(B^{-3/4})` estimator violating Theorem 5.2 across the
entire `ξ(B)`-ball for any `C₃ > 0`. -/
theorem lower_bound_exp_bhatia_davis_counterexample :
    let R : ℝ := 2; let p : ℝ≥0∞ := 2
    let c : Fin 1 → ℝ := fun _ ↦ 1; let s₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let σ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ √3 / 2
    (∀ k, s₀ k ∈ Ioo 0 R) ∧ (∀ k, 0 < betaRadius R s₀ k) ∧
      (∃ ν₀, IsBoundedScoreEnv R s₀ σ ν₀) ∧
      ∀ C > 0, ∃ B ≥ lowerExpThreshold p R s₀ σ c, ∃ T : ℕ, ∃ alg : SequentialAlgorithm 1 1 T,
        (∀ s, ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c →
          ∀ ν, IsBoundedScoreEnv R s σ ν → (∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) ∧
            Integrable (fun q ↦ ‖WithLp.toLp p (q.2 - s)‖) (runMeasure alg ν) ∧
            (∫ q, ‖WithLp.toLp p (q.2 - s)‖ ∂runMeasure alg ν <
              C * √(optimalAllocObj p σ c / B)) ∧
            (∫⁻ q, ENNReal.ofReal ‖WithLp.toLp p (q.2 - s)‖ ∂runMeasure alg ν <
              ENNReal.ofReal (C * √(optimalAllocObj p σ c / B)))) ∧
        ((⨆ (s) (_ : ‖WithLp.toLp p (s - s₀)‖ ≤ lowerExpRadius p B σ c)
            (ν) (_ : IsBoundedScoreEnv R s σ ν),
            ∫⁻ q, ENNReal.ofReal ‖WithLp.toLp p (q.2 - s)‖ ∂runMeasure alg ν) <
          ENNReal.ofReal (C * √(optimalAllocObj p σ c / B))) := by
  intro R p c s₀ σ
  have hs₀ : ∀ k, s₀ k ∈ Ioo 0 R := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hrad : ∀ k, betaRadius R s₀ k = 1 / 2 := fun _ ↦ by
    rw [betaRadius_def]; dsimp [s₀, R]; norm_num
  have hreal : ∃ ν₀, IsBoundedScoreEnv R s₀ σ ν₀ := by
    let μ₀ : Measure ℝ := (3 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 2
    have hprob : IsProbabilityMeasure μ₀ := ⟨by
      dsimp [μ₀]; rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
        ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← ENNReal.coe_add]; norm_num⟩
    have hint (f : ℝ → ℝ) : ∫ x, f x ∂μ₀ = (3 / 4 : ℝ) * f 0 + (1 / 4 : ℝ) * f 2 := by
      have hi0 : Integrable f ((3 / 4 : ℝ≥0) • Measure.dirac 0) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
      have hi2 : Integrable f ((1 / 4 : ℝ≥0) • Measure.dirac 2) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
      dsimp [μ₀]; rw [integral_add_measure hi0 hi2, integral_smul_nnreal_measure,
        integral_smul_nnreal_measure, integral_dirac, integral_dirac]; simp [NNReal.smul_def]
    have hmean : ∫ x, x ∂μ₀ = 1 / 2 := by rw [hint (fun x ↦ x)]; norm_num
    refine ⟨fun _ _ ↦ μ₀, isBoundedScoreEnv_iff.mpr ⟨fun _ _ ↦ hprob, fun _ _ ↦ by
      rw [ae_iff, show {x : ℝ | ¬x ∈ Icc 0 R} = (Icc 0 R)ᶜ from rfl]
      dsimp [μ₀, R]; simp [Measure.dirac_apply' _ measurableSet_Icc.compl],
      fun _ _ ↦ hmean, fun _ _ ↦ by
        rw [variance_eq_integral aemeasurable_id]; simp only [id_eq, hmean]
        rw [hint (fun x ↦ (x - 1 / 2) ^ 2)]; dsimp [σ]; rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num⟩⟩
  refine ⟨hs₀, (fun k ↦ by rw [hrad k]; norm_num), hreal, fun C hC ↦ ?_⟩
  have hm : minCostVar σ c 0 = 3 / 4 := by
    rw [minCostVar_def, Subsingleton.elim (optimalJudge σ c 0) 0]
    dsimp [σ, c]; rw [one_mul, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hobj : optimalAllocObj p σ c = 3 / 4 := by
    rw [optimalAllocObj_def, Fin.sum_univ_one, hm, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel (allocExp_pos (by norm_num)).ne', Real.rpow_one]
  have hthresh : lowerExpThreshold p R s₀ σ c = 3 / 4 := by
    rw [lowerExpThreshold_def, Fin.sum_univ_one]
    simp only [Finset.univ_unique, Finset.sup'_singleton, Fin.default_eq_zero, hm, hrad 0]
    rw [show 4 * ((1 / 2 : ℝ)) ^ 2 = 1 by norm_num, div_one, ← Real.rpow_add (by norm_num),
      add_sub_cancel, Real.rpow_one]
  set B : ℝ := max 4 (1 / (16 * C ^ 2) + 81 / C ^ 4)
  have hB4 : 4 ≤ B := le_max_left _ _; have hB_pos : 0 < B := by linarith
  set N : ℕ := ⌊B⌋₊
  have hN_pos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hN_le : (N : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hB_half_N : B / 2 ≤ N := by linarith [Nat.sub_one_lt_floor B]
  set ξ : ℝ := lowerExpRadius p B σ c
  have hξ_eq : ξ = √(3 / (64 * B)) := by dsimp [ξ]; rw [lowerExpRadius_def, hobj]; ring_nf
  have hξ_lt_inv : ξ < 1 / (4 * √B) := by
    rw [hξ_eq, show (1 / (4 * √B) : ℝ) = √(4 / (64 * B)) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; ring]
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) (by positivity))
  have hξ_lt_one : ξ < 1 := by
    have h2 : (2 : ℝ) ≤ √B := Real.le_sqrt_of_sq_le (by linarith)
    linarith [hξ_lt_inv, show 1 / (4 * √B) ≤ 1 / 8 by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith]
  set M : ℝ := ξ ^ 2 + √(ξ / N)
  have hM_lt : M < C * √(optimalAllocObj p σ c / B) := by
    have hsqrtB : 0 < √B := Real.sqrt_pos.mpr hB_pos
    have hc1 : 1 ≤ 4 * C * √B := by
      have h1 := Real.le_sqrt_of_sq_le (show (1 / (4 * C)) ^ 2 ≤ B by
        rw [div_pow, one_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
        exact (le_add_of_nonneg_right (by positivity : 0 ≤ 81 / C ^ 4)).trans (le_max_right _ _))
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * C)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hc2 : 9 ≤ C ^ 2 * √B := by
      have h2 := Real.le_sqrt_of_sq_le (show (9 / C ^ 2) ^ 2 ≤ B by
        rw [div_pow, show (9 : ℝ) ^ 2 = 81 by norm_num, show (C ^ 2) ^ 2 = C ^ 4 by ring]
        exact (le_add_of_nonneg_left (by positivity : 0 ≤ 1 / (16 * C ^ 2))).trans
          (le_max_right _ _))
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
      rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hC.ne')] at this
    have h1 : ξ ^ 2 < C / (4 * √B) := by
      rw [show ξ ^ 2 = 3 / (64 * B) by rw [hξ_eq, Real.sq_sqrt (by positivity)],
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sq_sqrt hB_pos.le, sq_nonneg (√B)]
    have h2 : √(ξ / N) < C / (4 * √B) := by
      have hdiv : ξ / N < 1 / (2 * B * √B) := (div_lt_div₀ hξ_lt_inv hB_half_N (by positivity)
        (by positivity)).trans_eq (by field_simp; ring)
      have hlt2 : 1 / (2 * B * √B) < C ^ 2 / (16 * B) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [hB_pos, hc2]
      rw [← Real.sqrt_sq (div_nonneg hC.le (mul_nonneg (by norm_num) hsqrtB.le))]
      exact Real.sqrt_lt_sqrt (div_nonneg (lowerExpRadius_nonneg _ _ _ _) (Nat.cast_nonneg _))
        (hdiv.trans (hlt2.trans_eq (by
          rw [div_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, Real.sq_sqrt hB_pos.le])))
    have h3 : C / (2 * √B) < C * √(optimalAllocObj p σ c / B) := by
      rw [hobj, show C / (2 * √B) = C * √(1 / (4 * B)) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring,
        show (3 / 4 : ℝ) / B = 3 / (4 * B) by ring]
      exact mul_lt_mul_of_pos_left
        (Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) (by positivity)))
        hC
    linarith [add_lt_add h1 h2, show C / (4 * √B) + C / (4 * √B) = C / (2 * √B) by ring]
  have hRHS_pos : 0 < C * √(optimalAllocObj p σ c / B) := by rw [hobj]; positivity
  refine ⟨B, (by rw [hthresh]; linarith), N, bhatiaDavisAlg N, fun s hs ν hν ↦ ?_, ?_⟩
  · obtain ⟨hcost, hint, herr⟩ := bhatia_davis_alg_error_le hN_pos hξ_lt_one hs hν
    have herr_lt := herr.trans_lt hM_lt
    have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
    refine ⟨hcost.mono fun _ hω ↦ hω.trans hN_le, hint, herr_lt, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hRHS_pos).mpr herr_lt
  · refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hRHS_pos).mpr hM_lt)
    refine iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun ν ↦ iSup_le fun hν ↦ ?_
    obtain ⟨_, hint, herr⟩ := bhatia_davis_alg_error_le hN_pos hξ_lt_one hs hν
    have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal herr

end Papers.arxiv_2605_23362
