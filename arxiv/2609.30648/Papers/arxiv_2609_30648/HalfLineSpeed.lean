module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30648.Environment
public import Papers.arxiv_2609_30648.HalfLineCrossing
public import Papers.arxiv_2609_30648.RootedTreeWalk

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.MarkovChain.Returns

/-!
# Half-Line Crossing Mean Limits, Hitting-Time SLLN, and Speed Transfers

Formalizes half-line RWRE quenched/annealed laws, `limitmean1`, `proposlimit1`, `newlemma1`,
`newlemma3`, and the reflected-block zero-speed criterion from Oraby and Telcs
(`arXiv:2609.30648v1`), under standard Lean axioms. Corresponds to `main__1_.tex` Section 3.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Half-line RWRE edge weights, quenched/annealed laws, and speed predicate -/

section HalfLineMeasures
variable {Ω_w : Type*}

/-- Nonnegative half-line edge conductances `u_k(ω) = max(w_k(ω), 0)` from weight ratios `r`. -/
noncomputable def halfLineEdgeWeights (r : ℕ → Ω_w → ℝ) (ω : Ω_w) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (envWeight r k ω)
/-- Function-level unfolding of `halfLineEdgeWeights`. -/
theorem halfLineEdgeWeights_def (r : ℕ → Ω_w → ℝ) (ω : Ω_w) :
    halfLineEdgeWeights r ω = fun k ↦ Real.toNNReal (envWeight r k ω) := by rfl
/-- Pointwise evaluation of `halfLineEdgeWeights`. -/
@[simp, grind =] theorem halfLineEdgeWeights_apply (r : ℕ → Ω_w → ℝ) (ω : Ω_w) (k : ℕ) :
    halfLineEdgeWeights r ω k = Real.toNNReal (envWeight r k ω) := by rfl
/-- Positivity of `halfLineEdgeWeights r ω k` when `0 < r j ω` for all `j ≥ 1`. -/
theorem halfLineEdgeWeights_pos {r : ℕ → Ω_w → ℝ} {ω : Ω_w} (hr : ∀ j ≥ 1, 0 < r j ω)
    (k : ℕ) : 0 < halfLineEdgeWeights r ω k :=
  Real.toNNReal_pos.mpr (envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1)
/-- Inverse step ratio identity `halfLineStepRatio (halfLineEdgeWeights r ω) k = (r k ω)⁻¹`. -/
theorem halfLineStepRatio_halfLineEdgeWeights {r : ℕ → Ω_w → ℝ} {ω : Ω_w}
    (hr : ∀ j ≥ 1, 0 < r j ω) {k : ℕ} (hk : 1 ≤ k) :
    halfLineStepRatio (halfLineEdgeWeights r ω) k = (r k ω)⁻¹ := by
  simpa only [halfLineEdgeWeights_def] using
    halfLineStepRatio_envWeight hk fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1
/-- Measurability of `ω ↦ halfLineEdgeWeights r ω k` when `r n` is measurable for `n ≥ 1`. -/
@[fun_prop] theorem measurable_halfLineEdgeWeights [MeasurableSpace Ω_w] {r : ℕ → Ω_w → ℝ}
    (hr : ∀ n ≥ 1, Measurable (r n)) (k : ℕ) : Measurable (fun ω ↦ halfLineEdgeWeights r ω k) :=
  (measurable_envWeight fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1).real_toNNReal

/-- Conductance kernel on `ℕ` induced by the random weight environment `r` at sample `ω`. -/
noncomputable def halfLineEnvConductance (r : ℕ → Ω_w → ℝ) (ω : Ω_w) (x y : ℕ) : ℝ≥0 :=
  halfLineConductance (halfLineEdgeWeights r ω) x y
/-- Function-level unfolding of `halfLineEnvConductance`. -/
theorem halfLineEnvConductance_def (r : ℕ → Ω_w → ℝ) (ω : Ω_w) :
    halfLineEnvConductance r ω = halfLineConductance (halfLineEdgeWeights r ω) := by rfl
/-- Pointwise evaluation of `halfLineEnvConductance`. -/
@[simp, grind =] theorem halfLineEnvConductance_apply (r : ℕ → Ω_w → ℝ) (ω : Ω_w) (x y : ℕ) :
    halfLineEnvConductance r ω x y = if y = x + 1 then Real.toNNReal (envWeight r x ω)
      else if x = y + 1 then Real.toNNReal (envWeight r y ω) else 0 := by
  dsimp only [halfLineEnvConductance]; rw [halfLineConductance_apply]; rfl
/-- Measurability of `ω ↦ halfLineEnvConductance r ω x y` for all `x, y : ℕ`. -/
theorem measurable_halfLineEnvConductance [MeasurableSpace Ω_w] {r : ℕ → Ω_w → ℝ}
    (hr : ∀ n ≥ 1, Measurable (r n)) (x y : ℕ) :
    Measurable (fun ω ↦ halfLineEnvConductance r ω x y) := by
  by_cases h1 : y = x + 1
  · simp only [halfLineEnvConductance_apply, h1, ↓reduceIte, ← halfLineEdgeWeights_apply]
    exact measurable_halfLineEdgeWeights hr x
  · by_cases h2 : x = y + 1
    · have hneq : y ≠ y + 1 + 1 := by omega
      simp only [halfLineEnvConductance_apply, h2, hneq, ↓reduceIte, ← halfLineEdgeWeights_apply]
      exact measurable_halfLineEdgeWeights hr y
    · simp only [halfLineEnvConductance_apply, h1, h2, ↓reduceIte]
      exact measurable_const
/-- Local finiteness of `halfLineEnvConductance r ω` for every `ω`. -/
theorem isLocallyFiniteConductance_halfLineEnv (r : ℕ → Ω_w → ℝ) (ω : Ω_w) :
    IsLocallyFiniteConductance (halfLineEnvConductance r ω) :=
  isLocallyFiniteConductance_halfLine (halfLineEdgeWeights r ω)

/-- Quenched half-line RWRE Markov kernel `ω ↦ RW_0(ω)` from `Ω_w` to `ℕ → ℕ`. -/
noncomputable def halfLineQuenchedKernel [MeasurableSpace Ω_w] (r : ℕ → Ω_w → ℝ)
    (hr : ∀ n ≥ 1, Measurable (r n)) : Kernel Ω_w (ℕ → ℕ) :=
  rwQuenchedKernel (halfLineEnvConductance r) 0
    (measurable_halfLineEnvConductance hr) (isLocallyFiniteConductance_halfLineEnv r)
/-- Pointwise evaluation of `halfLineQuenchedKernel`. -/
@[simp, grind =] theorem halfLineQuenchedKernel_apply [MeasurableSpace Ω_w] (r : ℕ → Ω_w → ℝ)
    (hr : ∀ n ≥ 1, Measurable (r n)) (ω : Ω_w) : halfLineQuenchedKernel r hr ω =
      markovChainLaw (Measure.dirac 0) (halfLineKernel (halfLineEdgeWeights r ω)) := by
  dsimp only [halfLineQuenchedKernel]; rw [rwQuenchedKernel_apply]
  congr 1; rw [halfLineKernel_def, halfLineEnvConductance_def]
/-- Function-level unfolding of `halfLineQuenchedKernel`. -/
theorem halfLineQuenchedKernel_def [MeasurableSpace Ω_w] (r : ℕ → Ω_w → ℝ)
    (hr : ∀ n ≥ 1, Measurable (r n)) : ⇑(halfLineQuenchedKernel r hr) = fun ω ↦
      markovChainLaw (Measure.dirac 0) (halfLineKernel (halfLineEdgeWeights r ω)) :=
  funext (halfLineQuenchedKernel_apply r hr)
/-- `halfLineQuenchedKernel` is a Markov kernel. -/
instance instIsMarkovKernelHalfLineQuenchedKernel [MeasurableSpace Ω_w] (r : ℕ → Ω_w → ℝ)
    (hr : ∀ n ≥ 1, Measurable (r n)) : IsMarkovKernel (halfLineQuenchedKernel r hr) := by
  dsimp only [halfLineQuenchedKernel]; infer_instance

/-- Joint environment-and-walk measure `S_0` on `Ω_w × (ℕ → ℕ)`. -/
noncomputable def halfLineJointMeasure [MeasurableSpace Ω_w] (Q : Measure Ω_w)
    (r : ℕ → Ω_w → ℝ) (hr : ∀ n ≥ 1, Measurable (r n)) : Measure (Ω_w × (ℕ → ℕ)) :=
  jointWalkMeasure Q (halfLineEnvConductance r) 0
    (measurable_halfLineEnvConductance hr) (isLocallyFiniteConductance_halfLineEnv r)
/-- Definitional unfolding of `halfLineJointMeasure`. -/
theorem halfLineJointMeasure_def [MeasurableSpace Ω_w] (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ)
    (hr : ∀ n ≥ 1, Measurable (r n)) :
    halfLineJointMeasure Q r hr = Q ⊗ₘ halfLineQuenchedKernel r hr := by
  dsimp only [halfLineJointMeasure, halfLineQuenchedKernel]; rw [jointWalkMeasure_def]
/-- Setwise evaluation of `halfLineJointMeasure`. -/
@[simp, grind =] theorem halfLineJointMeasure_apply [MeasurableSpace Ω_w] (Q : Measure Ω_w)
    (r : ℕ → Ω_w → ℝ) (hr : ∀ n ≥ 1, Measurable (r n)) (s : Set (Ω_w × (ℕ → ℕ))) :
    halfLineJointMeasure Q r hr s = (Q ⊗ₘ halfLineQuenchedKernel r hr) s := by
  rw [halfLineJointMeasure_def]
/-- `halfLineJointMeasure` is a probability measure whenever `Q` is. -/
instance instIsProbabilityMeasureHalfLineJointMeasure [MeasurableSpace Ω_w] (Q : Measure Ω_w)
    [IsProbabilityMeasure Q] (r : ℕ → Ω_w → ℝ) (hr : ∀ n ≥ 1, Measurable (r n)) :
    IsProbabilityMeasure (halfLineJointMeasure Q r hr) := by
  rw [halfLineJointMeasure_def]; infer_instance

/-- Annealed half-line RWRE measure `S = halfLineQuenchedKernel ∘ₘ Q` on `ℕ → ℕ`. -/
noncomputable def halfLineAnnealedMeasure [MeasurableSpace Ω_w] (Q : Measure Ω_w)
    (r : ℕ → Ω_w → ℝ) (hr : ∀ n ≥ 1, Measurable (r n)) : Measure (ℕ → ℕ) :=
  annealedWalkMeasure Q (halfLineEnvConductance r) 0
    (measurable_halfLineEnvConductance hr) (isLocallyFiniteConductance_halfLineEnv r)
/-- Definitional unfolding of `halfLineAnnealedMeasure`. -/
theorem halfLineAnnealedMeasure_def [MeasurableSpace Ω_w] (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ)
    (hr : ∀ n ≥ 1, Measurable (r n)) :
    halfLineAnnealedMeasure Q r hr = halfLineQuenchedKernel r hr ∘ₘ Q := by
  dsimp only [halfLineAnnealedMeasure, halfLineQuenchedKernel]; rw [annealedWalkMeasure_def]
/-- Setwise evaluation of `halfLineAnnealedMeasure`. -/
@[simp, grind =] theorem halfLineAnnealedMeasure_apply [MeasurableSpace Ω_w] (Q : Measure Ω_w)
    (r : ℕ → Ω_w → ℝ) (hr : ∀ n ≥ 1, Measurable (r n)) (s : Set (ℕ → ℕ)) :
    halfLineAnnealedMeasure Q r hr s = (halfLineQuenchedKernel r hr ∘ₘ Q) s := by
  rw [halfLineAnnealedMeasure_def]
/-- `halfLineAnnealedMeasure` is a probability measure whenever `Q` is. -/
instance instIsProbabilityMeasureHalfLineAnnealedMeasure [MeasurableSpace Ω_w] (Q : Measure Ω_w)
    [IsProbabilityMeasure Q] (r : ℕ → Ω_w → ℝ) (hr : ∀ n ≥ 1, Measurable (r n)) :
    IsProbabilityMeasure (halfLineAnnealedMeasure Q r hr) := by
  rw [halfLineAnnealedMeasure_def]; infer_instance

/-- Quenched-to-annealed equivalence for measurable events on `ℕ → ℕ`. -/
theorem ae_halfLineAnnealedMeasure_iff_ae_quenched [MeasurableSpace Ω_w] (Q : Measure Ω_w)
    (r : ℕ → Ω_w → ℝ) (hr : ∀ n ≥ 1, Measurable (r n)) {E : (ℕ → ℕ) → Prop}
    (hE : MeasurableSet {x | E x}) : (∀ᵐ x ∂(halfLineAnnealedMeasure Q r hr), E x) ↔
      ∀ᵐ ω ∂Q, ∀ᵐ x ∂(halfLineQuenchedKernel r hr ω), E x :=
  ae_annealedWalkMeasure_iff_ae_quenched Q _ 0 _ _ hE

/-- Almost-sure linear speed `X_n / n → v` for a half-line path measure `S` on `ℕ → ℕ`. -/
def HasHalfLineSpeed (S : Measure (ℕ → ℕ)) (v : ℝ) : Prop :=
  ∀ᵐ x ∂S, Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 v)
/-- Definitional unfolding of `HasHalfLineSpeed`. -/
theorem hasHalfLineSpeed_def (S : Measure (ℕ → ℕ)) (v : ℝ) : HasHalfLineSpeed S v =
    (∀ᵐ x ∂S, Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 v)) := by rfl
/-- Characterization of `HasHalfLineSpeed`. -/
@[simp, grind =] theorem hasHalfLineSpeed_iff (S : Measure (ℕ → ℕ)) (v : ℝ) :
    HasHalfLineSpeed S v ↔ ∀ᵐ x ∂S, Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 v) :=
  Iff.rfl

end HalfLineMeasures

/-! ### 2. Independence helpers and Lemma `limitmean1` -/

section LimitMean1

private def posIcc (a b : ℕ) : Finset {i : ℕ // 1 ≤ i} :=
  (Finset.Icc a b).subtype fun i ↦ 1 ≤ i

private def restrictPos {S : Finset {i : ℕ // 1 ≤ i}} (v : S → ℝ) (i : ℕ) : ℝ :=
  if h : ∃ hi : 1 ≤ i, ⟨i, hi⟩ ∈ S then v ⟨⟨i, h.1⟩, h.2⟩ else 0

private lemma measurable_restrictPos (S : Finset {i : ℕ // 1 ≤ i}) (i : ℕ) :
    Measurable (fun v : S → ℝ ↦ restrictPos v i) := by
  dsimp only [restrictPos]; split_ifs; exacts [measurable_pi_apply _, measurable_const]

private lemma measurable_etaSeq_of {Ω : Type*} [MeasurableSpace Ω] {s : ℕ → Ω → ℝ}
    (hs_meas : ∀ n ≥ 1, Measurable (s n)) (k : ℕ) :
    Measurable (fun ω ↦ etaSeq (fun i ↦ s i ω) k) := by
  simp_rw [etaSeq_eq_sum_prod]
  exact Finset.measurable_sum _ fun j hj ↦ Finset.measurable_prod _ fun i hi ↦
    hs_meas i ((Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hi).1)

private def tailProd (s : ℕ → ℝ) (j k : ℕ) : ℝ := ∏ i ∈ Finset.Icc (j + 1) k, s i
private def tailEta (s : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (j + 1) k, ∏ i ∈ Finset.Icc m k, s i

private lemma prod_restrictPos {Ω : Type*} (s : ℕ → Ω → ℝ) (ω : Ω) {a b m n : ℕ}
    (ha : 1 ≤ a) (hm : a ≤ m) (hn : n ≤ b) :
    ∏ i ∈ Finset.Icc m n, restrictPos (fun x : posIcc a b ↦ s x.1 ω) i =
      ∏ i ∈ Finset.Icc m n, s i ω :=
  Finset.prod_congr rfl fun i hi ↦ by
    have hmem : i ∈ Finset.Icc a b := Finset.mem_Icc.mpr
      ⟨hm.trans (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hn⟩
    dsimp only [restrictPos]
    split_ifs with h <;> [rfl; exact absurd ⟨ha.trans (Finset.mem_Icc.mp hmem).1,
      Finset.mem_subtype.mpr hmem⟩ h]

private lemma indepFun_etaSeq_pair_tail {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ → Ω → ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q) (j k : ℕ) :
    (fun ω ↦ etaSeq (fun i ↦ s i ω) j) ⟂ᵢ[Q]
      (fun ω ↦ (tailEta (fun i ↦ s i ω) j k, tailProd (fun i ↦ s i ω) j k)) := by
  have hfin := hs_ind.indepFun_finset (posIcc 1 j) (posIcc (j + 1) k)
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [posIcc, Finset.mem_subtype, Finset.mem_Icc] at h1 h2; omega)
    fun i ↦ hs_meas i.1 i.2
  refine (hfin.comp (measurable_etaSeq_of (fun i _ ↦ measurable_restrictPos _ i) j)
    ((Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_prod _ fun i _ ↦
      measurable_restrictPos _ i).prodMk (Finset.measurable_prod _ fun i _ ↦
      measurable_restrictPos _ i))).congr
    (EventuallyEq.of_eq (funext fun ω ↦ by
      simp_rw [etaSeq_eq_sum_prod]
      exact Finset.sum_congr rfl fun m hm ↦
        prod_restrictPos s ω le_rfl (Finset.mem_Icc.mp hm).1 le_rfl))
    (EventuallyEq.of_eq (funext fun ω ↦ by
      ext <;> dsimp only [Function.comp_apply, tailEta, tailProd]
      · exact Finset.sum_congr rfl fun m hm ↦
          prod_restrictPos s ω (Nat.le_add_left 1 j) (Finset.mem_Icc.mp hm).1 le_rfl
      · exact prod_restrictPos s ω (Nat.le_add_left 1 j) le_rfl le_rfl))

private lemma indepFun_s_etaSeq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ → Ω → ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q) (k : ℕ) :
    s (k + 1) ⟂ᵢ[Q] (fun ω ↦ etaSeq (fun i ↦ s i ω) k) :=
  ((indepFun_etaSeq_pair_tail hs_meas hs_ind k (k + 1)).symm.comp measurable_snd
    measurable_id).congr (EventuallyEq.of_eq (funext fun _ ↦ by simp [tailProd])) EventuallyEq.rfl

/-- Integrability of `etaSeq (s · ω) k` for mutually independent integrable `s_n`. -/
theorem integrable_etaSeq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ → Ω → ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_int : ∀ n ≥ 1, Integrable (s n) Q) (k : ℕ) :
    Integrable (fun ω ↦ etaSeq (fun i ↦ s i ω) k) Q := by
  have := hs_ind.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
    exact (((indepFun_s_etaSeq hs_meas hs_ind k).comp measurable_id
      (measurable_id.const_add 1)).integrable_mul (hs_int (k + 1) (by omega))
      ((integrable_const 1).add ih)).congr (Eventually.of_forall fun _ ↦ by simp [etaSeq_succ])

/-- Product expectation identity `E[η_k(s)] = η_k(E[s])` for independent `s_n`. -/
theorem integral_etaSeq_eq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ → Ω → ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_int : ∀ n ≥ 1, Integrable (s n) Q) (k : ℕ) :
    ∫ ω, etaSeq (fun i ↦ s i ω) k ∂Q = etaSeq (fun i ↦ ∫ ω, s i ω ∂Q) k := by
  have := hs_ind.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : ∫ ω, s (k + 1) ω * (1 + etaSeq (fun i ↦ s i ω) k) ∂Q =
        (∫ ω, s (k + 1) ω ∂Q) * ∫ ω, (1 + etaSeq (fun i ↦ s i ω) k) ∂Q := by
      simpa only [Function.comp_apply, id_eq] using ((indepFun_s_etaSeq hs_meas hs_ind k).comp
        measurable_id (measurable_id.const_add 1)).integral_fun_mul_eq_mul_integral
        (hs_meas (k + 1) (by omega)).aestronglyMeasurable
        ((measurable_etaSeq_of hs_meas k).const_add 1).aestronglyMeasurable
    simp_rw [etaSeq_succ]
    rw [hmul, integral_add (integrable_const 1)
      (integrable_etaSeq_of_iIndepFun hs_meas hs_ind hs_int k),
      integral_const, probReal_univ, smul_eq_mul, mul_one, ih]

/-- Product expectation identity `E[μ_k(s)] = μ_k(E[s])` for independent `s_n`. -/
theorem integral_meanCross_eq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ → Ω → ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_int : ∀ n ≥ 1, Integrable (s n) Q) (k : ℕ) :
    ∫ ω, meanCross (fun i ↦ s i ω) k ∂Q = meanCross (fun i ↦ ∫ ω, s i ω ∂Q) k := by
  have := hs_ind.isProbabilityMeasure; simp_rw [meanCross_apply]
  rw [integral_add (integrable_const 1)
    ((integrable_etaSeq_of_iIndepFun hs_meas hs_ind hs_int k).const_mul 2), integral_const,
    probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
    integral_etaSeq_eq_of_iIndepFun hs_meas hs_ind hs_int]

/-- Deterministic limit `η_k(s̄) → sLim / (1 - sLim)` whenever `0 ≤ s̄_i` and `s̄_i → sLim < 1`. -/
theorem tendsto_etaSeq_of_tendsto_lt_one {sBar : ℕ → ℝ} {sLim : ℝ}
    (hs_nn : ∀ i ≥ 1, 0 ≤ sBar i) (hs_lt : sLim < 1) (hs_tend : Tendsto sBar atTop (𝓝 sLim)) :
    Tendsto (etaSeq sBar) atTop (𝓝 (sLim / (1 - sLim))) := by
  have h1s : 0 < 1 - sLim := sub_pos.mpr hs_lt
  have hs0 : 0 ≤ sLim := ge_of_tendsto hs_tend ((eventually_ge_atTop 1).mono hs_nn)
  let L := sLim / (1 - sLim); let q := (1 + sLim) / 2
  have hL_eq : sLim * (1 + L) = L := by dsimp [L]; field_simp [h1s.ne']; ring
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hL1 : 0 < 1 + L := by have := div_nonneg hs0 h1s.le; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and <|
    (hs_tend.eventually (gt_mem_nhds (by dsimp [q]; linarith : sLim < q))).and
    (hs_tend.eventually (Metric.ball_mem_nhds sLim
      (by positivity : 0 < (1 - q) * ε / (2 * (1 + L)))))
  have hrec (t : ℕ) : |etaSeq sBar (M₀ + t) - L| ≤ q ^ t * |etaSeq sBar M₀ - L| + ε / 2 := by
    induction t with
    | zero => rw [add_zero, pow_zero, one_mul]; exact le_add_of_nonneg_right (by positivity)
    | succ t ih =>
      obtain ⟨_, hN, hK⟩ := hM₀ (M₀ + t + 1) (by omega); rw [← Nat.add_assoc, etaSeq_succ]
      have h1 : |sBar (M₀ + t + 1) * (etaSeq sBar (M₀ + t) - L)| ≤
          q * |etaSeq sBar (M₀ + t) - L| := by
        rw [abs_mul, abs_of_nonneg (hs_nn _ (by omega))]
        exact mul_le_mul_of_nonneg_right hN.le (abs_nonneg _)
      have h2 : |(sBar (M₀ + t + 1) - sLim) * (1 + L)| ≤ (1 - q) * (ε / 2) := by
        rw [abs_mul, abs_of_pos hL1]
        exact (mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using hK.le) hL1.le).trans_eq
          (by field_simp [hL1.ne'])
      have hsp : sBar (M₀ + t + 1) * (1 + etaSeq sBar (M₀ + t)) - L =
          sBar (M₀ + t + 1) * (etaSeq sBar (M₀ + t) - L) +
            (sBar (M₀ + t + 1) - sLim) * (1 + L) := by linear_combination hL_eq
      linarith [(hsp ▸ abs_add_le _ _).trans (add_le_add h1 h2),
        mul_le_mul_of_nonneg_left ih hq0.le,
        show q * (q ^ t * |etaSeq sBar M₀ - L| + ε / 2) + (1 - q) * (ε / 2) =
          q ^ (t + 1) * |etaSeq sBar M₀ - L| + ε / 2 by rw [pow_succ']; ring]
  have hpow : Tendsto (fun m : ℕ ↦ q ^ m * (|etaSeq sBar M₀ - L| + 1)) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _
  obtain ⟨K₃, hK₃⟩ :=
    eventually_atTop.mp (hpow.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨M₀ + K₃, fun n hn ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show M₀ ≤ n by omega)
  have h1 : q ^ t * |etaSeq sBar M₀ - L| < ε / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq0.le t)).trans_lt (hK₃ t (by omega))
  rw [Real.dist_eq]; linarith [hrec t]

/-- Deterministic limit `μ_k(s̄) → (1 + sLim) / (1 - sLim)` for `0 ≤ s̄_i → sLim < 1`. -/
theorem tendsto_meanCross_of_tendsto_lt_one {sBar : ℕ → ℝ} {sLim : ℝ}
    (hs_nn : ∀ i ≥ 1, 0 ≤ sBar i) (hs_lt : sLim < 1) (hs_tend : Tendsto sBar atTop (𝓝 sLim)) :
    Tendsto (meanCross sBar) atTop (𝓝 ((1 + sLim) / (1 - sLim))) := by
  have hlim : (1 : ℝ) + 2 * (sLim / (1 - sLim)) = (1 + sLim) / (1 - sLim) := by
    have : 1 - sLim ≠ 0 := sub_ne_zero.mpr hs_lt.ne'; field_simp [this]; ring
  simpa [meanCross_def, hlim] using (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_etaSeq_of_tendsto_lt_one hs_nn hs_lt hs_tend).const_mul 2)

/-- General-ratio **Lemma `limitmean1`**: for independent nonnegative-a.s. integrable `s_n`
with `E[s_n] → sLim < 1`, `E[μ_k(s)] → (1 + sLim) / (1 - sLim)`. -/
theorem tendsto_integral_meanCross_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ → Ω → ℝ} {sLim : ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_nn : ∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 ≤ s n ω) (hs_int : ∀ n ≥ 1, Integrable (s n) Q)
    (hs_lt : sLim < 1) (hs_tend : Tendsto (fun n : ℕ ↦ ∫ ω, s n ω ∂Q) atTop (𝓝 sLim)) :
    Tendsto (fun k : ℕ ↦ ∫ ω, meanCross (fun i ↦ s i ω) k ∂Q) atTop
      (𝓝 ((1 + sLim) / (1 - sLim))) := by
  simpa only [integral_meanCross_eq_of_iIndepFun hs_meas hs_ind hs_int] using
    tendsto_meanCross_of_tendsto_lt_one (fun i hi ↦ integral_nonneg_of_ae (hs_nn i hi))
      hs_lt hs_tend

/-- **Lemma `limitmean1`**: under `IsRandomWeightEnv Q r`, `HasMeanInvRatio Q r s_w`, and
`s_w < 1`, `E_Q[μ_k(w)] → (1 + s_w) / (1 - s_w)`. -/
theorem tendsto_integral_meanCross_limitmean1 {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} {s_w : ℝ} (henv : IsRandomWeightEnv Q r)
    (hs_mean : HasMeanInvRatio Q r s_w) (hs_lt : s_w < 1) :
    Tendsto (fun k : ℕ ↦ ∫ ω, meanCross (fun i ↦ (r i ω)⁻¹) k ∂Q) atTop
      (𝓝 ((1 + s_w) / (1 - s_w))) :=
  tendsto_integral_meanCross_of_iIndepFun (fun _ hn ↦ (henv.measurable hn).inv)
    (henv.iIndepFun.comp (fun _ x ↦ x⁻¹) fun _ ↦ measurable_inv)
    (fun _ hn ↦ (henv.ae_pos hn).mono fun _ hpos ↦ inv_nonneg.mpr hpos.le)
    (hasMeanInvRatio_iff.mp hs_mean).1 hs_lt (hasMeanInvRatio_iff.mp hs_mean).2

end LimitMean1

/-! ### 3. Proposition 1 (`proposlimit1`): annealed expected hitting time -/

section Proposition1

private lemma meanCross_congr {s₁ s₂ : ℕ → ℝ} (h : ∀ i ≥ 1, s₁ i = s₂ i) (k : ℕ) :
    meanCross s₁ k = meanCross s₂ k := by
  simp only [meanCross_apply, etaSeq_eq_sum_prod]
  exact congrArg (1 + 2 * ·) (Finset.sum_congr rfl fun j hj ↦ Finset.prod_congr rfl fun i hi ↦
    h i ((Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hi).1))

/-- **Annealed hitting-time expectation identity**: `E_S[T_n] = ∑_{k < n} E_Q[μ_k(w)]`. -/
theorem integral_annealed_halfLineHitting_eq {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    (henv : IsRandomWeightEnv Q r) (hinv_int : ∀ n ≥ 1, Integrable (fun ω ↦ (r n ω)⁻¹) Q)
    (n : ℕ) :
    ∫ x, (((halfLineHitting n x).untopD 0 : ℕ) : ℝ)
        ∂(halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn) =
      ∑ k ∈ Finset.range n, ∫ ω, meanCross (fun i ↦ (r i ω)⁻¹) k ∂Q := by
  let hr : ∀ n ≥ 1, Measurable (r n) := fun _ hn ↦ henv.measurable hn
  let f : (ℕ → ℕ) → ℝ := fun x ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ)
  have hf_meas : Measurable f :=
    (measurable_of_countable _).comp ((measurable_halfLineHitting n).untopD 0)
  have hf_inner : ∀ᵐ ω ∂Q, Integrable f (halfLineQuenchedKernel r hr ω) :=
    henv.ae_forall_pos.mono fun _ hω ↦ by
      rw [halfLineQuenchedKernel_apply]
      exact (memLp_halfLineHitting_toNat_two (halfLineEdgeWeights_pos hω) n).integrable one_le_two
  have hinner_ae : (fun ω ↦ ∫ x, f x ∂(halfLineQuenchedKernel r hr ω)) =ᵐ[Q]
      fun ω ↦ ∑ k ∈ Finset.range n, meanCross (fun i ↦ (r i ω)⁻¹) k :=
    henv.ae_forall_pos.mono fun _ hω ↦ by
      dsimp only; rw [halfLineQuenchedKernel_apply,
        integral_halfLineHitting_eq_sum_meanCross (halfLineEdgeWeights_pos hω) n]
      exact Finset.sum_congr rfl fun k _ ↦
        meanCross_congr (fun _ hi ↦ halfLineStepRatio_halfLineEdgeWeights hω hi) k
  have hterm_int : ∀ k ∈ Finset.range n,
      Integrable (fun ω ↦ meanCross (fun i ↦ (r i ω)⁻¹) k) Q := fun k _ ↦ by
    simp_rw [meanCross_apply]
    exact (integrable_const 1).add ((integrable_etaSeq_of_iIndepFun (fun _ hn ↦ (hr _ hn).inv)
      (henv.iIndepFun.comp (fun _ x ↦ x⁻¹) fun _ ↦ measurable_inv) hinv_int k).const_mul 2)
  have hl_eq : ∫⁻ x, ‖f x‖ₑ ∂(halfLineQuenchedKernel r hr ∘ₘ Q) =
      ENNReal.ofReal (∫ ω, ∫ x, f x ∂(halfLineQuenchedKernel r hr ω) ∂Q) := by
    simp_rw [show ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) from
      fun _ ↦ Real.eNorm_of_nonneg (Nat.cast_nonneg _)]
    rw [Measure.lintegral_bind (halfLineQuenchedKernel r hr).aemeasurable
        hf_meas.ennreal_ofReal.aemeasurable,
      lintegral_congr_ae (hf_inner.mono fun _ hω ↦ (ofReal_integral_eq_lintegral_ofReal hω
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).symm),
      ofReal_integral_eq_lintegral_ofReal
        ((integrable_finsetSum _ hterm_int).congr hinner_ae.symm)
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
  rw [halfLineAnnealedMeasure_def, Measure.integral_bind (halfLineQuenchedKernel r hr).aemeasurable
    ⟨hf_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr (hl_eq ▸ ENNReal.ofReal_lt_top)⟩,
    integral_congr_ae hinner_ae, integral_finsetSum _ hterm_int]

/-- **Proposition 1 (`proposlimit1`)**: under `IsRandomWeightEnv Q r`, `HasMeanInvRatio Q r s_w`,
and `s_w < 1`, `E_S[T_n] / n → (1 + s_w) / (1 - s_w)`. -/
theorem tendsto_integral_annealed_halfLineHitting_div_proposlimit1 {Ω_w : Type*}
    [MeasurableSpace Ω_w] {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    {s_w : ℝ} (henv : IsRandomWeightEnv Q r) (hs_mean : HasMeanInvRatio Q r s_w)
    (hs_lt : s_w < 1) :
    Tendsto (fun n : ℕ ↦ (∫ x, (((halfLineHitting n x).untopD 0 : ℕ) : ℝ)
        ∂(halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn)) / (n : ℝ))
      atTop (𝓝 ((1 + s_w) / (1 - s_w))) := by
  refine (tendsto_integral_meanCross_limitmean1 henv hs_mean hs_lt).cesaro.congr fun n ↦ ?_
  rw [integral_annealed_halfLineHitting_eq henv (hasMeanInvRatio_iff.mp hs_mean).1 n,
    div_eq_inv_mul]

end Proposition1

/-! ### 4. Lemma 3 (`newlemma1`): quenched SLLN and Cesàro SLLN under Condition B -/

section Lemma3NewLemma1

private lemma ae_forall_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {P : ℕ → Ω → Prop}
    (h : ∀ n ≥ 1, ∀ᵐ ω ∂Q, P n ω) : ∀ᵐ ω ∂Q, ∀ n ≥ 1, P n ω :=
  ae_all_iff.mpr fun n ↦ if hn : 1 ≤ n then (h n hn).mono fun _ hω _ ↦ hω else
    Eventually.of_forall fun _ hge ↦ absurd hge hn

private lemma summable_var_div_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {C : ℝ} (hv : ∀ k, variance (X k) P ≤ C) :
    Summable (fun k : ℕ ↦ variance (X k) P / ((k : ℝ) + 1) ^ 2) :=
  ((((_root_.summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr
    fun _ ↦ by push_cast; rfl).mul_left C).of_nonneg_of_le
    (fun _ ↦ div_nonneg (variance_nonneg _ _) (by positivity))
    fun k ↦ by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hv k) (by positivity)

private lemma memLp_two_of_bdd {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {f : Ω → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ᵐ ω ∂Q, 0 ≤ f ω ∧ f ω ≤ B) : MemLp f 2 Q :=
  MemLp.of_bound hm.aestronglyMeasurable B (hb.mono fun _ ⟨h0, _⟩ ↦ by rwa [Real.norm_of_nonneg h0])

private lemma tendsto_add_one_div_nhds_one :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hk0]

private lemma etaSeq_split (s : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    etaSeq s k = tailEta s j k + tailProd s j k * etaSeq s j := by
  rw [etaSeq_eq_sum_prod, etaSeq_eq_sum_prod,
    show Finset.Icc 1 k = Finset.Icc 1 j ∪ Finset.Icc (j + 1) k from by
      ext; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega), add_comm]
  congr 1; rw [mul_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := (Finset.mem_Icc.mp hm).2
  rw [show Finset.Icc m k = Finset.Icc m j ∪ Finset.Icc (j + 1) k from by
    ext; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega)]; rfl

private lemma integral_prod_Icc_eq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s : ℕ → Ω → ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q) {a b : ℕ} (ha : 1 ≤ a) :
    ∫ ω, ∏ i ∈ Finset.Icc a b, s i ω ∂Q = ∏ i ∈ Finset.Icc a b, ∫ ω, s i ω ∂Q := by
  let g : Finset.Icc a b → {k : ℕ // 1 ≤ k} := fun i ↦ ⟨i.1, ha.trans (Finset.mem_Icc.mp i.2).1⟩
  have hg : Function.Injective g :=
    fun _ _ h ↦ Subtype.ext (by simpa [g] using congrArg Subtype.val h)
  have h := (hs_ind.precomp hg).integral_fun_prod_eq_prod_integral
    fun i ↦ (hs_meas i.1 (ha.trans (Finset.mem_Icc.mp i.2).1)).aestronglyMeasurable
  rw [show (fun ω ↦ ∏ i ∈ Finset.Icc a b, s i ω) = fun ω ↦ ∏ i : Finset.Icc a b, s (g i).1 ω by
    funext ω; exact (Finset.prod_coe_sort (Finset.Icc a b) (fun i ↦ s i ω)).symm,
    ← Finset.prod_coe_sort (Finset.Icc a b) (fun i ↦ ∫ ω, s i ω ∂Q)]
  exact h

private lemma cov_etaSeq_eq_of_bdd {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {s : ℕ → Ω → ℝ} (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_nn : ∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 ≤ s n ω) {M C₀ : ℝ} (hM : 0 ≤ M)
    (hs_M : ∀ n ≥ 1, ∀ᵐ ω ∂Q, s n ω ≤ M) (hη_C₀ : ∀ k, ∀ᵐ ω ∂Q, etaSeq (fun i ↦ s i ω) k ≤ C₀)
    {j k : ℕ} (hjk : j ≤ k) :
    cov[fun ω ↦ etaSeq (fun i ↦ s i ω) j, fun ω ↦ etaSeq (fun i ↦ s i ω) k; Q] =
      (∏ i ∈ Finset.Icc (j + 1) k, ∫ ω, s i ω ∂Q) *
        variance (fun ω ↦ etaSeq (fun i ↦ s i ω) j) Q := by
  let X := fun ω ↦ etaSeq (fun i ↦ s i ω) j
  let Y := fun ω ↦ tailEta (fun i ↦ s i ω) j k
  let Z := fun ω ↦ tailProd (fun i ↦ s i ω) j k
  have hXm : Measurable X := measurable_etaSeq_of hs_meas j
  have hYm : Measurable Y := Finset.measurable_sum _ fun m hm ↦ Finset.measurable_prod _ fun i hi ↦
    hs_meas i ((Finset.mem_Icc.mp hm).1.trans (Finset.mem_Icc.mp hi).1 |>.trans' (by omega))
  have hZm : Measurable Z := Finset.measurable_prod _ fun i hi ↦
    hs_meas i ((Finset.mem_Icc.mp hi).1.trans' (by omega))
  have hae_nn := ae_forall_one hs_nn; have hae_M := ae_forall_one hs_M
  have hX_bdd : ∀ᵐ ω ∂Q, 0 ≤ X ω ∧ X ω ≤ C₀ :=
    (hae_nn.and (hη_C₀ j)).mono fun _ ⟨h0, hC⟩ ↦ ⟨etaSeq_nonneg h0 j, hC⟩
  have hZ_bdd : ∀ᵐ ω ∂Q, 0 ≤ Z ω ∧ Z ω ≤ M ^ (k - j) := (hae_nn.and hae_M).mono fun _ ⟨h0, hMω⟩ ↦
    ⟨Finset.prod_nonneg fun i hi ↦ h0 i ((Finset.mem_Icc.mp hi).1.trans' (by omega)),
      (Finset.prod_le_prod₀ (fun i hi ↦ h0 i ((Finset.mem_Icc.mp hi).1.trans' (by omega)))
        fun i hi ↦ hMω i ((Finset.mem_Icc.mp hi).1.trans' (by omega))).trans_eq
        (by rw [Finset.prod_const, Nat.card_Icc]; congr 1; omega)⟩
  have hY_bdd : ∀ᵐ ω ∂Q, 0 ≤ Y ω ∧ Y ω ≤ C₀ := by
    filter_upwards [hae_nn, hX_bdd, hZ_bdd, hη_C₀ k] with ω h0 hX hZ hC
    have hY0 : 0 ≤ Y ω := Finset.sum_nonneg fun m hm ↦ Finset.prod_nonneg fun i hi ↦
      h0 i ((Finset.mem_Icc.mp hm).1.trans (Finset.mem_Icc.mp hi).1 |>.trans' (by omega))
    have := etaSeq_split (fun i ↦ s i ω) hjk
    exact ⟨hY0, by linarith [mul_nonneg hZ.1 hX.1]⟩
  have hLpX := memLp_two_of_bdd hXm hX_bdd; have hLpY := memLp_two_of_bdd hYm hY_bdd
  have hLpZX := memLp_two_of_bdd (hZm.mul hXm) ((hZ_bdd.and hX_bdd).mono fun _ ⟨hZ, hX⟩ ↦
    ⟨mul_nonneg hZ.1 hX.1, mul_le_mul hZ.2 hX.2 hX.1 (pow_nonneg hM _)⟩)
  have hP := indepFun_etaSeq_pair_tail hs_meas hs_ind j k
  have hXY : cov[X, Y; Q] = 0 :=
    (hP.comp measurable_id measurable_fst).covariance_eq_zero hLpX hLpY
  have hZX : Z ⟂ᵢ[Q] X := (hP.comp measurable_id measurable_snd).symm
  rw [show (fun ω ↦ etaSeq (fun i ↦ s i ω) k) = Y + Z * X from funext fun _ ↦ etaSeq_split _ hjk,
    covariance_add_right hLpX hLpY hLpZX, hXY, zero_add, covariance_eq_sub hLpX hLpZX]
  have h1 : Q[X * (Z * X)] = Q[Z] * Q[fun ω ↦ X ω ^ 2] := by
    rw [show X * (Z * X) = fun ω ↦ Z ω * (X ω ^ 2) by ext; simp; ring]
    exact (hZX.comp measurable_id (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      hZm.aestronglyMeasurable (hXm.pow_const 2).aestronglyMeasurable
  have h2 : Q[Z * X] = Q[Z] * Q[X] :=
    hZX.integral_fun_mul_eq_mul_integral hZm.aestronglyMeasurable hXm.aestronglyMeasurable
  have hvar := variance_eq_sub hLpX; simp only [Pi.pow_apply] at hvar
  have hZint : Q[Z] = ∏ i ∈ Finset.Icc (j + 1) k, Q[s i] :=
    integral_prod_Icc_eq_of_iIndepFun hs_meas hs_ind (by omega)
  rw [h1, h2, hZint]
  linear_combination (∏ i ∈ Finset.Icc (j + 1) k, Q[s i]) * hvar.symm

private lemma ae_tendsto_sq_sub_mean_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} (hXLp : ∀ k, MemLp (X k) 2 Q) {B : ℝ}
    (hvar : ∀ n : ℕ, variance (∑ k ∈ Finset.range n, X k) Q ≤ B * (n : ℝ)) :
    ∀ᵐ ω ∂Q, Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range (m ^ 2), X k ω) / ((m ^ 2 : ℕ) : ℝ) -
      ∫ y, (∑ k ∈ Finset.range (m ^ 2), X k y) / ((m ^ 2 : ℕ) : ℝ) ∂Q) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := by simpa using (variance_nonneg _ Q).trans (hvar 1)
  let Sbar (m : ℕ) (ω : Ω) : ℝ := (∑ k ∈ Finset.range (m ^ 2), X k ω) / ((m ^ 2 : ℕ) : ℝ)
  have hstep : ∀ r : ℕ, ∀ᵐ ω ∂Q, ∀ᶠ m : ℕ in atTop,
      |Sbar m ω - ∫ y, Sbar m y ∂Q| < 1 / ((r : ℝ) + 1) := fun r ↦ by
    let ε : ℝ := 1 / ((r : ℝ) + 1); have hε : 0 < ε := by positivity
    let E (m : ℕ) : Set Ω := {ω | ε ≤ |Sbar m ω - ∫ y, Sbar m y ∂Q|}
    have hleE (m : ℕ) : Q (E m) ≤ ENNReal.ofReal ((B / ε ^ 2) * ((m : ℝ) ^ 2)⁻¹) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hE0 : E 0 = ∅ := by ext; simp [E, Sbar, hε.not_ge]
        simp [hE0]
      · have hm2 : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by positivity
        have hS_eq : Sbar m = fun ω ↦ (((m ^ 2 : ℕ) : ℝ))⁻¹ * (∑ k ∈ Finset.range (m ^ 2), X k) ω :=
          funext fun _ ↦ by simp [Sbar, div_eq_inv_mul]
        have hvarB : variance (Sbar m) Q ≤ B / (m : ℝ) ^ 2 := by
          rw [hS_eq, variance_const_mul]
          exact (mul_le_mul_of_nonneg_left (hvar (m ^ 2)) (sq_nonneg _)).trans_eq
            (by push_cast; field_simp [hm2.ne'])
        exact (meas_ge_le_variance_div_sq (hS_eq ▸ (memLp_finsetSum' (Finset.range (m ^ 2))
          fun k _ ↦ hXLp k).const_mul _) hε).trans (ENNReal.ofReal_le_ofReal
          ((div_le_div_of_nonneg_right hvarB (sq_nonneg ε)).trans_eq (by ring)))
    have hsumE : ∑' m : ℕ, Q (E m) ≠ ∞ := ((tsum_le_tsum hleE).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (B / ε ^ 2))]
      exact ENNReal.ofReal_lt_top)).ne
    exact (ae_eventually_notMem hsumE).mono fun _ hω ↦ hω.mono fun _ hm ↦ not_le.mp hm
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ; obtain ⟨N, hN⟩ := eventually_atTop.mp (hω r)
  exact ⟨N, fun m hm ↦ by rw [Real.dist_eq, sub_zero]; exact (hN m hm).trans hr⟩

private lemma tendsto_cesaro_of_sq {a : ℕ → ℝ} {L : ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (hsq : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range (m ^ 2), a k) / ((m ^ 2 : ℕ) : ℝ))
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (𝓝 L) := by
  let S (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, a k
  have hS_mono : Monotone S := fun _ _ hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun k _ _ ↦ ha_nn k
  have hm_top : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b ^ 2, fun _ hn ↦ by simpa using Nat.sqrt_le_sqrt hn⟩
  have hr2 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2) / ((k : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa [div_pow] using tendsto_add_one_div_nhds_one.pow 2
  have hr1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa using (hr2.inv₀ one_ne_zero).congr fun k ↦ by push_cast; rw [inv_div]
  have hlo : Tendsto (fun n : ℕ ↦ S (Nat.sqrt n ^ 2) / (((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 L) := by
    have hmul : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n : ℝ) ^ 2 / (((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2)) *
        (S (Nat.sqrt n ^ 2) / ((Nat.sqrt n ^ 2 : ℕ) : ℝ))) atTop (𝓝 L) := by
      simpa [one_mul] using (hr1.comp hm_top).mul (hsq.comp hm_top)
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hm0 : (Nat.sqrt n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sqrt_pos.mpr hn).ne'
    push_cast; field_simp [hm0]
  have hhi : Tendsto (fun n : ℕ ↦ S ((Nat.sqrt n + 1) ^ 2) / ((Nat.sqrt n : ℝ) ^ 2))
      atTop (𝓝 L) := by
    have hmul : Tendsto (fun n : ℕ ↦ (((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 / ((Nat.sqrt n : ℝ) ^ 2)) *
        (S ((Nat.sqrt n + 1) ^ 2) / (((Nat.sqrt n + 1) ^ 2 : ℕ) : ℝ))) atTop (𝓝 L) := by
      simpa [one_mul] using (hr2.comp hm_top).mul (hsq.comp ((tendsto_add_atTop_nat 1).comp hm_top))
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hm0 : (Nat.sqrt n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sqrt_pos.mpr hn).ne'
    push_cast; field_simp [hm0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_ge_atTop 1).mono fun n hn ↦ (div_le_div_of_nonneg_right (hS_mono (Nat.sqrt_le' n))
      (by positivity)).trans (div_le_div_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ ha_nn k)
      (Nat.cast_pos.mpr hn) (by exact_mod_cast (Nat.lt_succ_sqrt' n).le)))
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hm : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
      exact (div_le_div_of_nonneg_right (hS_mono (Nat.lt_succ_sqrt' n).le)
        (Nat.cast_nonneg n)).trans (div_le_div_of_nonneg_left
          (Finset.sum_nonneg fun k _ ↦ ha_nn k) (by positivity) (by exact_mod_cast Nat.sqrt_le' n)))

private lemma variance_sum_le_of_cov_geom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ} (hXLp : ∀ k, MemLp (X k) 2 Q) {A ρ : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcov : ∀ {j k : ℕ}, j ≤ k → cov[X j, X k; Q] ≤ A * ρ ^ (k - j)) (n : ℕ) :
    variance (∑ k ∈ Finset.range n, X k) Q ≤ (2 * (A / (1 - ρ))) * (n : ℝ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; rw [variance_sum' fun k _ ↦ hXLp k]
  have hpair (j k : ℕ) : cov[X j, X k; Q] ≤
      (if j ≤ k then A * ρ ^ (k - j) else 0) + (if k ≤ j then A * ρ ^ (j - k) else 0) := by
    rcases le_total j k with hjk | hkj
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
      linarith [hcov hjk, show 0 ≤ if k ≤ j then A * ρ ^ (j - k) else 0 by split_ifs <;> positivity]
    · rw [covariance_comm] at *; rw [ite_eq_left_iff.mpr fun h ↦ absurd hkj h]
      linarith [hcov hkj, show 0 ≤ if j ≤ k then A * ρ ^ (k - j) else 0 by split_ifs <;> positivity]
  have hrow : ∀ j ∈ Finset.range n,
      ∑ k ∈ Finset.range n, (if j ≤ k then A * ρ ^ (k - j) else 0) ≤ A / (1 - ρ) := fun j _ ↦ by
    rw [← Finset.sum_filter, show (Finset.range n).filter (j ≤ ·) = Finset.Ico j n by
      ext; simp; omega, Finset.sum_Ico_eq_sum_range]
    simp_rw [Nat.add_sub_cancel_left, ← Finset.mul_sum]
    have hgeom : ∑ d ∈ Finset.range (n - j), ρ ^ d ≤ 1 / (1 - ρ) := by
      rw [geom_sum_eq hρ1.ne, show (ρ ^ (n - j) - 1) / (ρ - 1) = (1 - ρ ^ (n - j)) / (1 - ρ)
        by field_simp [h1ρ.ne', show ρ - 1 ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 (n - j)]) h1ρ.le
    exact (mul_le_mul_of_nonneg_left hgeom hA).trans_eq (mul_one_div A (1 - ρ))
  calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, cov[X j, X k; Q]
      ≤ (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (if j ≤ k then A * ρ ^ (k - j) else 0)) +
          (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, (if k ≤ j then A * ρ ^ (j - k) else 0)) := by
        refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpair j k).trans_eq ?_
        simp_rw [Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
    _ ≤ (∑ _j ∈ Finset.range n, A / (1 - ρ)) + (∑ _k ∈ Finset.range n, A / (1 - ρ)) :=
        add_le_add (Finset.sum_le_sum hrow) (Finset.sum_le_sum hrow)
    _ = (2 * (A / (1 - ρ))) * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- General **Cesàro SLLN for `η_k` (`\label{eqcesaro}`)**: for independent `s_n` with
`0 ≤ s_n ≤ (c_n)⁻¹` a.s., `c_n → cLim > 1`, and `E[s_n] → sLim`,
`(1 / n) ∑_{k < n} η_k(s) → sLim / (1 - sLim)` almost surely. -/
theorem ae_tendsto_cesaro_etaSeq_of_bounded {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {s : ℕ → Ω → ℝ} {c : ℕ → ℝ} {cLim sLim : ℝ}
    (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_nn : ∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 ≤ s n ω) (hcLim : 1 < cLim) (_hc_pos : ∀ n ≥ 1, 0 < c n)
    (hc_tend : Tendsto c atTop (𝓝 cLim)) (hs_le : ∀ n ≥ 1, ∀ᵐ ω ∂Q, s n ω ≤ (c n)⁻¹)
    (hs_tend : Tendsto (fun n : ℕ ↦ ∫ ω, s n ω ∂Q) atTop (𝓝 sLim)) :
    ∀ᵐ ω ∂Q,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, etaSeq (fun i ↦ s i ω) k) / (n : ℝ))
        atTop (𝓝 (sLim / (1 - sLim))) := by
  let ρ₀ := 2 / (1 + cLim); have hρ_pos : 0 < ρ₀ := by positivity
  have hρ_lt : ρ₀ < 1 := by dsimp [ρ₀]; rw [div_lt_one (by linarith)]; linarith
  have hc_inv_tend := hc_tend.inv₀ (zero_lt_one.trans hcLim).ne'
  have hinv_lt : cLim⁻¹ < ρ₀ := by
    rw [inv_lt_comm₀ (zero_lt_one.trans hcLim) hρ_pos]; dsimp [ρ₀]; rw [inv_div]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hc_inv_tend.eventually (gt_mem_nhds hinv_lt))
  let i₀ := max N₀ 1
  let M := max 1 (Finset.sup' (Finset.Icc 1 i₀)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N₀ 1⟩⟩ fun i ↦ (c i)⁻¹)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_bound : ∀ i ≥ 1, (c i)⁻¹ ≤ M := fun i hi ↦ if hii0 : i ≤ i₀ then
      (Finset.le_sup' (fun j ↦ (c j)⁻¹) (Finset.mem_Icc.mpr ⟨hi, hii0⟩)).trans (le_max_right _ _)
    else ((hN₀ i ((le_max_left N₀ 1).trans (by omega))).le.trans hρ_lt.le).trans hM_ge1
  have hs_int : ∀ n ≥ 1, Integrable (s n) Q := fun n hn ↦
    Integrable.of_mem_Icc 0 (c n)⁻¹ (hs_meas n hn).aemeasurable ((hs_nn n hn).and (hs_le n hn))
  obtain ⟨C₀, _, hC₀_bound⟩ := etaSeq_le_of_le_inv_seq hcLim hc_tend
  have hae_all_s := (ae_forall_one hs_nn).and (ae_forall_one hs_le)
  have hη_bdd (k : ℕ) : ∀ᵐ ω ∂Q, 0 ≤ etaSeq (fun i ↦ s i ω) k ∧ etaSeq (fun i ↦ s i ω) k ≤ C₀ :=
    hae_all_s.mono fun ω ⟨h0, hle⟩ ↦ ⟨etaSeq_nonneg h0 k, (hC₀_bound _ h0 hle k).1⟩
  have hsBar_nn : ∀ i ≥ 1, 0 ≤ ∫ ω, s i ω ∂Q := fun i hi ↦ integral_nonneg_of_ae (hs_nn i hi)
  have hsBar_le : ∀ i ≥ 1, ∫ ω, s i ω ∂Q ≤ (c i)⁻¹ := fun i hi ↦
    (integral_mono_ae (hs_int i hi) (integrable_const _) (hs_le i hi)).trans_eq (by simp)
  have hsLim_lt : sLim < 1 := (le_of_tendsto_of_tendsto hs_tend hc_inv_tend
    ((eventually_ge_atTop 1).mono fun n hn ↦ hsBar_le n hn)).trans_lt (inv_lt_one_of_one_lt₀ hcLim)
  let K₀ := (M / ρ₀) ^ i₀
  have hprod_le {j k : ℕ} (hjk : j ≤ k) :
      ∏ i ∈ Finset.Icc (j + 1) k, ∫ ω, s i ω ∂Q ≤ K₀ * ρ₀ ^ (k - j) := by
    calc ∏ i ∈ Finset.Icc (j + 1) k, ∫ ω, s i ω ∂Q
        ≤ ∏ i ∈ Finset.Icc (j + 1) k, ((if i ≤ i₀ then M / ρ₀ else 1) * ρ₀) :=
          Finset.prod_le_prod₀ (fun i hi ↦ hsBar_nn i (by have := (Finset.mem_Icc.mp hi).1; omega))
            fun i hi ↦ by
              have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1.trans' (by omega)
              split_ifs with hii0
              · rw [div_mul_cancel₀ _ hρ_pos.ne']; exact (hsBar_le i hi1).trans (hM_bound i hi1)
              · rw [one_mul]; exact (hsBar_le i hi1).trans (hN₀ i (by omega)).le
      _ = (∏ i ∈ Finset.Icc (j + 1) k, (if i ≤ i₀ then M / ρ₀ else 1)) * ρ₀ ^ (k - j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]; congr 2; omega
      _ ≤ K₀ * ρ₀ ^ (k - j) := mul_le_mul_of_nonneg_right (by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          refine pow_le_pow_right₀ ((one_le_div hρ_pos).mpr (hρ_lt.le.trans hM_ge1)) ?_
          have hsub : (Finset.Icc (j + 1) k).filter (· ≤ i₀) ⊆ Finset.Icc 1 i₀ := fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; exact ⟨by omega, hi.2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega))
          (pow_nonneg hρ_pos.le _)
  let X (k : ℕ) (ω : Ω) := etaSeq (fun i ↦ s i ω) k
  have hXm (k : ℕ) : Measurable (X k) := measurable_etaSeq_of hs_meas k
  have hXLp (k : ℕ) : MemLp (X k) 2 Q := memLp_two_of_bdd (hXm k) (hη_bdd k)
  have hcov_le {j k : ℕ} (hjk : j ≤ k) : cov[X j, X k; Q] ≤ C₀ ^ 2 * K₀ * ρ₀ ^ (k - j) := by
    rw [cov_etaSeq_eq_of_bdd hs_meas hs_ind hs_nn (by positivity)
      (fun n hn ↦ (hs_le n hn).mono fun _ h ↦ h.trans (hM_bound n hn))
      (fun m ↦ (hη_bdd m).mono fun _ h ↦ h.2) hjk]
    have hvj : variance (X j) Q ≤ C₀ ^ 2 :=
      (variance_le_sq_of_bounded (a := 0) (b := C₀) (hη_bdd j)
        (hXm j).aemeasurable).trans (by nlinarith)
    exact (mul_le_mul (hprod_le hjk) hvj (variance_nonneg _ _) (by positivity)).trans_eq (by ring)
  have hmean_tend : Tendsto (fun n : ℕ ↦ Q[fun ω ↦ (∑ k ∈ Finset.range n, X k ω) / (n : ℝ)])
      atTop (𝓝 (sLim / (1 - sLim))) := by
    have hη_lim : Tendsto (fun k : ℕ ↦ ∫ ω, X k ω ∂Q) atTop (𝓝 (sLim / (1 - sLim))) := by
      simpa only [X, integral_etaSeq_eq_of_iIndepFun hs_meas hs_ind hs_int] using
        tendsto_etaSeq_of_tendsto_lt_one hsBar_nn hsLim_lt hs_tend
    refine hη_lim.cesaro.congr fun n ↦ ?_
    rw [integral_div, integral_finsetSum _ fun k _ ↦ (hXLp k).integrable one_le_two, div_eq_inv_mul]
  have hsq_tend : ∀ᵐ ω ∂Q, Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range (m ^ 2), X k ω) /
      ((m ^ 2 : ℕ) : ℝ)) atTop (𝓝 (sLim / (1 - sLim))) := by
    filter_upwards [ae_tendsto_sq_sub_mean_zero hXLp (variance_sum_le_of_cov_geom hXLp
      (by positivity : 0 ≤ C₀ ^ 2 * K₀) hρ_pos.le hρ_lt hcov_le)] with ω hω
    have hadd := hω.add (hmean_tend.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    rw [zero_add] at hadd; exact hadd.congr fun _ ↦ by dsimp only [Function.comp_apply]; ring
  filter_upwards [hsq_tend, ae_all_iff.mpr fun k ↦ (hη_bdd k).mono fun _ h ↦ h.1] with ω hsq hnn
  exact tendsto_cesaro_of_sq hnn hsq

/-- General **Cesàro SLLN for `μ_k` (`\label{eqcesaro}`)**: under the assumptions of
`ae_tendsto_cesaro_etaSeq_of_bounded`, `(1 / n) ∑_{k < n} μ_k(s) → (1 + sLim) / (1 - sLim)` a.s.
-/
theorem ae_tendsto_cesaro_meanCross_of_bounded {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {s : ℕ → Ω → ℝ} {c : ℕ → ℝ} {cLim sLim : ℝ}
    (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_nn : ∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 ≤ s n ω) (hcLim : 1 < cLim) (hc_pos : ∀ n ≥ 1, 0 < c n)
    (hc_tend : Tendsto c atTop (𝓝 cLim)) (hs_le : ∀ n ≥ 1, ∀ᵐ ω ∂Q, s n ω ≤ (c n)⁻¹)
    (hs_tend : Tendsto (fun n : ℕ ↦ ∫ ω, s n ω ∂Q) atTop (𝓝 sLim)) :
    ∀ᵐ ω ∂Q,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, meanCross (fun i ↦ s i ω) k) / (n : ℝ))
        atTop (𝓝 ((1 + sLim) / (1 - sLim))) := by
  have hsLim_lt : sLim < 1 := (le_of_tendsto_of_tendsto hs_tend
    (hc_tend.inv₀ (zero_lt_one.trans hcLim).ne') ((eventually_ge_atTop 1).mono fun n hn ↦
      (integral_mono_ae (Integrable.of_mem_Icc 0 (c n)⁻¹ (hs_meas n hn).aemeasurable
        ((hs_nn n hn).and (hs_le n hn))) (integrable_const _) (hs_le n hn)).trans_eq
        (by simp))).trans_lt (inv_lt_one_of_one_lt₀ hcLim)
  have hlim_eq : (1 : ℝ) + 2 * (sLim / (1 - sLim)) = (1 + sLim) / (1 - sLim) := by
    have : 1 - sLim ≠ 0 := sub_ne_zero.mpr hsLim_lt.ne'; field_simp [this]; ring
  filter_upwards [ae_tendsto_cesaro_etaSeq_of_bounded hs_meas hs_ind hs_nn hcLim hc_pos hc_tend
    hs_le hs_tend] with ω hω
  have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).add (hω.const_mul 2); rw [hlim_eq] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [meanCross_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]; field_simp [hn0]

/-- Deterministic quenched SLLN for hitting times: if `varCross (halfLineStepRatio u) k ≤ B`
uniformly, then `(T_n - ∑_{k < n} μ_k(u)) / n → 0` almost surely under `P_0(u)`. -/
theorem ae_tendsto_halfLineHitting_sub_sum_meanCross_div_zero_of_bdd {u : ℕ → ℝ≥0}
    (hu : ∀ j, 0 < u j) {B : ℝ} (hB : ∀ k, varCross (halfLineStepRatio u) k ≤ B) :
    ∀ᵐ x ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)),
      Tendsto (fun n : ℕ ↦ ((((halfLineHitting n x).untopD 0 : ℕ) : ℝ) -
          ∑ k ∈ Finset.range n, meanCross (halfLineStepRatio u) k) / (n : ℝ))
        atTop (𝓝 0) := by
  have hslln := ae_tendsto_sum_range_sub_integral_div_natCast_zero_of_iIndepFun
    (memLp_crossingTime_two hu) (iIndepFun_crossingTime hu) (summable_var_div_sq
      (P := markovChainLaw (Measure.dirac 0) (halfLineKernel u)) fun k ↦
        (variance_crossingTime_eq_varCross hu k).symm ▸ hB k)
  filter_upwards [hslln, ae_all_iff.mpr (ae_halfLineHitting_eq_sum_crossingTime hu)] with x hx hTx
  refine hx.congr fun n ↦ ?_; congr 1; rw [hTx n, Nat.cast_sum, Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ integral_crossingTime_eq_meanCross hu k)

/-- General-ratio **Lemma 3 (`newlemma1`)** (quenched): under bounded step ratios `s_k ≤ (c_k)⁻¹`
with `c_k → cLim > 1`, `T_n / n → (1 + sLim) / (1 - sLim)` quenched a.s. for `Q`-a.e. `ω`. -/
theorem ae_tendsto_halfLineHitting_div_quenched_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {u : Ω → ℕ → ℝ≥0} {s : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    {cLim sLim : ℝ} (hu_pos : ∀ᵐ ω ∂Q, ∀ j, 0 < u ω j)
    (hs_eq : ∀ᵐ ω ∂Q, ∀ k ≥ 1, halfLineStepRatio (u ω) k = s k ω)
    (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hs_nn : ∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 ≤ s n ω) (hcLim : 1 < cLim) (hc_pos : ∀ n ≥ 1, 0 < c n)
    (hc_tend : Tendsto c atTop (𝓝 cLim)) (hs_le : ∀ n ≥ 1, ∀ᵐ ω ∂Q, s n ω ≤ (c n)⁻¹)
    (hs_tend : Tendsto (fun n : ℕ ↦ ∫ ω, s n ω ∂Q) atTop (𝓝 sLim)) :
    ∀ᵐ ω ∂Q, ∀ᵐ x ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel (u ω))),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 ((1 + sLim) / (1 - sLim))) := by
  obtain ⟨B, _, hB⟩ := deterministicVarianceBound_bdd hcLim hc_pos hc_tend
  filter_upwards [hu_pos, hs_eq, ae_forall_one hs_le, ae_tendsto_cesaro_meanCross_of_bounded
    hs_meas hs_ind hs_nn hcLim hc_pos hc_tend hs_le hs_tend] with ω huω hsu hleω hces
  have hvar_bdd (k : ℕ) : varCross (halfLineStepRatio (u ω)) k ≤ B :=
    (varCross_mono (fun i _ ↦ halfLineStepRatio_nonneg (u ω) i)
      (fun i hi ↦ (hsu i hi).symm ▸ hleω i hi) k).trans
      (by simpa [deterministicVarianceBound_apply] using hB k)
  have hces' : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, meanCross (halfLineStepRatio (u ω)) k) / (n : ℝ))
      atTop (𝓝 ((1 + sLim) / (1 - sLim))) :=
    hces.congr fun n : ℕ ↦ congrArg (fun x : ℝ ↦ x / (n : ℝ))
      (Finset.sum_congr rfl fun k _ ↦ meanCross_congr (fun i hi ↦ (hsu i hi).symm) k)
  filter_upwards [ae_tendsto_halfLineHitting_sub_sum_meanCross_div_zero_of_bdd huω hvar_bdd]
    with x hx
  have hadd := hx.add hces'; rw [zero_add] at hadd
  exact hadd.congr fun n ↦ by rw [← add_div, sub_add_cancel]

/-- **Lemma 3 (`newlemma1`)** (quenched): under `IsRandomWeightEnv Q r`, `HasCondB Q r`, and
`HasMeanInvRatio Q r s_w`, `T_n / n → (1 + s_w) / (1 - s_w)` quenched a.s. for `Q`-a.e. `ω`. -/
theorem ae_tendsto_halfLineHitting_div_quenched_newlemma1 {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {s_w : ℝ}
    (henv : IsRandomWeightEnv Q r) (hB : HasCondB Q r) (hs_mean : HasMeanInvRatio Q r s_w) :
    ∀ᵐ ω ∂Q, ∀ᵐ x ∂(halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 ((1 + s_w) / (1 - s_w))) := by
  obtain ⟨c, cLim, hcLim, hc_pos, hc_tend, hrc⟩ := hasCondB_iff.mp hB
  simpa only [halfLineQuenchedKernel_apply] using ae_tendsto_halfLineHitting_div_quenched_of_bounded
    (henv.ae_forall_pos.mono fun ω hω j ↦ halfLineEdgeWeights_pos hω j)
    (henv.ae_forall_pos.mono fun ω hω k hk ↦ halfLineStepRatio_halfLineEdgeWeights hω hk)
    (fun _ hn ↦ (henv.measurable hn).inv)
    (henv.iIndepFun.comp (fun _ x ↦ x⁻¹) fun _ ↦ measurable_inv)
    (fun _ hn ↦ (henv.ae_pos hn).mono fun _ h ↦ inv_nonneg.mpr h.le)
    hcLim hc_pos hc_tend (fun n hn ↦ (hrc n hn).mono fun _ hω ↦ inv_anti₀ (hc_pos n hn) hω)
    (hasMeanInvRatio_iff.mp hs_mean).2

/-- **Lemma 3 (`newlemma1`)** (annealed): under `IsRandomWeightEnv Q r`, `HasCondB Q r`, and
`HasMeanInvRatio Q r s_w`, `T_n / n → (1 + s_w) / (1 - s_w)` `S`-almost surely. -/
theorem ae_tendsto_halfLineHitting_div_newlemma1 {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {s_w : ℝ}
    (henv : IsRandomWeightEnv Q r) (hB : HasCondB Q r) (hs_mean : HasMeanInvRatio Q r s_w) :
    ∀ᵐ x ∂(halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 ((1 + s_w) / (1 - s_w))) :=
  (ae_halfLineAnnealedMeasure_iff_ae_quenched Q r (fun _ hn ↦ henv.measurable hn)
    (MeasureTheory.measurableSet_tendsto_fun (fun n ↦
      ((measurable_of_countable _).comp ((measurable_halfLineHitting n).untopD 0)).div_const _)
      measurable_const)).mpr (ae_tendsto_halfLineHitting_div_quenched_newlemma1 henv hB hs_mean)

end Lemma3NewLemma1

/-! ### 5. Lemma 4 (`newlemma3`) and reflected-block zero-speed criterion -/

section Lemma4AndZeroSpeed

/-- Running path maximum `R_n(x) = max_{0 ≤ k ≤ n} x_k`. -/
def pathRange (x : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup x
/-- Function-level unfolding of `pathRange`. -/
theorem pathRange_def (x : ℕ → ℕ) : pathRange x = fun n ↦ (Finset.range (n + 1)).sup x := by rfl
/-- Pointwise evaluation of `pathRange`. -/
@[simp, grind =]
theorem pathRange_apply (x : ℕ → ℕ) (n : ℕ) :
    pathRange x n = (Finset.range (n + 1)).sup x := by rfl
/-- Coordinate bound `x_k ≤ R_n(x)` for `k ≤ n`. -/
theorem le_pathRange (x : ℕ → ℕ) {k n : ℕ} (hkn : k ≤ n) : x k ≤ pathRange x n :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
/-- Monotonicity of the running path maximum `n ↦ R_n(x)`. -/
theorem pathRange_mono (x : ℕ → ℕ) : Monotone (pathRange x) := fun _ _ hab ↦
  Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))

/-- The running maximum `R_n(x)` is hit no later than time `n`. -/
theorem halfLineHitting_pathRange_le (x : ℕ → ℕ) (n : ℕ) :
    halfLineHitting (pathRange x n) x ≤ (n : WithTop ℕ) := by
  obtain ⟨k, hk, hxk⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x
  rw [halfLineHitting_apply]
  exact (hittingAfter_le_of_mem k.zero_le hxk.symm).trans
    (WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- State `R_n(x) + 1` is hit strictly after time `n`. -/
theorem lt_halfLineHitting_pathRange_succ (x : ℕ → ℕ) (n : ℕ) :
    (n : WithTop ℕ) < halfLineHitting (pathRange x n + 1) x := by
  by_contra hle; have hle' := not_lt.mp hle
  rw [halfLineHitting_apply, Nat.cast_withTop, hittingAfter_le_iff] at hle'
  obtain ⟨k, ⟨_, hkn⟩, hkx⟩ := hle'
  have := le_pathRange x hkn; simp only [Set.mem_singleton_iff] at hkx; omega

private lemma coe_untopD {t : WithTop ℕ} (ht : t ≠ ⊤) : ((t.untopD 0 : ℕ) : WithTop ℕ) = t := by
  cases t <;> first | contradiction | rfl

private lemma eval_halfLineHitting_untopD {x : ℕ → ℕ} {b : ℕ} (hb : halfLineHitting b x ≠ ⊤) :
    x ((halfLineHitting b x).untopD 0) = b := by
  rw [halfLineHitting_apply] at hb ⊢
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hb
  have hm := hittingAfter_mem_set_of_ne_top (u := fun k (y : ℕ → ℕ) ↦ y k) (s := {b}) hb
  rw [← hk, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at hm
  simpa only [← hk, WithTop.untopD_coe] using Set.mem_singleton_iff.mp hm

private lemma untopD_halfLineHitting_le_of_coe_le {x : ℕ → ℕ} {b n : ℕ}
    (hle : halfLineHitting b x ≤ (n : WithTop ℕ)) : (halfLineHitting b x).untopD 0 ≤ n :=
  (WithTop.untopD_le_iff (ne_top_of_le_ne_top WithTop.coe_ne_top hle)).mpr hle

private lemma discrete_ivt {x : ℕ → ℕ}
    (hx_step : ∀ t, x (t + 1) = x t + 1 ∨ x t = x (t + 1) + 1 ∨ x (t + 1) = x t)
    {a t : ℕ} (h0 : x 0 ≤ a) (ht : a ≤ x t) : ∃ j ≤ t, x j = a := match t with
  | 0 => ⟨0, le_rfl, le_antisymm h0 ht⟩
  | t + 1 => if h : a ≤ x t then
      (discrete_ivt hx_step h0 h).imp fun _ p ↦ ⟨p.1.trans t.le_succ, p.2⟩
    else by rcases hx_step t with _ | _ | _ <;> [exact ⟨t + 1, le_rfl, by omega⟩; omega; omega]

private lemma untopD_halfLineHitting_mono {x : ℕ → ℕ} (hx0 : x 0 = 0)
    (hx_step : ∀ t, x (t + 1) = x t + 1 ∨ x t = x (t + 1) + 1 ∨ x (t + 1) = x t)
    {a b : ℕ} (hab : a ≤ b) (hb : halfLineHitting b x ≠ ⊤) :
    (halfLineHitting a x).untopD 0 ≤ (halfLineHitting b x).untopD 0 := by
  obtain ⟨i, hij, hxi⟩ := discrete_ivt hx_step (by omega)
    (hab.trans_eq (eval_halfLineHitting_untopD hb).symm)
  have hle : halfLineHitting a x ≤ halfLineHitting b x := by
    rw [halfLineHitting_apply, ← coe_untopD hb]
    exact (hittingAfter_le_of_mem i.zero_le hxi).trans (WithTop.coe_le_coe.mpr hij)
  exact (WithTop.untopD_le_iff (ne_top_of_le_ne_top hb hle)).mpr
    (hle.trans_eq (coe_untopD hb).symm)

private lemma halfLineHitting_ne_top_of_tendsto {x : ℕ → ℕ} (hx0 : x 0 = 0)
    (hx_step : ∀ t, x (t + 1) = x t + 1 ∨ x t = x (t + 1) + 1 ∨ x (t + 1) = x t)
    (hx_top : Tendsto x atTop atTop) (m : ℕ) : halfLineHitting m x ≠ ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_top.eventually_ge_atTop m)
  obtain ⟨j, _, hj⟩ := discrete_ivt hx_step (by omega) (hN N le_rfl)
  rw [halfLineHitting_apply]
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem j.zero_le hj)

/-- Pathwise backward-excursion bound `R_n(x) - x_n ≤ n - T_{R_n(x)}`. -/
theorem pathRange_sub_le_sub_halfLineHitting {x : ℕ → ℕ}
    (hx_step : ∀ t, x (t + 1) = x t + 1 ∨ x t = x (t + 1) + 1 ∨ x (t + 1) = x t) (n : ℕ) :
    pathRange x n - x n ≤ n - (halfLineHitting (pathRange x n) x).untopD 0 := by
  have hle := halfLineHitting_pathRange_le x n
  have hsub : ∀ {a b : ℕ}, a ≤ b → x a - x b ≤ b - a := fun {a b} hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc]; rcases hx_step (a + d) with h | h | h <;> omega
  have h1 := hsub (untopD_halfLineHitting_le_of_coe_le hle)
  rwa [eval_halfLineHitting_untopD (ne_top_of_le_ne_top WithTop.coe_ne_top hle)] at h1

private lemma halfLineKernel_communicates_zero {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (m : ℕ) :
    (halfLineKernel u).Communicates 0 m := by
  have hR (k : ℕ) : (halfLineKernel u).Reaches k (k + 1) := Kernel.reaches_of_pos <| match k with
    | 0 => by rw [halfLineKernel_zero_of_pos (hu 0)]; simp
    | j + 1 => by
      have := halfLineStepRatio_nonneg u (j + 1)
      rw [halfLineKernel_succ_apply_right hu j, ENNReal.ofReal_pos]; positivity
  have hL (k : ℕ) : (halfLineKernel u).Reaches (k + 1) k := Kernel.reaches_of_pos <| by
    rw [halfLineKernel_succ_apply_left hu k, ENNReal.ofReal_pos]
    exact div_pos (halfLineStepRatio_pos hu (by omega))
      (by linarith [halfLineStepRatio_pos hu (by omega : 1 ≤ k + 1)])
  exact (Kernel.communicates_def 0 m).mpr
    ⟨Nat.rec (Kernel.Reaches.refl 0) (fun k ih ↦ ih.trans (hR k)) m,
     Nat.rec (Kernel.Reaches.refl 0) (fun k ih ↦ (hL k).trans ih) m⟩

/-- Under a transient nearest-neighbor kernel `halfLineKernel u` (`∀ j, 0 < u j`), almost every
path started from `0` tends to `+∞`. -/
theorem ae_tendsto_atTop_of_isTransient_halfLine {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    (htr : (halfLineKernel u).IsTransient 0) :
    ∀ᵐ x ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)), Tendsto x atTop atTop := by
  have hfin_m (m : ℕ) : ∀ᵐ x ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)),
      {n | x n = m}.Finite := Measure.ae_finite_setOf_eq_markovChainLaw _ _
    (Kernel.isTransient_iff_return_probability_lt_one.mp
      ((halfLineKernel_communicates_zero hu m).isTransient_iff.mp htr))
  filter_upwards [ae_all_iff.mpr hfin_m] with x hx
  rw [tendsto_atTop_atTop]; intro B
  have hfinU : (⋃ m ∈ Finset.range B, {n | x n = m}).Finite :=
    (Finset.range B).finite_toSet.biUnion fun m _ ↦ hx m
  obtain ⟨N, hN⟩ := (hfinU.insert 0).bddAbove
  refine ⟨N + 1, fun n hn ↦ by_contra fun hlt ↦ ?_⟩
  have := hN (Set.mem_insert_of_mem _ (Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) rfl))
  omega

/-- **Lemma 4 (`newlemma3`) — positive speed (`L > 0`)**: pathwise space-time equivalence on
nearest-neighbor trajectories tending to `+∞`. -/
theorem tendsto_div_of_tendsto_halfLineHitting_div {x : ℕ → ℕ} (hx0 : x 0 = 0)
    (hx_step : ∀ t, x (t + 1) = x t + 1 ∨ x t = x (t + 1) + 1 ∨ x (t + 1) = x t)
    (hx_top : Tendsto x atTop atTop) {L : ℝ} (hL : 0 < L)
    (hT : Tendsto (fun m : ℕ ↦ (((halfLineHitting m x).untopD 0 : ℕ) : ℝ) / (m : ℝ))
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 L⁻¹) := by
  let R := pathRange x; let t (m : ℕ) : ℕ := (halfLineHitting m x).untopD 0
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_pathRange x le_rfl) hx_top
  have hT_fin := halfLineHitting_ne_top_of_tendsto hx0 hx_step hx_top
  have hT_R : Tendsto (fun n ↦ (t (R n) : ℝ) / (R n : ℝ)) atTop (𝓝 L) := hT.comp hR_top
  have hT_R1 : Tendsto (fun n ↦ (t (R n + 1) : ℝ) / (R n : ℝ)) atTop (𝓝 L) := by
    have hmul : Tendsto (fun n ↦ ((t (R n + 1) : ℝ) / ((R n + 1 : ℕ) : ℝ)) *
        (((R n + 1 : ℕ) : ℝ) / (R n : ℝ))) atTop (𝓝 L) := by
      dsimp only [t]
      simpa only [Function.comp_apply, mul_one] using
        (hT.comp ((tendsto_add_atTop_nat 1).comp hR_top)).mul
          (tendsto_add_one_div_nhds_one.comp hR_top)
    refine hmul.congr' ((hR_top.eventually_ge_atTop 1).mono fun n hR1 ↦ ?_)
    have hR0 : (R n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hR0]
  have hn_div_R : Tendsto (fun n : ℕ ↦ (n : ℝ) / (R n : ℝ)) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hT_R hT_R1
      ((hR_top.eventually_ge_atTop 1).mono fun n _ ↦ div_le_div_of_nonneg_right
        (by exact_mod_cast untopD_halfLineHitting_le_of_coe_le (halfLineHitting_pathRange_le x n))
        (Nat.cast_nonneg _))
      ((hR_top.eventually_ge_atTop 1).mono fun n _ ↦ div_le_div_of_nonneg_right
        (by exact_mod_cast ((WithTop.lt_untopD_iff fun h ↦ absurd h (hT_fin (R n + 1))).mpr
          (lt_halfLineHitting_pathRange_succ x n)).le) (Nat.cast_nonneg _))
  have hR_div_n : Tendsto (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop (𝓝 L⁻¹) :=
    (hn_div_R.inv₀ hL.ne').congr fun _ ↦ by rw [inv_div]
  have hlo : Tendsto (fun n : ℕ ↦
      (R n : ℝ) / (n : ℝ) - 1 + ((t (R n) : ℝ) / (R n : ℝ)) * ((R n : ℝ) / (n : ℝ)))
      atTop (𝓝 L⁻¹) := by
    simpa [mul_inv_cancel₀ hL.ne'] using
      (hR_div_n.sub (tendsto_const_nhds (x := (1 : ℝ)))).add (hT_R.mul hR_div_n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hR_div_n
    ((eventually_ge_atTop 1).and (hR_top.eventually_ge_atTop 1) |>.mono fun n ⟨hn1, hR1⟩ ↦ ?_)
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast le_pathRange x le_rfl) (Nat.cast_nonneg _))
  have hsub := pathRange_sub_le_sub_halfLineHitting hx_step n
  have hxR := le_pathRange x (k := n) le_rfl
  have ht_le := untopD_halfLineHitting_le_of_coe_le (halfLineHitting_pathRange_le x n)
  have hreal : (R n : ℝ) - (n : ℝ) + (t (R n) : ℝ) ≤ (x n : ℝ) := by
    exact_mod_cast (by dsimp [R, t] at hsub hxR ht_le ⊢; omega : (R n : ℤ) - n + t (R n) ≤ x n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hR0 : (R n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (R n : ℝ) / (n : ℝ) - 1 + ((t (R n) : ℝ) / (R n : ℝ)) * ((R n : ℝ) / (n : ℝ))
      = ((R n : ℝ) - (n : ℝ) + (t (R n) : ℝ)) / (n : ℝ) := by field_simp [hn0.ne', hR0]
    _ ≤ (x n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hreal hn0.le

/-- **Lemma 4 (`newlemma3`) — zero speed without transience**: for any path `x : ℕ → ℕ`, if
`T_m / m → +∞`, then `x_n / n → 0`. -/
theorem tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop_any {x : ℕ → ℕ}
    (hT : Tendsto (fun m : ℕ ↦ (((halfLineHitting m x).untopD 0 : ℕ) : ℝ) / (m : ℝ))
      atTop atTop) :
    Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  let R := pathRange x
  by_cases hbdd : BddAbove (Set.range R)
  · obtain ⟨B, hB⟩ := hbdd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (B : ℝ) / (n : ℝ)) atTop (𝓝 0))
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (by exact_mod_cast (le_pathRange x le_rfl).trans (hB (Set.mem_range_self n)))
        (Nat.cast_nonneg _))
  · have hR_top : Tendsto R atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨_, ⟨N, rfl⟩, hN⟩ := not_bddAbove_iff.mp hbdd M
      exact ⟨N, fun n hn ↦ hN.le.trans (pathRange_mono x hn)⟩
    have hT_R := hT.comp hR_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT_R.inv_tendsto_atTop
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1, hR_top.eventually_ge_atTop 1,
      hT_R.eventually_gt_atTop 0] with n _ hR1 hq_pos
    have ht_le := untopD_halfLineHitting_le_of_coe_le (halfLineHitting_pathRange_le x n)
    have hR0 : (0 : ℝ) < R n := Nat.cast_pos.mpr hR1
    calc (x n : ℝ) / (n : ℝ) ≤ (R n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast le_pathRange x le_rfl) (Nat.cast_nonneg _)
      _ = ((n : ℝ) / (R n : ℝ))⁻¹ := by rw [inv_div]
      _ ≤ ((((halfLineHitting (R n) x).untopD 0 : ℕ) : ℝ) / (R n : ℝ))⁻¹ :=
          inv_anti₀ hq_pos (div_le_div_of_nonneg_right (by exact_mod_cast ht_le) hR0.le)

/-- **Lemma 4 (`newlemma3`) — zero speed (`T_m / m → +∞`)**: for `x → +∞` and `T_m / m → +∞`,
`x_n / n → 0`. -/
theorem tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop {x : ℕ → ℕ}
    (_hx_top : Tendsto x atTop atTop)
    (hT : Tendsto (fun m : ℕ ↦ (((halfLineHitting m x).untopD 0 : ℕ) : ℝ) / (m : ℝ))
      atTop atTop) :
    Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop_any hT

/-- **Probabilistic Lemma 4 (`newlemma3`)** (transient RW on `ℕ`, finite `L > 0`): if
`halfLineKernel u` is transient at `0` and `T_n / n → L > 0` a.s., then `HasHalfLineSpeed`
holds with speed `L⁻¹`. -/
theorem ae_tendsto_halfLine_speed_of_hitting_newlemma3 {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    (htr : (halfLineKernel u).IsTransient 0) {L : ℝ} (hL : 0 < L)
    (hT : ∀ᵐ x ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 L)) :
    HasHalfLineSpeed (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) L⁻¹ := by
  rw [hasHalfLineSpeed_iff]
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (halfLineKernel u) 0,
    ae_step_le_one_halfLineKernel u (Measure.dirac 0),
    ae_tendsto_atTop_of_isTransient_halfLine hu htr, hT] with x hx0 hstep htop hxT
  exact tendsto_div_of_tendsto_halfLineHitting_div hx0 hstep htop hL hxT

private lemma iIndepFun_blocks {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    {S : ℕ → Finset ι} (hS_disj : Pairwise fun m n ↦ Disjoint (S m) (S n))
    (g : (m : ℕ) → ((i : S m) → ℝ) → β) (hg : ∀ m, Measurable (g m)) :
    iIndepFun (fun m ω ↦ g m (fun i ↦ X i.1 ω)) P := by
  classical
  have := hX_ind.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets
  induction T using Finset.induction_on with
  | empty => simp
  | @insert m T hm ih =>
    have hdisj : Disjoint (S m) (T.biUnion S) := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rcases Finset.mem_biUnion.mp hk2 with ⟨j, hj, hk2⟩
      exact Finset.disjoint_left.mp (hS_disj fun h ↦ hm (by subst h; exact hj)) hk1 hk2
    let T2 : Set (T → β) := Set.pi Set.univ fun j : T ↦ sets j.1
    let g2 : ((i : T.biUnion S) → ℝ) → (T → β) := fun v j ↦
      g j.1 (fun i ↦ v ⟨i.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, i.2⟩⟩)
    have hg2 : Measurable g2 := measurable_pi_iff.mpr fun j ↦
      (hg j.1).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hmul := ((hX_ind.indepFun_finset (S m) (T.biUnion S) hdisj hX_meas).comp (hg m) hg2)
      |>.measure_inter_preimage_eq_mul (sets m) T2 (hsets m (Finset.mem_insert_self m T))
        (MeasurableSet.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hpre2 : (g2 ∘ fun ω (i : T.biUnion S) ↦ X i.1 ω) ⁻¹' T2 =
        ⋂ j ∈ T, (fun ω ↦ g j (fun i ↦ X i.1 ω)) ⁻¹' sets j := by ext ω; simp [T2, g2, Set.mem_pi]
    rw [hpre2] at hmul; dsimp only [Function.comp_def] at hmul
    rw [Finset.set_biInter_insert, Finset.prod_insert hm, hmul,
      ih fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)]

/-- **Deterministic reflected-block zero-speed criterion**: if for every block length `L ≥ 2` and
`ε ∈ (0, 1)`, the asymptotic density of blocks `m` where `∀ j ∈ (0, L)`, `1 - ε ≤ s_{mL+j}`
equals `1`, then `T_n / n → +∞` almost surely under `P_0(u)`. -/
theorem ae_tendsto_halfLineHitting_div_atTop_of_block_density {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    (hdens : ∀ L ≥ 2, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, Set.indicator
        {m | ∀ j ∈ Finset.Ioo 0 L, 1 - ε ≤ halfLineStepRatio u (m * L + j)}
        (fun _ ↦ (1 : ℝ)) m) / (M : ℝ)) atTop (𝓝 1)) :
    ∀ᵐ x ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop atTop := by
  let P0 := markovChainLaw (Measure.dirac 0) (halfLineKernel u)
  have hM : ∀ M₀ : ℕ, ∀ᵐ x ∂P0, ∀ᶠ n : ℕ in atTop,
      (M₀ : ℝ) ≤ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ) := fun M₀ ↦ by
    classical
    let L := 4 * (M₀ + 2); have hL2 : 2 ≤ L := by dsimp [L]; omega
    obtain ⟨ε, hε, K, _, hblk⟩ := exists_reflBlock_trunc_mean_ge hL2
    let G (m : ℕ) := ∀ j ∈ Finset.Ioo 0 L, 1 - ε ≤ halfLineStepRatio u (m * L + j)
    let Y (m : ℕ) (x : ℕ → ℕ) : ℝ := if G m then ((min (crossingBlock m L x) K : ℕ) : ℝ) else 0
    have hYm (m : ℕ) : Measurable (Y m) := by
      dsimp only [Y]; split_ifs
      · exact (measurable_of_countable _).comp ((measurable_crossingBlock m L).min measurable_const)
      · exact measurable_const
    have hY_bdd (m : ℕ) (x : ℕ → ℕ) : Y m x ∈ Set.Icc (0 : ℝ) (K : ℝ) := by
      dsimp only [Y]; split_ifs
      exacts [⟨Nat.cast_nonneg _, by exact_mod_cast min_le_right _ _⟩, ⟨le_rfl, Nat.cast_nonneg _⟩]
    have hsum := summable_var_div_sq (P := P0) (C := (K : ℝ) ^ 2) fun m ↦
      (variance_le_sq_of_bounded (Eventually.of_forall (hY_bdd m))
        (hYm m).aemeasurable).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) K])
    have hmean_ge (M : ℕ) : ((L : ℝ) ^ 2 / 2) * ((∑ m ∈ Finset.range M,
          Set.indicator {m | G m} (fun _ ↦ (1 : ℝ)) m) / (M : ℝ)) ≤
        (∑ m ∈ Finset.range M, ∫ x, Y m x ∂P0) / (M : ℝ) := by
      rw [mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg _)
      by_cases hm : G m
      · rw [Set.indicator_of_mem hm, mul_one]; simpa [Y, hm] using hblk u hu m hm
      · rw [Set.indicator_of_notMem hm, mul_zero]; simp [Y, hm]
    have hdiv_top : Tendsto (fun n : ℕ ↦ n / L) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * L, fun _ hn ↦ (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hn⟩
    filter_upwards
      [ae_tendsto_sum_range_sub_integral_div_natCast_zero_of_iIndepFun
          (fun m ↦ memLp_two_of_bdd (hYm m) (Eventually.of_forall (hY_bdd m)))
          ((iIndepFun_crossingBlock_nat hu L).comp
            (fun m (v : ℕ) ↦ if G m then ((min v K : ℕ) : ℝ) else 0)
            fun _ ↦ measurable_of_countable _) hsum,
        markovChainLaw_dirac_ae_apply_zero (halfLineKernel u) 0,
        ae_step_le_one_halfLineKernel u (Measure.dirac 0),
        ae_all_iff.mpr (ae_halfLineHitting_ne_top hu),
        ae_all_iff.mpr fun m ↦ ae_crossingBlock_eq_sum_crossingTime hu m L,
        ae_all_iff.mpr (ae_halfLineHitting_eq_sum_crossingTime hu)] with
      x hx hx0 hstep hfin hblkx hTx
    filter_upwards [eventually_ge_atTop (4 * L),
      hdiv_top.eventually ((hdens L hL2 ε hε).eventually
        (le_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))),
      hdiv_top.eventually (hx.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0)))] with
      n hnL hMd hMx
    let M := n / L
    have hM4 : 4 ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hnL
    have h3n : (3 : ℝ) * (n : ℝ) ≤ 4 * (M : ℝ) * (L : ℝ) := by
      have hdiv : n = L * M + n % L := (Nat.div_add_mod n L).symm
      have hmod : n % L < L := Nat.mod_lt n (by omega)
      have hML : 4 * L ≤ M * L := Nat.mul_le_mul_right L hM4
      rw [mul_assoc]; exact_mod_cast (by nlinarith : 3 * n ≤ 4 * (M * L))
    have hY_eq : (∑ m ∈ Finset.range M, Y m x) / (M : ℝ) =
        (∑ m ∈ Finset.range M, (Y m x - ∫ y, Y m y ∂P0)) / (M : ℝ) +
          (∑ m ∈ Finset.range M, ∫ y, Y m y ∂P0) / (M : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]; simp_rw [sub_add_cancel]
    have hY_avg : (3 / 8 : ℝ) * (L : ℝ) ^ 2 - 1 ≤ (∑ m ∈ Finset.range M, Y m x) / (M : ℝ) := by
      nlinarith [hmean_ge M, sq_nonneg (L : ℝ)]
    have hsum_blk : ∑ m ∈ Finset.range M, crossingBlock m L x =
        (halfLineHitting (M * L) x).untopD 0 := by
      rw [hTx (M * L)]; induction M with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, hblkx k, Finset.sum_range_add_sum_Ico
          (fun i ↦ crossingTime i x) (Nat.mul_le_mul_right L (Nat.le_succ k))]
    have hT_mul : (M : ℝ) * ((3 / 8 : ℝ) * (L : ℝ) ^ 2 - 1) ≤
        (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) := calc
      (M : ℝ) * ((3 / 8 : ℝ) * (L : ℝ) ^ 2 - 1)
          ≤ (M : ℝ) * ((∑ m ∈ Finset.range M, Y m x) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hY_avg (Nat.cast_nonneg _)
      _ = ∑ m ∈ Finset.range M, Y m x := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
      _ ≤ ∑ m ∈ Finset.range M, (crossingBlock m L x : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ by dsimp only [Y]; split_ifs
              <;> [exact_mod_cast min_le_left _ _; exact Nat.cast_nonneg _]
      _ ≤ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) := by
            rw [← Nat.cast_sum, hsum_blk]; exact_mod_cast
              untopD_halfLineHitting_mono hx0 hstep (Nat.div_mul_le_self n L) (hfin n)
    have hL_eq : (L : ℝ) = 4 * ((M₀ : ℝ) + 2) := by dsimp [L]; push_cast; ring
    have hL8 : (8 : ℝ) ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) M₀]
    have hlow : (0 : ℝ) ≤ (3 / 8 : ℝ) * (L : ℝ) ^ 2 - 1 := by nlinarith
    have h4LM : (4 : ℝ) * (L : ℝ) * (M₀ : ℝ) ≤ 3 * ((3 / 8 : ℝ) * (L : ℝ) ^ 2 - 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) M₀]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hpoly : (4 : ℝ) * (L : ℝ) * ((M₀ : ℝ) * (n : ℝ)) ≤
        (4 : ℝ) * (L : ℝ) * (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) := by nlinarith
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))]
    exact le_of_mul_le_mul_left hpoly (by positivity : (0 : ℝ) < 4 * L)
  filter_upwards [ae_all_iff.mpr hM] with x hx
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge b; obtain ⟨N, hN⟩ := eventually_atTop.mp (hx M₀)
  exact ⟨N, fun n hn ↦ hM₀.trans (hN n hn)⟩

/-- General random-environment **reflected-block zero-speed criterion**: for independent
`s_k(ω)` matching `halfLineStepRatio (u ω) k` a.s., if `Q(1 - ε ≤ s_k) → 1` for every
`ε ∈ (0, 1)`, then `T_n / n → +∞` quenched a.s. for `Q`-a.e. `ω`. -/
theorem ae_tendsto_halfLineHitting_div_atTop_of_prob_ge_tendsto_one {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {u : Ω → ℕ → ℝ≥0}
    {s : ℕ → Ω → ℝ} (hu_pos : ∀ᵐ ω ∂Q, ∀ j, 0 < u ω j)
    (hs_eq : ∀ᵐ ω ∂Q, ∀ k ≥ 1, halfLineStepRatio (u ω) k = s k ω)
    (hs_meas : ∀ n ≥ 1, Measurable (s n))
    (hs_ind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ s i.1) Q)
    (hprob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun k : ℕ ↦ Q.real {ω | 1 - ε ≤ s k ω}) atTop (𝓝 1)) :
    ∀ᵐ ω ∂Q, ∀ᵐ x ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel (u ω))),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop atTop := by
  have hfixed : ∀ L ≥ 2, ∀ q : ℕ, ∀ᵐ ω ∂Q,
      Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, Set.indicator
        {m | ∀ j ∈ Finset.Ioo 0 L, 1 - (1 / ((q : ℝ) + 2)) ≤ s (m * L + j) ω}
        (fun _ ↦ (1 : ℝ)) m) / (M : ℝ)) atTop (𝓝 1) := fun L hL q ↦ by
    classical
    let ε₀ := 1 / ((q : ℝ) + 2)
    have hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity,
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) q])⟩
    let S (m : ℕ) : Finset {i : ℕ // 1 ≤ i} := (Finset.Ioo 0 L).attach.map
      ⟨fun j ↦ ⟨m * L + j.1, by have := (Finset.mem_Ioo.mp j.2).1; omega⟩,
        fun _ _ hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    have hS_disj : Pairwise fun m n ↦ Disjoint (S m) (S n) := fun m n hmn ↦
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [S, Finset.mem_map, Finset.mem_attach, true_and] at hi1 hi2
        obtain ⟨⟨j₁, hj₁⟩, h1⟩ := hi1; obtain ⟨⟨j₂, hj₂⟩, h2⟩ := hi2
        simp only [Finset.mem_Ioo] at hj₁ hj₂
        have hval : m * L + j₁ = n * L + j₂ := congrArg Subtype.val (h1.trans h2.symm)
        rcases lt_or_gt_of_ne hmn with _ | _ <;> nlinarith
    let idx (m : ℕ) (j : Finset.Ioo 0 L) : S m :=
      ⟨⟨m * L + j.1, by have := (Finset.mem_Ioo.mp j.2).1; omega⟩,
        Finset.mem_map.mpr ⟨⟨j.1, j.2⟩, Finset.mem_attach _ _, rfl⟩⟩
    let A (m : ℕ) : Set Ω := {ω | ∀ j ∈ Finset.Ioo 0 L, 1 - ε₀ ≤ s (m * L + j) ω}
    let I (m : ℕ) (ω : Ω) : ℝ := (A m).indicator (fun _ ↦ (1 : ℝ)) ω
    have hAm (m : ℕ) : MeasurableSet (A m) := by
      rw [show A m = ⋂ j ∈ Finset.Ioo 0 L, {ω | 1 - ε₀ ≤ s (m * L + j) ω} by ext; simp [A]]
      exact MeasurableSet.biInter (Finset.Ioo 0 L).countable_toSet fun j hj ↦
        measurableSet_le measurable_const (hs_meas _ (by have := (Finset.mem_Ioo.mp hj).1; omega))
    let g (m : ℕ) (v : (i : S m) → ℝ) : ℝ :=
      if ∀ j : Finset.Ioo 0 L, 1 - ε₀ ≤ v (idx m j) then 1 else 0
    have hg (m : ℕ) : Measurable (g m) := measurable_const.ite (by
      rw [show {v : (i : S m) → ℝ | ∀ j : Finset.Ioo 0 L, 1 - ε₀ ≤ v (idx m j)} =
        ⋂ j : Finset.Ioo 0 L, {v | 1 - ε₀ ≤ v (idx m j)} by ext; simp]
      exact MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const (measurable_pi_apply _))
      measurable_const
    have hI_eq (m : ℕ) (ω : Ω) : I m ω = g m (fun i ↦ s i.1 ω) := by
      dsimp only [I, g, idx]; rw [Set.indicator_apply]
      split_ifs with h1 h2 h2
      exacts [rfl, absurd (fun j : Finset.Ioo 0 L ↦ h1 j.1 j.2) h2,
        absurd (fun j hj ↦ h2 ⟨j, hj⟩) h1, rfl]
    have hI_ind : iIndepFun I Q := by
      simpa only [← hI_eq] using iIndepFun_blocks (fun i ↦ hs_meas i.1 i.2) hs_ind hS_disj g hg
    have hI_bdd (m : ℕ) (ω : Ω) : I m ω ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [I]; rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hQA_tend : Tendsto (fun m : ℕ ↦ Q.real (A m)) atTop (𝓝 1) := by
      have hcomp : ∀ j ∈ Finset.Ioo 0 L,
          Tendsto (fun m : ℕ ↦ 1 - Q.real {ω | 1 - ε₀ ≤ s (m * L + j) ω}) atTop (𝓝 0) :=
        fun j _ ↦ by
          have hidx : Tendsto (fun m : ℕ ↦ m * L + j) atTop atTop := tendsto_atTop_atTop.mpr
            fun b ↦ ⟨b, fun m hm ↦ by have := Nat.le_mul_of_pos_right m (by omega : 0 < L); omega⟩
          simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hprob ε₀ hε₀).comp hidx)
      have hge (m : ℕ) : 1 - ∑ j ∈ Finset.Ioo 0 L,
          (1 - Q.real {ω | 1 - ε₀ ≤ s (m * L + j) ω}) ≤ Q.real (A m) := by
        have hunion : Q.real (A m)ᶜ ≤
            ∑ j ∈ Finset.Ioo 0 L, Q.real {ω | 1 - ε₀ ≤ s (m * L + j) ω}ᶜ := by
          rw [show (A m)ᶜ = ⋃ j ∈ Finset.Ioo 0 L, {ω | 1 - ε₀ ≤ s (m * L + j) ω}ᶜ by
            ext; simp [A, and_assoc]]
          exact measureReal_biUnion_finset_le _ _
        rw [probReal_compl_eq_one_sub (hAm m), Finset.sum_congr rfl fun j hj ↦
          probReal_compl_eq_one_sub (measurableSet_le measurable_const
            (hs_meas _ (by have := (Finset.mem_Ioo.mp hj).1; omega)))] at hunion
        linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [Finset.sum_const_zero, sub_zero] using
          tendsto_const_nhds.sub (tendsto_finsetSum _ hcomp))
        tendsto_const_nhds hge (fun _ ↦ measureReal_le_one)
    filter_upwards [ae_tendsto_sum_range_sub_integral_div_natCast_zero_of_iIndepFun
      (fun m ↦ memLp_two_of_bdd (measurable_const.indicator (hAm m))
        (Eventually.of_forall (hI_bdd m))) hI_ind (summable_var_div_sq (P := Q) (C := 1) fun m ↦
          (variance_le_sq_of_bounded (Eventually.of_forall (hI_bdd m))
            (measurable_const.indicator (hAm m)).aemeasurable).trans (by norm_num))] with ω hω
    have hadd := hω.add hQA_tend.cesaro; rw [zero_add] at hadd
    refine hadd.congr' ((eventually_ge_atTop 1).mono fun M _ ↦ ?_)
    have hsum_Q : ∑ m ∈ Finset.range M, ∫ y, (A m).indicator (fun _ ↦ (1 : ℝ)) y ∂Q =
        ∑ m ∈ Finset.range M, Q.real (A m) :=
      Finset.sum_congr rfl fun m _ ↦ integral_indicator_one (hAm m)
    dsimp only; rw [← div_eq_inv_mul, ← hsum_Q, ← add_div, ← Finset.sum_add_distrib]
    simp_rw [sub_add_cancel]; rfl
  have hae_fixed : ∀ᵐ ω ∂Q, ∀ L ≥ 2, ∀ q : ℕ, Tendsto (fun M : ℕ ↦
      (∑ m ∈ Finset.range M, Set.indicator
        {m | ∀ j ∈ Finset.Ioo 0 L, 1 - (1 / ((q : ℝ) + 2)) ≤ s (m * L + j) ω}
        (fun _ ↦ (1 : ℝ)) m) / (M : ℝ)) atTop (𝓝 1) := ae_all_iff.mpr fun L ↦
    if hL : 2 ≤ L then (ae_all_iff.mpr fun q ↦ hfixed L hL q).mono fun _ h _ ↦ h
    else Eventually.of_forall fun _ hge ↦ absurd hge hL
  filter_upwards [hu_pos, hs_eq, hae_fixed] with ω huω hsu hdensω
  refine ae_tendsto_halfLineHitting_div_atTop_of_block_density huω fun L hL ε hε ↦ ?_
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε.1
  have hle_q : (1 : ℝ) / ((q : ℝ) + 2) ≤ ε :=
    ((div_lt_div_of_pos_left one_pos (by positivity) (by linarith)).trans hq).le
  have hsub : {m : ℕ | ∀ j ∈ Finset.Ioo 0 L, 1 - (1 / ((q : ℝ) + 2)) ≤ s (m * L + j) ω} ⊆
      {m : ℕ | ∀ j ∈ Finset.Ioo 0 L, 1 - ε ≤ halfLineStepRatio (u ω) (m * L + j)} :=
    fun m hm j hj ↦ by
      rw [hsu (m * L + j) (by have := (Finset.mem_Ioo.mp hj).1; omega)]; linarith [hm j hj]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hdensω L hL q) tendsto_const_nhds
    (Eventually.of_forall fun M ↦ div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦
      Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) m) (Nat.cast_nonneg _))
    ((eventually_ge_atTop 1).mono fun M hM1 ↦ by
      rw [div_le_one (Nat.cast_pos.mpr hM1)]
      exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by
        rw [Set.indicator_apply]; split_ifs <;> norm_num).trans_eq (by simp))

/-- **Reflected-block zero-speed criterion (quenched & annealed `T_n / n → ∞`)**: under
`IsRandomWeightEnv Q r`, if `Q(1 - ε ≤ (r_k)⁻¹) → 1` for every `ε ∈ (0, 1)`, then `T_n / n → +∞`
quenched a.s. and annealed `S`-a.s. -/
theorem ae_tendsto_halfLineHitting_div_atTop_of_ae_prob_ge_tendsto_one {Ω_w : Type*}
    [MeasurableSpace Ω_w] {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    (henv : IsRandomWeightEnv Q r)
    (hprob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun k : ℕ ↦ Q.real {ω | 1 - ε ≤ (r k ω)⁻¹}) atTop (𝓝 1)) :
    (∀ᵐ ω ∂Q, ∀ᵐ x ∂(halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ)) atTop atTop) ∧
    (∀ᵐ x ∂(halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop atTop) := by
  let hr : ∀ n ≥ 1, Measurable (r n) := fun _ hn ↦ henv.measurable hn
  have hq : ∀ᵐ ω ∂Q, ∀ᵐ x ∂(halfLineQuenchedKernel r hr ω),
      Tendsto (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ))
        atTop atTop := by
    simpa only [halfLineQuenchedKernel_apply] using
      ae_tendsto_halfLineHitting_div_atTop_of_prob_ge_tendsto_one
        (henv.ae_forall_pos.mono fun ω hω j ↦ halfLineEdgeWeights_pos hω j)
        (henv.ae_forall_pos.mono fun ω hω k hk ↦ halfLineStepRatio_halfLineEdgeWeights hω hk)
        (fun _ hn ↦ (henv.measurable hn).inv)
        (henv.iIndepFun.comp (fun _ x ↦ x⁻¹) fun _ ↦ measurable_inv) hprob
  have hmeas_top : MeasurableSet {x : ℕ → ℕ | Tendsto
      (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ)) atTop atTop} := by
    have heq : {x : ℕ → ℕ | Tendsto
          (fun n : ℕ ↦ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ)) atTop atTop} =
        ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
          {x | (M : ℝ) ≤ (((halfLineHitting n x).untopD 0 : ℕ) : ℝ) / (n : ℝ)} := by
      ext x; simp only [Set.mem_ofPred_eq, tendsto_atTop_atTop, Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun h M ↦ h (M : ℝ), fun h b ↦ let ⟨M, hM⟩ := exists_nat_ge b
        (h M).imp fun _ hN n hn ↦ hM.trans (hN n hn)⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const
        (((measurable_of_countable _).comp ((measurable_halfLineHitting n).untopD 0)).div_const _)
  exact ⟨hq, (ae_halfLineAnnealedMeasure_iff_ae_quenched Q r hr hmeas_top).mpr hq⟩

/-- **Reflected-block zero-speed theorem (`v_L = 0`)**: under `IsRandomWeightEnv Q r`, if
`Q(1 - ε ≤ (r_k)⁻¹) → 1` for every `ε ∈ (0, 1)`, then `HasHalfLineSpeed` holds with speed `0`
both quenched a.s. and annealed `S`-a.s. -/
theorem ae_tendsto_halfLineSpeed_zero_of_ae_prob_ge_tendsto_one {Ω_w : Type*}
    [MeasurableSpace Ω_w] {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    (henv : IsRandomWeightEnv Q r)
    (hprob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun k : ℕ ↦ Q.real {ω | 1 - ε ≤ (r k ω)⁻¹}) atTop (𝓝 1)) :
    (∀ᵐ ω ∂Q,
      HasHalfLineSpeed (halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω) 0) ∧
      HasHalfLineSpeed (halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn) 0 := by
  obtain ⟨hq, ha⟩ := ae_tendsto_halfLineHitting_div_atTop_of_ae_prob_ge_tendsto_one henv hprob
  exact ⟨hq.mono fun _ hω ↦ (hasHalfLineSpeed_iff _ _).mpr
      (hω.mono fun _ hx ↦ tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop_any hx),
    (hasHalfLineSpeed_iff _ _).mpr
      (ha.mono fun _ hx ↦ tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop_any hx)⟩

end Lemma4AndZeroSpeed

end Papers.arxiv_2609_30648
