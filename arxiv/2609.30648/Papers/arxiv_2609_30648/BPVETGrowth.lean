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

public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Instances.EReal.Lemmas

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2609_30648.AppendixLimits
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Branching Process in a Varying Environment (`BPVET`) Growth Asymptotics

Formalizes the `BPVET` tree (`1 ≤ d^+_{n,ℓ} ≤ D`), normalized martingale $W_n = Z_n / M_n$,
`L²`-bounded limit $W_\infty > 0$ a.s., and $\log Z_n / \log n \to \gamma_v$ a.s. of Oraby and
Telcs (`arXiv:2609.30648v1`), proved under standard Lean axioms.

## Main declarations
* `bpvetTreeMeasure`, `HasBoundedOffspringSupport`, `bpvetOffspringMean`, `bpvetMeanSize`,
  `HasBPVETLogGrowth`, `bpvetNormSize`: `BPVET` product law, parameters, and normalized size.
* `integral_ulamHarrisGenSize_bpvetTreeMeasure`, `tendsto_log_bpvetMeanSize_div_log`: exact mean
  $E[Z_n] = M_n$ and $\log M_n / \log n \to \gamma_v$.
* `bpvetFiltration`, `martingale_bpvetNormSize`, `bpvetMartingaleLimit`,
  `ae_bpvetMartingaleLimit_pos`, `ae_tendsto_log_ulamHarrisGenSize_div_log`: `L²` martingale
  convergence $W_n \to W_\infty > 0$ and $\log Z_n / \log n \to \gamma_v$ a.s.

## Source correspondence & errata
`main__1_.tex` (`arXiv:2609.30648v1`), Section 1 (`\label{S1}`,
lines 89–95). Errata: None.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. BPVET product measure and offspring parameters -/
section BPVETDefs

/-- Product probability measure on `List ℕ → ℕ` for a `BPVET` with generation laws `μ n`. -/
noncomputable def bpvetTreeMeasure (μ : ℕ → Measure ℕ) : Measure (List ℕ → ℕ) :=
  Measure.infinitePi (fun u : List ℕ ↦ μ u.length)
theorem bpvetTreeMeasure_def (μ : ℕ → Measure ℕ) :
    bpvetTreeMeasure μ = Measure.infinitePi (fun u : List ℕ ↦ μ u.length) := by rfl
@[simp, grind =] theorem bpvetTreeMeasure_apply (μ : ℕ → Measure ℕ) (s : Set (List ℕ → ℕ)) :
    bpvetTreeMeasure μ s = Measure.infinitePi (fun u : List ℕ ↦ μ u.length) s := by rfl
instance instIsProbabilityMeasureBpvetTreeMeasure (μ : ℕ → Measure ℕ)
    [∀ n, IsProbabilityMeasure (μ n)] : IsProbabilityMeasure (bpvetTreeMeasure μ) := by
  rw [bpvetTreeMeasure_def]; infer_instance

/-- Coordinate evaluation at `u` preserves measure from `bpvetTreeMeasure μ` to `μ u.length`. -/
theorem measurePreserving_eval_bpvetTreeMeasure (μ : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure
    (μ n)] (u : List ℕ) : MeasurePreserving (Function.eval u) (bpvetTreeMeasure μ)
      (μ u.length) := measurePreserving_eval_infinitePi (fun v : List ℕ ↦ μ v.length) u

/-- Offspring counts at distinct vertices are mutually independent under `bpvetTreeMeasure μ`. -/
theorem iIndepFun_eval_bpvetTreeMeasure (μ : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (μ n)] :
    iIndepFun (fun (u : List ℕ) (ω : List ℕ → ℕ) ↦ ω u) (bpvetTreeMeasure μ) :=
  iIndepFun_infinitePi (P := fun v : List ℕ ↦ μ v.length) (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Shifting a configuration at `v` pushes forward `bpvetTreeMeasure μ` to the shifted law. -/
theorem bpvetTreeMeasure_map_ulamHarrisShift (μ : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (μ n)]
    (v : List ℕ) : (bpvetTreeMeasure μ).map (ulamHarrisShift v) =
      bpvetTreeMeasure (fun n ↦ μ (v.length + n)) := by
  simpa only [bpvetTreeMeasure_def, List.length_append, show ulamHarrisShift v = fun ω i ↦
      ω (v ++ i) from funext (ulamHarrisShift_def v)] using
    Measure.map_infinitePi_infinitePi_of_inj (P := fun w : List ℕ ↦ μ w.length)
      (List.append_right_injective v)

/-- Bounded-support survival hypothesis: `1 ≤ D` and `1 ≤ k ≤ D` `μ n`-a.s. for all `n`. -/
def HasBoundedOffspringSupport (μ : ℕ → Measure ℕ) (D : ℕ) : Prop :=
  1 ≤ D ∧ ∀ n, ∀ᵐ k ∂(μ n), 1 ≤ k ∧ k ≤ D
theorem hasBoundedOffspringSupport_def (μ : ℕ → Measure ℕ) (D : ℕ) :
    HasBoundedOffspringSupport μ D = (1 ≤ D ∧ ∀ n, ∀ᵐ k ∂(μ n), 1 ≤ k ∧ k ≤ D) := by rfl
@[simp, grind =] theorem hasBoundedOffspringSupport_iff {μ : ℕ → Measure ℕ} {D : ℕ} :
    HasBoundedOffspringSupport μ D ↔ 1 ≤ D ∧ ∀ n, ∀ᵐ k ∂(μ n), 1 ≤ k ∧ k ≤ D := by rfl

/-- Expected offspring count `m_k = E[d^+_k]` in generation `k`. -/
noncomputable def bpvetOffspringMean (μ : ℕ → Measure ℕ) (k : ℕ) : ℝ := ∫ n : ℕ, (n : ℝ) ∂(μ k)
theorem bpvetOffspringMean_def (μ : ℕ → Measure ℕ) (k : ℕ) :
    bpvetOffspringMean μ k = ∫ n : ℕ, (n : ℝ) ∂(μ k) := by rfl
@[simp, grind =] theorem bpvetOffspringMean_apply (μ : ℕ → Measure ℕ) (k : ℕ) :
    bpvetOffspringMean μ k = ∫ n : ℕ, (n : ℝ) ∂(μ k) := by rfl

/-- Mean generation size `M_n = ∏_{k < n} m_k` (`M_0 = 1`). -/
noncomputable def bpvetMeanSize (μ : ℕ → Measure ℕ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, bpvetOffspringMean μ k
theorem bpvetMeanSize_def (μ : ℕ → Measure ℕ) (n : ℕ) :
    bpvetMeanSize μ n = ∏ k ∈ range n, bpvetOffspringMean μ k := by rfl
@[simp, grind =] theorem bpvetMeanSize_apply (μ : ℕ → Measure ℕ) (n : ℕ) :
    bpvetMeanSize μ n = ∏ k ∈ range n, bpvetOffspringMean μ k := by rfl
@[grind =] theorem bpvetMeanSize_zero (μ : ℕ → Measure ℕ) : bpvetMeanSize μ 0 = 1 := by simp
@[grind =] theorem bpvetMeanSize_succ (μ : ℕ → Measure ℕ) (n : ℕ) :
    bpvetMeanSize μ (n + 1) = bpvetMeanSize μ n * bpvetOffspringMean μ n := prod_range_succ ..

/-- Logarithmic growth exponent `γ_v = lim_n n * log (m_n)` in `EReal` for a `BPVET`. -/
def HasBPVETLogGrowth (μ : ℕ → Measure ℕ) (γ_v : EReal) : Prop :=
  Tendsto (fun n : ℕ ↦ (((n : ℝ) * Real.log (bpvetOffspringMean μ n) : ℝ) : EReal)) atTop (𝓝 γ_v)
theorem hasBPVETLogGrowth_def (μ : ℕ → Measure ℕ) (γ_v : EReal) : HasBPVETLogGrowth μ γ_v =
    Tendsto (fun n : ℕ ↦ (((n : ℝ) * Real.log (bpvetOffspringMean μ n) : ℝ) : EReal)) atTop
      (𝓝 γ_v) := by rfl
@[simp, grind =] theorem hasBPVETLogGrowth_iff {μ : ℕ → Measure ℕ} {γ_v : EReal} :
    HasBPVETLogGrowth μ γ_v ↔ Tendsto (fun n : ℕ ↦ (((n : ℝ) *
      Real.log (bpvetOffspringMean μ n) : ℝ) : EReal)) atTop (𝓝 γ_v) := by rfl

/-- Normalized generation size `W_n(ω) = Z_n(ω) / M_n` for a `BPVET`. -/
noncomputable def bpvetNormSize (μ : ℕ → Measure ℕ) (n : ℕ) (ω : List ℕ → ℕ) : ℝ :=
  (ulamHarrisGenSize ω n : ℝ) / bpvetMeanSize μ n
theorem bpvetNormSize_def (μ : ℕ → Measure ℕ) (n : ℕ) :
    bpvetNormSize μ n = fun ω ↦ (ulamHarrisGenSize ω n : ℝ) / bpvetMeanSize μ n := by rfl
@[simp, grind =] theorem bpvetNormSize_apply (μ : ℕ → Measure ℕ) (n : ℕ) (ω : List ℕ → ℕ) :
    bpvetNormSize μ n ω = (ulamHarrisGenSize ω n : ℝ) / bpvetMeanSize μ n := by rfl
@[grind =] theorem bpvetNormSize_zero (μ : ℕ → Measure ℕ) (ω : List ℕ → ℕ) :
    bpvetNormSize μ 0 ω = 1 := by simp
@[fun_prop] theorem measurable_bpvetNormSize (μ : ℕ → Measure ℕ) (n : ℕ) :
    Measurable (bpvetNormSize μ n) :=
  (measurable_from_top.comp (measurable_ulamHarrisGenSize n)).div_const _

section
variable {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ}
/-- Every polynomial moment `(k : ℝ) ^ p` is `μ n`-integrable under bounded offspring support. -/
theorem integrable_natCast_pow_bpvet (hD : HasBoundedOffspringSupport μ D) (n p : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ p) (μ n) := Integrable.of_mem_Icc 0 ((D : ℝ) ^ p)
  (measurable_of_countable _).aemeasurable ((hD.2 n).mono fun k hk ↦ ⟨by positivity,
    pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk.2) p⟩)
private lemma integrable_natCast_bpvet (hD : HasBoundedOffspringSupport μ D) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (μ k) := by simpa using integrable_natCast_pow_bpvet hD k 1
/-- Bounds `1 ≤ bpvetOffspringMean μ k ≤ D` and positivity under `HasBoundedOffspringSupport`. -/
theorem one_le_bpvetOffspringMean (hD : HasBoundedOffspringSupport μ D) (k : ℕ) :
    1 ≤ bpvetOffspringMean μ k := by
  simpa using integral_mono_ae (integrable_const (1 : ℝ)) (integrable_natCast_bpvet hD k)
    ((hD.2 k).mono fun _ hn ↦ Nat.one_le_cast.mpr hn.1)
theorem bpvetOffspringMean_le (hD : HasBoundedOffspringSupport μ D) (k : ℕ) :
    bpvetOffspringMean μ k ≤ D := by
  simpa using integral_mono_ae (integrable_natCast_bpvet hD k) (integrable_const (D : ℝ))
    ((hD.2 k).mono fun _ hn ↦ Nat.cast_le.mpr hn.2)
theorem bpvetOffspringMean_pos (hD : HasBoundedOffspringSupport μ D) (k : ℕ) :
    0 < bpvetOffspringMean μ k := zero_lt_one.trans_le (one_le_bpvetOffspringMean hD k)
/-- Bounds `1 ≤ M_n ≤ D ^ n`, positivity, and monotonicity under `HasBoundedOffspringSupport`. -/
theorem one_le_bpvetMeanSize (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    1 ≤ bpvetMeanSize μ n := (bpvetMeanSize_def μ n).symm ▸ by
  simpa using prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun k _ ↦ one_le_bpvetOffspringMean hD k
theorem bpvetMeanSize_pos (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    0 < bpvetMeanSize μ n := zero_lt_one.trans_le (one_le_bpvetMeanSize hD n)
theorem monotone_bpvetMeanSize (hD : HasBoundedOffspringSupport μ D) :
    Monotone (bpvetMeanSize μ) := monotone_nat_of_le_succ fun n ↦ bpvetMeanSize_succ μ n ▸
  le_mul_of_one_le_right (bpvetMeanSize_pos hD n).le (one_le_bpvetOffspringMean hD n)
theorem bpvetMeanSize_le_pow (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    bpvetMeanSize μ n ≤ (D : ℝ) ^ n := bpvetMeanSize_def μ n ▸ (prod_le_prod₀ (fun k _ ↦
  (bpvetOffspringMean_pos hD k).le) fun k _ ↦ bpvetOffspringMean_le hD k).trans_eq (by simp)
theorem bpvetNormSize_nonneg (hD : HasBoundedOffspringSupport μ D) (n : ℕ) (ω : List ℕ → ℕ) :
    0 ≤ bpvetNormSize μ n ω := div_nonneg (Nat.cast_nonneg _) (bpvetMeanSize_pos hD n).le
end
end BPVETDefs

/-! ### 2. Bounded Ulam–Harris words, expected generation size, and growth of `M_n` -/
section ExpectedGenerationSize

/-- All Ulam–Harris words of length `n` with all letters `< D`. -/
def wordsOfLenBound (D : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (wordsOfLenBound D n).biUnion fun u ↦ (range D).image (fun i ↦ u ++ [i])
@[simp, grind =] theorem wordsOfLenBound_zero (D : ℕ) : wordsOfLenBound D 0 = {[]} := by rfl
@[simp, grind =] theorem wordsOfLenBound_succ (D n : ℕ) : wordsOfLenBound D (n + 1) =
    (wordsOfLenBound D n).biUnion fun u ↦ (range D).image (fun i ↦ u ++ [i]) := by
  rw [wordsOfLenBound]
@[simp, grind =] theorem mem_wordsOfLenBound {D n : ℕ} {u : List ℕ} :
    u ∈ wordsOfLenBound D n ↔ u.length = n ∧ ∀ i ∈ u, i < D := by
  induction n generalizing u with
  | zero => exact ⟨fun h ↦ by simp_all, fun h ↦ by simp [List.length_eq_zero_iff.mp h.1]⟩
  | succ n ih =>
    simp only [wordsOfLenBound_succ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨w, hw, i, hi, he⟩ ↦ ?_, fun ⟨hl, hb⟩ ↦ ?_⟩
    · obtain ⟨hl, hb⟩ := ih.mp hw; subst he
      exact ⟨by simp [hl], fun j hj ↦ (List.mem_append.mp hj).elim (hb j) (by simp_all)⟩
    · have h : u ≠ [] := mt List.length_eq_zero_iff.mpr (by omega)
      exact ⟨u.dropLast, ih.mpr ⟨by simp [hl], fun j hj ↦ hb j (List.dropLast_append_getLast h ▸
        List.mem_append_left _ hj)⟩, u.getLast h, hb _ (List.getLast_mem h),
        List.dropLast_append_getLast h⟩
@[simp, grind =] theorem card_wordsOfLenBound (D n : ℕ) : (wordsOfLenBound D n).card = D ^ n := by
  induction n with | zero => simp | succ n ih =>
    rw [wordsOfLenBound_succ, card_biUnion fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun w h1
      h2 ↦ huv (by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, he⟩ :=
        Finset.mem_image.mp h2; simpa using (congrArg List.dropLast he).symm)]
    simp [Finset.card_image_of_injective _ fun _ _ h ↦
      List.singleton_inj.mp (List.append_cancel_left h), ih, pow_succ]

/-- All Ulam–Harris words of length `< n` with all letters `< D`. -/
def wordsLt (D n : ℕ) : Finset (List ℕ) := (range n).biUnion (wordsOfLenBound D)
theorem wordsLt_def (D n : ℕ) : wordsLt D n = (range n).biUnion (wordsOfLenBound D) := by rfl
@[simp, grind =] theorem wordsLt_apply (D n : ℕ) :
    wordsLt D n = (range n).biUnion (wordsOfLenBound D) := by rfl
@[grind =] theorem wordsLt_zero (D : ℕ) : wordsLt D 0 = ∅ := by simp
@[grind =] theorem wordsLt_succ (D n : ℕ) : wordsLt D (n + 1) =
    wordsLt D n ∪ wordsOfLenBound D n := by
  rw [wordsLt_def, wordsLt_def, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
@[grind =] theorem mem_wordsLt {D n : ℕ} {u : List ℕ} : u ∈ wordsLt D n ↔
    u.length < n ∧ ∀ i ∈ u, i < D := by
  simp only [wordsLt_def, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLenBound]
  exact ⟨fun ⟨_, hk, hl, hb⟩ ↦ ⟨hl ▸ hk, hb⟩, fun ⟨hl, hb⟩ ↦ ⟨u.length, hl, rfl, hb⟩⟩

/-- Almost surely under `bpvetTreeMeasure μ`, every vertex `u` has `1 ≤ ω u ≤ D`. -/
theorem ae_forall_one_le_and_le_bpvetTreeMeasure {μ : ℕ → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} (hD : HasBoundedOffspringSupport μ D) : ∀ᵐ ω
      ∂(bpvetTreeMeasure μ), ∀ u : List ℕ, 1 ≤ ω u ∧ ω u ≤ D := ae_all_iff.mpr fun u ↦
  (measurePreserving_eval_bpvetTreeMeasure μ u).quasiMeasurePreserving.ae (hD.2 u.length)

/-- When `ω v ≤ D` on `wordsLt D n`, `ulamHarrisGenFinset ω n ⊆ wordsOfLenBound D n`. -/
theorem ulamHarrisGenFinset_subset_wordsOfLenBound {D n : ℕ} {ω : List ℕ → ℕ}
    (hω : ∀ v ∈ wordsLt D n, ω v ≤ D) : ulamHarrisGenFinset ω n ⊆ wordsOfLenBound D n := by
  induction n with | zero => simp | succ n ih =>
    intro w hw; simp only [ulamHarrisGenFinset_succ, wordsOfLenBound_succ, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range] at hw ⊢; obtain ⟨u, hu, i, hi, rfl⟩ := hw
    have hs := ih (fun v hv ↦ hω v (wordsLt_succ D n ▸ Finset.mem_union_left _ hv)) hu
    exact ⟨u, hs, i, hi.trans_le (hω u (wordsLt_succ D n ▸ Finset.mem_union_right _ hs)), rfl⟩

/-- Monotonicity and growth bounds for `ulamHarrisGenSize` under `1 ≤ ω v ≤ D`. -/
theorem ulamHarrisGenSize_le_succ {D n : ℕ} {ω : List ℕ → ℕ} (hω : ∀ v ∈ wordsLt D (n + 1),
    1 ≤ ω v ∧ ω v ≤ D) : ulamHarrisGenSize ω n ≤ ulamHarrisGenSize ω (n + 1) := by
  rw [ulamHarrisGenSize_succ_eq_sum, ulamHarrisGenSize_apply, card_eq_sum_ones]
  have hs := ulamHarrisGenFinset_subset_wordsOfLenBound
    fun v hv ↦ (hω v (wordsLt_succ D n ▸ Finset.mem_union_left _ hv)).2
  exact sum_le_sum fun u hu ↦ (hω u (wordsLt_succ D n ▸ Finset.mem_union_right _ (hs hu))).1
theorem one_le_ulamHarrisGenSize {D n : ℕ} {ω : List ℕ → ℕ}
    (hω : ∀ v ∈ wordsLt D n, 1 ≤ ω v ∧ ω v ≤ D) : 1 ≤ ulamHarrisGenSize ω n := by
  induction n with | zero => simp | succ n ih => exact (ih fun v hv ↦
    hω v (wordsLt_succ D n ▸ Finset.mem_union_left _ hv)).trans (ulamHarrisGenSize_le_succ hω)
theorem ulamHarrisGenSize_le_pow {D n : ℕ} {ω : List ℕ → ℕ} (hω : ∀ v ∈ wordsLt D n, ω v ≤ D) :
    ulamHarrisGenSize ω n ≤ D ^ n := ulamHarrisGenSize_apply ω n ▸ card_wordsOfLenBound D n ▸
  card_le_card (ulamHarrisGenFinset_subset_wordsOfLenBound hω)

@[instance_reducible] private def rMeas (S : Set (List ℕ)) : MeasurableSpace (List ℕ → ℕ) :=
  MeasurableSpace.comap (fun ω (v : S) ↦ ω v.1) inferInstance
private lemma rMeas_le (S : Set (List ℕ)) : rMeas S ≤ MeasurableSpace.pi :=
  (measurable_pi_iff.mpr fun v ↦ measurable_pi_apply v.1).comap_le
private lemma mCoord {S : Set (List ℕ)} {u : List ℕ} (hu : u ∈ S) : Measurable[rMeas S]
    (fun ω : List ℕ → ℕ ↦ ω u) := (measurable_pi_apply (⟨u, hu⟩ : S)).comp
  (Measurable.of_comap_le (f := fun (ω : List ℕ → ℕ) (v : S) ↦ ω v.1) le_rfl)
private lemma mNat {S : Set (List ℕ)} {u : List ℕ} (hu : u ∈ S) : Measurable[rMeas S]
    (fun ω : List ℕ → ℕ ↦ (ω u : ℝ)) := (measurable_from_top (α := ℕ)).comp (mCoord hu)
private lemma rMeas_mono {S T : Set (List ℕ)} (hST : S ⊆ T) : rMeas S ≤ rMeas T :=
  (@measurable_pi_iff _ S _ (rMeas T) _ _).mpr (fun v : S ↦ mCoord (hST v.2)) |>.comap_le
section
variable {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ}
private lemma indepSets {S T : Set (List ℕ)} (hST : Disjoint S T) :
    Indep (rMeas S) (rMeas T) (bpvetTreeMeasure μ) := (IndepFun_iff_Indep _ _ _).mp
  ((iIndepFun_eval_bpvetTreeMeasure μ).indepFun_set S T hST fun i ↦ measurable_pi_apply i)
private lemma intMulDisj {S T : Set (List ℕ)} (hST : Disjoint S T) {f g : (List ℕ → ℕ) → ℝ}
    (hf : Measurable[rMeas S] f) (hg : Measurable[rMeas T] g) : ∫ ω, f ω * g ω
      ∂(bpvetTreeMeasure μ) = (∫ ω, f ω ∂(bpvetTreeMeasure μ)) * ∫ ω, g ω ∂(bpvetTreeMeasure μ) :=
  IndepFun.integral_fun_mul_eq_mul_integral ((IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le
    (indepSets hST) hf.comap_le hg.comap_le)) (hf.mono (rMeas_le _) le_rfl).aestronglyMeasurable
    (hg.mono (rMeas_le _) le_rfl).aestronglyMeasurable
private lemma mAliveLt (n : ℕ) {v : List ℕ} (hv : v.length ≤ n) :
    Measurable[rMeas {w | w.length < n}] (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω v) := by
  induction v using List.reverseRecOn with
  | nil => simp [ulamHarrisAlive_nil]
  | append_singleton w i ih =>
    have hw : w.length < n := by simp at hv; omega
    rw [show (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω (w ++ [i])) = fun ω ↦ ulamHarrisAlive ω w &&
      decide (i < ω w) from funext fun ω ↦ ulamHarrisAlive_snoc ..]
    exact (measurable_of_countable fun p : Bool × ℕ ↦ p.1 && decide (i < p.2)).comp
      ((ih hw.le).prodMk (mCoord hw))
private noncomputable def genInd (n : ℕ) (u : List ℕ) (ω : List ℕ → ℕ) : ℝ := by
  classical exact if u ∈ ulamHarrisGenFinset ω n then 1 else 0
private lemma genInd_Icc (n : ℕ) (u : List ℕ) (ω : List ℕ → ℕ) :
    genInd n u ω ∈ Icc (0 : ℝ) 1 := by classical dsimp [genInd]; split_ifs <;> norm_num
private lemma mGenInd (n : ℕ) (u : List ℕ) :
    Measurable[rMeas {w | w.length < n}] (genInd n u) := by
  classical by_cases hlen : u.length = n
  · exact (show genInd n u = fun ω ↦ if ulamHarrisAlive ω u then (1 : ℝ) else 0 by ext ω; simp
        [genInd, mem_ulamHarrisGenFinset, hlen]) ▸ (measurable_of_countable (α := Bool) fun b ↦
      if b then (1 : ℝ) else 0).comp (mAliveLt n hlen.le)
  · exact (show genInd n u = 0 by ext ω; simp [genInd, mem_ulamHarrisGenFinset, hlen]) ▸
      measurable_const
private lemma sumGen {ω : List ℕ → ℕ} {n : ℕ} (hω : ∀ v ∈ wordsLt D n, ω v ≤ D) (g : List ℕ → ℝ) :
    ∑ u ∈ ulamHarrisGenFinset ω n, g u = ∑ u ∈ wordsOfLenBound D n, genInd n u ω * g u := by
  classical rw [← sum_subset (ulamHarrisGenFinset_subset_wordsOfLenBound hω) fun u _ hu ↦ by simp
    [genInd, hu]]; exact sum_congr rfl fun u hu ↦ by simp [genInd, hu]
private lemma aeGenDiff (hD : HasBoundedOffspringSupport μ D) (n : ℕ) : ∀ᵐ ω ∂(bpvetTreeMeasure μ),
    (ulamHarrisGenSize ω (n + 1) : ℝ) - (ulamHarrisGenSize ω n : ℝ) * bpvetOffspringMean μ n =
      ∑ u ∈ wordsOfLenBound D n, genInd n u ω * ((ω u : ℝ) - bpvetOffspringMean μ n) := by
  filter_upwards [ae_forall_one_le_and_le_bpvetTreeMeasure hD] with ω hω
  rw [ulamHarrisGenSize_succ_eq_sum, ulamHarrisGenSize_apply, card_eq_sum_ones]; push_cast
  rw [sum_mul, ← sum_sub_distrib]; simp only [one_mul]; exact sumGen (fun v _ ↦ (hω v).2) _
private lemma memLpDiff (hD : HasBoundedOffspringSupport μ D) (u : List ℕ) (n : ℕ)
    {f : (List ℕ → ℕ) → ℝ} (hf_m : Measurable f) (hf_bd : ∀ ω, |f ω| ≤ 1) :
    MemLp (fun ω ↦ f ω * ((ω u : ℝ) - bpvetOffspringMean μ n)) 2 (bpvetTreeMeasure μ) :=
  MemLp.of_bound (hf_m.mul ((measurable_from_top.comp (measurable_pi_apply u)).sub_const
    _)).aestronglyMeasurable D ((ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_mul]; refine (mul_le_mul (hf_bd ω) (abs_le.mpr ⟨?_, ?_⟩)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _) <;> linarith [Nat.cast_nonneg (α := ℝ)
          (ω u), Nat.cast_le (α := ℝ).mpr (hω u).2, bpvetOffspringMean_le hD n,
          one_le_bpvetOffspringMean hD n])
private lemma intDiffZero (hD : HasBoundedOffspringSupport μ D) {S : Set (List ℕ)} {u : List ℕ}
    (hu : u ∉ S) {f : (List ℕ → ℕ) → ℝ} (hf : Measurable[rMeas S] f) :
    ∫ ω, f ω * ((ω u : ℝ) - bpvetOffspringMean μ u.length) ∂(bpvetTreeMeasure μ) = 0 := by
  have hmp := measurePreserving_eval_bpvetTreeMeasure μ u
  rw [intMulDisj (Set.disjoint_singleton_right.mpr hu) hf ((mNat (Set.mem_singleton u)).sub_const
    _), ← integral_map hmp.measurable.aemeasurable (measurable_of_countable (fun k : ℕ ↦
      (k : ℝ) - bpvetOffspringMean μ u.length)).aestronglyMeasurable, hmp.map_eq, integral_sub
    (integrable_natCast_bpvet hD u.length) (integrable_const _), integral_const, smul_eq_mul,
    probReal_univ, one_mul, bpvetOffspringMean_apply, sub_self, mul_zero]
private lemma intGenSucc (hD : HasBoundedOffspringSupport μ D) (n : ℕ) {s : Set (List ℕ → ℕ)}
    (hs : MeasurableSet[rMeas {w | w.length < n}] s) :
    ∫ ω in s, (ulamHarrisGenSize ω (n + 1) : ℝ) ∂(bpvetTreeMeasure μ) =
      (∫ ω in s, (ulamHarrisGenSize ω n : ℝ) ∂(bpvetTreeMeasure μ)) * bpvetOffspringMean μ n := by
  classical let P := bpvetTreeMeasure μ; let m := bpvetOffspringMean μ
  have hintZ (k) : Integrable (fun ω ↦ (ulamHarrisGenSize ω k : ℝ)) P := Integrable.of_mem_Icc 0
    ((D : ℝ) ^ k) (measurable_from_top.comp (measurable_ulamHarrisGenSize k)).aemeasurable
    ((ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun _ hω ↦ ⟨Nat.cast_nonneg _, by
      exact_mod_cast ulamHarrisGenSize_le_pow (D := D) (n := k) fun v _ ↦ (hω v).2⟩)
  have hae : s.indicator (fun ω ↦ (ulamHarrisGenSize ω (n + 1) : ℝ) - (ulamHarrisGenSize ω n : ℝ)
      * m n) =ᵐ[P] fun ω ↦ ∑ u ∈ wordsOfLenBound D n, s.indicator (genInd n u) ω * ((ω u : ℝ) -
        m n) := (aeGenDiff hD n).mono fun ω hω ↦ by
    by_cases h : ω ∈ s <;> [(simp only [Set.indicator_of_mem h]; exact hω); simp [h]]
  rw [← sub_eq_zero, ← integral_mul_const, ← integral_sub (hintZ (n + 1)).integrableOn
    ((hintZ n).mul_const _).integrableOn, ← integral_indicator (rMeas_le _ s hs),
    integral_congr_ae hae, integral_finsetSum _ fun u _ ↦ (memLpDiff hD u n (((mGenInd n
      u).indicator hs).mono (rMeas_le _) le_rfl) fun ω ↦ by by_cases h : ω ∈ s <;>
        simp [h, abs_of_nonneg (genInd_Icc n u ω).1, (genInd_Icc n u ω).2]).integrable one_le_two]
  exact sum_eq_zero fun u hu ↦ have hl := (mem_wordsOfLenBound.mp hu).1; congrArg
    (bpvetOffspringMean μ) hl ▸ intDiffZero hD (by simp [hl]) ((mGenInd n u).indicator hs)
private lemma tErealAdd {f g : ℕ → ℝ} {γ : EReal} (hγ : 0 ≤ γ) (hf : Tendsto
    (fun n ↦ (f n : EReal)) atTop (𝓝 γ)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop (𝓝 γ) := by
  induction γ using EReal.rec with
  | bot => exact absurd hγ (by simp)
  | coe _ => rw [EReal.tendsto_coe]; simpa using (EReal.tendsto_coe.mp hf).add hg
  | top => rw [EReal.tendsto_coe_nhds_top_iff] at hf ⊢; exact hf.atTop_add hg
/-- Exact expected generation size `E[Z_n] = M_n` for a `BPVET` with bounded support. -/
theorem integral_ulamHarrisGenSize_bpvetTreeMeasure (hD : HasBoundedOffspringSupport μ D)
    (n : ℕ) : ∫ ω, (ulamHarrisGenSize ω n : ℝ) ∂(bpvetTreeMeasure μ) = bpvetMeanSize μ n := by
  induction n with | zero => simp | succ n ih =>
    have hstep := intGenSucc hD n (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hstep; rw [hstep, ih, bpvetMeanSize_succ]

/-- The normalized generation size `W_n = Z_n / M_n` has expectation `1` for every `n`. -/
theorem integral_bpvetNormSize_bpvetTreeMeasure (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    ∫ ω, bpvetNormSize μ n ω ∂(bpvetTreeMeasure μ) = 1 := by
  simp only [bpvetNormSize_apply]; rw [integral_div,
    integral_ulamHarrisGenSize_bpvetTreeMeasure hD n, div_self (bpvetMeanSize_pos hD n).ne']

/-- Logarithmic Cesàro growth of the mean generation size: `log M_n / log n → γ_v` in `EReal`. -/
theorem tendsto_log_bpvetMeanSize_div_log (hD : HasBoundedOffspringSupport μ D) {γ_v : EReal}
    (hγ : HasBPVETLogGrowth μ γ_v) : Tendsto
      (fun n : ℕ ↦ ((Real.log (bpvetMeanSize μ n) / Real.log n : ℝ) : EReal)) atTop (𝓝 γ_v) := by
  let m := bpvetOffspringMean μ; have hces := nonneg_and_tendsto_sum_Icc_div_log_ereal
    (fun k _ ↦ Real.log_nonneg (one_le_bpvetOffspringMean hD k)) hγ
  have hbd (k) : 0 ≤ Real.log (m k) ∧ Real.log (m k) ≤ Real.log D := ⟨Real.log_nonneg
    (one_le_bpvetOffspringMean hD k), Real.log_le_log (bpvetOffspringMean_pos hD k)
    (bpvetOffspringMean_le hD k)⟩
  refine (tErealAdd (g := fun n : ℕ ↦ (Real.log (m 0) - Real.log (m n)) / Real.log n) hces.1
    hces.2 (squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn]
      refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hnn <;> linarith [hbd 0, hbd n])
    ((tendsto_const_nhds (x := Real.log D)).div_atTop (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)))).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  simp only [m, bpvetMeanSize_def, Real.log_prod fun k _ ↦ (bpvetOffspringMean_pos hD k).ne',
    range_eq_Ico, sum_eq_sum_Ico_succ_bot hn, Nat.zero_add, ← Finset.Ico_succ_right_eq_Icc,
    Order.succ_eq_add_one, sum_Ico_succ_top hn]; congr 1; ring
end
end ExpectedGenerationSize

/-! ### 3. `L²`-bounded martingale convergence `W_n → W_∞ > 0` and `log Z_n / log n → γ_v` -/
section MartingaleConvergence

/-- Canonical generation filtration `ℱ_n = σ(ω(v) : |v| < n)` on `List ℕ → ℕ`. -/
def bpvetFiltration : Filtration ℕ (inferInstance : MeasurableSpace (List ℕ → ℕ)) where
  seq n := rMeas {v : List ℕ | v.length < n}
  mono' _ _ hmn := rMeas_mono fun _ hv ↦ lt_of_lt_of_le hv hmn
  le' n := rMeas_le {v : List ℕ | v.length < n}
theorem bpvetFiltration_def : (bpvetFiltration : ℕ → MeasurableSpace (List ℕ → ℕ)) = fun n ↦
    MeasurableSpace.comap (fun ω (u : {v : List ℕ // v.length < n}) ↦ ω u.1)
      inferInstance := by rfl
@[simp, grind =] theorem bpvetFiltration_apply (n : ℕ) : bpvetFiltration n =
    MeasurableSpace.comap (fun ω (u : {v : List ℕ // v.length < n}) ↦ ω u.1)
      inferInstance := by rfl

private lemma measGenEq (n : ℕ) (A : Finset (List ℕ)) :
    MeasurableSet[bpvetFiltration n] {ω : List ℕ → ℕ | ulamHarrisGenFinset ω n = A} := by
  by_cases hlen : ∀ u ∈ A, u.length = n
  · exact (show {ω : List ℕ → ℕ | ulamHarrisGenFinset ω n = A} = ⋂ u : {v : List ℕ //
        v.length = n}, {ω | ulamHarrisAlive ω u.1 = decide (u.1 ∈ A)} by
      ext ω; simp only [mem_ofPred_eq, Finset.ext_iff, mem_iInter, Subtype.forall]
      refine ⟨fun h v hv ↦ ?_, fun h u ↦ ?_⟩
      · have hv' := h v; rw [mem_ulamHarrisGenFinset] at hv'
        exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using
          ⟨fun ha ↦ hv'.mp ⟨hv, ha⟩, fun hA ↦ (hv'.mpr hA).2⟩)
      · rw [mem_ulamHarrisGenFinset]
        exact ⟨fun ⟨hl, ha⟩ ↦ by
            simpa [decide_eq_true_eq] using (Bool.eq_iff_iff.mp (h u hl)).mp ha,
          fun hu ↦ ⟨hlen u hu, (Bool.eq_iff_iff.mp (h u (hlen u hu))).mpr (decide_eq_true hu)⟩⟩) ▸
      @MeasurableSet.iInter _ _ (bpvetFiltration n) _ _ fun u ↦ @MeasurableSet.preimage _ _ _
        (bpvetFiltration n) _ _ (measurableSet_singleton _) (mAliveLt n u.2.le)
  · exact (show {ω : List ℕ → ℕ | ulamHarrisGenFinset ω n = A} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hlen fun u hu ↦ (mem_ulamHarrisGenFinset.mp (h.symm ▸ hu)).1).symm ▸
      @MeasurableSet.empty _ (bpvetFiltration n)
private lemma adaptedNorm (μ : ℕ → Measure ℕ) :
    StronglyAdapted bpvetFiltration (bpvetNormSize μ) := fun n ↦ bpvetNormSize_def μ n ▸
  (((measurable_of_countable (α := ℕ) fun k ↦ (k : ℝ)).comp (@measurable_to_countable' ℕ
    (List ℕ → ℕ) _ _ (bpvetFiltration n) _ fun k ↦ (show (fun ω : List ℕ → ℕ ↦ ulamHarrisGenSize
      ω n) ⁻¹' {k} = ⋃ A : {A : Finset (List ℕ) // A.card = k}, {ω | ulamHarrisGenFinset ω n =
        A.1} by ext ω; simp [ulamHarrisGenSize_apply]) ▸ @MeasurableSet.iUnion _ _
      (bpvetFiltration n) _ _ fun A ↦ measGenEq n A.1)).div_const _).stronglyMeasurable

/-- Variance bound `Var(Y) ≤ (D - 1) * (E[Y] - 1)` for a random variable `1 ≤ Y ≤ D` a.s. -/
theorem variance_bpvet_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {D : ℕ} {Y : Ω → ℝ} (hY_meas : AEMeasurable Y ν) (hY : ∀ᵐ ω ∂ν, (1 : ℝ) ≤ Y ω ∧ Y ω ≤ D) :
    variance Y ν ≤ ((D : ℝ) - 1) * ((∫ ω, Y ω ∂ν) - 1) := by
  have h1 : (1 : ℝ) ≤ ∫ ω, Y ω ∂ν := by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) (Integrable.of_mem_Icc 1 D hY_meas hY)
      (hY.mono fun _ h ↦ h.1)
  exact (variance_le_sub_mul_sub hY hY_meas).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h1))

/-- Almost-sure martingale limit `W_∞` of `(W_n)`. -/
noncomputable def bpvetMartingaleLimit (μ : ℕ → Measure ℕ) (ω : List ℕ → ℕ) : ℝ :=
  bpvetFiltration.limitProcess (bpvetNormSize μ) (bpvetTreeMeasure μ) ω
theorem bpvetMartingaleLimit_def (μ : ℕ → Measure ℕ) (ω : List ℕ → ℕ) : bpvetMartingaleLimit μ ω =
    bpvetFiltration.limitProcess (bpvetNormSize μ) (bpvetTreeMeasure μ) ω := by rfl
@[simp, grind =] theorem bpvetMartingaleLimit_apply (μ : ℕ → Measure ℕ) (ω : List ℕ → ℕ) :
    bpvetMartingaleLimit μ ω =
      bpvetFiltration.limitProcess (bpvetNormSize μ) (bpvetTreeMeasure μ) ω := by rfl
private lemma intSq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 ν) : Integrable (fun ω ↦ f ω ^ 2) ν :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf

section
variable {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ}
private lemma memLpNorm (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    MemLp (bpvetNormSize μ n) 2 (bpvetTreeMeasure μ) :=
  MemLp.of_bound (measurable_bpvetNormSize μ n).aestronglyMeasurable ((D : ℝ) ^ n) <|
    (ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (bpvetNormSize_nonneg hD n ω), bpvetNormSize_apply]
      exact (div_le_self (Nat.cast_nonneg _) (one_le_bpvetMeanSize hD n)).trans
        (by exact_mod_cast ulamHarrisGenSize_le_pow (D := D) (n := n) fun v _ ↦ (hω v).2)

/-- The normalized generation size `(W_n)` is a `bpvetFiltration`-martingale under
`bpvetTreeMeasure μ`. -/
theorem martingale_bpvetNormSize (hD : HasBoundedOffspringSupport μ D) :
    Martingale (bpvetNormSize μ) bpvetFiltration (bpvetTreeMeasure μ) :=
  have hint (n) : Integrable (bpvetNormSize μ n) (bpvetTreeMeasure μ) :=
    (memLpNorm hD n).integrable one_le_two
  martingale_nat (adaptedNorm μ) hint fun n ↦ ae_eq_condExp_of_forall_setIntegral_eq
    (bpvetFiltration.le n) (hint (n + 1)) (fun _ _ _ ↦ (hint n).integrableOn) (fun s hs _ ↦ by
      simp_rw [bpvetNormSize_apply, integral_div, intGenSucc hD n (hs : MeasurableSet[rMeas _] s),
        bpvetMeanSize_succ, mul_div_mul_right _ _ (bpvetOffspringMean_pos hD n).ne'])
    (adaptedNorm μ n).aestronglyMeasurable
private lemma intDiffSuccSq (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    ∫ ω, (bpvetNormSize μ (n + 1) ω - bpvetNormSize μ n ω) ^ 2 ∂(bpvetTreeMeasure μ) ≤
      ((D : ℝ) - 1) * ((bpvetMeanSize μ n)⁻¹ - (bpvetMeanSize μ (n + 1))⁻¹) := by
  let P := bpvetTreeMeasure μ; let M := bpvetMeanSize μ; let m := bpvetOffspringMean μ
  let W := bpvetNormSize μ; let B := wordsOfLenBound D n
  let Z := fun u ω ↦ genInd n u ω * ((ω u : ℝ) - m n)
  have hMp := bpvetMeanSize_pos hD n; have hmp := bpvetOffspringMean_pos hD n
  have hZL2 (u) : MemLp (Z u) 2 P := memLpDiff hD u n ((mGenInd n u).mono (rMeas_le _) le_rfl)
    fun ω ↦ abs_le.mpr ⟨by linarith [(genInd_Icc n u ω).1], (genInd_Icc n u ω).2⟩
  have hae : ∀ᵐ ω ∂P, M (n + 1) ^ 2 * (W (n + 1) ω - W n ω) ^ 2 =
      ∑ u ∈ B, ∑ v ∈ B, Z u ω * Z v ω := (aeGenDiff hD n).mono fun ω hω ↦ by
    have hW : M (n + 1) * (W (n + 1) ω - W n ω) = (ulamHarrisGenSize ω (n + 1) : ℝ) -
        (ulamHarrisGenSize ω n : ℝ) * m n := by
      simp only [M, m, W, bpvetNormSize_apply, bpvetMeanSize_succ]; field_simp [hMp.ne', hmp.ne']
    rw [← mul_pow, hW, hω, sq, sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  have hoff : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ∫ ω, Z u ω * Z v ω ∂P = 0 := fun u _ v hv huv ↦ by
    have hvl := (mem_wordsOfLenBound.mp hv).1
    have hgi (w) : Measurable[rMeas ({w' | w'.length < n} ∪ {u})] (genInd n w) :=
      (mGenInd n w).mono (rMeas_mono Set.subset_union_left) le_rfl
    rw [show (fun ω ↦ Z u ω * Z v ω) = fun ω ↦ (Z u ω * genInd n v ω) * ((ω v : ℝ) - m n) from
        funext fun ω ↦ by dsimp [Z]; ring, show m n = bpvetOffspringMean μ v.length from hvl ▸ rfl]
    refine intDiffZero hD (S := {w' | w'.length < n} ∪ {u}) (fun h ↦ ?_)
      (((hgi u).mul ((mNat (Set.mem_union_right _ rfl)).sub_const _)).mul (hgi v))
    rcases h with (hlt : v.length < n) | (he : v = u)
    · omega
    · exact huv he.symm
  have hdiag : ∀ u ∈ B, ∫ ω, Z u ω * Z u ω ∂P =
      (∫ ω, genInd n u ω ∂P) * variance (fun k : ℕ ↦ (k : ℝ)) (μ n) := fun u hu ↦ by
    have hl := (mem_wordsOfLenBound.mp hu).1
    have hmp := measurePreserving_eval_bpvetTreeMeasure μ u
    have hmap : Measure.map (Function.eval u) P = μ n := hl ▸ hmp.map_eq
    rw [show (fun ω ↦ Z u ω * Z u ω) = fun ω ↦ genInd n u ω * ((ω u : ℝ) - m n) ^ 2 from
      funext fun ω ↦ by classical dsimp [Z, genInd]; split_ifs <;> ring, intMulDisj
      (S := {w | w.length < n}) (T := {u}) (Set.disjoint_singleton_right.mpr (by simp [hl]))
      (mGenInd n u) (((mNat (Set.mem_singleton u)).sub_const _).pow_const 2),
      variance_eq_integral (measurable_from_top (α := ℕ)).aemeasurable, ← hmap,
      integral_map hmp.measurable.aemeasurable (by fun_prop)]
    simp only [Function.eval, m, bpvetOffspringMean_apply, hmap]; rfl
  have hsumI : ∑ u ∈ B, ∫ ω, genInd n u ω ∂P = M n := by
    rw [← integral_finsetSum _ fun u _ ↦ Integrable.of_mem_Icc (0 : ℝ) 1 ((mGenInd n u).mono
        (rMeas_le _) le_rfl).aemeasurable (Eventually.of_forall (genInd_Icc n u)),
      integral_congr_ae ((ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun ω hω ↦ by
        simpa [ulamHarrisGenSize_apply] using (sumGen (fun v _ ↦ (hω v).2) fun _ ↦ 1).symm)]
    exact integral_ulamHarrisGenSize_bpvetTreeMeasure hD n
  have huv (u v) : Integrable (fun ω ↦ Z u ω * Z v ω) P := (hZL2 u).integrable_mul (hZL2 v)
  have h1 := one_le_bpvetOffspringMean hD n
  refine le_of_mul_le_mul_left ?_ (pow_pos (bpvetMeanSize_pos hD (n + 1)) 2)
  rw [← integral_const_mul, integral_congr_ae hae, integral_finsetSum _ fun u _ ↦
      integrable_finsetSum _ fun v _ ↦ huv u v, sum_congr rfl fun u hu ↦ by rw
        [integral_finsetSum _ fun v _ ↦ huv u v, sum_eq_single u (fun v hv hne ↦
          hoff u hu v hv hne.symm) (fun hn ↦ absurd hu hn), hdiag u hu], ← sum_mul, hsumI,
    show M (n + 1) ^ 2 * (((D : ℝ) - 1) * ((M n)⁻¹ - (M (n + 1))⁻¹)) = M n * (((D : ℝ) - 1) *
      (m n - 1)) * m n by dsimp only [M, m]; rw [bpvetMeanSize_succ]; field_simp [hMp.ne',
      hmp.ne']]
  exact (mul_le_mul_of_nonneg_left (variance_bpvet_le (measurable_from_top (α := ℕ)).aemeasurable
    ((hD.2 n).mono fun _ hk ↦ ⟨Nat.one_le_cast.mpr hk.1, Nat.cast_le.mpr hk.2⟩)) hMp.le).trans
    (le_mul_of_one_le_right (mul_nonneg hMp.le (mul_nonneg (sub_nonneg.mpr
      (Nat.one_le_cast.mpr hD.1)) (sub_nonneg.mpr h1))) h1)

/-- Orthogonal `L²` increment bound `E[(W_n - W_m)²] ≤ (D - 1)(M_m⁻¹ - M_n⁻¹)` for `m ≤ n`. -/
theorem integral_sub_sq_bpvetNormSize_le (hD : HasBoundedOffspringSupport μ D) {m n : ℕ}
    (hmn : m ≤ n) :
    ∫ ω, (bpvetNormSize μ n ω - bpvetNormSize μ m ω) ^ 2 ∂(bpvetTreeMeasure μ) ≤
      ((D : ℝ) - 1) * ((bpvetMeanSize μ m)⁻¹ - (bpvetMeanSize μ n)⁻¹) := by
  let P := bpvetTreeMeasure μ; let W := bpvetNormSize μ
  have hM := martingale_bpvetNormSize hD; have hL2 := memLpNorm hD
  have hint (j) : Integrable (W j) P := (hL2 j).integrable one_le_two
  induction n, hmn using Nat.le_induction with | base => simp | succ k hmk ih =>
    let A := W k - W m; let B := W (k + 1) - W k
    have hce0 : P[B | bpvetFiltration k] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub (hint (k + 1)) (hint k) (bpvetFiltration k),
        hM.condExp_ae_eq k.le_succ] with ω h1 h2
      change P[B | bpvetFiltration k] ω = 0; rw [h1, Pi.sub_apply, h2, condExp_of_stronglyMeasurable
        (bpvetFiltration.le k) (hM.stronglyAdapted k) (hint k), sub_self]
    have hAB : Integrable (A * B) P :=
      ((hL2 k).sub (hL2 m)).integrable_mul ((hL2 (k + 1)).sub (hL2 k))
    have hcross : ∫ ω, A ω * B ω ∂P = 0 := by
      rw [show (fun ω ↦ A ω * B ω) = A * B from rfl, ← integral_condExp (bpvetFiltration.le k),
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left ((hM.stronglyAdapted k).sub
          ((hM.stronglyAdapted m).mono (bpvetFiltration.mono hmk))) hAB ((hint (k + 1)).sub
            (hint k)))]
      exact (integral_congr_ae (hce0.mono fun ω hω ↦ mul_eq_zero_of_right (A ω) hω)).trans
        (integral_zero _ _)
    have hi1 : Integrable (fun ω ↦ A ω ^ 2) P := intSq ((hL2 k).sub (hL2 m))
    have hi2 : Integrable (fun ω ↦ B ω ^ 2) P := intSq ((hL2 (k + 1)).sub (hL2 k))
    have hAB2 : Integrable (fun ω ↦ 2 * (A ω * B ω)) P := hAB.const_mul 2
    have h12 : Integrable (fun ω ↦ A ω ^ 2 + 2 * (A ω * B ω)) P := hi1.add hAB2
    rw [show (fun ω ↦ (W (k + 1) ω - W m ω) ^ 2) = fun ω ↦ (A ω ^ 2 + 2 * (A ω * B ω)) +
        B ω ^ 2 from funext fun ω ↦ by dsimp [A, B]; ring,
      integral_add h12 hi2, integral_add hi1 hAB2, integral_const_mul, hcross]
    dsimp only [A, B, Pi.sub_apply] at *; linarith [ih, intDiffSuccSq hD k]

/-- Uniform `L²` bound `E[W_n²] ≤ D` for all `n : ℕ`. -/
theorem integral_sq_bpvetNormSize_le (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    ∫ ω, (bpvetNormSize μ n ω) ^ 2 ∂(bpvetTreeMeasure μ) ≤ D := by
  let P := bpvetTreeMeasure μ; let W := bpvetNormSize μ; have hL2 := memLpNorm hD n
  have h2 := intSq hL2; have hsub := integral_sub_sq_bpvetNormSize_le hD (Nat.zero_le n)
  have h1 : Integrable (fun ω ↦ 2 * W n ω) P := (hL2.integrable one_le_two).const_mul 2
  have h21 : Integrable (fun ω ↦ W n ω ^ 2 - 2 * W n ω) P := h2.sub h1
  rw [show (fun ω ↦ (W n ω - W 0 ω) ^ 2) = fun ω ↦ (W n ω ^ 2 - 2 * W n ω) + 1 from funext fun
      ω ↦ by dsimp only [W]; rw [bpvetNormSize_zero]; ring,
    integral_add h21 (integrable_const _), integral_sub h2 h1, integral_const_mul,
    integral_bpvetNormSize_bpvetTreeMeasure hD n, integral_const, smul_eq_mul, probReal_univ,
    one_mul, bpvetMeanSize_zero, inv_one] at hsub
  nlinarith [inv_nonneg.mpr (bpvetMeanSize_pos hD n).le,
    sub_nonneg.mpr (Nat.one_le_cast (α := ℝ).mpr hD.1)]
private lemma eLpNormNormBd (hD : HasBoundedOffspringSupport μ D) (n : ℕ) :
    eLpNorm (bpvetNormSize μ n) 2 (bpvetTreeMeasure μ) ≤
      ENNReal.ofReal ((D : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹) := by
  rw [(memLpNorm hD n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    (by simp_rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
        exact integral_sq_bpvetNormSize_le hD n) (by norm_num))

/-- Almost-sure martingale limit `W_∞` of `(W_n)`. -/
theorem ae_tendsto_bpvetNormSize (hD : HasBoundedOffspringSupport μ D) : ∀ᵐ ω ∂(bpvetTreeMeasure μ),
    Tendsto (fun n ↦ bpvetNormSize μ n ω) atTop (𝓝 (bpvetMartingaleLimit μ ω)) :=
  (martingale_bpvetNormSize hD).ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two (eLpNormNormBd hD)
private lemma memLpLim (hD : HasBoundedOffspringSupport μ D) :
    MemLp (bpvetMartingaleLimit μ) 2 (bpvetTreeMeasure μ) :=
  (martingale_bpvetNormSize hD).memLp_limitProcess_of_eLpNorm_bdd (eLpNormNormBd hD)

/-- Second moment bound `E[W_∞²] ≤ D` for the martingale limit `W_∞`. -/
theorem integral_sq_bpvetMartingaleLimit_le (hD : HasBoundedOffspringSupport μ D) :
    ∫ ω, (bpvetMartingaleLimit μ ω) ^ 2 ∂(bpvetTreeMeasure μ) ≤ D := by
  refine (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg D)).mp (le_of_eq_of_le
    (ofReal_integral_eq_lintegral_ofReal (intSq (memLpLim hD))
      (.of_forall fun _ ↦ sq_nonneg _)) ?_)
  rw [lintegral_congr_ae ((ae_tendsto_bpvetNormSize hD).mono fun ω hω ↦ by
    have hl := (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _).comp
      hω).liminf_eq.symm; dsimp only [Function.comp_apply] at hl; exact hl)]
  exact (lintegral_liminf_le fun n ↦ ENNReal.continuous_ofReal.measurable.comp
    ((measurable_bpvetNormSize μ n).pow_const 2)).trans (liminf_le_of_frequently_le'
    (Eventually.frequently (.of_forall fun n ↦ by
      simp_rw [Function.comp_apply, ← ofReal_integral_eq_lintegral_ofReal (intSq (memLpNorm hD n))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (integral_sq_bpvetNormSize_le hD n))))

/-- First moment `E[W_∞] = 1` for the martingale limit `W_∞`. -/
theorem integral_bpvetMartingaleLimit_eq_one (hD : HasBoundedOffspringSupport μ D) :
    ∫ ω, bpvetMartingaleLimit μ ω ∂(bpvetTreeMeasure μ) = 1 := by
  rw [← integral_condExp (bpvetFiltration.le 0), show bpvetMartingaleLimit μ =
      bpvetFiltration.limitProcess (bpvetNormSize μ) (bpvetTreeMeasure μ) from funext
        (bpvetMartingaleLimit_def μ), ← integral_congr_ae ((martingale_bpvetNormSize
      hD).ae_eq_condExp_limitProcess_of_eLpNorm_bdd (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
      (eLpNormNormBd hD) 0), integral_bpvetNormSize_bpvetTreeMeasure hD 0]
end
private lemma genSizeAdd (ω : List ℕ → ℕ) (k m : ℕ) : ulamHarrisGenSize ω (k + m) =
    ∑ u ∈ ulamHarrisGenFinset ω k, ulamHarrisGenSize (ulamHarrisShift u ω) m := by
  induction k generalizing ω with | zero => simp | succ k ih =>
    rw [Nat.add_right_comm, ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift]
    simp_rw [ih]; rw [ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift, sum_biUnion]
    · exact sum_congr rfl fun _ _ ↦ by rw [sum_map]; simp [← ulamHarrisShift_append]
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro w hwi hwj
      obtain ⟨_, _, rfl⟩ := mem_map.mp hwi; obtain ⟨_, _, heq⟩ := mem_map.mp hwj
      exact hij (List.cons.inj heq).1.symm
private lemma meanSizeAdd (μ : ℕ → Measure ℕ) (k m : ℕ) :
    bpvetMeanSize μ (k + m) = bpvetMeanSize μ k * bpvetMeanSize (fun j ↦ μ (k + j)) m := by
  induction m with | zero => simp | succ m ih =>
    rw [← Nat.add_assoc, bpvetMeanSize_succ, ih, bpvetMeanSize_succ, mul_assoc]; rfl
private lemma pzLe {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {D : ℕ} {X : Ω → ℝ} (hXm : Measurable X) (hX : MemLp X 2 ν) (hX_nn : 0 ≤ᵐ[ν] X)
    (hE : ∫ ω, X ω ∂ν = 1) (hE2 : ∫ ω, X ω ^ 2 ∂ν ≤ D) :
    ν {ω | X ω ≤ 0} ≤ ENNReal.ofReal (1 - 1 / (D : ℝ)) := by
  have hD : (0 : ℝ) < D := by
    have hv := variance_nonneg X ν; rw [variance_eq_sub hX, hE] at hv; dsimp at hv; linarith
  let A : Set Ω := {ω | 0 < X ω}; let g : Ω → ℝ := A.indicator 1
  have hA : MeasurableSet A := measurableSet_lt measurable_const hXm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (g := g) hX
    (MemLp.indicator hA.nullMeasurableSet (memLp_const 1))
  have hXg : ∀ᵐ ω ∂ν, X ω * g ω = X ω := hX_nn.mono fun ω hω ↦ by
    dsimp [g]; by_cases h : 0 < X ω <;> [simp [A, h]; simp [A, le_antisymm (not_lt.mp h) hω]]
  rw [integral_congr_ae hXg, hE, one_pow, show (fun ω ↦ g ω ^ 2) = g from funext fun ω ↦ by
      by_cases h : ω ∈ A <;> simp [g, h], integral_indicator_one hA] at hcs
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← Measure.real_def, show {ω | X ω ≤ 0} = Aᶜ
    from by ext ω; simp [A], measureReal_compl hA, probReal_univ]
  exact ENNReal.ofReal_le_ofReal (by linarith [(div_le_iff₀ hD).mpr (hcs.trans
    ((mul_le_mul_of_nonneg_right hE2 measureReal_nonneg).trans_eq (mul_comm _ _)))])
section
variable {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ}
private lemma measInterShift {k : ℕ} {S₀ : Set (List ℕ → ℕ)}
    (hS₀ : MeasurableSet[bpvetFiltration k] S₀) {E : Set (List ℕ → ℕ)} (hE : MeasurableSet E)
    {A : Finset (List ℕ)} (hA : ∀ u ∈ A, u.length = k) : bpvetTreeMeasure μ
      (S₀ ∩ ⋂ u ∈ A, (ulamHarrisShift u) ⁻¹' E) = bpvetTreeMeasure μ S₀ *
        (bpvetTreeMeasure (fun j ↦ μ (k + j)) E) ^ A.card := by
  classical
  have hsh : ∀ (S : Set (List ℕ)) u, (∀ s, u ++ s ∈ S) → Measurable[rMeas S]
      (ulamHarrisShift u) := fun S u huS ↦ (@measurable_pi_iff _ (List ℕ) _ (rMeas S) _ _).mpr
    fun s ↦ (by simpa only [ulamHarrisShift_apply] using mCoord (huS s))
  induction A using Finset.induction with | empty => simp | @insert a B ha ih =>
    have hal := hA a (mem_insert_self a B); have hBl u hu := hA u (mem_insert_of_mem hu)
    let I : Set (List ℕ) := {w | w.length < k} ∪ ⋃ u ∈ B, {w | u <+: w}
    have hdisj : Disjoint I {w | a <+: w} := Set.disjoint_left.mpr fun w hwI ⟨s, hs⟩ ↦ by
      rcases hs with rfl; rcases hwI with hlt | hwB
      · change (a ++ s).length < k at hlt; simp [hal] at hlt
      · obtain ⟨u, huB, _, ht⟩ := mem_iUnion₂.mp hwB; exact ha ((by simpa [hal, hBl u huB] using
          (congrArg (List.take k) ht).symm : a = u) ▸ huB)
    have hS₁ : MeasurableSet[rMeas I] (S₀ ∩ ⋂ u ∈ B, (ulamHarrisShift u) ⁻¹' E) :=
      (rMeas_mono Set.subset_union_left S₀ hS₀).inter (MeasurableSet.biInter B.countable_toSet
        fun u hu ↦ hE.preimage (hsh I u fun s ↦ Or.inr (Set.mem_biUnion hu ⟨s, rfl⟩)))
    rw [show S₀ ∩ ⋂ u ∈ insert a B, (ulamHarrisShift u) ⁻¹' E = (S₀ ∩ ⋂ u ∈ B,
        (ulamHarrisShift u) ⁻¹' E) ∩ (ulamHarrisShift a) ⁻¹' E by rw [set_biInter_insert,
          ← Set.inter_assoc, Set.inter_right_comm],
      ((indepSets hdisj).indepSet_of_measurableSet hS₁ (hE.preimage
        (hsh {w | a <+: w} a fun s ↦ ⟨s, rfl⟩))).measure_inter_eq_mul, ih hBl, ← hal,
      ← bpvetTreeMeasure_map_ulamHarrisShift μ a, Measure.map_apply (measurable_ulamHarrisShift a)
        hE, card_insert_of_notMem ha, pow_succ, mul_assoc]
private lemma aeGenTop (hD : HasBoundedOffspringSupport μ D)
    (hsum : ¬ Summable (fun k ↦ bpvetOffspringMean μ k - 1)) :
    ∀ᵐ ω ∂(bpvetTreeMeasure μ), Tendsto (fun n ↦ ulamHarrisGenSize ω n) atTop atTop := by
  let P := bpvetTreeMeasure μ; let E k : Set (List ℕ → ℕ) := {ω | 2 ≤ ω (List.replicate k 0)}
  have hEm (k) : MeasurableSet (E k) := measurableSet_le measurable_const (measurable_pi_apply _)
  have hmk (k) : bpvetOffspringMean μ k - 1 ≤ (D : ℝ) * P.real (E k) := by
    have hmp := List.length_replicate (n := k) (a := 0) ▸
      measurePreserving_eval_bpvetTreeMeasure μ (List.replicate k 0)
    have hle : ∫ x : ℕ, ((x : ℝ) - 1) ∂(μ k) ≤ ∫ x : ℕ, (Ici (2 : ℕ)).indicator
        (fun _ ↦ (D : ℝ)) x ∂(μ k) := integral_mono_ae ((integrable_natCast_bpvet hD k).sub
      (integrable_const (1 : ℝ))) ((integrable_const (D : ℝ)).indicator
        (measurableSet_Ici (a := (2 : ℕ)))) ((hD.2 k).mono fun n ⟨_, hn⟩ ↦ by
      by_cases h2 : 2 ≤ n
      · rw [indicator_of_mem h2]; linarith [Nat.cast_le (α := ℝ).mpr hn]
      · rw [indicator_of_notMem h2, show n = 1 by omega]; norm_num)
    rwa [integral_sub (integrable_natCast_bpvet hD k) (integrable_const _), integral_const,
      smul_eq_mul, probReal_univ, one_mul, ← bpvetOffspringMean_apply μ k,
      integral_indicator_const (D : ℝ) (measurableSet_Ici (a := (2 : ℕ))), smul_eq_mul, mul_comm,
      Measure.real_def, ← hmp.measure_preimage measurableSet_Ici.nullMeasurableSet,
      ← Measure.real_def] at hle
  have hls : ∀ᵐ ω ∂P, ω ∈ limsup E atTop := mem_ae_iff.mpr <| (prob_compl_eq_zero_iff
    (limsup_eq_iInf_iSup_of_nat (u := E) ▸ MeasurableSet.iInter fun _ ↦ .iUnion fun i ↦
      .iUnion fun _ ↦ hEm i)).mpr (measure_limsup_eq_one hEm ((ProbabilityTheory.iIndepFun.precomp
    (g := fun k : ℕ ↦ List.replicate k 0) (fun _ _ h ↦ by simpa using congrArg List.length h)
    (iIndepFun_eval_bpvetTreeMeasure μ)).iIndep.iIndepSets'.iIndepSet_of_mem (fun _ ↦
      (measurableSet_le measurable_const measurable_id).preimage (Measurable.of_comap_le le_rfl))
    hEm) (by_contra fun hne ↦ hsum (Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr
      (one_le_bpvetOffspringMean hD k)) hmk (Summable.mul_left _ (ENNReal.summable_toReal hne)))))
  filter_upwards [ae_forall_one_le_and_le_bpvetTreeMeasure hD, hls] with ω hω hf
  rw [mem_limsup_iff_frequently_mem] at hf
  have hrep (k) : List.replicate k 0 ∈ ulamHarrisGenFinset ω k := by
    induction k with | zero => simp | succ k ih =>
      rw [mem_ulamHarrisGenFinset] at ih ⊢; exact ⟨by simp, by rw [List.replicate_succ',
        ulamHarrisAlive_snoc, ih.2, Bool.true_and, decide_eq_true_eq]; exact (hω _).1⟩
  refine tendsto_atTop_atTop.mpr fun N ↦ ?_
  induction N with | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩ | succ N ih =>
    obtain ⟨k₀, hk₀⟩ := ih; obtain ⟨k, hk, h2⟩ := frequently_atTop.mp hf k₀
    exact ⟨k + 1, fun n hn ↦ (Nat.succ_le_of_lt ((hk₀ k hk).trans_lt
      (show ulamHarrisGenSize ω k < ulamHarrisGenSize ω (k + 1) by
        rw [ulamHarrisGenSize_succ_eq_sum, ulamHarrisGenSize_apply, card_eq_sum_ones]
        exact sum_lt_sum (fun u _ ↦ (hω u).1) ⟨_, hrep k, h2⟩))).trans
      (monotone_nat_of_le_succ (f := ulamHarrisGenSize ω) (fun _ ↦
        ulamHarrisGenSize_le_succ (D := D) fun v _ ↦ hω v) hn)⟩
private lemma measLimNonposLe (hD : HasBoundedOffspringSupport μ D)
    (hZ_top : ∀ᵐ ω ∂(bpvetTreeMeasure μ), Tendsto (fun n ↦ ulamHarrisGenSize ω n) atTop atTop)
    (N : ℕ) : bpvetTreeMeasure μ {ω | bpvetMartingaleLimit μ ω ≤ 0} ≤
      ENNReal.ofReal ((1 - 1 / (D : ℝ)) ^ N) := by
  let P := bpvetTreeMeasure μ; let Z := ulamHarrisGenSize; let F := ulamHarrisGenFinset
  let Wlim := bpvetMartingaleLimit μ; let q : ℝ := 1 - 1 / (D : ℝ)
  have hq : 0 ≤ q ∧ q ≤ 1 := ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hD.1)
    (by positivity)), sub_le_self _ (by positivity)⟩
  have hk_bd (k : ℕ) : P {ω | N ≤ Z ω k ∧ Wlim ω ≤ 0} ≤ ENNReal.ofReal (q ^ N) := by
    let μ_k : ℕ → Measure ℕ := fun j ↦ μ (k + j); let W_k := bpvetMartingaleLimit μ_k
    have hDk : HasBoundedOffspringSupport μ_k D := ⟨hD.1, fun j ↦ hD.2 (k + j)⟩
    have hWsm : StronglyMeasurable W_k :=
      bpvetFiltration.stronglyMeasurable_limitProcess.mono (iSup_le bpvetFiltration.le)
    have hWnn : 0 ≤ᵐ[bpvetTreeMeasure μ_k] W_k := (ae_tendsto_bpvetNormSize hDk).mono fun η hη ↦
      ge_of_tendsto hη (Eventually.of_forall fun m ↦ bpvetNormSize_nonneg hDk m η)
    let 𝒜 := (wordsOfLenBound D k).powerset.filter fun A ↦ N ≤ A.card
    let F_A (A : Finset (List ℕ)) : Set (List ℕ → ℕ) :=
      {ω | F ω k = A} ∩ ⋂ u ∈ A, (ulamHarrisShift u) ⁻¹' {η | W_k η ≤ 0}
    have hcov : ∀ᵐ ω ∂P, N ≤ Z ω k ∧ Wlim ω ≤ 0 → ∃ A ∈ 𝒜, ω ∈ F_A A := by
      filter_upwards [ae_forall_one_le_and_le_bpvetTreeMeasure hD, ae_tendsto_bpvetNormSize hD,
        (eventually_all_finset (wordsOfLenBound D k) (l := ae P)).mpr fun u hu ↦
          QuasiMeasurePreserving.ae ⟨(measurable_ulamHarrisShift u).aemeasurable, by
            rw [bpvetTreeMeasure_map_ulamHarrisShift, (mem_wordsOfLenBound.mp hu).1]⟩
            ((ae_tendsto_bpvetNormSize hDk).and hWnn)] with ω hω hWt hs ⟨hNZ, _⟩
      have hsub := ulamHarrisGenFinset_subset_wordsOfLenBound (n := k) fun v _ ↦ (hω v).2
      refine ⟨F ω k, mem_filter.mpr ⟨mem_powerset.mpr hsub, ulamHarrisGenSize_apply ω k ▸ hNZ⟩,
        ⟨rfl, mem_iInter₂.mpr fun u hu ↦ ?_⟩⟩
      have hst : Tendsto (fun m ↦ bpvetNormSize μ (k + m) ω) atTop
          (𝓝 ((bpvetMeanSize μ k)⁻¹ * ∑ v ∈ F ω k, W_k (ulamHarrisShift v ω))) :=
        (tendsto_const_nhds.mul (tendsto_finsetSum (F ω k) fun v hv ↦
          (hs v (hsub hv)).1)).congr fun m ↦ by
            simp only [μ_k, bpvetNormSize_apply, genSizeAdd ω k m, meanSizeAdd, Nat.cast_sum,
              div_eq_mul_inv, sum_mul, mul_sum, mul_inv]; exact sum_congr rfl fun _ _ ↦ by ring
      exact (single_le_sum (fun v hv ↦ (hs v (hsub hv)).2) hu).trans (nonpos_of_mul_nonpos_right
        (a := (bpvetMeanSize μ k)⁻¹) (by linarith [tendsto_nhds_unique ((hWt.comp
          (tendsto_add_atTop_nat k)).congr fun m ↦ Nat.add_comm k m ▸ rfl) hst])
        (inv_pos.mpr (bpvetMeanSize_pos hD k)))
    calc P {ω | N ≤ Z ω k ∧ Wlim ω ≤ 0}
        ≤ ∑ A ∈ 𝒜, P (F_A A) := (measure_mono_ae (hcov.mono fun _ hω hm ↦
            (hω hm).elim fun _ h ↦ Set.mem_biUnion h.1 h.2)).trans
            (measure_biUnion_finset_le 𝒜 F_A)
      _ ≤ ∑ A ∈ 𝒜, P {ω | F ω k = A} * ENNReal.ofReal (q ^ N) := sum_le_sum fun A hA ↦ by
          obtain ⟨hAp, hNA⟩ := mem_filter.mp hA
          rw [measInterShift (μ := μ) (measGenEq k A) (measurableSet_le hWsm.measurable
            measurable_const) fun u hu ↦ (mem_wordsOfLenBound.mp (mem_powerset.mp hAp hu)).1]
          gcongr; exact (pow_le_pow_left' (pzLe hWsm.measurable (memLpLim hDk) hWnn
            (integral_bpvetMartingaleLimit_eq_one hDk) (integral_sq_bpvetMartingaleLimit_le hDk))
            A.card).trans (ENNReal.ofReal_pow hq.1 A.card ▸
              ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq.1 hq.2 hNA))
      _ ≤ ENNReal.ofReal (q ^ N) := by
          rw [← sum_mul, ← measure_biUnion_finset (fun A _ B _ hAB ↦ Set.disjoint_left.mpr fun ω
            (h1 : F ω k = A) (h2 : F ω k = B) ↦ hAB (h1.symm.trans h2)) fun A _ ↦
            bpvetFiltration.le k _ (measGenEq k A)]
          exact mul_le_of_le_one_left bot_le ((measure_mono (Set.subset_univ _)).trans_eq
            measure_univ)
  let S : ℕ → Set (List ℕ → ℕ) := fun k ↦ {ω | (∀ m ≥ k, N ≤ Z ω m) ∧ Wlim ω ≤ 0}
  refine (measure_mono_ae (t := ⋃ k, S k) (hZ_top.mono fun ω hω hW0 ↦
      let ⟨k, hk⟩ := tendsto_atTop_atTop.mp hω N; mem_iUnion.mpr ⟨k, hk, hW0⟩)).trans
    (le_of_tendsto (tendsto_measure_iUnion_atTop (s := S) fun _ _ hk _ h ↦
      ⟨fun m hm ↦ h.1 m (hk.trans hm), h.2⟩) (Eventually.of_forall fun k ↦
      (hk_bd k).trans' (measure_mono fun _ h ↦ ⟨h.1 k le_rfl, h.2⟩)))

/-- Almost-sure positivity `0 < W_∞` of the `BPVET` martingale limit. -/
theorem ae_bpvetMartingaleLimit_pos (hD : HasBoundedOffspringSupport μ D) :
    ∀ᵐ ω ∂(bpvetTreeMeasure μ), 0 < bpvetMartingaleLimit μ ω := by
  classical by_cases hsum : Summable (fun k ↦ bpvetOffspringMean μ k - 1)
  · have hle (n) : bpvetMeanSize μ n ≤ Real.exp (∑' k, (bpvetOffspringMean μ k - 1)) :=
      ((bpvetMeanSize_def μ n).symm ▸ ((prod_le_prod₀ (fun k _ ↦
        (bpvetOffspringMean_pos hD k).le) fun k _ ↦ by
          linarith [Real.add_one_le_exp (bpvetOffspringMean μ k - 1)]).trans_eq
        (Real.exp_sum _ _).symm)).trans (Real.exp_le_exp.mpr (hsum.sum_le_tsum (range n) fun k _ ↦
          sub_nonneg.mpr (one_le_bpvetOffspringMean hD k)))
    filter_upwards [ae_forall_one_le_and_le_bpvetTreeMeasure hD, ae_tendsto_bpvetNormSize hD]
      with ω hω htend
    exact lt_of_lt_of_le (one_div_pos.mpr (Real.exp_pos _)) (ge_of_tendsto htend
      (Eventually.of_forall fun n ↦ div_le_div₀ (Nat.cast_nonneg _) (Nat.one_le_cast.mpr
        (one_le_ulamHarrisGenSize fun v _ ↦ hω v)) (bpvetMeanSize_pos hD n) (hle n)))
  · have hpow : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 - 1 / (D : ℝ)) ^ N)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hD.1) (Nat.cast_nonneg D)))
        (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr hD.1))))
    exact ae_iff.mpr <| by
      simpa only [not_lt] using le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hpow
        (Eventually.of_forall (measLimNonposLe hD (aeGenTop hD hsum)))) bot_le

/-- Almost-sure logarithmic growth `log Z_n / log n → γ_v` for a `BPVET` with bounded offspring
support. -/
theorem ae_tendsto_log_ulamHarrisGenSize_div_log (hD : HasBoundedOffspringSupport μ D)
    {γ_v : EReal} (hγ : HasBPVETLogGrowth μ γ_v) : ∀ᵐ ω ∂(bpvetTreeMeasure μ), Tendsto
      (fun n : ℕ ↦ ((Real.log (ulamHarrisGenSize ω n) / Real.log n : ℝ) : EReal))
        atTop (𝓝 γ_v) := by
  filter_upwards [ae_forall_one_le_and_le_bpvetTreeMeasure hD, ae_tendsto_bpvetNormSize hD,
    ae_bpvetMartingaleLimit_pos hD] with ω hω hW_tend hW_pos
  refine (tErealAdd (nonneg_and_tendsto_sum_Icc_div_log_ereal (fun k _ ↦ Real.log_nonneg
      (one_le_bpvetOffspringMean hD k)) hγ).1 (tendsto_log_bpvetMeanSize_div_log hD hγ)
    (((Real.continuousAt_log hW_pos.ne').tendsto.comp hW_tend).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [bpvetNormSize_apply, Real.log_div (Nat.cast_pos.mpr
    (one_le_ulamHarrisGenSize fun v _ ↦ hω v)).ne' (bpvetMeanSize_pos hD n).ne']; congr 1; ring
end
end MartingaleConvergence

end Papers.arxiv_2609_30648
