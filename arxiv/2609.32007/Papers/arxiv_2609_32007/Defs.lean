module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PaperLib.Probability.Concentration.AdaptedBernoulli
public import PaperLib.Probability.Concentration.DiscreteDivergence
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Product
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Interactive Proof of Proximity Model (`arXiv:2609.32007`, Sections 2 & 4)

This module formalizes the foundational notation, distance functions, hash-function independence,
sampling access models, and the designated-honest-prover tolerant Interactive Proof of Proximity
(IPP) model of Couteau, Melissaris, and Paris (`arXiv:2609.32007`, Section 2 `prelims.tex` and the
preamble of Section 4 `unified-4-5.tex`).

## Main definitions

* `absHammingWeight`, `relHammingWeight`, `relHammingDist`, `hammingWeightSet`, `stringPropDist`,
  `distPropDist`: Hamming weights, relative Hamming distance, string-property distance, and
  total-variation distribution-property distance (`prelims.tex:3-11`).
* `pushforwardDist`, `weightedHammingWeight`, `dwHWDist`: pushforward distribution `D_f`,
  `D`-weighted Hamming weight `wt_D(f)`, and weighted Hamming-weight distance `Δ_dwHW`
  (`prelims.tex:12-16`, `unified-4-5.tex:1-18`, Remark `\label{rem:whw-distance}`).
* `IsTIndependent`: `t`-independent random function `h : Fin m → Fin n`
  (Definition `\label{def:t-independent}`, `prelims.tex:31-34`), bridged to upstream
  `Cslib.Probability.IsKWiseIndependentHash` and `PaperLib.Probability.IsTIndependentPMF`.
* `IsGrayBoxSampler`: deterministic chosen-randomness sampling oracle `G : (Fin R → Bool) → X`
  with `G(U_R) = D` (Definition `\label{def:gray-box-sampling}`, `unified-4-5.tex:38-48`).

## Main results

* `stringPropDist_hammingWeightSet`: relative Hamming distance to `HW_n(σ)` equals
  `|wt(x) - σ / n|`.
* `dwHWDist_eq_tvDist_bernoulli`: `Δ_dwHW((D, f), σ)` equals the total variation distance between
  the pushforward `D_f` and `Ber(σ)` (Remark `\label{rem:whw-distance}`).
* `isTIndependentPMF_of_cslib`: bridge from upstream `Cslib.Probability.IsKWiseIndependentHash` to
  `PaperLib.Probability.IsTIndependentPMF`.
* `exists_gf2_pairwiseIndependent_tapes`: explicit affine `𝔽_{2^s}` construction of pairwise
  independent random tapes `Fin m → (Fin R → Bool)` with seed length `2 max(1, R, ⌈log₂ m⌉)` bits.
* `iidSamples_hoeffding_abs_gt`, `iidSamples_hoeffding_gt`: Hoeffding concentration bounds on
  `iidSamples D m` derived from upstream `CslibFrontier.Probability.Concentration`.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset Filter PaperLib PaperLib.Probability
open scoped Asymptotics NNReal ENNReal

/-! ### Finite `PMF` evaluation lemmas and Hoeffding bridge -/

/-- Support-restricted congruence for `PMF.map`. -/
theorem pmf_map_congr {α β : Type*} (μ : PMF α) {f g : α → β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have h0 : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

/-- Support-restricted congruence for `PMF.bind`. -/
theorem pmf_bind_congr {α β : Type*} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have h0 : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

/-- The sum of real probabilities of a `PMF` over a `Fintype` equals `1`. -/
theorem pmf_sum_toReal {α : Type*} [Fintype α] (D : PMF α) :
    ∑ x : α, (D x).toReal = 1 := by
  have hne : ∀ x ∈ (univ : Finset α), D x ≠ ⊤ := fun x _ ↦ D.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := .unconditional _), D.tsum_coe,
    ENNReal.toReal_one]

/-- Outer-measure probability on a finite type as an explicit finite sum. -/
theorem pmf_prob_eq_sum {α : Type*} [Fintype α] (D : PMF α) (S : Set α) :
    (D.toOuterMeasure S).toReal =
      ∑ x : α, (D x).toReal * (by classical exact if x ∈ S then (1 : ℝ) else 0) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype (L := .unconditional _)]
  have hne : ∀ x ∈ (univ : Finset α), Set.indicator S D x ≠ ⊤ := by
    intro x _; by_cases hx : x ∈ S <;> simp [hx, D.apply_ne_top x]
  rw [ENNReal.toReal_sum hne]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- Every `PMF` assigns outer measure at most `1` to every event. -/
theorem pmf_outerMeasure_le_one {α : Type*} (D : PMF α) (S : Set α) :
    D.toOuterMeasure S ≤ 1 := by
  calc
    D.toOuterMeasure S ≤ D.toOuterMeasure Set.univ := D.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, D.tsum_coe]

/-- Monotonicity of real event probability on any `PMF`. -/
theorem pmf_prob_mono {α : Type*} (D : PMF α) {S T : Set α} (hST : S ⊆ T) :
    (D.toOuterMeasure S).toReal ≤ (D.toOuterMeasure T).toReal :=
  (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one D S))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one D T))).mpr
    (D.toOuterMeasure.mono hST)

/-- Finite union bound for real event probabilities on any `PMF`. -/
theorem pmf_prob_union_le {α : Type*} (D : PMF α) (S T : Set α) :
    (D.toOuterMeasure (S ∪ T)).toReal ≤
      (D.toOuterMeasure S).toReal + (D.toOuterMeasure T).toReal := by
  have hS : D.toOuterMeasure S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one D S)
  have hT : D.toOuterMeasure T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one D T)
  have hU : D.toOuterMeasure (S ∪ T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one D (S ∪ T))
  rw [← ENNReal.toReal_add hS hT]
  exact (ENNReal.toReal_le_toReal hU (ENNReal.add_ne_top.mpr ⟨hS, hT⟩)).mpr
    (MeasureTheory.measure_union_le (μ := D.toOuterMeasure) S T)

/-- Complement identity for real event probabilities on a finite `PMF`. -/
theorem pmf_prob_compl {α : Type*} [Finite α] (D : PMF α) (S : Set α) :
    (D.toOuterMeasure Sᶜ).toReal = 1 - (D.toOuterMeasure S).toReal := by
  cases nonempty_fintype α
  classical
  rw [pmf_prob_eq_sum, pmf_prob_eq_sum, eq_sub_iff_add_eq, ← sum_add_distrib]
  refine (sum_congr rfl fun x _ ↦ ?_).trans (pmf_sum_toReal D)
  by_cases hx : x ∈ S <;> simp [hx]

/-- Event probability under `PMF.bind` is bounded above by a uniform conditional bound `b ≥ 0`. -/
theorem pmf_bind_prob_le {α β : Type*} (μ : PMF α) (κ : α → PMF β) (S : Set β) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ a ∈ μ.support, ((κ a).toOuterMeasure S).toReal ≤ b) :
    ((μ.bind κ).toOuterMeasure S).toReal ≤ b := by
  have hle : (μ.bind κ).toOuterMeasure S ≤ ENNReal.ofReal b := by
    have hrhs : ENNReal.ofReal b = ∑' a : α, μ a * ENNReal.ofReal b := by
      rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    rw [PMF.toOuterMeasure_bind_apply, hrhs]
    refine CompleteLattice.summable.tsum_le_tsum (fun a ↦ ?_) CompleteLattice.summable
    by_cases ha : a ∈ μ.support
    · refine mul_le_mul_right ?_ (μ a)
      have hnt : (κ a).toOuterMeasure S ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ S)
      rw [← ENNReal.ofReal_toReal hnt]
      exact ENNReal.ofReal_le_ofReal (h a ha)
    · have h0 : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [h0]
  have hnt : (μ.bind κ).toOuterMeasure S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ S)
  exact ((ENNReal.toReal_le_toReal hnt ENNReal.ofReal_ne_top).mpr hle).trans
    (le_of_eq (ENNReal.toReal_ofReal hb))

/-- Event probability under `PMF.bind` is bounded below by a uniform conditional lower bound `b`. -/
theorem pmf_bind_prob_ge {α β : Type*} (μ : PMF α) (κ : α → PMF β) (S : Set β) {b : ℝ}
    (h : ∀ a ∈ μ.support, b ≤ ((κ a).toOuterMeasure S).toReal) :
    b ≤ ((μ.bind κ).toOuterMeasure S).toReal := by
  by_cases hb : 0 ≤ b
  · have hge : ENNReal.ofReal b ≤ (μ.bind κ).toOuterMeasure S := by
      have hlhs : ENNReal.ofReal b = ∑' a : α, μ a * ENNReal.ofReal b := by
        rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      rw [PMF.toOuterMeasure_bind_apply, hlhs]
      refine CompleteLattice.summable.tsum_le_tsum (fun a ↦ ?_) CompleteLattice.summable
      by_cases ha : a ∈ μ.support
      · refine mul_le_mul_right ?_ (μ a)
        have hnt : (κ a).toOuterMeasure S ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ S)
        rw [← ENNReal.ofReal_toReal hnt]
        exact ENNReal.ofReal_le_ofReal (h a ha)
      · have h0 : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [h0]
    have hnt : (μ.bind κ).toOuterMeasure S ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ S)
    rw [← ENNReal.toReal_ofReal hb]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hnt).mpr hge
  · linarith [show 0 ≤ ((μ.bind κ).toOuterMeasure S).toReal from ENNReal.toReal_nonneg]

/-- Splitting a `PMF.bind` event probability across a good prefix set `G` and its complement:
`Pr[S] ≤ Pr[Gᶜ] + sup_{a ∈ G} Pr_{κ a}[S]`. -/
theorem pmf_bind_prob_le_split {α β : Type*} (μ : PMF α) (κ : α → PMF β)
    (G : Set α) (S : Set β) {b : ℝ} (hb : 0 ≤ b)
    (hG : ∀ a ∈ μ.support, a ∈ G → ((κ a).toOuterMeasure S).toReal ≤ b) :
    ((μ.bind κ).toOuterMeasure S).toReal ≤ (μ.toOuterMeasure Gᶜ).toReal + b := by
  classical
  have hle : (μ.bind κ).toOuterMeasure S ≤ μ.toOuterMeasure Gᶜ + ENNReal.ofReal b := by
    have hb_ts : ENNReal.ofReal b = ∑' a : α, μ a * ENNReal.ofReal b := by
      rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, hb_ts, ← tsum_add]
    refine CompleteLattice.summable.tsum_le_tsum (fun a ↦ ?_) CompleteLattice.summable
    by_cases hsupp : a ∈ μ.support
    · by_cases ha : a ∈ G
      · simp only [Set.indicator_apply, Set.mem_compl_iff, ha, not_true_eq_false, ↓reduceIte,
          zero_add]
        refine mul_le_mul_right ?_ (μ a)
        have hnt : (κ a).toOuterMeasure S ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ S)
        rw [← ENNReal.ofReal_toReal hnt]
        exact ENNReal.ofReal_le_ofReal (hG a hsupp ha)
      · simp only [Set.indicator_apply, Set.mem_compl_iff, ha, not_false_eq_true, ↓reduceIte]
        calc
          μ a * (κ a).toOuterMeasure S ≤ μ a * 1 :=
            mul_le_mul_right (pmf_outerMeasure_le_one _ S) (μ a)
          _ = μ a := mul_one _
          _ ≤ μ a + μ a * ENNReal.ofReal b := le_self_add
    · have h0 : μ a = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [h0]
  have hnt1 : (μ.bind κ).toOuterMeasure S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ S)
  have hntG : μ.toOuterMeasure Gᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ Gᶜ)
  have hr := (ENNReal.toReal_le_toReal hnt1
    (ENNReal.add_ne_top.mpr ⟨hntG, ENNReal.ofReal_ne_top⟩)).mpr hle
  rwa [ENNReal.toReal_add hntG ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb] at hr

/-- For `[Fintype α]`, `PaperLib.Probability.iidSamples D m` agrees pointwise with
`Cslib.Probability.PMF.pi (fun _ : Fin m ↦ D)`. -/
private lemma iidSamples_eq_cslib_pi {α : Type*} [Finite α] (D : PMF α) (m : ℕ) :
    have _ : Fintype α := Fintype.ofFinite α
    iidSamples D m = Cslib.Probability.PMF.pi (fun _ : Fin m ↦ D) := by
  let _ : Fintype α := Fintype.ofFinite α
  intro _
  have hprod : ∀ k : ℕ, ∀ v : Fin k → α, iidSamples D k v = ∏ i : Fin k, D (v i) := by
    intro k
    induction k with
    | zero =>
      intro v
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      subst hv
      simp
    | succ k ih =>
      intro v
      rw [iidSamples_succ, PMF.bind_apply, tsum_fintype (L := .unconditional _)]
      have hsnoc : Fin.snoc (Fin.init v) (v (Fin.last k)) = v := Fin.snoc_init_self v
      rw [sum_eq_single (Fin.init v)]
      · rw [ih, PMF.map_apply, tsum_fintype (L := .unconditional _),
          sum_eq_single (v (Fin.last k))]
        · simp [hsnoc, Fin.prod_univ_castSucc, Fin.init]
        · intro a _ ha
          have hne : v ≠ Fin.snoc (Fin.init v) a := by
            intro heq
            have := congrFun heq (Fin.last k)
            simp at this
            exact ha this.symm
          simp [hne]
        · intro hmem; exact absurd (mem_univ _) hmem
      · intro h _ hh
        have h0 : (D.map (Fin.snoc h)) v = 0 := by
          rw [PMF.map_apply, tsum_fintype (L := .unconditional _)]
          refine sum_eq_zero fun a _ ↦ ?_
          have hne : v ≠ Fin.snoc h a := by
            intro heq
            apply hh
            funext i
            have := congrFun heq i.castSucc
            simpa [Fin.init] using this.symm
          simp [hne]
        simp [h0]
      · intro hmem; exact absurd (mem_univ _) hmem
  ext v
  rw [hprod m v, ← Cslib.Probability.PMF.iid_eq_pi D m, Cslib.Probability.PMF.iid_apply]

/-- Two-sided Hoeffding inequality for empirical means of `[0, 1]`-valued functions under
`iidSamples D m`, obtained directly from `CslibFrontier.Probability.Concentration`. -/
theorem iidSamples_hoeffding_abs_gt {α : Type*} [Fintype α] (D : PMF α) (f : α → ℝ)
    (hf : ∀ x : α, f x ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ : ℝ := ∑ x : α, (D x).toReal * f x
    ((iidSamples D m).toOuterMeasure
      {ω : Fin m → α | τ < |(∑ j : Fin m, f (ω j)) / (m : ℝ) - μ|}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * τ ^ 2) := by
  intro μ
  rw [iidSamples_eq_cslib_pi]
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : {ω : Fin m → α | τ < |(∑ j : Fin m, f (ω j)) / (m : ℝ) - μ|} ⊆
      {ω : Fin m → α | (Fintype.card (Fin m) : ℝ) * τ ≤
        |(∑ j : Fin m, f (ω j)) - ∑ _j : Fin m, ∑ x : α, (D x).toReal * f x|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] at hω ⊢
    have hdiff : (∑ j : Fin m, f (ω j)) - (m : ℝ) * μ =
        ((∑ j : Fin m, f (ω j)) / (m : ℝ) - μ) * (m : ℝ) := by
      field_simp
    rw [hdiff, abs_mul, abs_of_pos hm_r]
    nlinarith
  have hbound := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge (fun _ : Fin m ↦ D)
    (fun _ x ↦ f x) zero_le_one (fun _ x _ ↦ hf x)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card (Fin m))) hτ)
  refine (pmf_prob_mono _ hsub).trans (hbound.trans (le_of_eq ?_))
  simp only [Fintype.card_fin, one_pow, mul_one]
  congr 2
  have hmne : (m : ℝ) ≠ 0 := hm_r.ne'
  field_simp

/-- One-sided upper Hoeffding inequality for empirical means of `[0, 1]`-valued functions under
`iidSamples D m`, obtained directly from `CslibFrontier.Probability.Concentration`. -/
theorem iidSamples_hoeffding_gt {α : Type*} [Fintype α] (D : PMF α) (f : α → ℝ)
    (hf : ∀ x : α, f x ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m) {μ_ub τ : ℝ}
    (hμ : ∑ x : α, (D x).toReal * f x ≤ μ_ub) (hτ : 0 ≤ τ) :
    ((iidSamples D m).toOuterMeasure
      {ω : Fin m → α | μ_ub + τ < (∑ j : Fin m, f (ω j)) / (m : ℝ)}).toReal ≤
      Real.exp (-2 * (m : ℝ) * τ ^ 2) := by
  rw [iidSamples_eq_cslib_pi]
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub : {ω : Fin m → α | μ_ub + τ < (∑ j : Fin m, f (ω j)) / (m : ℝ)} ⊆
      {ω : Fin m → α | (∑ _j : Fin m, ∑ x : α, (D x).toReal * f x) + (m : ℝ) * τ ≤
        ∑ j : Fin m, f (ω j)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hω ⊢
    rw [lt_div_iff₀ hm_r] at hω
    nlinarith
  have hbound := Cslib.Probability.PMF.pi_sum_ge_mean_add (fun _ : Fin m ↦ D)
    (fun _ x ↦ f x) zero_le_one (fun _ x _ ↦ hf x) (mul_nonneg hm_r.le hτ)
  refine (pmf_prob_mono _ hsub).trans (hbound.trans (le_of_eq ?_))
  simp only [Fintype.card_fin, one_pow, mul_one]
  congr 1
  have hmne : (m : ℝ) ≠ 0 := hm_r.ne'
  field_simp

/-! ### Fixed-length binary message encoding -/

/-- Encode a natural number `x` in little-endian binary using exactly `len` bits. -/
def encodeNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | len + 1, x => decide (x % 2 = 1) :: encodeNat len (x / 2)

/-- Decode a little-endian binary bit list into a natural number. -/
def decodeNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNat bs

@[simp]
theorem length_encodeNat (len x : ℕ) : (encodeNat len x).length = len := by
  induction len generalizing x with
  | zero => rfl
  | succ len ih => simp [encodeNat, ih]

/-- `decodeNat` is a left inverse to `encodeNat len` for all `x < 2 ^ len`. -/
@[simp]
theorem decodeNat_encodeNat {len x : ℕ} (hx : x < 2 ^ len) :
    decodeNat (encodeNat len x) = x := by
  induction len generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx; rfl
  | succ len ih =>
    simp only [encodeNat, decodeNat]
    have hlt : x / 2 < 2 ^ len := by
      rw [pow_succ] at hx; omega
    rw [ih hlt]
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega

/-- Fixed-length binary encoding of `i : Fin M` using `Nat.clog 2 M` bits. -/
@[expose]
def encodeFin {M : ℕ} (i : Fin M) : List Bool :=
  encodeNat (Nat.clog 2 M) i.1

/-- Decode a bit string of length `Nat.clog 2 M` into `Option (Fin M)`. -/
@[expose]
def decodeFin (M : ℕ) (bs : List Bool) : Option (Fin M) :=
  if bs.length = Nat.clog 2 M then
    let v := decodeNat bs
    if hv : v < M then some ⟨v, hv⟩ else none
  else none

@[simp]
theorem length_encodeFin {M : ℕ} (i : Fin M) : (encodeFin i).length = Nat.clog 2 M :=
  length_encodeNat _ _

@[simp]
theorem decodeFin_encodeFin {M : ℕ} (i : Fin M) : decodeFin M (encodeFin i) = some i := by
  have hle : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog Nat.one_lt_two M
  have hlt : i.1 < 2 ^ Nat.clog 2 M := lt_of_lt_of_le i.2 hle
  simp [decodeFin, encodeFin, decodeNat_encodeNat hlt, i.2]

/-- Concatenate `m` fixed-length `ℓ`-bit encodings of a vector `v : Fin m → α`. -/
def encodeVec {α : Type*} (enc : α → List Bool) : ∀ {m : ℕ}, (Fin m → α) → List Bool
  | 0, _ => []
  | _ + 1, v => enc (v 0) ++ encodeVec enc (fun i ↦ v i.succ)

/-- Decode a concatenated `m`-tuple of `ℓ`-bit blocks using a block decoder `dec`. -/
def decodeVec {α : Type*} (ℓ : ℕ) (dec : List Bool → Option α) :
    ∀ m : ℕ, List Bool → Option (Fin m → α)
  | 0, [] => some Fin.elim0
  | 0, _ :: _ => none
  | m + 1, bs =>
    if bs.length = (m + 1) * ℓ then
      match dec (bs.take ℓ), decodeVec ℓ dec m (bs.drop ℓ) with
      | some a, some tail => some (Fin.cons a tail)
      | _, _ => none
    else none

/-- Encoding an `m`-tuple of `ℓ`-bit blocks produces exactly `m * ℓ` bits. -/
theorem length_encodeVec {α : Type*} {enc : α → List Bool} {ℓ : ℕ}
    (hlen : ∀ a, (enc a).length = ℓ) :
    ∀ {m : ℕ} (v : Fin m → α), (encodeVec enc v).length = m * ℓ
  | 0, _ => by simp [encodeVec]
  | m + 1, v => by
    simp only [encodeVec, List.length_append, hlen, length_encodeVec hlen]
    ring

/-- Round-trip property of `encodeVec` and `decodeVec`. -/
theorem decodeVec_encodeVec {α : Type*} {enc : α → List Bool} {dec : List Bool → Option α}
    {ℓ : ℕ} (hlen : ∀ a, (enc a).length = ℓ) (hdec : ∀ a, dec (enc a) = some a) :
    ∀ {m : ℕ} (v : Fin m → α), decodeVec ℓ dec m (encodeVec enc v) = some v
  | 0, v => by
    simp only [encodeVec, decodeVec]
    congr 1; exact Subsingleton.elim _ _
  | m + 1, v => by
    have hl : (enc (v 0) ++ encodeVec enc (fun i ↦ v i.succ)).length = (m + 1) * ℓ :=
      length_encodeVec hlen v
    rw [encodeVec, decodeVec, ite_eq_left_iff.mpr fun h ↦ absurd hl h]
    have htake : List.take ℓ (enc (v 0) ++ encodeVec enc (fun i ↦ v i.succ)) = enc (v 0) := by
      simp [List.take_append_of_le_length (hlen (v 0)).ge, hlen (v 0)]
    have hdrop : List.drop ℓ (enc (v 0) ++ encodeVec enc (fun i ↦ v i.succ)) =
        encodeVec enc (fun i ↦ v i.succ) := by
      simp [List.drop_append_of_le_length (hlen (v 0)).ge, hlen (v 0)]
    rw [htake, hdrop, hdec (v 0), decodeVec_encodeVec hlen hdec]
    dsimp only
    exact congrArg some (Fin.cons_self_tail v)

/-! ### Section 2.1: Hamming weights, property distances, and `t`-independent functions -/

/-- Absolute Hamming weight `‖x‖₁ = |{i ∈ [n] : x_i = 1}|` of a bit string `x : Fin n → Bool`
(`prelims.tex:8`). -/
@[expose]
def absHammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #(univ.filter fun i : Fin n ↦ x i = true)

/-- Relative Hamming weight `wt(x) = ‖x‖₁ / n` of a bit string `x : Fin n → Bool`
(`prelims.tex:10`). -/
@[expose]
noncomputable def relHammingWeight {n : ℕ} (x : Fin n → Bool) : ℝ :=
  (absHammingWeight x : ℝ) / (n : ℝ)

/-- Relative Hamming distance `Δ(x, y) = (1 / n) |{i ∈ [n] : x_i ≠ y_i}|` between two length-`n`
bit strings, built on Mathlib's `hammingDist` (`prelims.tex:4`). -/
@[expose]
noncomputable def relHammingDist {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  (hammingDist x y : ℝ) / (n : ℝ)

/-- Distance `Δ(x, Π_n) = inf_{y ∈ Π_n} Δ(x, y)` from a bit string `x` to a property
`Π_n ⊆ {0, 1}^n` (`prelims.tex:4`). -/
@[expose]
noncomputable def stringPropDist {n : ℕ} (x : Fin n → Bool) (prop : Set (Fin n → Bool)) : ℝ :=
  sInf (relHammingDist x '' prop)

/-- Total variation distance `TV(D, D') = (1 / 2) ∑_x |D(x) - D'(x)|` between two `PMF`s on a
finite domain, invoking upstream `Cslib.Probability.PMF.instMetricSpace` (`prelims.tex:4`). -/
noncomputable abbrev tvDistPMF {α : Type*} [Fintype α] (D D' : PMF α) : ℝ :=
  @Dist.dist (PMF α) Cslib.Probability.PMF.instMetricSpace.toDist D D'

/-- Distance `Δ(D, Π_n) = inf_{D' ∈ Π_n} TV(D, D')` from a finite distribution `D` to a
distribution property `Π_n` under total variation distance (`prelims.tex:4`). -/
@[expose]
noncomputable def distPropDist {α : Type*} [Fintype α] (D : PMF α) (prop : Set (PMF α)) : ℝ :=
  sInf (tvDistPMF D '' prop)

/-- The exact Hamming-weight property `HW_n(k) = {x ∈ {0, 1}^n : ‖x‖₁ = k}` for integer weight `k`
(`hamming_weight.tex:276`). -/
@[expose]
def hammingWeightSet (n k : ℕ) : Set (Fin n → Bool) :=
  {x | absHammingWeight x = k}

/-- Problem-specific tolerant Hamming-weight distance `Δ_HW(x, ρ) = |wt(x) - ρ|` for a claimed
relative weight `ρ` (`ρ = σ / n` for integer claim `σ`). -/
@[expose]
noncomputable def hwDist {n : ℕ} (x : Fin n → Bool) (ρ : ℝ) : ℝ :=
  |relHammingWeight x - ρ|

/-- Relative Hamming weight lies in `[0, 1]` for every `n ≥ 1`. -/
theorem relHammingWeight_mem_Icc {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    relHammingWeight x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn_r.le, (div_le_one hn_r).mpr ?_⟩
  exact_mod_cast (card_filter_le univ (fun i : Fin n ↦ x i = true)).trans (by simp)

/-- Relative Hamming weight as an average of `{0, 1}` indicators. -/
theorem relHammingWeight_eq_sum_div {n : ℕ} (x : Fin n → Bool) :
    relHammingWeight x = (∑ i : Fin n, if x i = true then (1 : ℝ) else 0) / (n : ℝ) := by
  simp [relHammingWeight, absHammingWeight, sum_boole]

/-- For every `0 < n` and integer claim `k ≤ n`, the relative Hamming distance from `x` to the
level set `hammingWeightSet n k` equals `|wt(x) - k / n|`. -/
theorem stringPropDist_hammingWeightSet {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (x : Fin n → Bool) :
    stringPropDist x (hammingWeightSet n k) = hwDist x ((k : ℝ) / (n : ℝ)) := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Step 1: Lower bound `|‖x‖₁ - k| ≤ hammingDist x y` for every `y` of weight `k`.
  have hlb : ∀ y ∈ hammingWeightSet n k,
      hwDist x ((k : ℝ) / (n : ℝ)) ≤ relHammingDist x y := by
    intro y hy
    rw [hammingWeightSet, Set.mem_ofPred_eq] at hy
    unfold hwDist relHammingWeight relHammingDist
    rw [← sub_div, abs_div, abs_of_pos hn_r]
    refine div_le_div_of_nonneg_right ?_ hn_r.le
    rw [← hy]
    have h1 : absHammingWeight x ≤ absHammingWeight y + hammingDist x y := by
      unfold absHammingWeight hammingDist
      calc
        #(univ.filter fun i : Fin n ↦ x i = true)
          ≤ #((univ.filter fun i : Fin n ↦ y i = true) ∪
              (univ.filter fun i : Fin n ↦ x i ≠ y i)) := by
            refine card_le_card fun i hi ↦ ?_
            rw [mem_filter] at hi
            rw [mem_union, mem_filter, mem_filter]
            by_cases hyi : y i = true
            · exact Or.inl ⟨mem_univ i, hyi⟩
            · exact Or.inr ⟨mem_univ i, by rw [hi.2]; exact fun h ↦ hyi h.symm⟩
        _ ≤ #(univ.filter fun i : Fin n ↦ y i = true) +
              #(univ.filter fun i : Fin n ↦ x i ≠ y i) := card_union_le _ _
    have h2 : absHammingWeight y ≤ absHammingWeight x + hammingDist x y := by
      unfold absHammingWeight hammingDist
      calc
        #(univ.filter fun i : Fin n ↦ y i = true)
          ≤ #((univ.filter fun i : Fin n ↦ x i = true) ∪
              (univ.filter fun i : Fin n ↦ x i ≠ y i)) := by
            refine card_le_card fun i hi ↦ ?_
            rw [mem_filter] at hi
            rw [mem_union, mem_filter, mem_filter]
            by_cases hxi : x i = true
            · exact Or.inl ⟨mem_univ i, hxi⟩
            · exact Or.inr ⟨mem_univ i, by rw [hi.2]; exact hxi⟩
        _ ≤ #(univ.filter fun i : Fin n ↦ x i = true) +
              #(univ.filter fun i : Fin n ↦ x i ≠ y i) := card_union_le _ _
    have h1r : (absHammingWeight x : ℝ) ≤ (absHammingWeight y : ℝ) + (hammingDist x y : ℝ) := by
      exact_mod_cast h1
    have h2r : (absHammingWeight y : ℝ) ≤ (absHammingWeight x : ℝ) + (hammingDist x y : ℝ) := by
      exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 2: Construct `y ∈ hammingWeightSet n k` attaining `hammingDist x y = |‖x‖₁ - k|`.
  have hattain : ∃ y ∈ hammingWeightSet n k,
      relHammingDist x y = hwDist x ((k : ℝ) / (n : ℝ)) := by
    let ones : Finset (Fin n) := univ.filter fun i ↦ x i = true
    let zeros : Finset (Fin n) := univ.filter fun i ↦ x i = false
    have hones : #ones = absHammingWeight x := rfl
    have hzeros : #zeros = n - absHammingWeight x := by
      have hpart : #ones + #zeros = n := by
        have := sum_filter_add_sum_filter_not (univ : Finset (Fin n)) (fun i ↦ x i = true)
          (fun _ ↦ (1 : ℕ))
        have hnot : (univ.filter fun i : Fin n ↦ ¬x i = true) = zeros := by
          ext i; cases x i <;> simp [zeros]
        rw [hnot] at this
        simpa [ones] using this
      omega
    rcases le_or_gt (absHammingWeight x) k with hle | hgt
    · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (s := zeros)
        (n := k - absHammingWeight x) (by omega)
      let y : Fin n → Bool := fun i ↦ x i || decide (i ∈ S)
      have hdisj : Disjoint ones S := by
        rw [disjoint_left]
        intro i hi1 hiS
        have hi0 := hSsub hiS
        simp only [ones, zeros, mem_filter] at hi1 hi0
        rw [hi1.2] at hi0; cases hi0.2
      have hy_wt : absHammingWeight y = k := by
        have hfilt : (univ.filter fun i : Fin n ↦ y i = true) = ones ∪ S := by
          ext i; simp [y, ones]
        rw [absHammingWeight, hfilt, card_union_of_disjoint hdisj, hones, hScard]
        omega
      have hy_dist : hammingDist x y = k - absHammingWeight x := by
        have hfilt : (univ.filter fun i : Fin n ↦ x i ≠ y i) = S := by
          ext i
          simp only [mem_filter, mem_univ, true_and, y]
          by_cases hiS : i ∈ S
          · have hi0 : x i = false := (mem_filter.mp (hSsub hiS)).2
            simp [hiS, hi0]
          · simp [hiS]
        rw [hammingDist, hfilt, hScard]
      refine ⟨y, hy_wt, ?_⟩
      unfold relHammingDist hwDist relHammingWeight
      rw [hy_dist, ← sub_div, abs_div, abs_of_pos hn_r]
      congr 1
      have hle_r : (absHammingWeight x : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
      rw [Nat.cast_sub hle, abs_of_nonpos (by linarith)]
      ring
    · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (s := ones)
        (n := absHammingWeight x - k) (by omega)
      let y : Fin n → Bool := fun i ↦ x i && !decide (i ∈ S)
      have hy_wt : absHammingWeight y = k := by
        have hfilt : (univ.filter fun i : Fin n ↦ y i = true) = ones \ S := by
          ext i; simp [y, ones]
        rw [absHammingWeight, hfilt, card_sdiff, inter_eq_left.mpr hSsub, hScard, hones]
        omega
      have hy_dist : hammingDist x y = absHammingWeight x - k := by
        have hfilt : (univ.filter fun i : Fin n ↦ x i ≠ y i) = S := by
          ext i
          simp only [mem_filter, mem_univ, true_and, y]
          by_cases hiS : i ∈ S
          · have hi1 : x i = true := (mem_filter.mp (hSsub hiS)).2
            simp [hiS, hi1]
          · simp [hiS]
        rw [hammingDist, hfilt, hScard]
      refine ⟨y, hy_wt, ?_⟩
      unfold relHammingDist hwDist relHammingWeight
      rw [hy_dist, ← sub_div, abs_div, abs_of_pos hn_r]
      congr 1
      have hgt_r : (k : ℝ) ≤ (absHammingWeight x : ℝ) := Nat.cast_le.mpr hgt.le
      rw [Nat.cast_sub hgt.le, abs_of_nonneg (by linarith)]
  obtain ⟨y₀, hy₀, hdy₀⟩ := hattain
  apply le_antisymm
  · rw [← hdy₀]
    exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact div_nonneg (Nat.cast_nonneg _) hn_r.le⟩
      ⟨y₀, hy₀, rfl⟩
  · exact le_csInf ⟨_, y₀, hy₀, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hlb y hy)

/-- Distance of the all-zeros string `0^n` to `HW_n(k)` equals `k / n`
(`hamming_weight.tex:418`). -/
theorem stringPropDist_zero_hammingWeightSet {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    stringPropDist (fun _ : Fin n ↦ false) (hammingWeightSet n k) = (k : ℝ) / (n : ℝ) := by
  rw [stringPropDist_hammingWeightSet hn hk]
  have h0 : relHammingWeight (fun _ : Fin n ↦ false) = 0 := by
    simp [relHammingWeight, absHammingWeight]
  rw [hwDist, h0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

/-- Distance of the all-ones string `1^n` to `HW_n(k)` equals `1 - k / n`
(`hamming_weight.tex:431`). -/
theorem stringPropDist_one_hammingWeightSet {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    stringPropDist (fun _ : Fin n ↦ true) (hammingWeightSet n k) = 1 - (k : ℝ) / (n : ℝ) := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [stringPropDist_hammingWeightSet hn hk]
  have h1 : relHammingWeight (fun _ : Fin n ↦ true) = 1 := by
    simp [relHammingWeight, absHammingWeight, div_self hn_r.ne']
  have hkn : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_r).mpr (Nat.cast_le.mpr hk)
  rw [hwDist, h1, abs_of_nonneg (by linarith)]

/-- Pushforward distribution `D_f = D.map f` of `D` under `f : α → β` (`prelims.tex:12`). -/
@[expose]
noncomputable def pushforwardDist {α β : Type*} (D : PMF α) (f : α → β) : PMF β :=
  D.map f

/-- The `D`-weighted Hamming weight `wt_D(f) := Pr_{X ~ D}[f(X) = 1]` of a Boolean evaluation
function `f : α → Bool` (`prelims.tex:14`, `unified-4-5.tex:3-7`). -/
@[expose]
noncomputable def weightedHammingWeight {α : Type*} (D : PMF α) (f : α → Bool) : ℝ :=
  (D.toOuterMeasure {x | f x = true}).toReal

/-- Problem-specific distance `Δ_dwHW((D, f), σ) := |wt_D(f) - σ|` for distributional weighted
Hamming-weight verification (Remark `\label{rem:whw-distance}`, `unified-4-5.tex:15-17`). -/
@[expose]
noncomputable def dwHWDist {α : Type*} (D : PMF α) (f : α → Bool) (σ : ℝ) : ℝ :=
  |weightedHammingWeight D f - σ|

/-- `wt_D(f)` lies in `[0, 1]`. -/
theorem weightedHammingWeight_mem_Icc {α : Type*} (D : PMF α) (f : α → Bool) :
    weightedHammingWeight D f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one D _))
    ENNReal.one_ne_top).mpr (pmf_outerMeasure_le_one D _)

/-- `wt_D(f) = E_{X ~ D}[f(X)] = E_{Y ~ D_f}[Y]` (`prelims.tex:14`). -/
theorem weightedHammingWeight_eq_expect {α : Type*} [Fintype α] (D : PMF α) (f : α → Bool) :
    weightedHammingWeight D f = ∑ x : α, (D x).toReal * (if f x = true then (1 : ℝ) else 0) := by
  rw [weightedHammingWeight, pmf_prob_eq_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : f x = true <;> simp [hx]

/-- `wt_D(f) = D_f(true)` (`prelims.tex:14`). -/
theorem weightedHammingWeight_eq_pushforward {α : Type*} [Finite α] (D : PMF α) (f : α → Bool) :
    weightedHammingWeight D f = ((pushforwardDist D f) true).toReal := by
  cases nonempty_fintype α
  classical
  rw [weightedHammingWeight_eq_expect, pushforwardDist, PMF.map_apply,
    tsum_fintype (L := .unconditional _)]
  rw [ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp [D.apply_ne_top x]]
  exact sum_congr rfl fun x _ ↦ by cases f x <;> simp

/-- Under the uniform distribution on `Fin n` (`n ≥ 1`), `wt_D(f) = wt(f)` (`unified-4-5.tex:9`). -/
theorem weightedHammingWeight_uniform {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    weightedHammingWeight (Cslib.Probability.PMF.uniformOfFintype (Fin n)) f =
      relHammingWeight f := by
  intro _
  rw [weightedHammingWeight_eq_expect, relHammingWeight_eq_sum_div]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_mul_eq_div]
  rw [← sum_div]

/-- Bernoulli distribution `Ber(σ)` on `Bool` assigning probability `σ` to `true` and `1 - σ` to
`false` (`σ ∈ [0, 1]`). -/
@[expose]
noncomputable def bernoulliPMF (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal σ else ENNReal.ofReal (1 - σ), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal σ else ENNReal.ofReal (1 - σ)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hσ0 (by linarith)]
      simp
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Remark `\label{rem:whw-distance}` (`unified-4-5.tex:11-18`): `Δ_dwHW((D, f), σ)` equals the
total variation distance between the pushforward distribution `D_f` and `Ber(σ)`. -/
theorem dwHWDist_eq_tvDist_bernoulli {α : Type*} [Finite α] (D : PMF α) (f : α → Bool)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    dwHWDist D f σ = tvDistPMF (pushforwardDist D f) (bernoulliPMF σ hσ0 hσ1) := by
  have hbt : (bernoulliPMF σ hσ0 hσ1 true).toReal = σ :=
    ENNReal.toReal_ofReal hσ0
  have hbf : (bernoulliPMF σ hσ0 hσ1 false).toReal = 1 - σ :=
    ENNReal.toReal_ofReal (by linarith)
  have hDf : ((pushforwardDist D f) false).toReal = 1 - ((pushforwardDist D f) true).toReal := by
    have h := pmf_sum_toReal (pushforwardDist D f)
    simp only [Fintype.sum_bool] at h
    linarith
  rw [tvDistPMF, Cslib.Probability.PMF.dist_eq, Fintype.sum_bool, dwHWDist,
    weightedHammingWeight_eq_pushforward, hDf, hbt, hbf]
  have habs : |1 - ((pushforwardDist D f) true).toReal - (1 - σ)| =
      |((pushforwardDist D f) true).toReal - σ| := by
    rw [← abs_neg]; congr 1; ring
  rw [habs]; ring

/-- **Definition 2.1** (`\label{def:t-independent}`, `prelims.tex:31-34`): for `t ≤ n`, a random
function `h : Fin m → Fin n` (distributed according to `μ : PMF (Fin m → Fin n)`) is
`t`-independent if `Pr[h(a₁) = α₁ ∧ ... ∧ h(a_t) = α_t] = 1 / n^t` for all distinct
`a₁, ..., a_t ∈ Fin m` and all `α₁, ..., α_t ∈ Fin n`. -/
@[expose]
def IsTIndependent {m n : ℕ} (t : ℕ) (μ : PMF (Fin m → Fin n)) : Prop :=
  t ≤ n ∧ IsTIndependentPMF t μ

/-- Characterization of `IsTIndependent`. -/
theorem isTIndependent_iff {m n : ℕ} (t : ℕ) (μ : PMF (Fin m → Fin n)) :
    IsTIndependent t μ ↔
      t ≤ n ∧ ∀ (a : Fin t ↪ Fin m) (α : Fin t → Fin n),
        (μ.toOuterMeasure {h | ∀ r : Fin t, h (a r) = α r}).toReal = (1 / (n : ℝ)) ^ t := by
  simp [IsTIndependent, isTIndependentPMF_iff]

/-- Bridge from upstream `Cslib.Probability.IsKWiseIndependentHash t h` to
`PaperLib.Probability.IsTIndependentPMF t ((Cslib.Probability.PMF.uniformOfFintype ι).map h)`. -/
theorem isTIndependentPMF_of_cslib {ι α β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {t : ℕ} {h : ι → α → β} (hh : Cslib.Probability.IsKWiseIndependentHash t h) :
    let _ : Nonempty ι := hh.nonempty
    IsTIndependentPMF t ((Cslib.Probability.PMF.uniformOfFintype ι).map h) := by
  classical
  let _ : Nonempty ι := hh.nonempty
  rw [isTIndependentPMF_iff]
  intro a b
  let T : Finset α := univ.image a
  have hT_card : #T = t := by
    rw [card_image_of_injective _ a.injective, card_univ, Fintype.card_fin]
  let y : T → β := fun x ↦
    have hex : ∃ r : Fin t, a r = x.1 := by
      obtain ⟨r, _, hr⟩ := mem_image.mp x.2; exact ⟨r, hr⟩
    b (Classical.choose hex)
  have hy : ∀ r : Fin t, y ⟨a r, mem_image_of_mem a (mem_univ r)⟩ = b r := by
    intro r
    have hex : ∃ r' : Fin t, a r' = a r := by
      obtain ⟨r', _, hr'⟩ := mem_image.mp (mem_image_of_mem a (mem_univ r)); exact ⟨r', hr'⟩
    exact congrArg b (a.injective (Classical.choose_spec hex))
  have hset : ∀ i : ι, (∀ r : Fin t, h i (a r) = b r) ↔ T.restrict (h i) = y := by
    intro i
    constructor
    · intro hall
      funext ⟨x, hx⟩
      obtain ⟨r, _, rfl⟩ := mem_image.mp hx
      simpa [Finset.restrict, hy r] using hall r
    · intro hrest r
      have := congrFun hrest ⟨a r, mem_image_of_mem a (mem_univ r)⟩
      simpa [Finset.restrict, hy r] using this
  have hdens := hh.dens_filter_restrict_eq hT_card.le y
  have hmap : (((Cslib.Probability.PMF.uniformOfFintype ι).map h).toOuterMeasure
      {g | ∀ r : Fin t, g (a r) = b r}).toReal =
      (#(univ.filter fun i : ι ↦ T.restrict (h i) = y) : ℝ) / (Fintype.card ι : ℝ) := by
    rw [PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Set.mem_preimage, Set.mem_ofPred_eq, hset, inv_mul_eq_div]
    rw [← sum_div, sum_boole]
  rw [hmap]
  have hq : ((#(univ.filter fun i : ι ↦ T.restrict (h i) = y) : ℚ≥0) / (Fintype.card ι : ℚ≥0)) =
      ((Fintype.card β : ℚ≥0) ^ t)⁻¹ := by
    rw [← hT_card]
    simpa [Finset.dens] using hdens
  have hr := congrArg (fun q : ℚ≥0 ↦ (q : ℝ)) hq
  simpa [one_div, inv_pow] using hr

/-- Explicit `𝔽_{2^s}` affine pairwise-independent random-tape family
`h(α, β)(j) = π(α · x_j + β)` producing `m` uniform pairwise-independent tapes in `Fin R → Bool`
from a `2s`-bit uniform seed with `s = max 1 (max R (Nat.clog 2 m))`
(`corrupted_queries.tex:448-458`). -/
theorem exists_gf2_pairwiseIndependent_tapes (R m : ℕ) :
    let s := max 1 (max R (Nat.clog 2 m))
    ∃ eval : Fin (2 ^ (2 * s)) → Fin m → (Fin R → Bool),
      let _ : Nonempty (Fin (2 ^ (2 * s))) := ⟨⟨0, by positivity⟩⟩
      IsTIndependentPMF 1 ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (2 * s)))).map eval) ∧
        IsTIndependentPMF 2
          ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (2 * s)))).map eval) := by
  classical
  intro s
  have hs_pos : 0 < s := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_R : R ≤ s := le_trans (le_max_left R _) (le_max_right 1 _)
  have hs_m : m ≤ 2 ^ s := by
    have hclog : Nat.clog 2 m ≤ s := le_trans (le_max_right R _) (le_max_right 1 _)
    exact (Nat.le_pow_clog Nat.one_lt_two m).trans (Nat.pow_le_pow_right (by norm_num) hclog)
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 s
  let _ : Fintype F := Fintype.ofFinite F
  have hcard_F : Fintype.card F = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 s hs_ne
  have hfinrank : Module.finrank (ZMod 2) F = s := GaloisField.finrank 2 hs_ne
  -- Fix an `𝔽_2`-linear isomorphism `F ≃ₗ[ZMod 2] (Fin s → ZMod 2)` and project to `Fin R → Bool`.
  let bF := Module.finBasis (ZMod 2) F
  let linEquiv : F ≃ₗ[ZMod 2] (Fin s → ZMod 2) :=
    bF.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hfinrank.symm))
  let zmodToBool : ZMod 2 ≃ Bool :=
    { toFun := fun z ↦ z.val == 1
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun z ↦ by fin_cases z <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  let proj : F → (Fin R → Bool) := fun x r ↦ zmodToBool (linEquiv x (Fin.castLE hs_R r))
  -- Every fiber of `proj` has exact size `2 ^ (s - R)`.
  have hproj_fiber : ∀ y : Fin R → Bool,
      #(univ.filter fun x : F ↦ proj x = y) = 2 ^ (s - R) := by
    intro y
    let eTail : (Fin s → ZMod 2) ≃ (Fin R → Bool) × (Fin (s - R) → ZMod 2) :=
      { toFun := fun v ↦
          (fun r ↦ zmodToBool (v (Fin.castLE hs_R r)),
           fun u ↦ v ⟨R + u.1, by omega⟩)
        invFun := fun p i ↦
          if h : i.1 < R then zmodToBool.symm (p.1 ⟨i.1, h⟩)
          else p.2 ⟨i.1 - R, by omega⟩
        left_inv := fun v ↦ by
          funext i
          by_cases h : i.1 < R
          · simp [h, Fin.castLE]
          · have hidx : (⟨R + (i.1 - R), by omega⟩ : Fin s) = i := by ext; dsimp; omega
            simp [h, hidx]
        right_inv := fun ⟨p1, p2⟩ ↦ by
          ext r
          · simp [Fin.castLE]
          · have hnot : ¬(R + r.1 < R) := by omega
            simp [hnot] }
    let eAll : F ≃ (Fin R → Bool) × (Fin (s - R) → ZMod 2) := linEquiv.toEquiv.trans eTail
    calc
      #(univ.filter fun x : F ↦ proj x = y)
        = #(univ.filter fun x : F ↦ (eAll x).1 = y) := rfl
      _ = #(univ : Finset (Fin (s - R) → ZMod 2)) :=
          card_bij (fun x _ ↦ (eAll x).2) (fun _ _ ↦ mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h2 ↦ eAll.injective (Prod.ext
              (by rw [(mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2]) h2))
            (fun u _ ↦ ⟨eAll.symm (y, u), by simp, by simp⟩)
      _ = 2 ^ (s - R) := by simp [ZMod.card]
  -- Pick an injection `pts : Fin m ↪ F` since `m ≤ 2 ^ s = |F|`.
  let equivF : Fin (2 ^ s) ≃ F := (Fintype.equivFinOfCardEq hcard_F).symm
  let pts : Fin m ↪ F := (Fin.castLEOrderEmb hs_m).toEmbedding.trans equivF.toEmbedding
  -- Identify `Fin (2 ^ (2 * s)) ≃ F × F`.
  have hcard_prod : Fintype.card (F × F) = 2 ^ (2 * s) := by
    rw [Fintype.card_prod, hcard_F, ← pow_add, two_mul]
  let seedEquiv : Fin (2 ^ (2 * s)) ≃ F × F := (Fintype.equivFinOfCardEq hcard_prod).symm
  let eval : Fin (2 ^ (2 * s)) → Fin m → (Fin R → Bool) := fun sd j ↦
    proj ((seedEquiv sd).1 * pts j + (seedEquiv sd).2)
  let _ : Nonempty (Fin (2 ^ (2 * s))) := ⟨⟨0, by positivity⟩⟩
  refine ⟨eval, ?_, ?_⟩
  · -- `1`-independence: for fixed `j` and `α`, `β ↦ α * pts j + β` is a bijection on `F`.
    rw [isTIndependentPMF_iff]
    intro a b
    rw [PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Set.mem_preimage,
      Set.mem_ofPred_eq, Fin.forall_fin_one, pow_one, ← mul_sum, sum_boole]
    have hcnt : #(univ.filter fun sd : Fin (2 ^ (2 * s)) ↦ eval sd (a 0) = b 0) =
        2 ^ s * 2 ^ (s - R) := by
      have h1 : #(univ.filter fun sd : Fin (2 ^ (2 * s)) ↦ eval sd (a 0) = b 0) =
          #(univ.filter fun p : F × F ↦ proj (p.1 * pts (a 0) + p.2) = b 0) :=
        card_bij (fun sd _ ↦ seedEquiv sd)
          (fun sd hsd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hsd).2⟩)
          (fun _ _ _ _ h ↦ seedEquiv.injective h)
          (fun p hp ↦ ⟨seedEquiv.symm p,
            mem_filter.mpr ⟨mem_univ _, by simpa [eval] using (mem_filter.mp hp).2⟩, by simp⟩)
      rw [h1]
      have h2 : #(univ.filter fun p : F × F ↦ proj (p.1 * pts (a 0) + p.2) = b 0) =
          ∑ α : F, #(univ.filter fun β : F ↦ proj (α * pts (a 0) + β) = b 0) := by
        rw [← card_sigma]
        refine card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
          (fun p hp ↦ mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩⟩)
          (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
          (fun q hq ↦ ⟨(q.1, q.2), mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp (mem_sigma.mp hq).2).2⟩, rfl⟩)
      rw [h2]
      have h3 : ∀ α : F, #(univ.filter fun β : F ↦ proj (α * pts (a 0) + β) = b 0) =
          2 ^ (s - R) := by
        intro α
        rw [← hproj_fiber (b 0)]
        exact card_bij (fun β _ ↦ α * pts (a 0) + β)
          (fun β hβ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hβ).2⟩)
          (fun _ _ _ _ h ↦ add_left_cancel h)
          (fun z hz ↦ ⟨z - α * pts (a 0),
            mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hz).2⟩, by ring⟩)
      simp [h3, hcard_F]
    rw [hcnt, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ (s - R) * (2 : ℝ) ^ R := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]
    push_cast
    field_simp
  · -- `2`-independence: for `x₁ ≠ x₂`, `(α, β) ↦ (α x₁ + β, α x₂ + β)` is a bijection on `F × F`.
    rw [isTIndependentPMF_iff]
    intro a b
    rw [PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Set.mem_preimage,
      Set.mem_ofPred_eq, Fin.forall_fin_two, ← mul_sum, sum_boole]
    have hx_ne : pts (a 0) ≠ pts (a 1) := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (a.injective (pts.injective h))
    have hsub_ne : pts (a 0) - pts (a 1) ≠ 0 := sub_ne_zero.mpr hx_ne
    let affEquiv : F × F ≃ F × F :=
      { toFun := fun p ↦ (p.1 * pts (a 0) + p.2, p.1 * pts (a 1) + p.2)
        invFun := fun q ↦
          let α := (q.1 - q.2) / (pts (a 0) - pts (a 1))
          (α, q.1 - α * pts (a 0))
        left_inv := fun ⟨α, β⟩ ↦ by
          ext
          · dsimp; field_simp; ring
          · dsimp; field_simp; ring
        right_inv := fun ⟨z₀, z₁⟩ ↦ by
          ext
          · dsimp; ring
          · dsimp; field_simp; ring }
    have hcnt : #(univ.filter fun sd : Fin (2 ^ (2 * s)) ↦
        eval sd (a 0) = b 0 ∧ eval sd (a 1) = b 1) = 2 ^ (s - R) * 2 ^ (s - R) := by
      let totEquiv : Fin (2 ^ (2 * s)) ≃ F × F := seedEquiv.trans affEquiv
      have h1 : #(univ.filter fun sd : Fin (2 ^ (2 * s)) ↦
          eval sd (a 0) = b 0 ∧ eval sd (a 1) = b 1) =
          #(univ.filter fun q : F × F ↦ proj q.1 = b 0 ∧ proj q.2 = b 1) :=
        card_bij (fun sd _ ↦ totEquiv sd)
          (fun sd hsd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hsd).2⟩)
          (fun _ _ _ _ h ↦ totEquiv.injective h)
          (fun q hq ↦ ⟨totEquiv.symm q, mem_filter.mpr ⟨mem_univ _, by
            have htot : totEquiv (totEquiv.symm q) = q := totEquiv.apply_symm_apply q
            change proj (totEquiv (totEquiv.symm q)).1 = b 0 ∧
              proj (totEquiv (totEquiv.symm q)).2 = b 1
            rw [htot]; exact (mem_filter.mp hq).2⟩, by simp⟩)
      rw [h1]
      have hprod_filt : (univ.filter fun q : F × F ↦ proj q.1 = b 0 ∧ proj q.2 = b 1) =
          (univ.filter fun x : F ↦ proj x = b 0) ×ˢ (univ.filter fun x : F ↦ proj x = b 1) := by
        ext ⟨q₀, q₁⟩; simp
      rw [hprod_filt, card_product, hproj_fiber, hproj_fiber]
    rw [hcnt, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (2 * s) =
        (2 : ℝ) ^ (s - R) * (2 : ℝ) ^ (s - R) * ((2 : ℝ) ^ R) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [hpow, one_div, inv_pow]
    push_cast
    field_simp

/-- On any `PMF Bool`, `(μ true).toReal = (μ.toOuterMeasure {true}).toReal`. -/
theorem pmf_bool_true_eq_outerMeasure (μ : PMF Bool) :
    (μ true).toReal = (μ.toOuterMeasure {true}).toReal := by
  rw [pmf_prob_eq_sum, Fintype.sum_bool]
  simp

/-- Default dummy sampling distribution on `PUnit` for pure-query protocols. -/
@[expose]
noncomputable def unitPMF : PMF PUnit :=
  PMF.pure PUnit.unit

@[simp]
theorem unitPMF_map {α : Type*} (f : PUnit → α) :
    unitPMF.map f = PMF.pure (f PUnit.unit) := by
  unfold unitPMF; exact PMF.pure_map f PUnit.unit

@[simp]
theorem unitPMF_bind {α : Type*} (f : PUnit → PMF α) :
    unitPMF.bind f = f PUnit.unit := by
  unfold unitPMF; exact PMF.pure_bind PUnit.unit f

/-- Indicator-sum formula for `absHammingWeight` in `ℕ`. -/
theorem absHammingWeight_eq_sum_nat {n : ℕ} (x : Fin n → Bool) :
    absHammingWeight x = ∑ i : Fin n, if x i = true then 1 else 0 := by
  simp [absHammingWeight, sum_boole]

/-- Indicator-sum formula for `absHammingWeight` in `ℝ`. -/
theorem absHammingWeight_eq_sum_real {n : ℕ} (x : Fin n → Bool) :
    (absHammingWeight x : ℝ) = ∑ i : Fin n, if x i = true then (1 : ℝ) else 0 := by
  simp [absHammingWeight, sum_boole]

@[simp]
theorem absHammingWeight_const_true {n : ℕ} :
    absHammingWeight (fun _ : Fin n ↦ true) = n := by
  simp [absHammingWeight]

@[simp]
theorem absHammingWeight_const_false {n : ℕ} :
    absHammingWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [absHammingWeight]

/-- Prefix-ones bit string `i ↦ decide (i < k)` (`k ≤ n`) has exact Hamming weight `k`. -/
theorem absHammingWeight_decide_lt {n k : ℕ} (hk : k ≤ n) :
    absHammingWeight (fun i : Fin n ↦ decide (i.1 < k)) = k := by
  unfold absHammingWeight
  calc #(univ.filter fun i : Fin n ↦ decide (i.1 < k) = true)
      = #(Finset.range k) :=
        card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ mem_range.mpr (by simpa using (mem_filter.mp hi).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (mem_range.mp hj) hk⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa using mem_range.mp hj⟩, rfl⟩)
    _ = k := card_range k

/-- `absHammingWeight x` from an explicit cardinality equality on the filter of `true` indices. -/
theorem absHammingWeight_eq_of_filter_card {n k : ℕ} {x : Fin n → Bool}
    (h : #(univ.filter fun i : Fin n ↦ x i = true) = k) :
    absHammingWeight x = k :=
  h

/-- `relHammingWeight x` from `absHammingWeight x = k`. -/
theorem relHammingWeight_of_absHammingWeight {n k : ℕ} {x : Fin n → Bool}
    (h : absHammingWeight x = k) :
    relHammingWeight x = (k : ℝ) / (n : ℝ) := by
  unfold relHammingWeight; rw [h]

/-- Scaling law `wt(x) · n = ‖x‖₁` for `n > 0`. -/
theorem relHammingWeight_mul_natCast {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    relHammingWeight x * (n : ℝ) = (absHammingWeight x : ℝ) := by
  have hn_r : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold relHammingWeight; exact div_mul_cancel₀ _ hn_r

/-- Empirical `{0, 1}`-indicator average equals `relHammingWeight`. -/
theorem relHammingWeight_eq_ind_avg {n : ℕ} (x : Fin n → Bool) (ind : Fin n → ℝ)
    (hind : ∀ i : Fin n, ind i = if x i = true then 1 else 0) :
    (∑ i : Fin n, ind i) / (n : ℝ) = relHammingWeight x := by
  rw [relHammingWeight_eq_sum_div]; congr 1; exact sum_congr rfl fun i _ ↦ hind i

/-- Difference between `relHammingWeight x` and `k / n` over a common denominator `n`. -/
theorem relHammingWeight_sub_div {n : ℕ} (x : Fin n → Bool) (r : ℝ) :
    relHammingWeight x - r / (n : ℝ) = ((absHammingWeight x : ℝ) - r) / (n : ℝ) := by
  unfold relHammingWeight; rw [← sub_div]

@[simp]
theorem hwDist_self {n : ℕ} (x : Fin n → Bool) :
    hwDist x (relHammingWeight x) = 0 := by
  simp [hwDist]

/-- Symmetry `Δ_HW(x, ρ) = |ρ - wt(x)|`. -/
theorem hwDist_eq_abs_sub_comm {n : ℕ} (x : Fin n → Bool) (ρ : ℝ) :
    hwDist x ρ = |ρ - relHammingWeight x| := by
  unfold hwDist; exact abs_sub_comm _ _

/-- Upper-bound characterization of `hwDist`. -/
theorem hwDist_le_iff {n : ℕ} (x : Fin n → Bool) (ρ ε : ℝ) :
    hwDist x ρ ≤ ε ↔ |relHammingWeight x - ρ| ≤ ε :=
  Iff.rfl

/-- Strict lower-bound characterization of `hwDist`. -/
theorem lt_hwDist_iff {n : ℕ} (x : Fin n → Bool) (ρ ε : ℝ) :
    ε < hwDist x ρ ↔ ε < |relHammingWeight x - ρ| :=
  Iff.rfl

/-- Non-strict lower-bound characterization of `hwDist`. -/
theorem le_hwDist_iff {n : ℕ} (x : Fin n → Bool) (ρ ε : ℝ) :
    ε ≤ hwDist x ρ ↔ ε ≤ |relHammingWeight x - ρ| :=
  Iff.rfl

/-- `hwDist x (r / n) = |‖x‖₁ - r| / n` for `0 < n`. -/
theorem hwDist_div_natCast {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) (r : ℝ) :
    hwDist x (r / (n : ℝ)) = |(absHammingWeight x : ℝ) - r| / (n : ℝ) := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold hwDist; rw [relHammingWeight_sub_div, abs_div, abs_of_pos hn_r]

/-- Explicit `ℓ₁ / 2` formula for `tvDistPMF`. -/
theorem tvDistPMF_eq_half_sum {α : Type*} [Fintype α] (D D' : PMF α) :
    tvDistPMF D D' = (∑ x : α, |(D x).toReal - (D' x).toReal|) / 2 := by
  rw [tvDistPMF, Cslib.Probability.PMF.dist_eq]

/-- Nonnegativity of `tvDistPMF`. -/
theorem tvDistPMF_nonneg {α : Type*} [Fintype α] (D D' : PMF α) :
    0 ≤ tvDistPMF D D' := by
  rw [tvDistPMF_eq_half_sum]; positivity

/-- `tvDistPMF D D' = 0 ↔ D = D'`. -/
theorem tvDistPMF_eq_zero_iff {α : Type*} [Fintype α] (D D' : PMF α) :
    tvDistPMF D D' = 0 ↔ D = D' :=
  @dist_eq_zero (PMF α) Cslib.Probability.PMF.instMetricSpace D D'

/-- Upper bound `distPropDist D prop ≤ tvDistPMF D Q` for any `Q ∈ prop`. -/
theorem distPropDist_le_of_mem {α : Type*} [Fintype α] (D : PMF α) {prop : Set (PMF α)}
    {Q : PMF α} (hQ : Q ∈ prop) :
    distPropDist D prop ≤ tvDistPMF D Q :=
  csInf_le ⟨0, by rintro _ ⟨R, _, rfl⟩; exact tvDistPMF_nonneg D R⟩ ⟨Q, hQ, rfl⟩

/-- Lower bound `b ≤ distPropDist D prop` when `prop` is nonempty and `b ≤ tvDistPMF D Q` on `prop`.
-/
theorem le_distPropDist_of_forall {α : Type*} [Fintype α] (D : PMF α) {prop : Set (PMF α)}
    {Q₀ : PMF α} (hQ₀ : Q₀ ∈ prop) {b : ℝ} (hb : ∀ Q ∈ prop, b ≤ tvDistPMF D Q) :
    b ≤ distPropDist D prop :=
  le_csInf ⟨tvDistPMF D Q₀, Q₀, hQ₀, rfl⟩ (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ)

/-- Pullback identity `wt_{μ.map G}(f) = wt_μ(f ∘ G)` for `weightedHammingWeight`. -/
theorem weightedHammingWeight_map {α β : Type*} (μ : PMF α) (G : α → β) (f : β → Bool) :
    weightedHammingWeight (μ.map G) f = weightedHammingWeight μ (f ∘ G) := by
  unfold weightedHammingWeight; rw [PMF.toOuterMeasure_map_apply]; rfl

/-- Outer-measure event characterization of `weightedHammingWeight`. -/
theorem weightedHammingWeight_eq_toReal_event {α : Type*} (D : PMF α) (f : α → Bool)
    {S : Set α} (hS : S = {x | f x = true}) :
    weightedHammingWeight D f = (D.toOuterMeasure S).toReal := by
  unfold weightedHammingWeight; rw [hS]

/-- Complement sum law `wt_D(f) + wt_D(¬f) = 1` on any finite type. -/
theorem weightedHammingWeight_add_not {α : Type*} [Finite α] (D : PMF α) (f : α → Bool) :
    weightedHammingWeight D f + weightedHammingWeight D (fun x ↦ !f x) = 1 := by
  unfold weightedHammingWeight
  have hc : {x : α | (!f x) = true} = {x : α | f x = true}ᶜ := by ext x; simp
  rw [hc, pmf_prob_compl]; ring

/-- Zero-distance characterization `dwHWDist D f σ = 0 ↔ weightedHammingWeight D f = σ`. -/
theorem dwHWDist_eq_zero_iff {α : Type*} (D : PMF α) (f : α → Bool) (σ : ℝ) :
    dwHWDist D f σ = 0 ↔ weightedHammingWeight D f = σ := by
  unfold dwHWDist; rw [abs_eq_zero, sub_eq_zero]

/-- Upper-bound characterization of `dwHWDist`. -/
theorem dwHWDist_le_iff {α : Type*} (D : PMF α) (f : α → Bool) (σ ε : ℝ) :
    dwHWDist D f σ ≤ ε ↔ |weightedHammingWeight D f - σ| ≤ ε :=
  Iff.rfl

/-- Strict lower-bound characterization of `dwHWDist`. -/
theorem lt_dwHWDist_iff {α : Type*} (D : PMF α) (f : α → Bool) (σ ε : ℝ) :
    ε < dwHWDist D f σ ↔ ε < |weightedHammingWeight D f - σ| :=
  Iff.rfl

/-- Pullback bridge `dwHWDist D f σ = hwDist y σ` whenever `relHammingWeight y = wt_D(f)`. -/
theorem hwDist_eq_dwHWDist_of_eq {n : ℕ} {α : Type*} {y : Fin n → Bool} {D : PMF α}
    {f : α → Bool} (h : relHammingWeight y = weightedHammingWeight D f) (σ : ℝ) :
    hwDist y σ = dwHWDist D f σ := by
  unfold hwDist dwHWDist; rw [h]

/-- Triangle-inequality transfer for `dwHWDist` across two distributions. -/
theorem dwHWDist_le_add_of_abs_sub_le {α : Type*} {D₁ D₂ : PMF α} {f : α → Bool} {σ ε τ : ℝ}
    (hd : |weightedHammingWeight D₁ f - weightedHammingWeight D₂ f| ≤ τ)
    (hc : dwHWDist D₂ f σ ≤ ε) :
    dwHWDist D₁ f σ ≤ ε + τ := by
  unfold dwHWDist at hc ⊢
  have htri := abs_add_le (weightedHammingWeight D₁ f - weightedHammingWeight D₂ f)
    (weightedHammingWeight D₂ f - σ)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- **Definition 4.3** (`\label{def:gray-box-sampling}`, `unified-4-5.tex:38-48`): a deterministic
generator `G : (Fin R → Bool) → X` is an `R`-bit gray-box (chosen-randomness) sampler for a
distribution `D : PMF X` if evaluating `G` on a uniformly random tape `r ← {0, 1}^R` yields a
sample distributed exactly according to `D`. -/
@[expose]
def IsGrayBoxSampler {X : Type*} (R : ℕ) (D : PMF X) (G : (Fin R → Bool) → X) : Prop :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool)).map G = D

end Papers.arxiv_2609_32007
