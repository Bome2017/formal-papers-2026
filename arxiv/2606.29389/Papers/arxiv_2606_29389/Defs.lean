module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Domunco, Andis Draguns, Philip Torr,
   Isaac Robinson, Christian Schroeder de Witt, "Exploring the Cryptographic Limits of
   Transformer Networks", arXiv:2606.29389, https://arxiv.org/abs/2606.29389. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity.Weight
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Preliminaries: Attention, Saturated Attention, and Layered Threshold Circuits

This module formalizes Section 2 (`sec:background`) and Section 3 (`sec:methodology`) of
Domunco, Draguns, Torr, Robinson, and Schroeder de Witt, *Exploring the Cryptographic Limits of
Transformer Networks* (`arXiv:2606.29389`).

## Main definitions

* `Papers.arxiv_2606_29389.softmaxRow`, `scaledDotProductAttention`, `silu`, `swiglu`:
  scaled dot-product attention (Section 2.1, Eq. 1) and SwiGLU gating.
* `Papers.arxiv_2606_29389.argmaxSet`, `saturatedAttention`:
  saturated attention distributing mass uniformly over maximum scores (Section 2.7).
* `Papers.arxiv_2606_29389.IntThresholdGate`:
  Hajnal et al. (1993) integer-weighted threshold gates (Section 2.2, Eq. 2), with a semantic
  bridge to `Cslib.Circuits.Boolean.WeightedThreshold` and an expressivity equivalence with
  count-based threshold gates `Cslib.threshold` (Section 5.2).
* `Papers.arxiv_2606_29389.ThresholdLayer`, `LayeredThresholdCircuit`:
  strictly layered integer-weighted threshold circuits (Section 3), their composition combinators
  (`append`, `carry`, `replicateParallel`, `rewireInput`), the 2-layer parity circuit `xorCircuit`,
  the bitwise XOR circuit `vecXorCircuit`, and the embedding `toCslibCircuit` into
  `Cslib.Circuits.Circuit`.

## Main results

* `Papers.arxiv_2606_29389.softmaxRow_not_zero_one`:
  standard row-wise softmax over `n ≥ 2` tokens never produces exact `{0, 1}` weights (Section 5.2).
* `Papers.arxiv_2606_29389.sum_saturatedAttention_eq_one`,
  `tendsto_softmaxRow_saturatedAttention`:
  saturated attention is a probability distribution and is the infinite-temperature limit of
  row-wise softmax.
* `Papers.arxiv_2606_29389.IntThresholdGate.eval_eq_countThreshold_literals`:
  every integer-weighted threshold gate is computed by a single count-based threshold gate on
  duplicated positive and negated input literals.
* `Papers.arxiv_2606_29389.LayeredThresholdCircuit.eval_xorCircuit`, `depth_xorCircuit`,
  `width_xorCircuit`:
  exact 2-layer, width-`k` threshold circuit for `k`-ary parity (`Cslib.parity`).
* `Papers.arxiv_2606_29389.LayeredThresholdCircuit.eval_toCslibCircuit`,
  `depth_toCslibCircuit_le`:
  semantic agreement and depth bound of `LayeredThresholdCircuit` in `Cslib.Circuits.Circuit`.
-/

public section

namespace Papers.arxiv_2606_29389

open Cslib Finset

/-! ### 1. Softmax, Scaled Dot-Product Attention, and SwiGLU (Section 2.1) -/

/-- Row-wise softmax over a finite real vector `v : Fin n → ℝ`:
`softmaxRow v i = exp (v i) / ∑ j, exp (v j)`. -/
noncomputable def softmaxRow {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (v i) / ∑ j : Fin n, Real.exp (v j)

/-- The denominator of `softmaxRow` is strictly positive whenever `n ≠ 0`. -/
private theorem sum_exp_pos {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    0 < ∑ j : Fin n, Real.exp (v j) :=
  Finset.sum_pos (fun j _ ↦ Real.exp_pos (v j)) Finset.univ_nonempty

/-- Every entry of `softmaxRow` is strictly positive for `n ≠ 0`. -/
theorem softmaxRow_pos {n : ℕ} [NeZero n] (v : Fin n → ℝ) (i : Fin n) :
    0 < softmaxRow v i :=
  div_pos (Real.exp_pos (v i)) (sum_exp_pos v)

/-- Every entry of `softmaxRow` is nonnegative. -/
theorem softmaxRow_nonneg {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    0 ≤ softmaxRow v i := by
  unfold softmaxRow
  positivity

/-- The entries of `softmaxRow` sum to `1` for every nonempty finite dimension `n ≠ 0`. -/
theorem sum_softmaxRow_eq_one {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ∑ i : Fin n, softmaxRow v i = 1 := by
  unfold softmaxRow
  rw [← Finset.sum_div, div_self (ne_of_gt (sum_exp_pos v))]

/-- For `n ≥ 2`, every entry of `softmaxRow` is strictly less than `1`. -/
theorem softmaxRow_lt_one {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (i : Fin n) :
    softmaxRow v i < 1 := by
  have : NeZero n := ⟨by omega⟩
  unfold softmaxRow
  rw [div_lt_one (sum_exp_pos v)]
  have hex : ∃ j : Fin n, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
  obtain ⟨j, hj⟩ := hex
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ k ∈ ({i, j} : Finset (Fin n)), Real.exp (v k) ≤ ∑ k : Fin n, Real.exp (v k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ le_of_lt (Real.exp_pos (v k)))
  rw [Finset.sum_pair hj.symm] at hle
  linarith [Real.exp_pos (v j)]

/-- Standard row-wise softmax over `n ≥ 2` tokens can never attain exact `{0, 1}` weights
(formalizing Section 5.2, lines 509–510). -/
theorem softmaxRow_not_zero_one {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (i : Fin n) :
    softmaxRow v i ≠ 0 ∧ softmaxRow v i ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨ne_of_gt (softmaxRow_pos v i), ne_of_lt (softmaxRow_lt_one hn v i)⟩

/-- Scaled dot-product attention (Section 2.1, Eq. 1):
`Attention(Q, K, V) = Softmax_row (Q Kᵀ / √d_k) V`. -/
noncomputable def scaledDotProductAttention {T d_k d_v : ℕ}
    (Q K : Matrix (Fin T) (Fin d_k) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ) :
    Matrix (Fin T) (Fin d_v) ℝ :=
  Matrix.of (fun i ↦ softmaxRow (fun j ↦ (Q * K.transpose) i j / Real.sqrt (d_k : ℝ))) * V

/-- Each row of `scaledDotProductAttention` is a convex combination of the rows of `V`. -/
theorem scaledDotProductAttention_apply {T d_k d_v : ℕ}
    (Q K : Matrix (Fin T) (Fin d_k) ℝ) (V : Matrix (Fin T) (Fin d_v) ℝ)
    (i : Fin T) (m : Fin d_v) :
    scaledDotProductAttention Q K V i m =
      ∑ j : Fin T,
        softmaxRow (fun k ↦ (Q * K.transpose) i k / Real.sqrt (d_k : ℝ)) j * V j m := by
  simp [scaledDotProductAttention, Matrix.mul_apply]

/-- The SiLU (Swish) activation `silu x = x / (1 + exp (-x))`. -/
noncomputable def silu (x : ℝ) : ℝ :=
  x / (1 + Real.exp (-x))

/-- Scalar SwiGLU gating `swiglu u v = silu u * v` (Shazeer 2020; Section 2.1). -/
noncomputable def swiglu (u v : ℝ) : ℝ :=
  silu u * v

/-- Position-wise SwiGLU feed-forward map on `ℝ^d` with hidden dimension `h`
(Section 2.1). -/
noncomputable def swigluFFN {d h : ℕ}
    (W₁ V₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin d) (Fin h) ℝ)
    (b₁ c₁ : Fin h → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  W₂.mulVec (fun j ↦ swiglu ((W₁.mulVec x) j + b₁ j) ((V₁.mulVec x) j + c₁ j))

/-! ### 2. Saturated Attention (Section 2.7, `bg:sat_trans`) -/

/-- The argmax index set `𝓜(a) = { i | ∀ j, a j ≤ a i }` (Section 2.7). -/
noncomputable def argmaxSet {n : ℕ} (a : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ j : Fin n, a j ≤ a i

/-- Membership characterization for `argmaxSet`. -/
theorem mem_argmaxSet_iff {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    i ∈ argmaxSet a ↔ ∀ j : Fin n, a j ≤ a i := by
  classical
  simp [argmaxSet]

/-- On any nonempty finite index set, `argmaxSet a` is nonempty. -/
theorem argmaxSet_nonempty {n : ℕ} [NeZero n] (a : Fin n → ℝ) :
    (argmaxSet a).Nonempty := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  exact ⟨i, (mem_argmaxSet_iff a i).2 (fun j ↦ hi j (Finset.mem_univ j))⟩

/-- Saturated attention distributes weight `1 / |𝓜(a)|` uniformly across `𝓜(a)` and `0`
elsewhere (Section 2.7, Eqs. 241–248). -/
noncomputable def saturatedAttention {n : ℕ} (a : Fin n → ℝ) (j : Fin n) : ℝ := by
  classical
  exact if j ∈ argmaxSet a then (1 : ℝ) / ((argmaxSet a).card : ℝ) else 0

/-- Saturated attention weights are nonnegative. -/
theorem saturatedAttention_nonneg {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    0 ≤ saturatedAttention a j := by
  classical
  unfold saturatedAttention
  split_ifs
  · positivity
  · exact le_rfl

/-- Saturated attention equals `1 / |𝓜(a)|` on argmax indices. -/
theorem saturatedAttention_eq_of_mem {n : ℕ} (a : Fin n → ℝ) {j : Fin n}
    (hj : j ∈ argmaxSet a) :
    saturatedAttention a j = 1 / ((argmaxSet a).card : ℝ) := by
  classical
  simp [saturatedAttention, hj]

/-- Saturated attention vanishes outside `𝓜(a)`. -/
theorem saturatedAttention_eq_zero_of_not_mem {n : ℕ} (a : Fin n → ℝ) {j : Fin n}
    (hj : j ∉ argmaxSet a) :
    saturatedAttention a j = 0 := by
  classical
  simp [saturatedAttention, hj]

/-- Saturated attention forms a probability distribution on any nonempty finite sequence. -/
theorem sum_saturatedAttention_eq_one {n : ℕ} [NeZero n] (a : Fin n → ℝ) :
    ∑ j : Fin n, saturatedAttention a j = 1 := by
  classical
  have hpos : (0 : ℝ) < ((argmaxSet a).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (argmaxSet_nonempty a))
  simp only [saturatedAttention]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter, mul_one_div_cancel (ne_of_gt hpos)]

/-- When `a` has a unique maximizer `i₀`, saturated attention puts weight `1` at `i₀` and `0`
elsewhere. -/
theorem saturatedAttention_of_unique_max {n : ℕ} (a : Fin n → ℝ) (i₀ : Fin n)
    (hmax : ∀ j : Fin n, j ≠ i₀ → a j < a i₀) (j : Fin n) :
    saturatedAttention a j = if j = i₀ then 1 else 0 := by
  classical
  have hset : argmaxSet a = {i₀} := by
    ext k
    rw [mem_argmaxSet_iff, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hne
      exact not_le_of_gt (hmax k hne) (hk i₀)
    · intro hk m
      rw [hk]
      by_cases hm : m = i₀
      · subst hm; exact le_rfl
      · exact le_of_lt (hmax m hm)
  unfold saturatedAttention
  simp [hset]

/-- Row-wise softmax at inverse temperature `β` converges to `saturatedAttention` as `β → ∞`. -/
theorem tendsto_softmaxRow_saturatedAttention {n : ℕ} [NeZero n] (a : Fin n → ℝ) (j : Fin n) :
    Filter.Tendsto (fun β : ℝ ↦ softmaxRow (fun i ↦ β * a i) j)
      Filter.atTop (nhds (saturatedAttention a j)) := by
  classical
  obtain ⟨m, hm⟩ := argmaxSet_nonempty a
  have hmax : ∀ i : Fin n, a i ≤ a m := (mem_argmaxSet_iff a m).1 hm
  have hrewrite : ∀ β : ℝ, softmaxRow (fun i ↦ β * a i) j =
      Real.exp (β * (a j - a m)) / ∑ i : Fin n, Real.exp (β * (a i - a m)) := by
    intro β
    unfold softmaxRow
    have hmul : ∑ i : Fin n, Real.exp (β * a i) =
        Real.exp (β * a m) * ∑ i : Fin n, Real.exp (β * (a i - a m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    have hnum : Real.exp (β * a j) = Real.exp (β * a m) * Real.exp (β * (a j - a m)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hnum, hmul, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
  simp_rw [hrewrite]
  have hterm : ∀ i : Fin n,
      Filter.Tendsto (fun β : ℝ ↦ Real.exp (β * (a i - a m))) Filter.atTop
        (nhds (if i ∈ argmaxSet a then (1 : ℝ) else 0)) := by
    intro i
    by_cases hi : i ∈ argmaxSet a
    · have heq : a i = a m := le_antisymm (hmax i) ((mem_argmaxSet_iff a i).1 hi m)
      simp [hi, heq]
    · have hlt : a i < a m := by
        refine lt_of_le_of_ne (hmax i) ?_
        intro heq
        exact hi ((mem_argmaxSet_iff a i).2 fun k ↦ heq ▸ hmax k)
      have hneg : a i - a m < 0 := sub_neg.2 hlt
      simp only [hi, ↓reduceIte]
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.atTop_mul_const_of_neg hneg Filter.tendsto_id)
  have hden : Filter.Tendsto (fun β : ℝ ↦ ∑ i : Fin n, Real.exp (β * (a i - a m)))
      Filter.atTop (nhds ((argmaxSet a).card : ℝ)) := by
    have hsum : ∀ s : Finset (Fin n),
        Filter.Tendsto (fun β : ℝ ↦ ∑ i ∈ s, Real.exp (β * (a i - a m)))
          Filter.atTop (nhds (∑ i ∈ s, if i ∈ argmaxSet a then (1 : ℝ) else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        simp_rw [Finset.sum_insert hx]
        exact (hterm x).add ih
    have hcard : ∑ i : Fin n, (if i ∈ argmaxSet a then (1 : ℝ) else 0) =
        ((argmaxSet a).card : ℝ) := by
      simp
    simpa only [hcard] using hsum Finset.univ
  have hcard_ne : ((argmaxSet a).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.2 (Finset.card_pos.2 (argmaxSet_nonempty a)))
  have hdiv : Filter.Tendsto
      (fun β : ℝ ↦ Real.exp (β * (a j - a m)) / ∑ i : Fin n, Real.exp (β * (a i - a m)))
      Filter.atTop
      (nhds ((if j ∈ argmaxSet a then (1 : ℝ) else 0) / ((argmaxSet a).card : ℝ))) :=
    (hterm j).div hden hcard_ne
  unfold saturatedAttention
  split_ifs at hdiv ⊢ with hj
  · exact hdiv
  · rwa [zero_div] at hdiv

/-! ### 3. Threshold Gates, `TC0`, and Expressivity Equivalence (Sections 2.2 & 5.2) -/

/-- The circuit complexity class `TC⁰`, directly reusing `Cslib.Circuits.Boolean.TC0`. -/
abbrev TC0 : Set (_root_.Language Bool) := Cslib.Circuits.Boolean.TC0

/-- `TC⁰` coincides with constant-depth polynomial-size threshold circuits
(`Cslib.Circuits.Boolean.TC0_eq_constDepth_threshold`). -/
theorem tc0_eq_constDepth_threshold :
    TC0 = Cslib.Circuits.Boolean.ConstDepth Cslib.Circuits.Boolean.Threshold.interpretation :=
  Cslib.Circuits.Boolean.TC0_eq_constDepth_threshold

/-- An integer-weighted threshold gate (Hajnal et al., 1993; Section 2.2, Eq. 2):
for integer weights `weights : Fin m → ℤ` and threshold `threshold : ℤ`, it evaluates on
`x : BitString m` to `1` iff `∑ i, weights i * x i ≥ threshold`. -/
@[ext]
structure IntThresholdGate (m : ℕ) where
  /-- Integer weights `α ∈ ℤ^m`. -/
  weights : Fin m → ℤ
  /-- Integer threshold `θ ∈ ℤ`. -/
  threshold : ℤ
  deriving DecidableEq

/-- Evaluate an integer-weighted threshold gate on a Boolean input vector `x : BitString m`. -/
@[expose]
def IntThresholdGate.eval {m : ℕ} (g : IntThresholdGate m) (x : BitString m) : Bool :=
  decide (g.threshold ≤ ∑ i : Fin m, g.weights i * (x i).toNat)

/-- Embed an integer-weighted threshold gate into `Cslib.Circuits.Boolean.WeightedThreshold.Op`. -/
@[expose]
def IntThresholdGate.toWeightedOp {m : ℕ} (g : IntThresholdGate m) :
    Cslib.Circuits.Boolean.WeightedThreshold.Op where
  arity := m
  weight := fun i ↦ (g.weights i : ℝ)
  threshold := (g.threshold : ℝ)

/-- `IntThresholdGate.eval` agrees identically with `Cslib`'s `WeightedThreshold.interpretation`. -/
theorem IntThresholdGate.eval_eq_weightedThreshold {m : ℕ} (g : IntThresholdGate m)
    (x : BitString m) :
    g.eval x = Cslib.Circuits.Boolean.WeightedThreshold.interpretation g.toWeightedOp x := by
  unfold IntThresholdGate.eval IntThresholdGate.toWeightedOp
    Cslib.Circuits.Boolean.WeightedThreshold.interpretation
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hcast : ((∑ i : Fin m, g.weights i * ((x i).toNat : ℤ) : ℤ) : ℝ) =
      ∑ i : Fin m, (g.weights i : ℝ) * ((x i).toNat : ℝ) := by
    push_cast
    rfl
  rw [← hcast, Int.cast_le]

/-- A count-based threshold gate `θ^{≥ k}` (Merrill et al., 2022; Section 5.2) as an
`IntThresholdGate` with unit weights and threshold `k`. -/
@[expose]
def IntThresholdGate.ofCountThreshold (m k : ℕ) : IntThresholdGate m where
  weights := fun _ ↦ 1
  threshold := (k : ℤ)

/-- `ofCountThreshold m k` computes `Cslib.threshold m k` identically. -/
@[simp]
theorem IntThresholdGate.eval_ofCountThreshold (m k : ℕ) (x : BitString m) :
    (IntThresholdGate.ofCountThreshold m k).eval x = Cslib.threshold m k x := by
  rw [Bool.eq_iff_iff, IntThresholdGate.eval, IntThresholdGate.ofCountThreshold,
    decide_eq_true_iff, Cslib.threshold_eq_true_iff, Cslib.BitString.weight_eq_sum_toNat]
  simp only [one_mul, ← Nat.cast_sum, Int.ofNat_le]

/-- Helper: summing `f` over `List.finRange m` equals `∑ i : Fin m, f i`. -/
private theorem list_sum_map_finRange {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin m → α) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
      ← ih (fun i ↦ f i.succ)]
    rfl

/-- Sum of magnitudes of all negative weights of an `IntThresholdGate`. -/
def IntThresholdGate.negWeightSum {m : ℕ} (g : IntThresholdGate m) : ℕ :=
  ∑ i : Fin m, if g.weights i < 0 then (g.weights i).natAbs else 0

/-- Total `ℓ₁` weight of an `IntThresholdGate` (number of duplicated literals needed for its
count-based threshold realization). -/
def IntThresholdGate.totalWeight {m : ℕ} (g : IntThresholdGate m) : ℕ :=
  ∑ i : Fin m, (g.weights i).natAbs

/-- Duplicated literal list realizing `g : IntThresholdGate m` via positive and negated inputs:
coordinate `i` contributes `(g.weights i).natAbs` copies of `x i` if `0 ≤ g.weights i`, or of
`!x i` if `g.weights i < 0`. -/
def IntThresholdGate.literalList {m : ℕ} (g : IntThresholdGate m) (x : BitString m) : List Bool :=
  (List.finRange m).flatMap fun i ↦
    List.replicate (g.weights i).natAbs (if g.weights i < 0 then !x i else x i)

/-- The length of `literalList g x` equals `totalWeight g`. -/
theorem IntThresholdGate.length_literalList {m : ℕ} (g : IntThresholdGate m) (x : BitString m) :
    (g.literalList x).length = g.totalWeight := by
  unfold literalList totalWeight
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact list_sum_map_finRange m (fun i ↦ (g.weights i).natAbs)

/-- Literal expansion of `x` as a `BitString g.totalWeight` for count-based threshold evaluation. -/
def IntThresholdGate.expandedLiterals {m : ℕ} (g : IntThresholdGate m) (x : BitString m) :
    BitString g.totalWeight :=
  fun k ↦ (g.literalList x)[k.val]'(by rw [g.length_literalList]; exact k.isLt)

/-- Expressivity equivalence (Section 5.2, lines 492–494): every integer-weighted threshold gate
`g : IntThresholdGate m` (Hajnal et al., 1993) is computed by a single count-based threshold gate
`Cslib.threshold` (Merrill et al., 2022) on duplicated positive and negated literals, with
shifted threshold `(g.threshold + g.negWeightSum).toNat`. -/
theorem IntThresholdGate.eval_eq_countThreshold_literals {m : ℕ} (g : IntThresholdGate m)
    (x : BitString m) :
    g.eval x =
      Cslib.threshold g.totalWeight (g.threshold + (g.negWeightSum : ℤ)).toNat
        (g.expandedLiterals x) := by
  have hweight : (Cslib.BitString.weight (g.expandedLiterals x) : ℤ) =
      (∑ i : Fin m, g.weights i * ((x i).toNat : ℤ)) + (g.negWeightSum : ℤ) := by
    have hcount : Cslib.BitString.weight (g.expandedLiterals x) =
        (g.literalList x).count true := by
      rw [Cslib.BitString.weight_eq_sum_toNat]
      have hlen := g.length_literalList x
      have hsum_list : ∀ (l : List Bool),
          ∑ k : Fin l.length, (l[k.val]'k.isLt).toNat = l.count true := by
        intro l
        induction l with
        | nil => simp
        | cons b bs ih =>
          dsimp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
            ih, List.count_cons, beq_iff_eq]
          cases b <;> simp [Nat.add_comm]
      have hfin : ∑ k : Fin g.totalWeight, ((g.expandedLiterals x k).toNat) =
          ∑ k : Fin (g.literalList x).length, ((g.literalList x)[k.val]'k.isLt).toNat := by
        refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k ↦ rfl
      rw [hfin, hsum_list]
    rw [hcount]
    unfold literalList negWeightSum
    have hflat : ∀ (L : List (Fin m)),
        ((L.flatMap fun i ↦
            List.replicate (g.weights i).natAbs
              (if g.weights i < 0 then !x i else x i)).count true : ℤ) =
          (L.map fun i ↦ g.weights i * ((x i).toNat : ℤ) +
            if g.weights i < 0 then ((g.weights i).natAbs : ℤ) else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons i is ih =>
        rw [List.flatMap_cons, List.count_append, Nat.cast_add, ih, List.map_cons, List.sum_cons]
        congr 1
        by_cases hneg : g.weights i < 0
        · have habs : ((g.weights i).natAbs : ℤ) = -g.weights i := by omega
          simp only [hneg, ↓reduceIte, List.count_replicate]
          cases hx : x i
          · simp [habs]
          · simp [habs]
        · have habs : ((g.weights i).natAbs : ℤ) = g.weights i := by omega
          simp only [hneg, ↓reduceIte, List.count_replicate]
          cases hx : x i
          · simp
          · simp [habs]
    rw [hflat (List.finRange m), list_sum_map_finRange, Finset.sum_add_distrib]
    push_cast
    rfl
  rw [Bool.eq_iff_iff, IntThresholdGate.eval, decide_eq_true_iff, Cslib.threshold_eq_true_iff]
  omega

/-- Explicit threshold evaluation formula for `IntThresholdGate`. -/
theorem IntThresholdGate.eval_eq_decide {m : ℕ} (g : IntThresholdGate m) (x : BitString m) :
    g.eval x = decide (g.threshold ≤ ∑ i : Fin m, g.weights i * ((x i).toNat : ℤ)) := rfl

/-- Constant Boolean gate `b` of arity `m`: all weights `0`, threshold `0` for `true` and `1`
for `false`. -/
@[expose]
def IntThresholdGate.const (m : ℕ) (b : Bool) : IntThresholdGate m where
  weights := fun _ ↦ 0
  threshold := if b then 0 else 1

/-- Constant gate evaluation returns `b` identically. -/
@[simp]
theorem IntThresholdGate.eval_const (m : ℕ) (b : Bool) (x : BitString m) :
    (IntThresholdGate.const m b).eval x = b := by
  cases b <;> simp [IntThresholdGate.eval, IntThresholdGate.const]

/-- Copy (identity) gate selecting wire `k : Fin m` via `1 · x_k ≥ 1`. -/
@[expose]
def IntThresholdGate.copy {m : ℕ} (k : Fin m) : IntThresholdGate m where
  weights := fun i ↦ if i = k then 1 else 0
  threshold := 1

/-- Weight coordinate of `IntThresholdGate.copy`. -/
theorem IntThresholdGate.weights_copy {m : ℕ} (k i : Fin m) :
    (IntThresholdGate.copy k).weights i = if i = k then 1 else 0 := rfl

/-- Copy gate evaluation returns `x k`. -/
@[simp]
theorem IntThresholdGate.eval_copy {m : ℕ} (k : Fin m) (x : BitString m) :
    (IntThresholdGate.copy k).eval x = x k := by
  unfold IntThresholdGate.eval IntThresholdGate.copy
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases hx : x k <;> simp

/-- Negation (NOT) gate on wire `k : Fin m` via `-1 · x_k ≥ 0`. -/
@[expose]
def IntThresholdGate.notWire {m : ℕ} (k : Fin m) : IntThresholdGate m where
  weights := fun i ↦ if i = k then -1 else 0
  threshold := 0

/-- Weight coordinate of `IntThresholdGate.notWire`. -/
theorem IntThresholdGate.weights_notWire {m : ℕ} (k i : Fin m) :
    (IntThresholdGate.notWire k).weights i = if i = k then -1 else 0 := rfl

/-- Negation gate evaluation returns `!x k`. -/
@[simp]
theorem IntThresholdGate.eval_notWire {m : ℕ} (k : Fin m) (x : BitString m) :
    (IntThresholdGate.notWire k).eval x = !x k := by
  unfold IntThresholdGate.eval IntThresholdGate.notWire
  simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases hx : x k <;> simp

/-- Constant-XOR gate on wire `k : Fin m`: identity if `c = false`, NOT if `c = true`
(used for the Keccak `ι` layer, Appendix B line 742). -/
@[expose]
def IntThresholdGate.xorConst {m : ℕ} (k : Fin m) (c : Bool) : IntThresholdGate m :=
  if c then IntThresholdGate.notWire k else IntThresholdGate.copy k

/-- `xorConst k c` evaluates to `x k ^^ c`. -/
@[simp]
theorem IntThresholdGate.eval_xorConst {m : ℕ} (k : Fin m) (c : Bool) (x : BitString m) :
    (IntThresholdGate.xorConst k c).eval x = (x k ^^ c) := by
  cases c <;> simp [IntThresholdGate.xorConst]

/-- Reifier inhibition gate `1[-x_a + x_b ≥ 1]` computing `¬x_a ∧ x_b`
(Appendix B line 736; Appendix E line 995). -/
@[expose]
def IntThresholdGate.inhib {m : ℕ} (a b : Fin m) : IntThresholdGate m where
  weights := fun i ↦ (if i = b then 1 else 0) - (if i = a then 1 else 0)
  threshold := 1

/-- Weight coordinate of `IntThresholdGate.inhib`. -/
theorem IntThresholdGate.weights_inhib {m : ℕ} (a b i : Fin m) :
    (IntThresholdGate.inhib a b).weights i =
      (if i = b then 1 else 0) - (if i = a then 1 else 0) := rfl

/-- Evaluation of the Reifier inhibition gate: `1[-x_a + x_b ≥ 1] = (!x_a && x_b)`. -/
@[simp]
theorem IntThresholdGate.eval_inhib {m : ℕ} (a b : Fin m) (x : BitString m) :
    (IntThresholdGate.inhib a b).eval x = (!x a && x b) := by
  unfold IntThresholdGate.eval IntThresholdGate.inhib
  have hsum :
      ∑ i : Fin m, ((if i = b then (1 : ℤ) else 0) - (if i = a then 1 else 0)) *
        ((x i).toNat : ℤ) =
        ((x b).toNat : ℤ) - ((x a).toNat : ℤ) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  cases ha : x a <;> cases hb : x b <;> simp

/-- Pull back an integer-weighted threshold gate along a wire reindexing `f : Fin m → Fin m'`
(zero-layer wiring permutation, used for Keccak `ρ` and `π`). -/
@[expose]
def IntThresholdGate.rewire {m m' : ℕ} (f : Fin m → Fin m')
    (g : IntThresholdGate m) : IntThresholdGate m' where
  weights := fun j ↦ ∑ i : Fin m with f i = j, g.weights i
  threshold := g.threshold

/-- Weight coordinate of `IntThresholdGate.rewire`. -/
theorem IntThresholdGate.weights_rewire {m m' : ℕ} (f : Fin m → Fin m')
    (g : IntThresholdGate m) (j : Fin m') :
    (g.rewire f).weights j = ∑ i : Fin m with f i = j, g.weights i := rfl

/-- Pulling back a gate along `f` composes its evaluation with `fun x ↦ x ∘ f`. -/
@[simp]
theorem IntThresholdGate.eval_rewire {m m' : ℕ} (f : Fin m → Fin m')
    (g : IntThresholdGate m) (x : BitString m') :
    (g.rewire f).eval x = g.eval (x ∘ f) := by
  unfold IntThresholdGate.eval IntThresholdGate.rewire
  congr 2
  simp only [Finset.sum_mul, Function.comp_apply]
  have hfib :=
    Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin m))) (g := f)
      (f := fun i : Fin m ↦ g.weights i * ((x (f i)).toNat : ℤ))
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.1 hi).2]

/-! ### 4. Strictly Layered Threshold Circuits (Sections 2.2, 3, 4) -/

/-- A single layer of `outW` integer-weighted threshold gates reading `inW` wires from the
immediately preceding layer. -/
@[ext]
structure ThresholdLayer (inW outW : ℕ) where
  /-- The threshold gate at each output wire of the layer. -/
  gates : Fin outW → IntThresholdGate inW
  deriving DecidableEq

/-- Evaluate a single threshold layer on `x : BitString inW`. -/
@[expose]
def ThresholdLayer.eval {inW outW : ℕ} (L : ThresholdLayer inW outW)
    (x : BitString inW) : BitString outW :=
  fun j ↦ (L.gates j).eval x

/-- Coordinate evaluation of a threshold layer. -/
theorem ThresholdLayer.eval_gate {inW outW : ℕ} (L : ThresholdLayer inW outW)
    (x : BitString inW) (j : Fin outW) : L.eval x j = (L.gates j).eval x := rfl

/-- Identity (copy) layer of width `n`. -/
@[expose]
def ThresholdLayer.idLayer (n : ℕ) : ThresholdLayer n n where
  gates := fun j ↦ IntThresholdGate.copy j

/-- The identity layer preserves its input bitstring. -/
@[simp]
theorem ThresholdLayer.eval_idLayer (n : ℕ) (x : BitString n) :
    (ThresholdLayer.idLayer n).eval x = x := by
  funext j
  simp [ThresholdLayer.eval, ThresholdLayer.idLayer]

/-- Pull back a layer along a wire map `f : Fin inW → Fin inW'`. -/
@[expose]
def ThresholdLayer.rewire {inW inW' outW : ℕ} (f : Fin inW → Fin inW')
    (L : ThresholdLayer inW outW) : ThresholdLayer inW' outW where
  gates := fun j ↦ (L.gates j).rewire f

/-- Gate coordinate of `ThresholdLayer.rewire`. -/
theorem ThresholdLayer.gates_rewire {inW inW' outW : ℕ} (f : Fin inW → Fin inW')
    (L : ThresholdLayer inW outW) (j : Fin outW) :
    (L.rewire f).gates j = (L.gates j).rewire f := rfl

/-- Rewiring a layer composes its evaluation with `fun x ↦ x ∘ f`. -/
@[simp]
theorem ThresholdLayer.eval_rewire {inW inW' outW : ℕ} (f : Fin inW → Fin inW')
    (L : ThresholdLayer inW outW) (x : BitString inW') :
    (L.rewire f).eval x = L.eval (x ∘ f) := by
  funext j
  simp [ThresholdLayer.eval, ThresholdLayer.rewire]

/-- Carry `k` auxiliary wires untouched alongside a threshold layer `L`. -/
@[expose]
def ThresholdLayer.carry {inW outW : ℕ} (k : ℕ) (L : ThresholdLayer inW outW) :
    ThresholdLayer (inW + k) (outW + k) where
  gates := Fin.addCases
    (fun j ↦ (L.gates j).rewire (Fin.castAdd k))
    (fun j ↦ IntThresholdGate.copy (Fin.natAdd inW j))

/-- Left-block gate of `ThresholdLayer.carry`. -/
theorem ThresholdLayer.gates_carry_left {inW outW : ℕ} (k : ℕ) (L : ThresholdLayer inW outW)
    (a : Fin outW) :
    (L.carry k).gates (Fin.castAdd k a) = (L.gates a).rewire (Fin.castAdd k) := by
  simp [ThresholdLayer.carry]

/-- Right-block (carried wire) gate of `ThresholdLayer.carry`. -/
theorem ThresholdLayer.gates_carry_right {inW outW : ℕ} (k : ℕ) (L : ThresholdLayer inW outW)
    (b : Fin k) :
    (L.carry k).gates (Fin.natAdd outW b) = IntThresholdGate.copy (Fin.natAdd inW b) := by
  simp [ThresholdLayer.carry]

/-- Evaluating `L.carry k` on `Fin.append x y` yields `Fin.append (L.eval x) y`. -/
@[simp]
theorem ThresholdLayer.eval_carry {inW outW : ℕ} (k : ℕ) (L : ThresholdLayer inW outW)
    (x : BitString inW) (y : BitString k) :
    (L.carry k).eval (Fin.append x y) = Fin.append (L.eval x) y := by
  funext j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · simp only [ThresholdLayer.eval, ThresholdLayer.carry, Fin.addCases_left,
      IntThresholdGate.eval_rewire, Fin.append_left]
    congr 1
    exact Fin.append_comp_castAdd x y
  · simp [ThresholdLayer.eval, ThresholdLayer.carry, Fin.addCases_right, Fin.append_right]

/-- Place `k` parallel copies of `L : ThresholdLayer inW outW` side by side on
`k * inW` input wires and `k * outW` output wires. -/
@[expose]
def ThresholdLayer.replicate {inW outW : ℕ} (k : ℕ) (L : ThresholdLayer inW outW) :
    ThresholdLayer (k * inW) (k * outW) where
  gates := fun idx ↦
    let block : Fin k := ⟨idx.val / outW,
      Nat.div_lt_of_lt_mul (by
        have hpos : 0 < outW := by
          by_contra h0
          have h0' : outW = 0 := by omega
          subst h0'
          exact absurd idx.isLt (by simp)
        simpa [Nat.mul_comm] using idx.isLt)⟩
    let pos : Fin outW := ⟨idx.val % outW, Nat.mod_lt _ (by
      by_contra h0
      have h0' : outW = 0 := by omega
      subst h0'
      exact absurd idx.isLt (by simp))⟩
    (L.gates pos).rewire (fun i : Fin inW ↦
      ⟨block.val * inW + i.val, by
        have hb : block.val + 1 ≤ k := block.isLt
        calc block.val * inW + i.val
            < block.val * inW + inW := Nat.add_lt_add_left i.isLt _
          _ = (block.val + 1) * inW := by ring
          _ ≤ k * inW := Nat.mul_le_mul_right inW hb⟩)

/-- Gate coordinate of `ThresholdLayer.replicate`. -/
theorem ThresholdLayer.gates_replicate {inW outW : ℕ} (k : ℕ) (L : ThresholdLayer inW outW)
    (idx : Fin (k * outW)) (hout : 0 < outW) :
    ∃ (f : Fin inW → Fin (k * inW)),
      Function.Injective f ∧
      (L.replicate k).gates idx = (L.gates ⟨idx.val % outW, Nat.mod_lt _ hout⟩).rewire f := by
  refine ⟨fun i : Fin inW ↦
      ⟨(idx.val / outW) * inW + i.val, by
        have hb : idx.val / outW + 1 ≤ k :=
          Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using idx.isLt)
        calc (idx.val / outW) * inW + i.val
            < (idx.val / outW) * inW + inW := Nat.add_lt_add_left i.isLt _
          _ = (idx.val / outW + 1) * inW := by ring
          _ ≤ k * inW := Nat.mul_le_mul_right inW hb⟩,
    fun a b hab ↦ Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; omega), rfl⟩

/-- Flatten `k` blocks of length `m` into a single `BitString (k * m)`. -/
@[expose]
def flattenBlocks {k m : ℕ} (blocks : Fin k → BitString m) : BitString (k * m) :=
  fun idx ↦
    have hm : 0 < m := by
      by_contra h0
      have h0' : m = 0 := by omega
      subst h0'
      exact absurd idx.isLt (by simp)
    blocks ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k m))⟩
      ⟨idx.val % m, Nat.mod_lt _ hm⟩

/-- Coordinate access for `flattenBlocks` when `0 < m`. -/
theorem flattenBlocks_get {k m : ℕ} (blocks : Fin k → BitString m) (idx : Fin (k * m))
    (hm : 0 < m) :
    flattenBlocks blocks idx =
      blocks ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k m))⟩
        ⟨idx.val % m, Nat.mod_lt _ hm⟩ := rfl

/-- Unflatten a `BitString (k * m)` into `k` blocks of length `m`. -/
@[expose]
def unflattenBlocks {k m : ℕ} (x : BitString (k * m)) (b : Fin k) (i : Fin m) : Bool :=
  x ⟨b.val * m + i.val, by
    have hb : b.val + 1 ≤ k := b.isLt
    calc b.val * m + i.val
        < b.val * m + m := Nat.add_lt_add_left i.isLt _
      _ = (b.val + 1) * m := by ring
      _ ≤ k * m := Nat.mul_le_mul_right m hb⟩

/-- Unflattening `flattenBlocks` recovers the original blocks. -/
@[simp]
theorem unflattenBlocks_flattenBlocks {k m : ℕ} (blocks : Fin k → BitString m) :
    unflattenBlocks (flattenBlocks blocks) = blocks := by
  funext b i
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  unfold unflattenBlocks flattenBlocks
  have hdiv : (b.val * m + i.val) / m = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (b.val * m + i.val) % m = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simp only [hdiv, hmod, Fin.eta]

/-- Flattening `unflattenBlocks` recovers the original bitstring. -/
@[simp]
theorem flattenBlocks_unflattenBlocks {k m : ℕ} (x : BitString (k * m)) :
    flattenBlocks (unflattenBlocks x) = x := by
  funext idx
  unfold flattenBlocks unflattenBlocks
  dsimp only
  congr 1
  apply Fin.ext
  simpa [Nat.mul_comm] using Nat.div_add_mod idx.val m

/-- Evaluating `L.replicate k` on `flattenBlocks blocks` evaluates `L` independently on each
block. -/
@[simp]
theorem ThresholdLayer.eval_replicate {inW outW : ℕ} (k : ℕ) (L : ThresholdLayer inW outW)
    (blocks : Fin k → BitString inW) :
    (L.replicate k).eval (flattenBlocks blocks) = flattenBlocks (fun b ↦ L.eval (blocks b)) := by
  funext idx
  have hout : 0 < outW := by
    by_contra h0
    have h0' : outW = 0 := by omega
    subst h0'
    exact absurd idx.isLt (by simp)
  simp only [ThresholdLayer.eval, ThresholdLayer.replicate, IntThresholdGate.eval_rewire,
    flattenBlocks]
  congr 1
  funext i
  have hin : 0 < inW := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  simp only [Function.comp_apply]
  have hdiv : (idx.val / outW * inW + i.val) / inW = idx.val / outW := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hin, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (idx.val / outW * inW + i.val) % inW = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hb : (⟨(idx.val / outW * inW + i.val) / inW,
      Nat.div_lt_of_lt_mul (by
        simpa [Nat.mul_comm] using (show idx.val / outW * inW + i.val < k * inW by
          have hb' : idx.val / outW + 1 ≤ k := Nat.div_lt_of_lt_mul (by
            simpa [Nat.mul_comm] using idx.isLt)
          calc idx.val / outW * inW + i.val
              < idx.val / outW * inW + inW := Nat.add_lt_add_left i.isLt _
            _ = (idx.val / outW + 1) * inW := by ring
            _ ≤ k * inW := Nat.mul_le_mul_right inW hb'))⟩ : Fin k) =
      ⟨idx.val / outW, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using idx.isLt)⟩ :=
    Fin.ext hdiv
  have hi : (⟨(idx.val / outW * inW + i.val) % inW, Nat.mod_lt _ hin⟩ : Fin inW) = i :=
    Fin.ext hmod
  exact congrArg₂ blocks hb hi

/-- A strictly layered integer-weighted threshold circuit from `n` input bits to `m` output bits
(Sections 2.2, 3, and 4). -/
inductive LayeredThresholdCircuit : ℕ → ℕ → Type where
  /-- Empty (zero-layer) wire-through circuit. -/
  | nil (n : ℕ) : LayeredThresholdCircuit n n
  /-- Prepend a threshold layer `layer : ThresholdLayer n mid` before `rest`. -/
  | cons {n mid m : ℕ} (layer : ThresholdLayer n mid)
      (rest : LayeredThresholdCircuit mid m) : LayeredThresholdCircuit n m

namespace LayeredThresholdCircuit

/-- Evaluate a strictly layered threshold circuit layer by layer. -/
@[expose]
def eval : {n m : ℕ} → LayeredThresholdCircuit n m → BitString n → BitString m
  | _, _, .nil _ => fun x ↦ x
  | _, _, .cons L rest => fun x ↦ rest.eval (L.eval x)

/-- Depth (number of gate layers, excluding the input layer). -/
@[expose]
def depth : {n m : ℕ} → LayeredThresholdCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + rest.depth

/-- Maximum width across all gate layers (0 for an empty circuit). -/
@[expose]
def width : {n m : ℕ} → LayeredThresholdCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (mid := mid) _ rest => max mid rest.width

/-- Maximum width across all layers including the input layer. -/
@[expose]
def maxAllWidth {n m : ℕ} (c : LayeredThresholdCircuit n m) : ℕ :=
  max n c.width

/-- Total number of intermediate and output threshold gates (excluding input nodes). -/
@[expose]
def gateCount : {n m : ℕ} → LayeredThresholdCircuit n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (mid := mid) _ rest => mid + rest.gateCount

/-- Total number of nodes (input nodes plus threshold gates, i.e. `G = T_in + T_scratch`). -/
@[expose]
def totalNodes {n m : ℕ} (c : LayeredThresholdCircuit n m) : ℕ :=
  n + c.gateCount

/-- Single-layer circuit built from one `ThresholdLayer`. -/
@[expose]
def single {n m : ℕ} (L : ThresholdLayer n m) : LayeredThresholdCircuit n m :=
  .cons L (.nil m)

@[simp] theorem eval_nil (n : ℕ) (x : BitString n) : (nil n).eval x = x := rfl
@[simp] theorem eval_cons {n mid m : ℕ} (L : ThresholdLayer n mid)
    (rest : LayeredThresholdCircuit mid m) (x : BitString n) :
    (cons L rest).eval x = rest.eval (L.eval x) := rfl
@[simp] theorem eval_single {n m : ℕ} (L : ThresholdLayer n m) (x : BitString n) :
    (single L).eval x = L.eval x := rfl

@[simp] theorem depth_nil (n : ℕ) : (nil n).depth = 0 := rfl
@[simp] theorem depth_cons {n mid m : ℕ} (L : ThresholdLayer n mid)
    (rest : LayeredThresholdCircuit mid m) :
    (cons L rest).depth = 1 + rest.depth := rfl
@[simp] theorem depth_single {n m : ℕ} (L : ThresholdLayer n m) : (single L).depth = 1 := rfl

@[simp] theorem width_nil (n : ℕ) : (nil n).width = 0 := rfl
@[simp] theorem width_cons {n mid m : ℕ} (L : ThresholdLayer n mid)
    (rest : LayeredThresholdCircuit mid m) :
    (cons L rest).width = max mid rest.width := rfl
@[simp] theorem width_single {n m : ℕ} (L : ThresholdLayer n m) : (single L).width = m := by
  simp [single]

@[simp] theorem gateCount_nil (n : ℕ) : (nil n).gateCount = 0 := rfl
@[simp] theorem gateCount_cons {n mid m : ℕ} (L : ThresholdLayer n mid)
    (rest : LayeredThresholdCircuit mid m) :
    (cons L rest).gateCount = mid + rest.gateCount := rfl
@[simp] theorem gateCount_single {n m : ℕ} (L : ThresholdLayer n m) :
    (single L).gateCount = m := by
  simp [single]

/-- Sequential composition (layer concatenation) of two layered threshold circuits. -/
@[expose]
def append : {n mid m : ℕ} → LayeredThresholdCircuit n mid →
    LayeredThresholdCircuit mid m → LayeredThresholdCircuit n m
  | _, _, _, .nil _, c₂ => c₂
  | _, _, _, .cons L rest, c₂ => .cons L (rest.append c₂)

/-- Sequential composition composes circuit evaluations. -/
@[simp]
theorem eval_append {n mid m : ℕ} (c₁ : LayeredThresholdCircuit n mid)
    (c₂ : LayeredThresholdCircuit mid m) (x : BitString n) :
    (c₁.append c₂).eval x = c₂.eval (c₁.eval x) := by
  induction c₁ with
  | nil _ => rfl
  | cons L rest ih => simp [append, ih]

/-- Sequential composition adds circuit depths. -/
@[simp]
theorem depth_append {n mid m : ℕ} (c₁ : LayeredThresholdCircuit n mid)
    (c₂ : LayeredThresholdCircuit mid m) :
    (c₁.append c₂).depth = c₁.depth + c₂.depth := by
  induction c₁ with
  | nil _ => simp [append]
  | cons L rest ih => simp [append, ih, Nat.add_assoc]

/-- Sequential composition takes the maximum gate-layer width. -/
@[simp]
theorem width_append {n mid m : ℕ} (c₁ : LayeredThresholdCircuit n mid)
    (c₂ : LayeredThresholdCircuit mid m) :
    (c₁.append c₂).width = max c₁.width c₂.width := by
  induction c₁ with
  | nil _ => simp [append]
  | cons L rest ih => simp [append, ih, Nat.max_assoc]

/-- Sequential composition adds gate counts. -/
@[simp]
theorem gateCount_append {n mid m : ℕ} (c₁ : LayeredThresholdCircuit n mid)
    (c₂ : LayeredThresholdCircuit mid m) :
    (c₁.append c₂).gateCount = c₁.gateCount + c₂.gateCount := by
  induction c₁ with
  | nil _ => simp [append]
  | cons L rest ih => simp [append, ih, Nat.add_assoc]

/-- Rewire the inputs of a nonempty layered threshold circuit along `f : Fin n → Fin n'` with
zero additional layers (zero-cost permutation wiring, e.g., Keccak `ρ` and `π`). -/
@[expose]
def rewireInput {n n' m : ℕ} (f : Fin n → Fin n') :
    (c : LayeredThresholdCircuit n m) → 0 < c.depth → LayeredThresholdCircuit n' m
  | .nil _, h => absurd h (Nat.lt_irrefl 0)
  | .cons L rest, _ => .cons (L.rewire f) rest

/-- Input rewiring composes evaluation with `fun x ↦ x ∘ f`. -/
@[simp]
theorem eval_rewireInput {n n' m : ℕ} (f : Fin n → Fin n')
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) (x : BitString n') :
    (c.rewireInput f hc).eval x = c.eval (x ∘ f) := by
  cases c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest => simp [rewireInput]

/-- Input rewiring preserves circuit depth (0 added layers). -/
@[simp]
theorem depth_rewireInput {n n' m : ℕ} (f : Fin n → Fin n')
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) :
    (c.rewireInput f hc).depth = c.depth := by
  cases c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest => rfl

/-- Input rewiring preserves circuit width. -/
@[simp]
theorem width_rewireInput {n n' m : ℕ} (f : Fin n → Fin n')
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) :
    (c.rewireInput f hc).width = c.width := by
  cases c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest => rfl

/-- Input rewiring preserves gate count. -/
@[simp]
theorem gateCount_rewireInput {n n' m : ℕ} (f : Fin n → Fin n')
    (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) :
    (c.rewireInput f hc).gateCount = c.gateCount := by
  cases c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest => rfl

/-- Carry `k` untouched bits through every layer of a circuit via identity gates. -/
@[expose]
def carry (k : ℕ) : {n m : ℕ} → LayeredThresholdCircuit n m →
    LayeredThresholdCircuit (n + k) (m + k)
  | _, _, .nil n => .nil (n + k)
  | _, _, .cons L rest => .cons (L.carry k) (rest.carry k)

/-- Carrying `k` bits preserves the suffix `y` while applying `c` to the prefix `x`. -/
@[simp]
theorem eval_carry {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m)
    (x : BitString n) (y : BitString k) :
    (c.carry k).eval (Fin.append x y) = Fin.append (c.eval x) y := by
  induction c with
  | nil _ => rfl
  | cons L rest ih => simp [carry, ih]

/-- Carrying `k` bits does not change circuit depth. -/
@[simp]
theorem depth_carry {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m) :
    (c.carry k).depth = c.depth := by
  induction c with
  | nil _ => rfl
  | cons _ rest ih => simp [carry, ih]

/-- Carrying `k` bits through a nonempty circuit increases its gate-layer width by exactly `k`. -/
theorem width_carry {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m) (hc : 0 < c.depth) :
    (c.carry k).width = c.width + k := by
  induction c with
  | nil _ => exact absurd hc (Nat.lt_irrefl 0)
  | cons L rest ih =>
    cases rest with
    | nil _ => simp [carry]
    | cons L' rest' =>
      have hpos : 0 < (cons L' rest').depth := by simp
      have hrec := ih hpos
      simp only [carry, width_cons] at hrec ⊢
      omega

/-- Carrying `k` bits adds `c.depth * k` copy gates. -/
@[simp]
theorem gateCount_carry {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m) :
    (c.carry k).gateCount = c.gateCount + c.depth * k := by
  induction c with
  | nil _ => simp [carry]
  | cons _ rest ih =>
    simp only [carry, gateCount_cons, depth_cons, ih]
    ring

/-- Run `k` identical copies of `c` in parallel across `k` disjoint input blocks. -/
@[expose]
def replicateParallel (k : ℕ) : {n m : ℕ} → LayeredThresholdCircuit n m →
    LayeredThresholdCircuit (k * n) (k * m)
  | _, _, .nil n => .nil (k * n)
  | _, _, .cons L rest => .cons (L.replicate k) (rest.replicateParallel k)

/-- Evaluating `c.replicateParallel k` on `flattenBlocks blocks` evaluates `c` on each block. -/
@[simp]
theorem eval_replicateParallel {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m)
    (blocks : Fin k → BitString n) :
    (c.replicateParallel k).eval (flattenBlocks blocks) =
      flattenBlocks (fun b ↦ c.eval (blocks b)) := by
  induction c with
  | nil _ => rfl
  | cons L rest ih =>
    simp only [replicateParallel, eval_cons, ThresholdLayer.eval_replicate]
    exact ih (fun b ↦ L.eval (blocks b))

/-- Parallel replication preserves depth. -/
@[simp]
theorem depth_replicateParallel {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m) :
    (c.replicateParallel k).depth = c.depth := by
  induction c with
  | nil _ => rfl
  | cons _ rest ih => simp [replicateParallel, ih]

/-- Parallel replication multiplies width by `k`. -/
@[simp]
theorem width_replicateParallel {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m) :
    (c.replicateParallel k).width = k * c.width := by
  induction c with
  | nil _ => simp [replicateParallel]
  | cons _ rest ih => simp [replicateParallel, ih, Nat.mul_max_mul_left]

/-- Parallel replication multiplies gate count by `k`. -/
@[simp]
theorem gateCount_replicateParallel {n m : ℕ} (k : ℕ) (c : LayeredThresholdCircuit n m) :
    (c.replicateParallel k).gateCount = k * c.gateCount := by
  induction c with
  | nil _ => simp [replicateParallel]
  | cons _ rest ih =>
    simp only [replicateParallel, gateCount_cons, ih]
    ring

/-- The 2-layer, width-`k` threshold circuit computing `k`-ary XOR / parity (Appendix B,
lines 726–730):
- Layer 1 (`k` gates): `g_j(x) = 1[∑ x_i ≥ j + 1]` for `j : Fin k`.
- Layer 2 (`1` gate): `1[∑ (-1)^j g_j ≥ 1]`. -/
@[expose]
def xorCircuit (k : ℕ) : LayeredThresholdCircuit k 1 :=
  .cons
    ⟨fun j : Fin k ↦ IntThresholdGate.ofCountThreshold k (j.val + 1)⟩
    (.single ⟨fun _ ↦ ⟨fun j : Fin k ↦ if j.val % 2 = 0 then 1 else -1, 1⟩⟩)

/-- Alternating sum of threshold indicators `∑_{j < k} (-1)^j · 1[w ≥ j + 1] = w % 2`
for any `w ≤ k`. -/
private theorem alternating_sum_threshold (k w : ℕ) (hw : w ≤ k) :
    ∑ j : Fin k, (if j.val % 2 = 0 then (1 : ℤ) else -1) *
      ((decide (j.val + 1 ≤ w)).toNat : ℤ) = (w % 2 : ℕ) := by
  induction k generalizing w with
  | zero =>
    have hw0 : w = 0 := by omega
    subst hw0
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hwk : w ≤ k
    · have hlast : ¬ (k + 1 ≤ w) := by omega
      rw [ih w hwk]
      simp [hlast]
    · have hweq : w = k + 1 := by omega
      subst hweq
      have hprev : ∑ j : Fin k, (if j.val % 2 = 0 then (1 : ℤ) else -1) *
          ((decide (j.val + 1 ≤ k + 1)).toNat : ℤ) =
          ∑ j : Fin k, (if j.val % 2 = 0 then (1 : ℤ) else -1) *
          ((decide (j.val + 1 ≤ k)).toNat : ℤ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : j.val + 1 ≤ k := j.isLt
        have h2 : j.val + 1 ≤ k + 1 := by omega
        simp [h1, h2]
      rw [hprev, ih k le_rfl]
      have hself : k + 1 ≤ k + 1 := le_rfl
      simp only [hself, decide_true, Bool.toNat_true, Nat.cast_one, mul_one]
      omega

/-- `xorCircuit k` computes `Cslib.parity k` identically. -/
@[simp]
theorem eval_xorCircuit (k : ℕ) (x : BitString k) :
    (xorCircuit k).eval x 0 = Cslib.parity k x := by
  rw [Cslib.parity_eq_decide_weight]
  change decide ((1 : ℤ) ≤ ∑ j : Fin k, (if j.val % 2 = 0 then (1 : ℤ) else -1) *
    (((IntThresholdGate.ofCountThreshold k (j.val + 1)).eval x).toNat : ℤ)) =
    decide (Cslib.BitString.weight x % 2 = 1)
  have hlayer : ∀ j : Fin k,
      (IntThresholdGate.ofCountThreshold k (j.val + 1)).eval x =
        decide (j.val + 1 ≤ Cslib.BitString.weight x) := by
    intro j
    rw [IntThresholdGate.eval_ofCountThreshold, Cslib.threshold_apply]
  simp_rw [hlayer]
  have hw : Cslib.BitString.weight x ≤ k := by simpa using Cslib.BitString.weight_le x
  rw [alternating_sum_threshold k (Cslib.BitString.weight x) hw]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

/-- `xorCircuit k` has exact depth `2`. -/
@[simp]
theorem depth_xorCircuit (k : ℕ) : (xorCircuit k).depth = 2 := rfl

/-- `xorCircuit k` has exact width `k` for `1 ≤ k`. -/
theorem width_xorCircuit {k : ℕ} (hk : 1 ≤ k) : (xorCircuit k).width = k := by
  simp [xorCircuit, hk]

/-- `xorCircuit k` has `k + 1` threshold gates. -/
@[simp]
theorem gateCount_xorCircuit (k : ℕ) : (xorCircuit k).gateCount = k + 1 := by
  simp [xorCircuit]

/-- 2-layer threshold circuit computing bitwise XOR of two `r`-bit vectors `u, v : BitString r`
(width `2 * r`, depth `2`). -/
@[expose]
def vecXorCircuit (r : ℕ) : LayeredThresholdCircuit (r + r) r :=
  .cons
    ⟨fun idx : Fin (r + r) ↦
      let i : Fin r := ⟨idx.val / 2, by omega⟩
      let thr : ℤ := if idx.val % 2 = 0 then 1 else 2
      ⟨fun j : Fin (r + r) ↦
        (if j = Fin.castAdd r i then 1 else 0) + (if j = Fin.natAdd r i then 1 else 0), thr⟩⟩
    (.single ⟨fun i : Fin r ↦
      IntThresholdGate.inhib ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val, by omega⟩⟩)

/-- `vecXorCircuit r` computes exact bitwise XOR `fun i ↦ u i ^^ v i`. -/
@[simp]
theorem eval_vecXorCircuit (r : ℕ) (u v : BitString r) :
    (vecXorCircuit r).eval (Fin.append u v) = fun i ↦ u i ^^ v i := by
  funext i
  simp only [vecXorCircuit, eval_cons, eval_single, ThresholdLayer.eval,
    IntThresholdGate.eval_inhib]
  have heval_pair : ∀ (idx : Fin (r + r)),
      (⟨fun j : Fin (r + r) ↦
          (if j = Fin.castAdd r ⟨idx.val / 2, by omega⟩ then (1 : ℤ) else 0) +
          (if j = Fin.natAdd r ⟨idx.val / 2, by omega⟩ then 1 else 0),
        if idx.val % 2 = 0 then 1 else 2⟩ : IntThresholdGate (r + r)).eval (Fin.append u v) =
      decide ((if idx.val % 2 = 0 then (1 : ℤ) else 2) ≤
        ((u ⟨idx.val / 2, by omega⟩).toNat : ℤ) + ((v ⟨idx.val / 2, by omega⟩).toNat : ℤ)) := by
    intro idx
    unfold IntThresholdGate.eval
    congr 1
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.append_left, Fin.append_right]
  rw [heval_pair ⟨2 * i.val + 1, by omega⟩, heval_pair ⟨2 * i.val, by omega⟩]
  have h1 : (2 * i.val + 1) / 2 = i.val := by omega
  have h2 : (2 * i.val) / 2 = i.val := by omega
  have h3 : (2 * i.val + 1) % 2 = 1 := by omega
  have h4 : (2 * i.val) % 2 = 0 := by omega
  simp only [h1, h2, h3, h4, Fin.eta]
  cases hu : u i <;> cases hv : v i <;> decide

/-- `vecXorCircuit r` has depth `2`. -/
@[simp]
theorem depth_vecXorCircuit (r : ℕ) : (vecXorCircuit r).depth = 2 := rfl

/-- `vecXorCircuit r` has width `2 * r`. -/
@[simp]
theorem width_vecXorCircuit (r : ℕ) : (vecXorCircuit r).width = 2 * r := by
  simp only [vecXorCircuit, width_cons, width_single]
  omega

/-- `vecXorCircuit r` has `3 * r` threshold gates. -/
@[simp]
theorem gateCount_vecXorCircuit (r : ℕ) : (vecXorCircuit r).gateCount = 3 * r := by
  simp only [vecXorCircuit, gateCount_cons, gateCount_single]
  ring

/-! ### 5. Semantic Embedding into `Cslib.Circuits.Circuit` -/

/-- Arity of `g.toWeightedOp` in `WeightedThreshold.signature` is `m`. -/
theorem arity_toWeightedOp {m : ℕ} (g : IntThresholdGate m) :
    Cslib.Circuits.Boolean.WeightedThreshold.signature.Arity g.toWeightedOp = m := rfl

/-- Convert a single `ThresholdLayer inW outW` into a `Cslib.Circuits.Circuit` over
`WeightedThreshold.signature` using `Circuit.pi` and `Circuit.oneGate`. -/
@[expose]
def toCslibLayer {inW outW : ℕ} (L : ThresholdLayer inW outW) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.WeightedThreshold.signature inW outW :=
  Cslib.Circuits.Circuit.pi fun j ↦
    Cslib.Circuits.Circuit.oneGate (L.gates j).toWeightedOp
      (Fin.cast (arity_toWeightedOp (L.gates j)))

/-- `toCslibLayer L` evaluates identically to `L.eval`. -/
theorem eval_toCslibLayer {inW outW : ℕ} (L : ThresholdLayer inW outW) (x : BitString inW) :
    (toCslibLayer L).eval Cslib.Circuits.Boolean.WeightedThreshold.interpretation x = L.eval x := by
  funext j
  rw [toCslibLayer, Cslib.Circuits.Circuit.eval_pi]
  dsimp only
  rw [Cslib.Circuits.Circuit.eval_oneGate]
  exact ((L.gates j).eval_eq_weightedThreshold x).symm

/-- `toCslibLayer L` has size `outW`. -/
@[simp]
theorem size_toCslibLayer {inW outW : ℕ} (L : ThresholdLayer inW outW) :
    (toCslibLayer L).size = outW := by
  rw [toCslibLayer, Cslib.Circuits.Circuit.size_pi]
  simp [Cslib.Circuits.Circuit.size_oneGate]

/-- `toCslibLayer L` has depth at most `1`. -/
theorem depth_toCslibLayer_le {inW outW : ℕ} (L : ThresholdLayer inW outW) :
    (toCslibLayer L).depth ≤ 1 := by
  rw [toCslibLayer]
  refine Cslib.Circuits.Circuit.depth_pi_le _ fun j ↦ ?_
  rw [Cslib.Circuits.Circuit.depth_oneGate]

/-- Embed any `LayeredThresholdCircuit n m` into `Cslib.Circuits.Circuit` over
`WeightedThreshold.signature`. -/
@[expose]
def toCslibCircuit : {n m : ℕ} → LayeredThresholdCircuit n m →
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.WeightedThreshold.signature n m
  | _, _, .nil _ => Cslib.Circuits.Circuit.wiring _ id
  | _, _, .cons L rest => rest.toCslibCircuit.comp (toCslibLayer L)

/-- Semantic agreement: evaluating `c.toCslibCircuit` in `Cslib`'s `WeightedThreshold` circuit
model equals `c.eval` identically. -/
theorem eval_toCslibCircuit {n m : ℕ} (c : LayeredThresholdCircuit n m) (x : BitString n) :
    c.toCslibCircuit.eval Cslib.Circuits.Boolean.WeightedThreshold.interpretation x = c.eval x := by
  induction c with
  | nil _ =>
    simp [toCslibCircuit, Cslib.Circuits.Circuit.eval_wiring]
  | cons L rest ih =>
    rw [toCslibCircuit, Cslib.Circuits.Circuit.eval_comp, eval_toCslibLayer, ih, eval_cons]

/-- The gate count of `c.toCslibCircuit` equals `c.gateCount`. -/
@[simp]
theorem size_toCslibCircuit {n m : ℕ} (c : LayeredThresholdCircuit n m) :
    c.toCslibCircuit.size = c.gateCount := by
  induction c with
  | nil _ => rfl
  | cons L rest ih =>
    rw [toCslibCircuit, Cslib.Circuits.Circuit.size_comp, size_toCslibLayer, ih, gateCount_cons]

/-- The DAG depth of `c.toCslibCircuit` is bounded above by the layered circuit depth `c.depth`. -/
theorem depth_toCslibCircuit_le {n m : ℕ} (c : LayeredThresholdCircuit n m) :
    c.toCslibCircuit.depth ≤ c.depth := by
  induction c with
  | nil _ =>
    simp [toCslibCircuit, Cslib.Circuits.Circuit.depth_wiring]
  | cons L rest ih =>
    have hcomp := Cslib.Circuits.Circuit.depth_comp_le rest.toCslibCircuit (toCslibLayer L)
    have hlay := depth_toCslibLayer_le L
    simp only [toCslibCircuit, depth_cons]
    omega

end LayeredThresholdCircuit

end Papers.arxiv_2606_29389
