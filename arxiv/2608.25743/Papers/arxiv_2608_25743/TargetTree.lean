module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.SequentialProbing
public import Papers.arxiv_2608_25743.NodeDataLaw
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Data.Finset.Sort

/-!
# Target-Tree Unrolling and Invariant Sequential Probing Calculus

This module develops unrolled computation trees (`TargetTree`), invariant-carrying sequential
product-measure bounds (`traceBranchU`, `*_inv`), and elementary uniform sampling/tree cost
bounds used by `probeTree` in `TreeProbing` for Lemma 2 and Lemma 16 of Kohler, Krzyżak, and
Molinero Römer (`arXiv:2608.25743v1`).

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.1 (Proof of Lemma , Steps 2–3, lines 1724–1830): tree unrolling,
  without-replacement invariant calculus, and uniform matching bounds.
- Section 5.8 (Proof of Lemma , lines 4730–4790): manifold-scaled single-tree
  matching prerequisites.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_25743

/-! ### Section 1: Target Trees and Network Unrolling -/

section TargetTrees

/-- Unrolled computation tree of depth `l` with input dimension `d` and hidden fan-in `r`. -/
inductive TargetTree (d r : ℕ) : ℕ → Type
  | leaf : (Fin d → ℝ) → ℝ → TargetTree d r 0
  | node {l : ℕ} : (Fin r → TargetTree d r l) → (Fin r → ℝ) → ℝ → TargetTree d r (l + 1)

/-- Evaluate a `TargetTree d r l` at `x : EuclideanSpace ℝ (Fin d)` using `Real.sigmoid`. -/
noncomputable def TargetTree.eval {d r : ℕ} :
    {l : ℕ} → TargetTree d r l → EuclideanSpace ℝ (Fin d) → ℝ
  | _, .leaf wt b => fun x ↦ Real.sigmoid ((∑ j : Fin d, wt j * x j) + b)
  | _, .node children w b =>
    fun x ↦ Real.sigmoid ((∑ c : Fin r, w c * (children c).eval x) + b)

@[simp]
lemma TargetTree.eval_leaf {d r : ℕ} (wt : Fin d → ℝ) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (TargetTree.leaf (r := r) wt b).eval x =
      Real.sigmoid ((∑ j : Fin d, wt j * x j) + b) := rfl

@[simp]
lemma TargetTree.eval_node {d r l : ℕ} (children : Fin r → TargetTree d r l)
    (w : Fin r → ℝ) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (TargetTree.node children w b).eval x =
      Real.sigmoid ((∑ c : Fin r, w c * (children c).eval x) + b) := rfl

/-- Evaluation of any `TargetTree` is nonnegative. -/
theorem TargetTree.eval_nonneg {d r : ℕ} :
    ∀ {l : ℕ} (t : TargetTree d r l) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ t.eval x
  | _, .leaf _wt _b, _x => Real.sigmoid_nonneg _
  | _, .node _children _w _b, _x => Real.sigmoid_nonneg _

/-- Evaluation of any `TargetTree` is at most `1`. -/
theorem TargetTree.eval_le_one {d r : ℕ} :
    ∀ {l : ℕ} (t : TargetTree d r l) (x : EuclideanSpace ℝ (Fin d)), t.eval x ≤ 1
  | _, .leaf _wt _b, _x => Real.sigmoid_le_one _
  | _, .node _children _w _b, _x => Real.sigmoid_le_one _

/-- Absolute evaluation of any `TargetTree` is bounded by `1`. -/
theorem TargetTree.abs_eval_le_one {d r : ℕ} {l : ℕ} (t : TargetTree d r l)
    (x : EuclideanSpace ℝ (Fin d)) : |t.eval x| ≤ 1 := by
  rw [abs_of_nonneg (t.eval_nonneg x)]
  exact t.eval_le_one x

/-- Parameter range predicate for `TargetTree`: leaf weights/biases bounded by `A` and internal
weights/biases bounded by `B`. -/
def TargetTree.InRange {d r : ℕ} (A B : ℝ) : {l : ℕ} → TargetTree d r l → Prop
  | _, .leaf wt b => (∀ j, |wt j| ≤ A) ∧ |b| ≤ A
  | _, .node children w b => (∀ c, (children c).InRange A B) ∧ (∀ c, |w c| ≤ B) ∧ |b| ≤ B

@[simp]
lemma TargetTree.inRange_leaf {d r : ℕ} (A B : ℝ) (wt : Fin d → ℝ) (b : ℝ) :
    (TargetTree.leaf (r := r) wt b).InRange A B ↔ (∀ j, |wt j| ≤ A) ∧ |b| ≤ A := Iff.rfl

@[simp]
lemma TargetTree.inRange_node {d r l : ℕ} (A B : ℝ) (children : Fin r → TargetTree d r l)
    (w : Fin r → ℝ) (b : ℝ) :
    (TargetTree.node children w b).InRange A B ↔
      (∀ c, (children c).InRange A B) ∧ (∀ c, |w c| ≤ B) ∧ |b| ≤ B := Iff.rfl

/-- Unroll a depth-`L`, width-`r` weight vector `w` from layer `l < L`, neuron `i`, into a
computation tree `TargetTree d r l`. -/
def unrollWeightVec {d L r : ℕ} (w : WeightVec d L r) :
    (l : ℕ) → l < L → Fin r → TargetTree d r l
  | 0, _, i => .leaf (fun j ↦ w (.inputW i j)) (w (.inputB i))
  | l' + 1, hl, i =>
    .node (fun c ↦ unrollWeightVec w l' (by omega) c)
      (fun c ↦ w (.hiddenW ⟨l', by omega⟩ i c)) (w (.hiddenB ⟨l', by omega⟩ i))

/-- Evaluating the unrolled weight vector agrees with `evalLayerNet`. -/
theorem TargetTree.eval_unrollWeightVec {d L r : ℕ} (w : WeightVec d L r) :
    ∀ (l : ℕ) (hl : l < L) (i : Fin r) (x : EuclideanSpace ℝ (Fin d)),
      (unrollWeightVec w l hl i).eval x = evalLayerNet w l i x
  | 0, _, i, x => by
    rw [unrollWeightVec, TargetTree.eval_leaf, evalLayerNet_zero]
  | l' + 1, hl, i, x => by
    have hlt : l' < L - 1 := by omega
    rw [unrollWeightVec, TargetTree.eval_node, evalLayerNet_succ w hlt]
    congr 2
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [TargetTree.eval_unrollWeightVec w l' (by omega) c x]

/-- Uniform weight bounds on `w` imply `InRange A B` on the unrolled tree. -/
theorem TargetTree.inRange_unrollWeightVec {d L r : ℕ} {A B : ℝ} (w : WeightVec d L r)
    (hw_inW : ∀ i j, |w (.inputW i j)| ≤ A) (hw_inB : ∀ i, |w (.inputB i)| ≤ A)
    (hw_hidW : ∀ l' i k, |w (.hiddenW l' i k)| ≤ B) (hw_hidB : ∀ l' i, |w (.hiddenB l' i)| ≤ B) :
    ∀ (l : ℕ) (hl : l < L) (i : Fin r), (unrollWeightVec w l hl i).InRange A B
  | 0, _, i => by
    rw [unrollWeightVec, TargetTree.inRange_leaf]
    exact ⟨fun j ↦ hw_inW i j, hw_inB i⟩
  | l' + 1, hl, i => by
    rw [unrollWeightVec, TargetTree.inRange_node]
    exact ⟨fun c ↦ TargetTree.inRange_unrollWeightVec w hw_inW hw_inB hw_hidW hw_hidB l'
      (by omega) c, fun c ↦ hw_hidW ⟨l', by omega⟩ i c, hw_hidB ⟨l', by omega⟩ i⟩

end TargetTrees

/-! ### Section 2: Trace-Local State-Dependent Branching and Invariant Calculus -/

section TraceBranchUAndInv

/-- State-dependent trace-local branching step, allowing `goodU` to inspect the current visited
coordinate set `U`. -/
def traceBranchU {ι γ : Type*} [DecidableEq ι] {β : ι → Type*}
    (p : ι) (goodU : Finset ι → β p → Bool) (tag : β p → γ)
    (R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι)
    (U : Finset ι) (z : ∀ i, β i) : Bool × Finset ι :=
  traceBranch p (goodU U) tag R_next U z

lemma traceBranchU_def {ι γ : Type*} [DecidableEq ι] {β : ι → Type*}
    (p : ι) (goodU : Finset ι → β p → Bool) (tag : β p → γ)
    (R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι)
    (U : Finset ι) (z : ∀ i, β i) :
    traceBranchU p goodU tag R_next U z = traceBranch p (goodU U) tag R_next U z := rfl

/-- `traceBranchU` preserves trace-locality when every branch continuation is trace-local. -/
theorem isPiTraceLocal_traceBranchU {ι γ : Type*} [DecidableEq ι] {β : ι → Type*}
    (p : ι) (goodU : Finset ι → β p → Bool) (tag : β p → γ)
    {R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hnext : ∀ g, IsPiTraceLocal (R_next g)) :
    IsPiTraceLocal (traceBranchU p goodU tag R_next) := fun U z ↦
  isPiTraceLocal_traceBranch p (goodU U) tag hnext U z

/-- Measurability of `traceBranchU` for finite tag type `γ`. -/
theorem measurable_traceBranchU {ι γ : Type*} [DecidableEq ι] [Finite γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (p : ι) (goodU : Finset ι → β p → Bool) (tag : β p → γ)
    {R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hmg : ∀ U, Measurable (goodU U)) (hmt : Measurable tag)
    (hmr : ∀ g U, Measurable (R_next g U)) (U : Finset ι) :
    Measurable (traceBranchU p goodU tag R_next U) :=
  measurable_traceBranch p (goodU U) tag (hmg U) hmt hmr U

/-- Probability lower bound for `traceBranchU` over a finite set of allowed tags `G`. -/
theorem measureReal_pi_traceBranchU_ge {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ι) (goodU : Finset ι → β p → Bool) (tag : β p → γ)
    {R_next : γ → Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hnext : ∀ g, IsPiTraceLocal (R_next g))
    (hmg : ∀ U, Measurable (goodU U)) (hmt : Measurable tag)
    (hmr : ∀ g U, Measurable (R_next g U))
    {U : Finset ι} (hpU : p ∉ U) (G : Finset γ) {q₁ q₂ : ℝ}
    (hq1 : q₁ ≤ ∑ g ∈ G, (ν p).real {v | goodU U v = true ∧ tag v = g})
    (hq2 : ∀ g ∈ G, q₂ ≤ (Measure.pi ν).real {z | (R_next g (insert p U) z).1 = true})
    (hq2_nn : 0 ≤ q₂) :
    q₁ * q₂ ≤ (Measure.pi ν).real {z | (traceBranchU p goodU tag R_next U z).1 = true} :=
  measureReal_pi_traceBranch_ge ν p (goodU U) tag hnext (hmg U) hmt hmr hpU G hq1 hq2 hq2_nn

private noncomputable def guardReader {ι : Type*} {β : ι → Type*}
    (Inv : Finset ι → Prop) (R : Finset ι → (∀ i, β i) → Bool × Finset ι) :
    Finset ι → (∀ i, β i) → Bool × Finset ι :=
  fun U z ↦ @ite _ (Inv U) (Classical.propDecidable _) (R U z) (true, U)

private lemma isPiTraceLocal_guardReader {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    (Inv : Finset ι → Prop) {R : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (hR : IsPiTraceLocal R) : IsPiTraceLocal (guardReader Inv R) := fun U z ↦ by
  dsimp [guardReader]
  split_ifs with hU
  · exact hR U z
  · exact ⟨Subset.rfl, fun _ _ ↦ rfl⟩

private lemma measurable_guardReader {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (Inv : Finset ι → Prop)
    {R : Finset ι → (∀ i, β i) → Bool × Finset ι} (hm : ∀ U, Measurable (R U)) (U : Finset ι) :
    Measurable (guardReader Inv R U) := by
  by_cases hU : Inv U
  · have hEq : guardReader Inv R U = R U := funext fun z ↦ by simp [guardReader, hU]
    rw [hEq]; exact hm U
  · have hEq : guardReader Inv R U = fun _ ↦ (true, U) :=
      funext fun z ↦ by simp [guardReader, hU]
    rw [hEq]; exact measurable_const

private lemma guardReader_fail_le {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (μ : Measure (∀ i, β i))
    (Inv : Finset ι → Prop) {R : Finset ι → (∀ i, β i) → Bool × Finset ι}
    {U : Finset ι} {q : ℝ} (hq_nn : 0 ≤ q)
    (hq : Inv U → μ.real {z | (R U z).1 = false} ≤ q) :
    μ.real {z | (guardReader Inv R U z).1 = false} ≤ q := by
  by_cases hU : Inv U
  · simpa [guardReader, hU] using hq hU
  · have hEmp : {z : ∀ i, β i | (guardReader Inv R U z).1 = false} = ∅ := by
      ext z; simp [guardReader, hU]
    rw [hEmp, measureReal_empty]; exact hq_nn

private lemma sum_fin_shift_inv {m : ℕ} (K : Fin (m + 1) → ℕ) (c : Fin m) :
    ∑ j : Fin c.succ.val, K ⟨j.val, by omega⟩ =
      K 0 + ∑ j : Fin c.val, K (⟨j.val, by omega⟩ : Fin m).succ := by
  have h1 := Fin.sum_univ_succ (fun j : Fin (c.val + 1) ↦ K ⟨j.val, by omega⟩)
  refine h1.trans ?_
  congr 1

/-- Invariant-carrying product lower bound for sequential conjunction (`bind`) of trace-local
readers. -/
theorem measureReal_pi_seq_bind_ge_inv {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : let _ := Classical.decEq ι; IsPiTraceLocal R₁)
    (h2 : let _ := Classical.decEq ι; IsPiTraceLocal R₂)
    (hm1 : ∀ U, Measurable (R₁ U)) (hm2 : ∀ U, Measurable (R₂ U))
    {U₀ : Finset ι} {K₁ : ℕ} (Inv : Finset ι → Prop)
    (hinv : ∀ z, Inv (R₁ U₀ z).2)
    (hcard1 : ∀ z, (R₁ U₀ z).2.card ≤ U₀.card + K₁)
    {p₁ p₂ : ℝ} (hp1 : p₁ ≤ (Measure.pi ν).real {z | (R₁ U₀ z).1 = true})
    (hp2 : ∀ U₁, Inv U₁ → U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₁ →
      p₂ ≤ (Measure.pi ν).real {z | (R₂ U₁ z).1 = true})
    (hp2_nn : 0 ≤ p₂) :
    p₁ * p₂ ≤ (Measure.pi ν).real
      {z | (let res := R₁ U₀ z; if res.1 then R₂ res.2 z else (false, res.2)).1 = true} := by
  let _ := Classical.decEq ι
  by_cases hp1_pos : 0 < p₁
  · have hpos_m : 0 < (Measure.pi ν).real {z | (R₁ U₀ z).1 = true} := hp1_pos.trans_le hp1
    have hne : ({z : ∀ i, β i | (R₁ U₀ z).1 = true}).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, measureReal_empty] at hpos_m
      exact lt_irrefl 0 hpos_m
    obtain ⟨z₀, _⟩ := hne
    have hp2_le1 : p₂ ≤ 1 :=
      (hp2 (R₁ U₀ z₀).2 (hinv z₀) (h1 U₀ z₀).1 (hcard1 z₀)).trans measureReal_le_one
    have hp2' : ∀ U₁, U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₁ →
        p₂ ≤ (Measure.pi ν).real {z | (guardReader Inv R₂ U₁ z).1 = true} := fun U₁ hs hc ↦ by
      by_cases hU : Inv U₁
      · simpa [guardReader, hU] using hp2 U₁ hU hs hc
      · have hUniv : {z : ∀ i, β i | (guardReader Inv R₂ U₁ z).1 = true} = Set.univ := by
          ext z; simp [guardReader, hU]
        rw [hUniv, probReal_univ]; exact hp2_le1
    have hres := measureReal_pi_seq_bind_ge ν h1 (isPiTraceLocal_guardReader Inv h2)
      hm1 (measurable_guardReader Inv hm2) hcard1 hp1 hp2' hp2_nn
    have hset : {z | (let res := R₁ U₀ z; if res.1 then guardReader Inv R₂ res.2 z
          else (false, res.2)).1 = true} =
        {z | (let res := R₁ U₀ z; if res.1 then R₂ res.2 z else (false, res.2)).1 = true} := by
      ext z; dsimp; split_ifs with h1t
      · simp [guardReader, hinv z]
      · rfl
    rwa [← hset]
  · have hp1_le : p₁ ≤ 0 := not_lt.mp hp1_pos
    exact (mul_nonpos_of_nonpos_of_nonneg hp1_le hp2_nn).trans measureReal_nonneg

/-- Invariant-carrying union-bound failure estimate for sequential conjunction (`bind`). -/
theorem measureReal_pi_seq_bind_fail_le_inv {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : let _ := Classical.decEq ι; IsPiTraceLocal R₁)
    (h2 : let _ := Classical.decEq ι; IsPiTraceLocal R₂)
    (hm1 : ∀ U, Measurable (R₁ U)) (hm2 : ∀ U, Measurable (R₂ U))
    {U₀ : Finset ι} {K₁ : ℕ} (Inv : Finset ι → Prop)
    (hinv : ∀ z, Inv (R₁ U₀ z).2)
    (hcard1 : ∀ z, (R₁ U₀ z).2.card ≤ U₀.card + K₁)
    {q₁ q₂ : ℝ} (hq1 : (Measure.pi ν).real {z | (R₁ U₀ z).1 = false} ≤ q₁)
    (hq2 : ∀ U₁, Inv U₁ → U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₁ →
      (Measure.pi ν).real {z | (R₂ U₁ z).1 = false} ≤ q₂)
    (hq2_nn : 0 ≤ q₂) :
    (Measure.pi ν).real
        {z | (let res := R₁ U₀ z; if res.1 then R₂ res.2 z else (false, res.2)).1 = false} ≤
      q₁ + q₂ := by
  let _ := Classical.decEq ι
  have hres := measureReal_pi_seq_bind_fail_le ν h1 (isPiTraceLocal_guardReader Inv h2)
    hm1 (measurable_guardReader Inv hm2) hcard1 hq1
    (fun U₁ hs hc ↦ guardReader_fail_le (Measure.pi ν) Inv hq2_nn (fun hU ↦ hq2 U₁ hU hs hc))
    hq2_nn
  have hset : {z | (let res := R₁ U₀ z; if res.1 then guardReader Inv R₂ res.2 z
        else (false, res.2)).1 = false} =
      {z | (let res := R₁ U₀ z; if res.1 then R₂ res.2 z else (false, res.2)).1 = false} := by
    ext z; dsimp; split_ifs with h1t
    · simp [guardReader, hinv z]
    · rfl
  rwa [← hset]

/-- Invariant-carrying product failure estimate for sequential disjunction (`or`). -/
theorem measureReal_pi_seq_or_fail_le_inv {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)]
    {R₁ R₂ : Finset ι → (∀ i, β i) → Bool × Finset ι}
    (h1 : let _ := Classical.decEq ι; IsPiTraceLocal R₁)
    (h2 : let _ := Classical.decEq ι; IsPiTraceLocal R₂)
    (hm1 : ∀ U, Measurable (R₁ U)) (hm2 : ∀ U, Measurable (R₂ U))
    {U₀ : Finset ι} {K₁ : ℕ} (Inv : Finset ι → Prop)
    (hinv : ∀ z, Inv (R₁ U₀ z).2)
    (hcard1 : ∀ z, (R₁ U₀ z).2.card ≤ U₀.card + K₁)
    {q₁ q₂ : ℝ} (hq1 : (Measure.pi ν).real {z | (R₁ U₀ z).1 = false} ≤ q₁)
    (hq2 : ∀ U₁, Inv U₁ → U₀ ⊆ U₁ → U₁.card ≤ U₀.card + K₁ →
      (Measure.pi ν).real {z | (R₂ U₁ z).1 = false} ≤ q₂)
    (hq2_nn : 0 ≤ q₂) :
    (Measure.pi ν).real
        {z | (let res := R₁ U₀ z; if res.1 then (true, res.2) else R₂ res.2 z).1 = false} ≤
      q₁ * q₂ := by
  let _ := Classical.decEq ι
  have hres := measureReal_pi_seq_or_fail_le ν h1 (isPiTraceLocal_guardReader Inv h2)
    hm1 (measurable_guardReader Inv hm2) hcard1 hq1
    (fun U₁ hs hc ↦ guardReader_fail_le (Measure.pi ν) Inv hq2_nn (fun hU ↦ hq2 U₁ hU hs hc))
    hq2_nn
  have hset : {z | (let res := R₁ U₀ z; if res.1 then (true, res.2)
        else guardReader Inv R₂ res.2 z).1 = false} =
      {z | (let res := R₁ U₀ z; if res.1 then (true, res.2) else R₂ res.2 z).1 = false} := by
    ext z; dsimp; split_ifs with h1t
    · rfl
    · simp [guardReader, hinv z]
  rwa [← hset]

/-- Invariant-carrying product lower bound on the success probability of `traceSeq`. -/
theorem measureReal_pi_traceSeq_ge_inv {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ)
      (p : Fin m → ℝ) (Inv : ℕ → Finset ι → Prop),
      (let _ := Classical.decEq ι; ∀ c, IsPiTraceLocal (R c)) →
      (∀ c U, Measurable (R c U)) →
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      (∀ c, 0 ≤ p c) →
      (∀ (c : Fin m) U z, Inv c.val U → Inv (c.val + 1) (R c U z).2) →
      ∀ (U₀ : Finset ι) (B : ℕ),
      Inv 0 U₀ →
      (∀ (c : Fin m) (U : Finset ι), Inv c.val U → U₀ ⊆ U →
        U.card ≤ B + ∑ j : Fin c.val, K ⟨j.val, by omega⟩ →
        p c ≤ (Measure.pi ν).real {z | (R c U z).1 = true}) →
      U₀.card ≤ B →
      ∏ c : Fin m, p c ≤ (Measure.pi ν).real {z | (traceSeq m R U₀ z).1 = true}
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [traceSeq, probReal_univ]
  | m + 1, R, K, p, Inv, hloc, hmeas, hcard, hp_nn, hstep, U₀, B, hinv0, hp_bd, hU₀B => by
    let _ := Classical.decEq ι
    have ih := fun U₁ (hinv1 : Inv 1 U₁) (hUsub : U₀ ⊆ U₁) (hUcard : U₁.card ≤ U₀.card + K 0) ↦
      measureReal_pi_traceSeq_ge_inv ν m (fun c ↦ R c.succ) (fun c ↦ K c.succ) (fun c ↦ p c.succ)
        (fun k U ↦ Inv (k + 1) U)
        (fun c ↦ hloc c.succ) (fun c ↦ hmeas c.succ) (fun c ↦ hcard c.succ)
        (fun c ↦ hp_nn c.succ) (fun c U z hU ↦ hstep c.succ U z hU)
        U₁ (B + K 0) hinv1 (fun c U hInvU hU1 hUc ↦ by
          refine hp_bd c.succ U hInvU (hUsub.trans hU1) ?_
          have hsum := sum_fin_shift_inv K c
          omega) (by omega)
    have h0 : p 0 ≤ (Measure.pi ν).real {z | (R 0 U₀ z).1 = true} :=
      hp_bd 0 U₀ hinv0 Finset.Subset.rfl (Nat.le_trans hU₀B (Nat.le_add_right _ _))
    have hprod_nn : 0 ≤ ∏ c : Fin m, p c.succ := Finset.prod_nonneg fun c _ ↦ hp_nn c.succ
    rw [Fin.prod_univ_succ]
    exact measureReal_pi_seq_bind_ge_inv ν (hloc 0)
      (isPiTraceLocal_traceSeq m (fun c ↦ R c.succ) fun c ↦ hloc c.succ)
      (hmeas 0) (measurable_traceSeq m (fun c ↦ R c.succ) fun c ↦ hmeas c.succ)
      (Inv 1) (fun z ↦ hstep 0 U₀ z hinv0) (hcard 0 U₀) h0 ih hprod_nn

/-- Invariant-carrying union bound on the failure probability of `traceSeq`. -/
theorem measureReal_pi_traceSeq_fail_le_inv {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ)
      (q : Fin m → ℝ) (Inv : ℕ → Finset ι → Prop),
      (let _ := Classical.decEq ι; ∀ c, IsPiTraceLocal (R c)) →
      (∀ c U, Measurable (R c U)) →
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      (∀ c, 0 ≤ q c) →
      (∀ (c : Fin m) U z, Inv c.val U → Inv (c.val + 1) (R c U z).2) →
      ∀ (U₀ : Finset ι) (B : ℕ),
      Inv 0 U₀ →
      (∀ (c : Fin m) (U : Finset ι), Inv c.val U → U₀ ⊆ U →
        U.card ≤ B + ∑ j : Fin c.val, K ⟨j.val, by omega⟩ →
        (Measure.pi ν).real {z | (R c U z).1 = false} ≤ q c) →
      U₀.card ≤ B →
      (Measure.pi ν).real {z | (traceSeq m R U₀ z).1 = false} ≤ ∑ c : Fin m, q c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [traceSeq]
  | m + 1, R, K, q, Inv, hloc, hmeas, hcard, hq_nn, hstep, U₀, B, hinv0, hq_bd, hU₀B => by
    let _ := Classical.decEq ι
    have ih := fun U₁ (hinv1 : Inv 1 U₁) (hUsub : U₀ ⊆ U₁) (hUcard : U₁.card ≤ U₀.card + K 0) ↦
      measureReal_pi_traceSeq_fail_le_inv ν m (fun c ↦ R c.succ) (fun c ↦ K c.succ)
        (fun c ↦ q c.succ) (fun k U ↦ Inv (k + 1) U)
        (fun c ↦ hloc c.succ) (fun c ↦ hmeas c.succ) (fun c ↦ hcard c.succ)
        (fun c ↦ hq_nn c.succ) (fun c U z hU ↦ hstep c.succ U z hU)
        U₁ (B + K 0) hinv1 (fun c U hInvU hU1 hUc ↦ by
          refine hq_bd c.succ U hInvU (hUsub.trans hU1) ?_
          have hsum := sum_fin_shift_inv K c
          omega) (by omega)
    have h0 : (Measure.pi ν).real {z | (R 0 U₀ z).1 = false} ≤ q 0 :=
      hq_bd 0 U₀ hinv0 Finset.Subset.rfl (Nat.le_trans hU₀B (Nat.le_add_right _ _))
    have hsum_nn : 0 ≤ ∑ c : Fin m, q c.succ := Finset.sum_nonneg fun c _ ↦ hq_nn c.succ
    rw [Fin.sum_univ_succ]
    exact measureReal_pi_seq_bind_fail_le_inv ν (hloc 0)
      (isPiTraceLocal_traceSeq m (fun c ↦ R c.succ) fun c ↦ hloc c.succ)
      (hmeas 0) (measurable_traceSeq m (fun c ↦ R c.succ) fun c ↦ hmeas c.succ)
      (Inv 1) (fun z ↦ hstep 0 U₀ z hinv0) (hcard 0 U₀) h0 ih hsum_nn

/-- Invariant-carrying product bound on the failure probability of `traceOr`. -/
theorem measureReal_pi_traceOr_fail_le_inv {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Nonempty (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι) (K : Fin m → ℕ)
      (q : Fin m → ℝ) (Inv : ℕ → Finset ι → Prop),
      (let _ := Classical.decEq ι; ∀ c, IsPiTraceLocal (R c)) →
      (∀ c U, Measurable (R c U)) →
      (∀ c U z, (R c U z).2.card ≤ U.card + K c) →
      (∀ c, 0 ≤ q c) →
      (∀ (c : Fin m) U z, Inv c.val U → Inv (c.val + 1) (R c U z).2) →
      ∀ (U₀ : Finset ι) (B : ℕ),
      Inv 0 U₀ →
      (∀ (c : Fin m) (U : Finset ι), Inv c.val U → U₀ ⊆ U →
        U.card ≤ B + ∑ j : Fin c.val, K ⟨j.val, by omega⟩ →
        (Measure.pi ν).real {z | (R c U z).1 = false} ≤ q c) →
      U₀.card ≤ B →
      (Measure.pi ν).real {z | (traceOr m R U₀ z).1 = false} ≤ ∏ c : Fin m, q c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [traceOr, probReal_univ]
  | m + 1, R, K, q, Inv, hloc, hmeas, hcard, hq_nn, hstep, U₀, B, hinv0, hq_bd, hU₀B => by
    let _ := Classical.decEq ι
    have ih := fun U₁ (hinv1 : Inv 1 U₁) (hUsub : U₀ ⊆ U₁) (hUcard : U₁.card ≤ U₀.card + K 0) ↦
      measureReal_pi_traceOr_fail_le_inv ν m (fun c ↦ R c.succ) (fun c ↦ K c.succ)
        (fun c ↦ q c.succ) (fun k U ↦ Inv (k + 1) U)
        (fun c ↦ hloc c.succ) (fun c ↦ hmeas c.succ) (fun c ↦ hcard c.succ)
        (fun c ↦ hq_nn c.succ) (fun c U z hU ↦ hstep c.succ U z hU)
        U₁ (B + K 0) hinv1 (fun c U hInvU hU1 hUc ↦ by
          refine hq_bd c.succ U hInvU (hUsub.trans hU1) ?_
          have hsum := sum_fin_shift_inv K c
          omega) (by omega)
    have h0 : (Measure.pi ν).real {z | (R 0 U₀ z).1 = false} ≤ q 0 :=
      hq_bd 0 U₀ hinv0 Finset.Subset.rfl (Nat.le_trans hU₀B (Nat.le_add_right _ _))
    have hprod_nn : 0 ≤ ∏ c : Fin m, q c.succ := Finset.prod_nonneg fun c _ ↦ hq_nn c.succ
    rw [Fin.prod_univ_succ]
    exact measureReal_pi_seq_or_fail_le_inv ν (hloc 0)
      (isPiTraceLocal_traceOr m (fun c ↦ R c.succ) fun c ↦ hloc c.succ)
      (hmeas 0) (measurable_traceOr m (fun c ↦ R c.succ) fun c ↦ hmeas c.succ)
      (Inv 1) (fun z ↦ hstep 0 U₀ z hinv0) (hcard 0 U₀) h0 ih hprod_nn

/-- Monotone step invariants are preserved through `traceOr`. -/
theorem traceOr_preserves_inv {ι : Type*} {β : ι → Type*}
    (Inv : ℕ → Finset ι → Prop)
    (hmono : ∀ i j U, i ≤ j → Inv i U → Inv j U) :
    ∀ (m : ℕ) (R : Fin m → Finset ι → (∀ i, β i) → Bool × Finset ι),
      (∀ (c : Fin m) U z, Inv c.val U → Inv (c.val + 1) (R c U z).2) →
      ∀ U z, Inv 0 U → Inv m (traceOr m R U z).2
  | 0, _, _, U, _, hinv0 => by simpa [traceOr] using hinv0
  | m + 1, R, hstep, U, z, hinv0 => by
    change Inv (m + 1) (let res := R 0 U z; if res.1 then (true, res.2)
      else traceOr m (fun c ↦ R c.succ) res.2 z).2
    dsimp only
    split_ifs with h1
    · exact hmono 1 (m + 1) (R 0 U z).2 (by omega) (hstep 0 U z hinv0)
    · exact traceOr_preserves_inv (fun k U' ↦ Inv (k + 1) U')
        (fun i j U' hij h ↦ hmono (i + 1) (j + 1) U' (by omega) h) m
        (fun c ↦ R c.succ) (fun c U' z' h ↦ hstep c.succ U' z' h) (R 0 U z).2 z
        (hstep 0 U z hinv0)

end TraceBranchUAndInv

/-! ### Section 3: Elementary Measure and Combinatorial Bounds -/

section MeasureAndCostBounds

/-- Lower bound on the `uniformIccMeasure R` probability of a ball `[t - ε, t + ε]` around any
point `t ∈ [-R, R]`. -/
theorem uniformIccMeasure_ball_ge {R ε t : ℝ} (hR : 0 < R) (hε0 : 0 ≤ ε) (hεR : ε ≤ R)
    (ht : |t| ≤ R) :
    ε / (2 * R) ≤ (uniformIccMeasure R).real {y : ℝ | |y - t| ≤ ε} := by
  have := isProbabilityMeasure_uniformIccMeasure hR
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  rcases le_total 0 t with ht0 | ht0
  · have hsub : Set.Icc (t - ε) t ⊆ {y : ℝ | |y - t| ≤ ε} := fun y hy ↦ by
      obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
      rw [Set.mem_ofPred_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hval := uniformIccMeasure_apply_Icc hR (a := t - ε) (b := t)
      (by linarith) (by linarith) ht2
    calc ε / (2 * R) = (t - (t - ε)) / (2 * R) := by ring
      _ = (uniformIccMeasure R).real (Set.Icc (t - ε) t) := hval.symm
      _ ≤ (uniformIccMeasure R).real {y : ℝ | |y - t| ≤ ε} := measureReal_mono hsub
  · have hsub : Set.Icc t (t + ε) ⊆ {y : ℝ | |y - t| ≤ ε} := fun y hy ↦ by
      obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
      rw [Set.mem_ofPred_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hval := uniformIccMeasure_apply_Icc hR (a := t) (b := t + ε)
      ht1 (by linarith) (by linarith)
    calc ε / (2 * R) = ((t + ε) - t) / (2 * R) := by ring
      _ = (uniformIccMeasure R).real (Set.Icc t (t + ε)) := hval.symm
      _ ≤ (uniformIccMeasure R).real {y : ℝ | |y - t| ≤ ε} := measureReal_mono hsub

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hax := ha x (Finset.mem_insert_self x s)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦
      (ha i (Finset.mem_insert_of_mem hi)).1
    have ih' := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

private lemma cast_descFactorial_eq_prod_range (n r : ℕ) :
    (n.descFactorial r : ℝ) = ∏ i ∈ Finset.range r, ((n - i : ℕ) : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]

/-- Probability that a uniformly chosen `r`-subset of `Fin r_n` is disjoint from `used` is at
least `1 / 2` whenever `used.card = 0` or `4 * r * used.card ≤ r_n`. -/
theorem uniformSubsetMeasure_disjoint_ge {r_n r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ r_n)
    (used : Finset (Fin r_n)) (hused : used.card = 0 ∨ 4 * r * used.card ≤ r_n) :
    (1 / 2 : ℝ) ≤
      (uniformSubsetMeasure r_n r).real {S : Finset (Fin r_n) | S.card = r ∧ Disjoint S used} := by
  have := isProbabilityMeasure_uniformSubsetMeasure hr
  let G : Finset (Finset (Fin r_n)) := (Finset.univ \ used).powersetCard r
  have hset : {S : Finset (Fin r_n) | S.card = r ∧ Disjoint S used} =
      ⋃ S ∈ G, ({S} : Set (Finset (Fin r_n))) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      exists_eq_right', G, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ,
      true_and]
    exact ⟨fun ⟨hc, hd⟩ ↦ ⟨hd, hc⟩, fun ⟨hd, hc⟩ ↦ ⟨hc, hd⟩⟩
  have hdisj : Set.PairwiseDisjoint (G : Set (Finset (Fin r_n)))
      (fun S ↦ ({S} : Set (Finset (Fin r_n)))) := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_singleton]
    exact hne
  have hmeas_single : ∀ S : Finset (Fin r_n), MeasurableSet ({S} : Set (Finset (Fin r_n))) :=
    fun _ ↦ MeasurableSet.singleton _
  have hcard_G : G.card = (r_n - used.card).choose r := by
    dsimp [G]
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hval : (uniformSubsetMeasure r_n r).real
        {S : Finset (Fin r_n) | S.card = r ∧ Disjoint S used} =
      ((r_n - used.card).choose r : ℝ) / (r_n.choose r : ℝ) := by
    rw [hset, measureReal_biUnion_finset hdisj (fun S _ ↦ hmeas_single S)]
    have hterm : ∀ S ∈ G, (uniformSubsetMeasure r_n r).real ({S} : Set (Finset (Fin r_n))) =
        (r_n.choose r : ℝ)⁻¹ := fun S hS ↦
      uniformSubsetMeasure_real_singleton (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_G, div_eq_mul_inv]
  rw [hval]
  rcases hused with hu0 | hu_le
  · rw [hu0, Nat.sub_zero, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne')]
    norm_num
  · by_cases hu_zero : used.card = 0
    · rw [hu_zero, Nat.sub_zero, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne')]
      norm_num
    · have hu1 : 1 ≤ used.card := Nat.pos_of_ne_zero hu_zero
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hratio : ((r_n - used.card).choose r : ℝ) / (r_n.choose r : ℝ) =
          ((r_n - used.card).descFactorial r : ℝ) / (r_n.descFactorial r : ℝ) := by
        have h1 : (r_n - used.card).descFactorial r = r.factorial * (r_n - used.card).choose r :=
          Nat.descFactorial_eq_factorial_mul_choose _ _
        have h2 : r_n.descFactorial r = r.factorial * r_n.choose r :=
          Nat.descFactorial_eq_factorial_mul_choose _ _
        have h1r : ((r_n - used.card).descFactorial r : ℝ) =
            (r.factorial : ℝ) * ((r_n - used.card).choose r : ℝ) := by exact_mod_cast h1
        have h2r : (r_n.descFactorial r : ℝ) = (r.factorial : ℝ) * (r_n.choose r : ℝ) := by
          exact_mod_cast h2
        rw [h1r, h2r, mul_div_mul_left _ _ hfac_pos.ne']
      have hrn_pos : (0 : ℝ) < (r_n : ℝ) := by
        exact_mod_cast (by nlinarith : 0 < r_n)
      have h2r_le : 2 * r ≤ r_n := by nlinarith
      have hur_le : used.card + r ≤ r_n := by nlinarith
      have hprod_eq : ((r_n - used.card).descFactorial r : ℝ) / (r_n.descFactorial r : ℝ) =
          ∏ i ∈ Finset.range r, (1 - (used.card : ℝ) / ((r_n - i : ℕ) : ℝ)) := by
        rw [cast_descFactorial_eq_prod_range, cast_descFactorial_eq_prod_range,
          ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hir : i < r := Finset.mem_range.mp hi
        have hden_pos : (0 : ℝ) < ((r_n - i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < r_n - i)
        have hsub : ((r_n - used.card - i : ℕ) : ℝ) =
            ((r_n - i : ℕ) : ℝ) - (used.card : ℝ) := by
          have hu_le_ni : used.card ≤ r_n - i := by omega
          have hi_le_rn : i ≤ r_n := by omega
          rw [show r_n - used.card - i = r_n - i - used.card by omega, Nat.cast_sub hu_le_ni]
        rw [hsub, sub_div, div_self hden_pos.ne']
      rw [hratio, hprod_eq]
      have ha_bd : ∀ i ∈ Finset.range r,
          0 ≤ (used.card : ℝ) / ((r_n - i : ℕ) : ℝ) ∧
            (used.card : ℝ) / ((r_n - i : ℕ) : ℝ) ≤ 1 := fun i hi ↦ by
        have hir : i < r := Finset.mem_range.mp hi
        have hden_pos : (0 : ℝ) < ((r_n - i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < r_n - i)
        refine ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le, ?_⟩
        rw [div_le_one hden_pos]
        exact_mod_cast (by omega : used.card ≤ r_n - i)
      have hsum_bd : ∑ i ∈ Finset.range r, (used.card : ℝ) / ((r_n - i : ℕ) : ℝ) ≤ 1 / 2 := by
        have hterm : ∀ i ∈ Finset.range r,
            (used.card : ℝ) / ((r_n - i : ℕ) : ℝ) ≤ 2 * (used.card : ℝ) / (r_n : ℝ) := by
          intro i hi
          have hir : i < r := Finset.mem_range.mp hi
          have hhalf : (r_n : ℝ) / 2 ≤ ((r_n - i : ℕ) : ℝ) := by
            have hle_i : 2 * i ≤ r_n := by omega
            have hi_rn : i ≤ r_n := by omega
            have : (r_n : ℝ) ≤ 2 * ((r_n - i : ℕ) : ℝ) := by
              rw [Nat.cast_sub hi_rn]
              have : (2 * i : ℝ) ≤ (r_n : ℝ) := by exact_mod_cast hle_i
              linarith
            linarith
          have hden_pos : (0 : ℝ) < (r_n : ℝ) / 2 := by positivity
          calc (used.card : ℝ) / ((r_n - i : ℕ) : ℝ)
              ≤ (used.card : ℝ) / ((r_n : ℝ) / 2) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hhalf
            _ = 2 * (used.card : ℝ) / (r_n : ℝ) := by ring
        calc ∑ i ∈ Finset.range r, (used.card : ℝ) / ((r_n - i : ℕ) : ℝ)
            ≤ ∑ _ ∈ Finset.range r, 2 * (used.card : ℝ) / (r_n : ℝ) := Finset.sum_le_sum hterm
          _ = (2 * (r : ℝ) * (used.card : ℝ)) / (r_n : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hrn_pos two_pos]
              have h4 : (4 : ℝ) * (r : ℝ) * (used.card : ℝ) ≤ (r_n : ℝ) := by exact_mod_cast hu_le
              linarith
      exact le_trans (by linarith) (one_sub_sum_le_prod_one_sub _ _ ha_bd)

/-- Maximum number of network nodes visited while probing a depth-`l`, fan-in-`r` tree. -/
def treeProbeCard (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => 1 + r * treeProbeCard r l

@[simp]
lemma treeProbeCard_zero (r : ℕ) : treeProbeCard r 0 = 1 := rfl

@[simp]
lemma treeProbeCard_succ (r l : ℕ) : treeProbeCard r (l + 1) = 1 + r * treeProbeCard r l := rfl

lemma treeProbeCard_pos (r l : ℕ) : 1 ≤ treeProbeCard r l := by
  cases l <;> simp [treeProbeCard]

/-- Upper bound `treeProbeCard r l ≤ (l + 1) * r ^ l` when `1 ≤ r`. -/
theorem treeProbeCard_le {r : ℕ} (hr : 1 ≤ r) : ∀ l : ℕ, treeProbeCard r l ≤ (l + 1) * r ^ l
  | 0 => by simp
  | l + 1 => by
    have ih := treeProbeCard_le hr l
    have hpow : 1 ≤ r ^ (l + 1) := Nat.one_le_pow (l + 1) r hr
    calc treeProbeCard r (l + 1) = 1 + r * treeProbeCard r l := rfl
      _ ≤ 1 + r * ((l + 1) * r ^ l) := Nat.add_le_add_left (Nat.mul_le_mul_left r ih) 1
      _ = 1 + (l + 1) * r ^ (l + 1) := by rw [pow_succ]; ring
      _ ≤ r ^ (l + 1) + (l + 1) * r ^ (l + 1) := Nat.add_le_add_right hpow _
      _ = (l + 2) * r ^ (l + 1) := by ring

/-- Total number of continuous scalar weights and biases matched while probing a depth-`l` tree. -/
def treeParamCost (d r : ℕ) : ℕ → ℕ
  | 0 => d + 1
  | l + 1 => (r + 1) + r * treeParamCost d r l

@[simp]
lemma treeParamCost_zero (d r : ℕ) : treeParamCost d r 0 = d + 1 := rfl

@[simp]
lemma treeParamCost_succ (d r l : ℕ) :
    treeParamCost d r (l + 1) = (r + 1) + r * treeParamCost d r l := rfl

/-- Upper bound `treeParamCost d r l ≤ (l + 1) * r ^ l * (d + 1)` when `1 ≤ d` and `1 ≤ r`. -/
theorem treeParamCost_le {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∀ l : ℕ, treeParamCost d r l ≤ (l + 1) * r ^ l * (d + 1)
  | 0 => by simp
  | l + 1 => by
    have ih := treeParamCost_le hd hr l
    have hpow : r ≤ r ^ (l + 1) := by
      calc r = 1 * r := (one_mul r).symm
        _ ≤ r ^ l * r := Nat.mul_le_mul_right r (Nat.one_le_pow l r hr)
        _ = r ^ (l + 1) := (pow_succ r l).symm
    have hnode : r + 1 ≤ r ^ (l + 1) * (d + 1) := by
      calc r + 1 ≤ 2 * r := by omega
        _ ≤ (d + 1) * r ^ (l + 1) := Nat.mul_le_mul (by omega) hpow
        _ = r ^ (l + 1) * (d + 1) := mul_comm _ _
    calc treeParamCost d r (l + 1) = (r + 1) + r * treeParamCost d r l := rfl
      _ ≤ (r + 1) + r * ((l + 1) * r ^ l * (d + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left r ih) _
      _ = (r + 1) + (l + 1) * r ^ (l + 1) * (d + 1) := by rw [pow_succ]; ring
      _ ≤ r ^ (l + 1) * (d + 1) + (l + 1) * r ^ (l + 1) * (d + 1) :=
          Nat.add_le_add_right hnode _
      _ = (l + 2) * r ^ (l + 1) * (d + 1) := by ring

end MeasureAndCostBounds

end Papers.arxiv_2608_25743
