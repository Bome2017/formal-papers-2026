module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Liu, Lihua Feng, Tingzeng Wu,
   "Bollobás-type inequalities for subspaces via weight invariance", arXiv:2603.25007,
   https://arxiv.org/abs/2603.25007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SetPair
public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Tuples
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Order.Prod.Lex.Basic

/-!
# Bollobás Set-Pairs Inequality and Weight-Invariance Proof of Tuza's Theorem

This module formalizes the two classical extremal set-family theorems from Section 1 of
Zhiyi Liu, Lihua Feng, and Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight
invariance* (`arXiv:2603.25007`), under standard Lean axioms:

1. **Bollobás's Set-Pairs Inequality (`theorem_1_2`)**: for any cross-disjoint family
   `(A i, B i)` of finite subsets of `α`, the reciprocal binomial sum
   `∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1`.
2. **Tuza's Inequality via Weight Invariance (`theorem_1_10`)**: for any weak Bollobás family
   `A : ι → Fin d → Finset α` of `d`-tuples of finite subsets of `α` and positive weights
   `p : Fin d → ℝ` summing to `1`, `∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ #(A i ℓ) ≤ 1`, proved by
   the paper's combinatorial weight-invariance replacement argument on the finite ground set
   formed by their union.
3. **Non-vacuity witness (`exists_weakBollobasTuple_sets_witness`)**: a concrete `d = 3`, `n = 2`,
   `m = 4` weak Bollobás system satisfying all hypotheses of `theorem_1_10`.

## Main declarations

- `Papers.arxiv_2603_25007.theorem_1_2`: Bollobás's set-pairs inequality.
- `Papers.arxiv_2603_25007.theorem_1_10`: Tuza's theorem for weak Bollobás set-tuple systems.
- `Papers.arxiv_2603_25007.exists_weakBollobasTuple_sets_witness`: concrete nontrivial witness.

## Source correspondence

- `LiuZY0322.tex` (`arXiv:2603.25007`):
  - `Theorem \ref{B65}` (`LiuZY0322.tex:96-101`): `theorem_1_2`.
  - `Theorem \ref{T89}` (`LiuZY0322.tex:229-234`, alternative proof `LiuZY0322.tex:456-502`):
    `theorem_1_10`. Note that `LiuZY0322.tex:232` prints `p_r` instead of `p_ℓ` inside
    `\prod_{\ell=1}^d`, an unbound index typo corrected to `p_ℓ` in the abstract (`L71`) and
    proof (`L464`).

## Formalization Notes

None (apart from the minor typographical index slip at `LiuZY0322.tex:232` printing `p_r` for
`p_ℓ`, unambiguous from `L71` and `L464`).
-/

public section

namespace Papers.arxiv_2603_25007

open Finset

section BollobasSetPairs

/-- **Bollobás's Set-Pairs Inequality**: if `(A i, B i)` is a cross-disjoint family of finite
subsets of `α` indexed by a finite type `ι`, then
`∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1`. -/
theorem theorem_1_2 {α ι : Type*} [Fintype ι] {A B : ι → Finset α}
    (h : PaperLib.Finset.IsCrossDisjointPairs A B) :
    ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1 :=
  PaperLib.Finset.sum_inv_choose_add_le_one_of_isCrossDisjointPairs h

end BollobasSetPairs

section TuzaSetTuples

/-! ### Encoding disjoint tuples and bounding potential -/

private noncomputable def tupleCode {α : Type*} {d : ℕ} (B : Fin d → Finset α) (x : α) :
    Option (Fin d) := by
  classical
  exact if h : ∃ ℓ : Fin d, x ∈ B ℓ then some h.choose else none

private lemma tupleCode_eq_some_iff {α : Type*} {d : ℕ} {B : Fin d → Finset α}
    (hB : Pairwise fun p q ↦ Disjoint (B p) (B q)) (x : α) (ℓ : Fin d) :
    tupleCode B x = some ℓ ↔ x ∈ B ℓ := by
  classical
  simp only [tupleCode]
  split_ifs with h
  · constructor
    · intro hEq
      exact Option.some.inj hEq ▸ h.choose_spec
    · intro hx
      congr 1
      by_contra hne
      exact Finset.disjoint_left.mp (hB hne) h.choose_spec hx
  · constructor
    · intro hEq
      cases hEq
    · intro hx
      exact False.elim (h ⟨ℓ, hx⟩)

private lemma tupleCode_injOn {α : Type*} {d : ℕ} :
    Set.InjOn (tupleCode (α := α) (d := d))
      { B : Fin d → Finset α | Pairwise fun p q ↦ Disjoint (B p) (B q) } := by
  intro B hB C hC hEq
  ext ℓ x
  rw [← tupleCode_eq_some_iff hB x ℓ, ← tupleCode_eq_some_iff hC x ℓ, hEq]

private lemma card_le_add_one_pow_of_weakBollobas {α ι : Type*} [Fintype α] [Fintype ι]
    [LinearOrder ι] {d : ℕ} {A : ι → Fin d → Finset α} (hA : Finset.IsWeakBollobasTuple A) :
    Fintype.card ι ≤ (d + 1) ^ Fintype.card α := by
  classical
  have hinj : Function.Injective (fun i ↦ tupleCode (A i)) := by
    intro i j hij
    have hBC : A i = A j :=
      tupleCode_injOn (hA.pairwise_disjoint i) (hA.pairwise_disjoint j) hij
    exact hA.inj hBC
  calc
    Fintype.card ι ≤ Fintype.card (α → Option (Fin d)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card α := by
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

private noncomputable def totalPotential {α ι : Type*} [Fintype ι] (d : ℕ)
    (A : ι → Fin d → Finset α) : ℕ :=
  ∑ i : ι, ∑ ℓ : Fin d, #(A i ℓ)

private noncomputable def tupleWeight {α : Type*} {d : ℕ} (p : Fin d → ℝ)
    (B : Fin d → Finset α) : ℝ :=
  ∏ ℓ : Fin d, p ℓ ^ #(B ℓ)

private noncomputable def totalWeight {α ι : Type*} [Fintype ι] {d : ℕ} (p : Fin d → ℝ)
    (A : ι → Fin d → Finset α) : ℝ :=
  ∑ i : ι, tupleWeight p (A i)

private lemma sum_card_le_card_of_pairwise {α : Type*} [Fintype α] {d : ℕ}
    {B : Fin d → Finset α} (hB : Pairwise fun p q ↦ Disjoint (B p) (B q)) :
    ∑ ℓ : Fin d, #(B ℓ) ≤ Fintype.card α := by
  classical
  calc
    ∑ ℓ : Fin d, #(B ℓ) = #(Finset.univ.biUnion B) := by
      rw [Finset.card_biUnion]
      intro p _ q _ hpq
      exact hB hpq
    _ ≤ Fintype.card α := Finset.card_le_univ _

private lemma totalPotential_le_of_weakBollobas {α ι : Type*} [Fintype α] [Fintype ι]
    [LinearOrder ι] {d : ℕ} {A : ι → Fin d → Finset α} (hA : Finset.IsWeakBollobasTuple A) :
    totalPotential d A ≤ Fintype.card α * (d + 1) ^ Fintype.card α := by
  calc
    totalPotential d A = ∑ i : ι, ∑ ℓ : Fin d, #(A i ℓ) := rfl
    _ ≤ ∑ _i : ι, Fintype.card α :=
      Finset.sum_le_sum fun i _ ↦ sum_card_le_card_of_pairwise (hA.pairwise_disjoint i)
    _ = Fintype.card ι * Fintype.card α := by simp
    _ ≤ (d + 1) ^ Fintype.card α * Fintype.card α :=
      Nat.mul_le_mul_right _ (card_le_add_one_pow_of_weakBollobas hA)
    _ = Fintype.card α * (d + 1) ^ Fintype.card α := Nat.mul_comm _ _

/-! ### Weight-invariance replacement operation -/

private def insertIntoSlot {α : Type*} [DecidableEq α] {d : ℕ} (x : α)
    (B : Fin d → Finset α) (r : Fin d) : Fin d → Finset α :=
  fun ℓ ↦ if ℓ = r then insert x (B ℓ) else B ℓ

private lemma subset_insertIntoSlot {α : Type*} [DecidableEq α] {d : ℕ} (x : α)
    (B : Fin d → Finset α) (r ℓ : Fin d) : B ℓ ⊆ insertIntoSlot x B r ℓ := by
  simp only [insertIntoSlot]
  split_ifs
  · exact Finset.subset_insert x (B ℓ)
  · exact Subset.rfl

private lemma mem_insertIntoSlot_self {α : Type*} [DecidableEq α] {d : ℕ} (x : α)
    (B : Fin d → Finset α) (r : Fin d) : x ∈ insertIntoSlot x B r r := by
  simp [insertIntoSlot]

private lemma insertIntoSlot_pairwise_disjoint {α : Type*} [DecidableEq α] {d : ℕ} {x : α}
    {B : Fin d → Finset α} (hB : Pairwise fun p q ↦ Disjoint (B p) (B q))
    (hx : ∀ ℓ : Fin d, x ∉ B ℓ) (r : Fin d) :
    Pairwise fun p q ↦ Disjoint (insertIntoSlot x B r p) (insertIntoSlot x B r q) := by
  intro p q hpq
  simp only [insertIntoSlot]
  rw [Finset.disjoint_left]
  intro y hyp hyq
  split_ifs at hyp hyq with hp hq
  · exact hpq (hp.trans hq.symm)
  · rcases Finset.mem_insert.mp hyp with rfl | hypB
    · exact hx q hyq
    · exact Finset.disjoint_left.mp (hB hpq) hypB hyq
  · rcases Finset.mem_insert.mp hyq with rfl | hyqB
    · exact hx p hyp
    · exact Finset.disjoint_left.mp (hB hpq) hyp hyqB
  · exact Finset.disjoint_left.mp (hB hpq) hyp hyq

private lemma tupleWeight_insertIntoSlot {α : Type*} [DecidableEq α] {d : ℕ}
    (p : Fin d → ℝ) {x : α} {B : Fin d → Finset α} (hx : ∀ ℓ : Fin d, x ∉ B ℓ) (r : Fin d) :
    tupleWeight p (insertIntoSlot x B r) = p r * tupleWeight p B := by
  classical
  have hprod :
      tupleWeight p (insertIntoSlot x B r) =
        ∏ ℓ : Fin d, (if ℓ = r then p r * p ℓ ^ #(B ℓ) else p ℓ ^ #(B ℓ)) := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp only [insertIntoSlot]
    split_ifs with hℓ
    · subst hℓ
      rw [Finset.card_insert_of_notMem (hx ℓ), pow_succ']
    · rfl
  rw [hprod, tupleWeight,
    ← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ p ℓ ^ #(B ℓ)) (Finset.mem_univ r)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun ℓ ↦ if ℓ = r then p r * p ℓ ^ #(B ℓ) else p ℓ ^ #(B ℓ)) (Finset.mem_univ r)]
  simp only [ite_true, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hℓ).1

private lemma sum_card_insertIntoSlot {α : Type*} [DecidableEq α] {d : ℕ} {x : α}
    {B : Fin d → Finset α} (hx : ∀ ℓ : Fin d, x ∉ B ℓ) (r : Fin d) :
    ∑ ℓ : Fin d, #(insertIntoSlot x B r ℓ) = (∑ ℓ : Fin d, #(B ℓ)) + 1 := by
  have hterm : ∀ ℓ : Fin d, #(insertIntoSlot x B r ℓ) = #(B ℓ) + if ℓ = r then 1 else 0 := by
    intro ℓ
    simp only [insertIntoSlot]
    split_ifs with hℓ
    · rw [Finset.card_insert_of_notMem (hx ℓ)]
    · rw [add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private structure SplitIdx {ι : Type*} (i₀ : ι) (d : ℕ) (hd : 0 < d) where
  val : ι ×ₗ Fin d
  prop : (ofLex val).1 = i₀ ∨ (ofLex val).2 = ⟨0, hd⟩

private lemma SplitIdx.ext {ι : Type*} {i₀ : ι} {d : ℕ} {hd : 0 < d}
    {a b : SplitIdx i₀ d hd} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

private local instance instLinearOrderSplitIdx {ι : Type*} [LinearOrder ι]
    (i₀ : ι) (d : ℕ) (hd : 0 < d) : LinearOrder (SplitIdx i₀ d hd) :=
  LinearOrder.lift' SplitIdx.val fun _ _ ↦ SplitIdx.ext

private noncomputable def splitEquiv {ι : Type*} (i₀ : ι) (d : ℕ) (hd : 0 < d) :
    Fin d ⊕ { i : ι // i ≠ i₀ } ≃ SplitIdx i₀ d hd := by
  classical
  exact
    { toFun := fun s ↦ match s with
        | Sum.inl r => ⟨toLex (i₀, r), Or.inl rfl⟩
        | Sum.inr j => ⟨toLex (j.1, ⟨0, hd⟩), Or.inr rfl⟩
      invFun := fun q ↦
        if h : (ofLex q.val).1 = i₀ then Sum.inl (ofLex q.val).2
        else Sum.inr ⟨(ofLex q.val).1, h⟩
      left_inv := fun s ↦ by
        rcases s with r | ⟨j, hj⟩
        · simp
        · simp [hj]
      right_inv := fun q ↦ by
        rcases q with ⟨⟨i, r⟩, hq⟩
        dsimp
        split_ifs with h
        · subst h
          rfl
        · rcases hq with h1 | h2
          · exact False.elim (h h1)
          · apply SplitIdx.ext
            exact congrArg toLex (Prod.ext rfl h2.symm) }

private noncomputable local instance instFintypeSplitIdx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (d : ℕ) (hd : 0 < d) : Fintype (SplitIdx i₀ d hd) :=
  Fintype.ofEquiv _ (splitEquiv i₀ d hd)

private def splitMap {α ι : Type*} [DecidableEq α] [DecidableEq ι] {d : ℕ} (hd : 0 < d)
    (A : ι → Fin d → Finset α) (i₀ : ι) (x : α) :
    SplitIdx i₀ d hd → Fin d → Finset α :=
  fun q ↦
    if (ofLex q.val).1 = i₀ then insertIntoSlot x (A i₀) (ofLex q.val).2
    else A (ofLex q.val).1

private lemma splitMap_isWeakBollobas {α ι : Type*} [DecidableEq α] [LinearOrder ι]
    {d : ℕ} (hd : 0 < d) {A : ι → Fin d → Finset α} (hA : Finset.IsWeakBollobasTuple A)
    {i₀ : ι} {x : α} (hx : ∀ ℓ : Fin d, x ∉ A i₀ ℓ) :
    Finset.IsWeakBollobasTuple (splitMap hd A i₀ x) := by
  classical
  refine isWeakBollobasTuple_iff.2 ⟨fun q ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
  · simp only [splitMap]
    split_ifs with h1
    · exact insertIntoSlot_pairwise_disjoint (hA.pairwise_disjoint i₀) hx (ofLex q.val).2
    · exact hA.pairwise_disjoint (ofLex q.val).1
  · have hlt : q₁.val < q₂.val := hq
    rw [Prod.Lex.lt_iff] at hlt
    rcases hlt with hfst | ⟨hfst, hsnd⟩
    · obtain ⟨p, q, hpq, hnd⟩ := hA.exists_not_disjoint hfst
      refine ⟨p, q, hpq, fun hdisj ↦ hnd ?_⟩
      refine Disjoint.mono ?_ ?_ hdisj
      · simp only [splitMap]
        split_ifs with h1
        · rw [h1]
          exact subset_insertIntoSlot x (A i₀) _ p
        · exact Subset.rfl
      · simp only [splitMap]
        split_ifs with h2
        · rw [h2]
          exact subset_insertIntoSlot x (A i₀) _ q
        · exact Subset.rfl
    · have hi₀₁ : (ofLex q₁.val).1 = i₀ := by
        by_contra hne
        rcases q₁.prop with h1 | h1
        · exact hne h1
        · rcases q₂.prop with h2 | h2
          · exact hne (hfst.trans h2)
          · rw [h1, h2] at hsnd
            exact lt_irrefl _ hsnd
      have hi₀₂ : (ofLex q₂.val).1 = i₀ := hfst.symm.trans hi₀₁
      refine ⟨(ofLex q₁.val).2, (ofLex q₂.val).2, hsnd.ne, fun hdisj ↦ ?_⟩
      have hx₁ : x ∈ splitMap hd A i₀ x q₁ (ofLex q₁.val).2 := by
        simp only [splitMap, hi₀₁, ite_true]
        exact mem_insertIntoSlot_self x (A i₀) _
      have hx₂ : x ∈ splitMap hd A i₀ x q₂ (ofLex q₂.val).2 := by
        simp only [splitMap, hi₀₂, ite_true]
        exact mem_insertIntoSlot_self x (A i₀) _
      exact Finset.disjoint_left.mp hdisj hx₁ hx₂

private noncomputable def unitEquiv {ι : Type*} (i₀ : ι) :
    Unit ⊕ { i : ι // i ≠ i₀ } ≃ ι := by
  classical
  exact
    { toFun := fun s ↦ match s with
        | Sum.inl () => i₀
        | Sum.inr j => j.1
      invFun := fun i ↦ if h : i = i₀ then Sum.inl () else Sum.inr ⟨i, h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨j, hj⟩
        · simp
        · simp [hj]
      right_inv := fun i ↦ by
        dsimp
        split_ifs with h
        · exact h.symm
        · rfl }

private lemma totalWeight_splitMap {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ) (hp_sum : ∑ ℓ, p ℓ = 1)
    (A : ι → Fin d → Finset α) {i₀ : ι} {x : α} (hx : ∀ ℓ : Fin d, x ∉ A i₀ ℓ) :
    totalWeight p (splitMap hd A i₀ x) = totalWeight p A := by
  classical
  have h1 : totalWeight p (splitMap hd A i₀ x) =
      (∑ r : Fin d, tupleWeight p (insertIntoSlot x (A i₀) r)) +
        ∑ j : { i : ι // i ≠ i₀ }, tupleWeight p (A j.1) := by
    rw [totalWeight, ← Fintype.sum_equiv (splitEquiv i₀ d hd)
      (fun s ↦ tupleWeight p (splitMap hd A i₀ x (splitEquiv i₀ d hd s)))
      (fun q ↦ tupleWeight p (splitMap hd A i₀ x q)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [splitEquiv, splitMap]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [splitEquiv, splitMap, j.2]
  have h2 : totalWeight p A =
      tupleWeight p (A i₀) + ∑ j : { i : ι // i ≠ i₀ }, tupleWeight p (A j.1) := by
    rw [totalWeight, ← Fintype.sum_equiv (unitEquiv i₀)
      (fun s ↦ tupleWeight p (A (unitEquiv i₀ s)))
      (fun i ↦ tupleWeight p (A i)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    rfl
  rw [h1, h2]
  congr 1
  calc
    ∑ r : Fin d, tupleWeight p (insertIntoSlot x (A i₀) r)
      = ∑ r : Fin d, p r * tupleWeight p (A i₀) :=
        Finset.sum_congr rfl fun r _ ↦ tupleWeight_insertIntoSlot p hx r
    _ = (∑ r : Fin d, p r) * tupleWeight p (A i₀) := (Finset.sum_mul _ _ _).symm
    _ = tupleWeight p (A i₀) := by rw [hp_sum, one_mul]

private lemma totalPotential_lt_splitMap {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 0 < d) (A : ι → Fin d → Finset α) {i₀ : ι} {x : α}
    (hx : ∀ ℓ : Fin d, x ∉ A i₀ ℓ) :
    totalPotential d A + d ≤ totalPotential d (splitMap hd A i₀ x) := by
  classical
  have h1 : totalPotential d (splitMap hd A i₀ x) =
      (∑ _r : Fin d, ((∑ ℓ : Fin d, #(A i₀ ℓ)) + 1)) +
        ∑ j : { i : ι // i ≠ i₀ }, ∑ ℓ : Fin d, #(A j.1 ℓ) := by
    rw [totalPotential, ← Fintype.sum_equiv (splitEquiv i₀ d hd)
      (fun s ↦ ∑ ℓ : Fin d, #(splitMap hd A i₀ x (splitEquiv i₀ d hd s) ℓ))
      (fun q ↦ ∑ ℓ : Fin d, #(splitMap hd A i₀ x q ℓ)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [splitEquiv, splitMap, sum_card_insertIntoSlot hx r]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [splitEquiv, splitMap, j.2]
  have h2 : totalPotential d A =
      (∑ ℓ : Fin d, #(A i₀ ℓ)) + ∑ j : { i : ι // i ≠ i₀ }, ∑ ℓ : Fin d, #(A j.1 ℓ) := by
    rw [totalPotential, ← Fintype.sum_equiv (unitEquiv i₀)
      (fun s ↦ ∑ ℓ : Fin d, #(A (unitEquiv i₀ s) ℓ))
      (fun i ↦ ∑ ℓ : Fin d, #(A i ℓ)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    rfl
  rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one]
  have hle : ∑ ℓ : Fin d, #(A i₀ ℓ) ≤ d * ∑ ℓ : Fin d, #(A i₀ ℓ) :=
    Nat.le_mul_of_pos_left _ hd
  omega

/-! ### Fiber cardinality and terminal multinomial bound -/

private lemma card_fiberFuns_eq_multinomial :
    ∀ {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (a : Fin d → ℕ),
      ∑ ℓ : Fin d, a ℓ = Fintype.card α →
        (Finset.univ.filter fun g : α → Fin d ↦
          ∀ ℓ : Fin d, (Finset.univ.filter fun x : α ↦ g x = ℓ).card = a ℓ).card =
            Nat.multinomial Finset.univ a
  | 0, α, _, _, a, ha => by
    have hcard0 : Fintype.card α = 0 := by simpa using ha.symm
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard0
    have huniv :
        (Finset.univ.filter fun g : α → Fin 0 ↦
          ∀ ℓ : Fin 0, (Finset.univ.filter fun x : α ↦ g x = ℓ).card = a ℓ) = Finset.univ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro ℓ
      exact Fin.elim0 ℓ
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard0, pow_zero]
    simp [Nat.multinomial]
  | d + 1, α, _, _, a, ha => by
    have ha' : a 0 + ∑ ℓ : Fin d, a ℓ.succ = Fintype.card α := by
      simpa [Fin.sum_univ_succ] using ha
    let S₀ : Finset (Finset α) := (Finset.univ : Finset α).powersetCard (a 0)
    let Fibers (T : S₀) :=
      { g' : { x : α // x ∉ T.1 } → Fin d //
        ∀ ℓ : Fin d, (Finset.univ.filter fun y ↦ g' y = ℓ).card = a ℓ.succ }
    let Target :=
      { g : α → Fin (d + 1) //
        ∀ ℓ : Fin (d + 1), (Finset.univ.filter fun x : α ↦ g x = ℓ).card = a ℓ }
    have hsigmaExt :
        ∀ {T₁ T₂ : S₀} (hT : T₁ = T₂) {f₁ : Fibers T₁} {f₂ : Fibers T₂}
          (hf : ∀ (x : α) (hx₁ : x ∉ T₁.1) (hx₂ : x ∉ T₂.1), f₁.1 ⟨x, hx₁⟩ = f₂.1 ⟨x, hx₂⟩),
          (⟨T₁, f₁⟩ : Σ T : S₀, Fibers T) = ⟨T₂, f₂⟩ := by
      rintro T₁ T₂ rfl ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hf
      congr 1
      apply Subtype.ext
      funext ⟨x, hx⟩
      exact hf x hx hx
    let equivSigma : (Σ T : S₀, Fibers T) ≃ Target :=
      { toFun := fun ⟨⟨T, hT⟩, ⟨g', hg'⟩⟩ ↦
          ⟨fun x ↦ if hx : x ∈ T then 0 else (g' ⟨x, hx⟩).succ, fun ℓ ↦ by
            refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
            · have hfil : (Finset.univ.filter fun x : α ↦
                  (if hx : x ∈ T then (0 : Fin (d + 1)) else (g' ⟨x, hx⟩).succ) = 0) = T := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs with hx
                · exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
                · exact ⟨fun h0 ↦ False.elim (Fin.succ_ne_zero _ h0),
                    fun hx' ↦ False.elim (hx hx')⟩
              rw [hfil]
              exact (Finset.mem_powersetCard.mp hT).2
            · let emb : { x : α // x ∉ T } ↪ α := Function.Embedding.subtype _
              have himg :
                  (Finset.univ.filter fun y : { x : α // x ∉ T } ↦ g' y = ℓ').map emb =
                    Finset.univ.filter fun x : α ↦
                      (if hx : x ∈ T then (0 : Fin (d + 1)) else
                        (g' ⟨x, hx⟩).succ) = ℓ'.succ := by
                ext x
                simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.Embedding.coe_subtype, emb]
                constructor
                · rintro ⟨⟨y, hy⟩, hy', rfl⟩
                  simp [hy, hy']
                · intro hx
                  have hnot : x ∉ T := by
                    intro hxT
                    simp only [hxT, dite_true] at hx
                    exact Fin.succ_ne_zero _ hx.symm
                  refine ⟨⟨x, hnot⟩, ?_, rfl⟩
                  simpa [hnot] using hx
              rw [← himg, Finset.card_map]
              exact hg' ℓ'⟩
        invFun := fun ⟨g, hg⟩ ↦
          let T : Finset α := Finset.univ.filter fun x : α ↦ g x = 0
          have hT : T ∈ S₀ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hg 0⟩
          ⟨⟨T, hT⟩, ⟨fun y ↦ (g y.1).pred (by
              intro h0
              exact y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)), fun ℓ' ↦ by
            let emb : { x : α // x ∉ T } ↪ α := Function.Embedding.subtype _
            have himg :
                (Finset.univ.filter fun y : { x : α // x ∉ T } ↦
                    (g y.1).pred (fun h0 ↦
                      y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)) = ℓ').map emb =
                  Finset.univ.filter fun x : α ↦ g x = ℓ'.succ := by
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coe_subtype, emb]
              constructor
              · rintro ⟨⟨y, hy⟩, hy', rfl⟩
                rw [← hy', Fin.succ_pred]
              · intro hx
                have hnot : x ∉ T := by
                  intro hxT
                  have gx0 : g x = 0 := (Finset.mem_filter.mp hxT).2
                  rw [gx0] at hx
                  exact Fin.succ_ne_zero _ hx.symm
                refine ⟨⟨x, hnot⟩, ?_, rfl⟩
                rw [← Fin.succ_inj, Fin.succ_pred]
                exact hx
            rw [← Finset.card_map emb, himg]
            exact hg ℓ'.succ⟩⟩
        left_inv := fun ⟨⟨T, hT⟩, ⟨g', hg'⟩⟩ ↦ by
          have hT_eq : (Finset.univ.filter fun x : α ↦
              (if hx : x ∈ T then (0 : Fin (d + 1)) else (g' ⟨x, hx⟩).succ) = 0) = T := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hx
            · exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
            · exact ⟨fun h0 ↦ False.elim (Fin.succ_ne_zero _ h0),
                fun hx' ↦ False.elim (hx hx')⟩
          refine hsigmaExt (Subtype.ext hT_eq) fun x hx₁ hx₂ ↦ ?_
          dsimp
          split_ifs with hx
          · exact False.elim (hx₂ hx)
          · exact Fin.pred_succ _
        right_inv := fun ⟨g, hg⟩ ↦ by
          refine Subtype.ext (funext fun x ↦ ?_)
          dsimp
          split_ifs with hx
          · exact ((Finset.mem_filter.mp hx).2).symm
          · exact Fin.succ_pred _ _ }
    have hfiber_card : ∀ T : S₀,
        Fintype.card (Fibers T) = Nat.multinomial Finset.univ (fun ℓ : Fin d ↦ a ℓ.succ) := by
      intro ⟨T, hT⟩
      have hcardT : T.card = a 0 := (Finset.mem_powersetCard.mp hT).2
      have hcardβ : Fintype.card { x : α // x ∉ T } = ∑ ℓ : Fin d, a ℓ.succ := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hcardT]
        omega
      have ih := card_fiberFuns_eq_multinomial (d := d) (α := { x : α // x ∉ T })
        (fun ℓ ↦ a ℓ.succ) hcardβ.symm
      rw [← Fintype.card_subtype] at ih
      exact ih
    have hS0_card : Fintype.card S₀ = (Fintype.card α).choose (a 0) := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
    have huniv :
        (Finset.univ : Finset (Fin (d + 1))) =
          Finset.cons 0 (Finset.univ.map (Fin.succEmb d)) (by simp) := by
      ext ℓ
      refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ <;> simp
    have hmult :
        Nat.multinomial Finset.univ a =
          (Fintype.card α).choose (a 0) *
            Nat.multinomial Finset.univ (fun ℓ : Fin d ↦ a ℓ.succ) := by
      rw [huniv, Nat.multinomial_cons, Finset.sum_map]
      have hsum_eq : a 0 + ∑ x : Fin d, a (Fin.succEmb d x) = Fintype.card α := ha'
      rw [hsum_eq]
      congr 1
      simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map]
      rfl
    calc
      (Finset.univ.filter fun g : α → Fin (d + 1) ↦
          ∀ ℓ : Fin (d + 1), (Finset.univ.filter fun x : α ↦ g x = ℓ).card = a ℓ).card
        = Fintype.card Target := (Fintype.card_subtype _).symm
      _ = Fintype.card (Σ T : S₀, Fibers T) := Fintype.card_congr equivSigma.symm
      _ = ∑ T : S₀, Fintype.card (Fibers T) := Fintype.card_sigma
      _ = ∑ _T : S₀, Nat.multinomial Finset.univ (fun ℓ : Fin d ↦ a ℓ.succ) :=
        Finset.sum_congr rfl fun T _ ↦ hfiber_card T
      _ = Fintype.card S₀ * Nat.multinomial Finset.univ (fun ℓ : Fin d ↦ a ℓ.succ) := by simp
      _ = Nat.multinomial Finset.univ a := by rw [hS0_card, hmult]

private lemma sum_prod_pow_le_one_of_covering {α ι : Type*} [Fintype ι] [LinearOrder ι]
    {n d : ℕ} {A : ι → Fin d → Finset α} [Fintype α] (hn : Fintype.card α = n)
    (hA : Finset.IsWeakBollobasTuple A) (hcov : ∀ (i : ι) (x : α), ∃ ℓ : Fin d, x ∈ A i ℓ)
    (p : Fin d → ℝ) (hp_nonneg : ∀ ℓ, 0 ≤ p ℓ) (hp_sum : ∑ ℓ, p ℓ = 1) :
    totalWeight p A ≤ 1 := by
  classical
  let colorOf (i : ι) (x : α) : Fin d := (hcov i x).choose
  have hcolor_iff : ∀ (i : ι) (x : α) (ℓ : Fin d), colorOf i x = ℓ ↔ x ∈ A i ℓ := by
    intro i x ℓ
    constructor
    · intro hEq
      exact hEq ▸ (hcov i x).choose_spec
    · intro hx
      by_contra hne
      exact Finset.disjoint_left.mp (hA.pairwise_disjoint i hne) (hcov i x).choose_spec hx
  have hfilter_eq : ∀ (i : ι) (ℓ : Fin d),
      Finset.univ.filter (fun x : α ↦ colorOf i x = ℓ) = A i ℓ := by
    intro i ℓ
    ext x
    simp [hcolor_iff]
  have hcolor_inj : Function.Injective colorOf := by
    intro i j hij
    apply hA.inj
    ext ℓ x
    rw [← hcolor_iff i x ℓ, ← hcolor_iff j x ℓ, hij]
  have hsum_card : ∀ i : ι, ∑ ℓ : Fin d, #(A i ℓ) = n := by
    intro i
    have hbi : Finset.univ.biUnion (A i) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hcov i x
    rw [← Finset.card_biUnion (fun p _ q _ hpq ↦ hA.pairwise_disjoint i hpq), hbi,
      Finset.card_univ, hn]
  let anti : Finset (Fin d → ℕ) := Finset.piAntidiag Finset.univ n
  let fiber (a : Fin d → ℕ) : Finset ι :=
    Finset.univ.filter fun i : ι ↦ (fun ℓ ↦ #(A i ℓ)) = a
  have hfiber_card : ∀ a ∈ anti, #(fiber a) ≤ Nat.multinomial Finset.univ a := by
    intro a ha
    have ha_sum : ∑ ℓ : Fin d, a ℓ = Fintype.card α := (Finset.mem_piAntidiag.mp ha).1.trans hn.symm
    rw [← card_fiberFuns_eq_multinomial a ha_sum]
    refine Finset.card_le_card_of_injOn colorOf (fun i hi ↦ ?_) (fun i _ j _ hij ↦ hcolor_inj hij)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, fiber] at hi ⊢
    intro ℓ
    rw [hfilter_eq i ℓ, ← hi]
  have hmaps : ∀ i ∈ (Finset.univ : Finset ι), (fun ℓ ↦ #(A i ℓ)) ∈ anti := by
    intro i _
    rw [Finset.mem_piAntidiag]
    exact ⟨hsum_card i, fun _ _ ↦ Finset.mem_univ _⟩
  calc
    totalWeight p A = ∑ i ∈ Finset.univ, tupleWeight p (A i) := rfl
    _ = ∑ a ∈ anti, ∑ i ∈ fiber a, tupleWeight p (A i) := by
      simpa [fiber] using
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := anti)
          (g := fun i ↦ fun ℓ ↦ #(A i ℓ)) hmaps (fun i ↦ tupleWeight p (A i))).symm
    _ = ∑ a ∈ anti, (#(fiber a) : ℝ) * ∏ ℓ : Fin d, p ℓ ^ a ℓ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hconst : ∀ i ∈ fiber a, tupleWeight p (A i) = ∏ ℓ : Fin d, p ℓ ^ a ℓ := by
        intro i hi
        have heq : (fun ℓ ↦ #(A i ℓ)) = a := (Finset.mem_filter.mp hi).2
        simp only [tupleWeight]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        rw [congrFun heq ℓ]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ anti, (Nat.multinomial Finset.univ a : ℝ) * ∏ ℓ : Fin d, p ℓ ^ a ℓ := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hprod_nonneg : 0 ≤ ∏ ℓ : Fin d, p ℓ ^ a ℓ :=
        Finset.prod_nonneg fun ℓ _ ↦ pow_nonneg (hp_nonneg ℓ) _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber_card a ha)) hprod_nonneg
    _ = (∑ ℓ : Fin d, p ℓ) ^ n := (Finset.sum_pow_eq_sum_piAntidiag Finset.univ p n).symm
    _ = 1 := by rw [hp_sum, one_pow]

/-! ### Strong induction on the potential gap and Tuza's theorem -/

private lemma tuza_aux {α : Type*} [Fintype α] {d : ℕ} (hd : 0 < d)
    (p : Fin d → ℝ) (hp_nonneg : ∀ ℓ, 0 ≤ p ℓ) (hp_sum : ∑ ℓ, p ℓ = 1) :
    ∀ k : ℕ, ∀ (ι : Type*) [Fintype ι] [LinearOrder ι] (A : ι → Fin d → Finset α),
      Finset.IsWeakBollobasTuple A →
      Fintype.card α * (d + 1) ^ Fintype.card α - totalPotential d A ≤ k →
      totalWeight p A ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ι _ _ A hA hk
    classical
    by_cases hcov : ∀ (i : ι) (x : α), ∃ ℓ : Fin d, x ∈ A i ℓ
    · exact sum_prod_pow_le_one_of_covering rfl hA hcov p hp_nonneg hp_sum
    · push Not at hcov
      obtain ⟨i₀, x, hx⟩ := hcov
      have hA' := splitMap_isWeakBollobas hd hA hx
      have hpot_le : totalPotential d (splitMap hd A i₀ x) ≤
          Fintype.card α * (d + 1) ^ Fintype.card α :=
        totalPotential_le_of_weakBollobas hA'
      have hpot_inc : totalPotential d A + d ≤ totalPotential d (splitMap hd A i₀ x) :=
        totalPotential_lt_splitMap hd A hx
      have hgap_lt :
          Fintype.card α * (d + 1) ^ Fintype.card α - totalPotential d (splitMap hd A i₀ x) <
            k := by
        have hgap_orig :
            totalPotential d A ≤ Fintype.card α * (d + 1) ^ Fintype.card α :=
          totalPotential_le_of_weakBollobas hA
        omega
      have hw' := ih _ hgap_lt (SplitIdx i₀ d hd) (splitMap hd A i₀ x) hA' le_rfl
      rwa [totalWeight_splitMap hd p hp_sum A hx] at hw'

/-- **Tuza's Inequality**: for any weak Bollobás system `A : ι → Fin d → Finset α` of `d`-tuples
of finite subsets of `α` and any positive weights `p : Fin d → ℝ` summing to `1`, the total
product weight `∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ #(A i ℓ)` is at most `1`. -/
theorem theorem_1_10 {α ι : Type*} [Fintype ι] [LinearOrder ι] {d : ℕ}
    {A : ι → Fin d → Finset α} (hA : Finset.IsWeakBollobasTuple A)
    (p : Fin d → ℝ) (hp_pos : ∀ ℓ, 0 < p ℓ) (hp_sum : ∑ ℓ, p ℓ = 1) :
    ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ #(A i ℓ) ≤ 1 := by
  classical
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    simp at hp_sum
  let e₀ := (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
  let he : Fin (Fintype.card ι) ≃ ι :=
    { toFun := fun j ↦ (e₀ j).1
      invFun := fun i ↦ e₀.symm ⟨i, Finset.mem_univ i⟩
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ by simp }
  have he_mono : StrictMono he := fun a b hab ↦ e₀.strictMono hab
  let U : Finset α := Finset.univ.biUnion fun i ↦ Finset.univ.biUnion (A i)
  have hsub : ∀ i ℓ, A i ℓ ⊆ U := fun i ℓ x hx ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hx⟩⟩
  let A' : Fin (Fintype.card ι) → Fin d → Finset ↥U :=
    fun j ℓ ↦ (A (he j) ℓ).subtype (· ∈ U)
  have hcardA' : ∀ j ℓ, #(A' j ℓ) = #(A (he j) ℓ) := fun j ℓ ↦ by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (hsub (he j) ℓ)]
  have hA' : Finset.IsWeakBollobasTuple A' := by
    have hcomp := hA.comp_strictMono he_mono
    refine isWeakBollobasTuple_iff.2 ⟨fun j p q hpq ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
    · dsimp only
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact Finset.disjoint_left.mp (hcomp.pairwise_disjoint j hpq)
        (Finset.mem_subtype.mp hu₁) (Finset.mem_subtype.mp hu₂)
    · obtain ⟨a, b, hab, hnd⟩ := hcomp.exists_not_disjoint hj
      refine ⟨a, b, hab, fun hdisj ↦ hnd ?_⟩
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      dsimp only [Function.comp_apply] at hx₁ hx₂
      let u : ↥U := ⟨x, hsub (he j₁) a hx₁⟩
      exact Finset.disjoint_left.mp hdisj
        (show u ∈ A' j₁ a from Finset.mem_subtype.mpr hx₁)
        (show u ∈ A' j₂ b from Finset.mem_subtype.mpr hx₂)
  have hsum :
      ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ #(A i ℓ) = totalWeight p A' := by
    rw [totalWeight, ← Fintype.sum_equiv he (fun j ↦ tupleWeight p (A' j))
      (fun i ↦ ∏ ℓ : Fin d, p ℓ ^ #(A i ℓ)) (fun j ↦ by
        simp only [tupleWeight]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        rw [hcardA' j ℓ])]
  rw [hsum]
  exact tuza_aux hd p (fun ℓ ↦ (hp_pos ℓ).le) hp_sum _ (Fin (Fintype.card ι)) A' hA' le_rfl

/-- Concrete non-vacuity witness for `theorem_1_10` with `d = 3`, `n = 2`, and `m = 4`:
the weak Bollobás family `[![{0}, {1}, ∅], ![{1}, {0}, ∅], ![{0, 1}, ∅, ∅], ![∅, ∅, {0, 1}]]`
over `Fin 2` with weights `![1 / 2, 1 / 4, 1 / 4]` satisfies all hypotheses and conclusion of
Tuza's inequality. -/
theorem exists_weakBollobasTuple_sets_witness :
    ∃ (A : Fin 4 → Fin 3 → Finset (Fin 2)) (p : Fin 3 → ℝ),
      Finset.IsWeakBollobasTuple A ∧ (∀ ℓ, 0 < p ℓ) ∧ (∑ ℓ, p ℓ = 1) ∧
        ∑ i : Fin 4, ∏ ℓ : Fin 3, p ℓ ^ #(A i ℓ) ≤ 1 := by
  let A : Fin 4 → Fin 3 → Finset (Fin 2) :=
    ![ ![{0}, {1}, ∅],
       ![{1}, {0}, ∅],
       ![{0, 1}, ∅, ∅],
       ![∅, ∅, {0, 1}] ]
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  have hA : Finset.IsWeakBollobasTuple A := by
    refine isWeakBollobasTuple_iff.2 ⟨fun i a b hab ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [A]
    · fin_cases i <;> fin_cases j
      all_goals
        try exact False.elim (by revert hij; decide)
      · exact ⟨0, 1, by decide, by simp [A]⟩
      · exact ⟨1, 0, by decide, by simp [A]⟩
      · exact ⟨0, 2, by decide, by simp [A]⟩
      · exact ⟨1, 0, by decide, by simp [A]⟩
      · exact ⟨0, 2, by decide, by simp [A]⟩
      · exact ⟨0, 2, by decide, by simp [A]⟩
  have hp_pos : ∀ ℓ, 0 < p ℓ := fun ℓ ↦ by
    fin_cases ℓ <;> norm_num [p]
  have hp_sum : ∑ ℓ, p ℓ = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [p]
  exact ⟨A, p, hA, hp_pos, hp_sum, theorem_1_10 hA p hp_pos hp_sum⟩

end TuzaSetTuples

end Papers.arxiv_2603_25007
