module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# BGW Tree Measures, Excursion Truncations, and Kemperman's Formula

This module establishes the measure-theoretic and probabilistic-combinatorial foundations for the
formalization of Dan and Metz-Donnadieu (`arXiv:2611.12525v1`):

1. **Countability**: `countable_orderedTree` and `countable_wellLabelledTree`.
2. **Bienaymé--Galton--Watson tree law $\Pi_x$ and excursion laws $\Pi^\pm, \nu_\pm, \eta_*$**:
   total mass `1` for critical and subcritical offspring distributions (`tsum_treeWeight_eq_one`),
   construction of `bgwLaw`, `truncLaw`, `posExcLaw`, `negExcLaw`, support characterization inside
   `IsPosExcursion` / `IsNegExcursion`, explicit product weight formula for `posExcLaw` and
   `negExcLaw`, and identification of `nuPlusPMF`, `nuMinusPMF`, and `etaStarPMF` under `bgwLaw 0`.
3. **Cyclic Lemma and Kemperman's Formula**: the deterministic `cyclic_lemma` and the i.i.d.
   hitting-time formula `kemperman_formula_cyclicInvariant` / `kemperman_formula`.

## Source correspondence

- `CombinatoireProfilVertical.tex` (`arXiv:2611.12525v1`):
  - Section 2.1.2: `tsum_treeWeight_eq_one`, `bgwLaw`.
  - Section 2.2.1: `firstHitCount`, `nuPlusPMF_eq_map_firstHitCount`,
    `nuMinusPMF_eq_map_firstHitCount`, `bgwLaw_map_rootChildCounts`.
  - Section 3.1: `truncLaw`, `posExcLaw`, `negExcLaw`, `mem_support_posExcLaw`,
    `mem_support_negExcLaw`, `posExcLaw_eq_excTreeWeight`, `negExcLaw_eq_excTreeWeight`,
    `nuPlusPMF`, `nuMinusPMF`.
  - Section 4.1: `cyclic_lemma`, `kemperman_formula_cyclicInvariant`, `kemperman_formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped ENNReal

private theorem ite_dec_congr {α : Type*} {P : Prop} (d₁ d₂ : Decidable P) (a b : α) :
    @ite α P d₁ a b = @ite α P d₂ a b := by
  by_cases h : P <;> simp [h]

private theorem ite_congr_prop {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hP hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (h.mp hP) hn)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hP),
      ite_eq_right_iff.mpr (fun hp ↦ absurd (h.mpr hp) hP)]

/-! ### 1. Countability of `OrderedTree α` and `WellLabelledTree x` -/

/-- Any type `OrderedTree α` over a countable label type `α` is countable. -/
theorem countable_orderedTree {α : Type*} [Countable α] : Countable (OrderedTree α) := by
  have hle : ∀ n : ℕ, Countable {t : OrderedTree α // t.nodeCount ≤ n} := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨⟨fun t ↦ False.elim (by have := t.1.one_le_nodeCount; have := t.2; omega),
        fun a ↦ False.elim (by have := a.1.one_le_nodeCount; have := a.2; omega)⟩⟩
    | succ n ih =>
      let _ : Countable {c : OrderedTree α // c.nodeCount ≤ n} := ih
      let f : {t : OrderedTree α // t.nodeCount ≤ n + 1} →
          α × List {c : OrderedTree α // c.nodeCount ≤ n} := fun ⟨t, _⟩ ↦ match t with
        | .node l cs => (l, cs.attach.map fun ⟨c, hc⟩ ↦
            ⟨c, by have := OrderedTree.nodeCount_child_lt (l := l) hc; omega⟩)
      refine Function.Injective.countable (f := f) ?_
      rintro ⟨⟨l₁, cs₁⟩, h₁⟩ ⟨⟨l₂, cs₂⟩, h₂⟩ hfeq
      simp only [f, Prod.mk.injEq] at hfeq
      rcases hfeq with ⟨rfl, hcs⟩
      have hcs' : cs₁ = cs₂ := by
        have hmap := congrArg (List.map fun x : {c : OrderedTree α // c.nodeCount ≤ n} ↦ x.1) hcs
        simpa [List.map_map, Function.comp_def, List.attach_map_val] using hmap
      subst hcs'; rfl
  let g : OrderedTree α → Σ n : ℕ, {t : OrderedTree α // t.nodeCount ≤ n} :=
    fun t ↦ ⟨t.nodeCount, ⟨t, le_rfl⟩⟩
  exact Function.Injective.countable (f := g) fun _ _ hg ↦
    congrArg (fun p : Σ n : ℕ, {t : OrderedTree α // t.nodeCount ≤ n} ↦ p.2.1) hg

/-- The type `WellLabelledTree x` of well-labelled trees rooted at `x` is countable. -/
theorem countable_wellLabelledTree (x : ℤ) : Countable (WellLabelledTree x) := by
  let _ : Countable (OrderedTree ℤ) := countable_orderedTree; exact Subtype.countable

/-! ### 2. Height Bounds, Tree Decomposition, and BGW Total Mass -/

mutual
  /-- Height (maximum number of vertices along a root-to-leaf path) of `t : OrderedTree α`. -/
  def treeHeight {α : Type*} : OrderedTree α → ℕ
    | .node _ cs => 1 + treeHeightList cs

  /-- Maximum height across a list of child subtrees. -/
  def treeHeightList {α : Type*} : List (OrderedTree α) → ℕ
    | [] => 0
    | c :: cs => max (treeHeight c) (treeHeightList cs)
end

private theorem treeHeightList_le_iff {α : Type*} (cs : List (OrderedTree α)) (n : ℕ) :
    treeHeightList cs ≤ n ↔ ∀ c ∈ cs, treeHeight c ≤ n := by
  induction cs with
  | nil => simp [treeHeightList]
  | cons c cs ih => simp only [treeHeightList, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

@[simp, grind =]
theorem treeHeight_node_le_succ_iff {α : Type*} (l : α) (cs : List (OrderedTree α)) (n : ℕ) :
    treeHeight (.node l cs) ≤ n + 1 ↔ ∀ c ∈ cs, treeHeight c ≤ n := by
  rw [treeHeight, Nat.add_comm 1, Nat.add_le_add_iff_right, treeHeightList_le_iff]

/-- Every `OrderedTree α` has height at least `1`. -/
theorem one_le_treeHeight {α : Type*} (t : OrderedTree α) : 1 ≤ treeHeight t := by
  cases t; rw [treeHeight]; omega

/-- Shift a well-labelled tree's labels by `d : ℤ`, mapping `WellLabelledTree x` to
`WellLabelledTree (x + d)`. -/
def shiftWellLabelled (d : ℤ) {x : ℤ} (t : WellLabelledTree x) : WellLabelledTree (x + d) :=
  ⟨shiftTree d t.1, (isWellLabelled_iff (x + d) (shiftTree d t.1)).mpr
    ⟨by rw [shiftTree_label, ((isWellLabelled_iff x t.1).mp t.2).1],
      isWellIncrement_shiftTree d ((isWellLabelled_iff x t.1).mp t.2).2⟩⟩

@[simp]
theorem shiftWellLabelled_val (d : ℤ) {x : ℤ} (t : WellLabelledTree x) :
    (shiftWellLabelled d t).1 = shiftTree d t.1 := by
  rw [shiftWellLabelled]

private theorem treeHeight_shiftTree (d : ℤ) (t : OrderedTree ℤ) :
    treeHeight (shiftTree d t) = treeHeight t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [shiftTree_node, treeHeight, treeHeight]; congr 1; clear l
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.map_cons, treeHeightList]
      rw [ih c List.mem_cons_self, ihcs (fun e he ↦ ih e (List.mem_cons_of_mem c he))]

private def shiftWellLabelledEquiv (x y : ℤ) : WellLabelledTree x ≃ WellLabelledTree y where
  toFun t := ⟨shiftTree (y - x) t.1, (isWellLabelled_iff y (shiftTree (y - x) t.1)).mpr
    ⟨by have hl := ((isWellLabelled_iff x t.1).mp t.2).1; rw [shiftTree_label, hl]; omega,
      isWellIncrement_shiftTree (y - x) ((isWellLabelled_iff x t.1).mp t.2).2⟩⟩
  invFun t := ⟨shiftTree (x - y) t.1, (isWellLabelled_iff x (shiftTree (x - y) t.1)).mpr
    ⟨by have hl := ((isWellLabelled_iff y t.1).mp t.2).1; rw [shiftTree_label, hl]; omega,
      isWellIncrement_shiftTree (x - y) ((isWellLabelled_iff y t.1).mp t.2).2⟩⟩
  left_inv t := by apply Subtype.ext; simp [show x - y + (y - x) = 0 by omega]
  right_inv t := by apply Subtype.ext; simp [show y - x + (x - y) = 0 by omega]

private def shiftHeightEquiv (x y : ℤ) (n : ℕ) :
    {t : WellLabelledTree x // treeHeight t.1 ≤ n} ≃
      {t : WellLabelledTree y // treeHeight t.1 ≤ n} where
  toFun t := ⟨shiftWellLabelledEquiv x y t.1, by
    change treeHeight (shiftTree (y - x) t.1.1) ≤ n; rw [treeHeight_shiftTree]; exact t.2⟩
  invFun t := ⟨(shiftWellLabelledEquiv x y).symm t.1, by
    change treeHeight (shiftTree (x - y) t.1.1) ≤ n; rw [treeHeight_shiftTree]; exact t.2⟩
  left_inv t := Subtype.ext ((shiftWellLabelledEquiv x y).left_inv t.1)
  right_inv t := Subtype.ext ((shiftWellLabelledEquiv x y).right_inv t.1)

private def piFinSuccEquiv {k : ℕ} (A : Fin (k + 1) → Type*) :
    (∀ i : Fin (k + 1), A i) ≃ A 0 × (∀ j : Fin k, A j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv _ := rfl

private theorem tsum_pi_prod_ennreal {k : ℕ} {A : Fin k → Type*}
    (f : ∀ i : Fin k, A i → ℝ≥0∞) :
    (∑' c : (∀ i : Fin k, A i), ∏ i : Fin k, f i (c i)) = ∏ i : Fin k, ∑' a : A i, f i a := by
  induction k with
  | zero => have : Subsingleton (∀ i : Fin 0, A i) := inferInstance; simp
  | succ k ih =>
    let e := piFinSuccEquiv A
    have h1 : (∑' c : (∀ i : Fin (k + 1), A i), ∏ i : Fin (k + 1), f i (c i)) =
        ∑' p : A 0 × (∀ j : Fin k, A j.succ), f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
      refine (Equiv.tsum_eq e.symm _).symm.trans (tsum_congr fun p ↦ ?_)
      rw [Fin.prod_univ_succ]; congr 1
    rw [h1, tsum_prod']
    have h2 : (∑' a : A 0, ∑' g : (∀ j : Fin k, A j.succ), f 0 a * ∏ j : Fin k, f j.succ (g j)) =
        (∑' a : A 0, f 0 a) * ∑' g : (∀ j : Fin k, A j.succ), ∏ j : Fin k, f j.succ (g j) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [h2, ih (fun j ↦ f j.succ), Fin.prod_univ_succ]

private theorem root_sigma_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {P : ∀ k, (Fin k → Step) → Type*}
    {w₁ : Fin k₁ → Step} {c₁ : P k₁ w₁} {w₂ : Fin k₂ → Step} {c₂ : P k₂ w₂}
    (hw : ∀ i : Fin k₁, w₁ i = w₂ (Fin.cast hk i)) (hc : HEq c₁ c₂) :
    HEq (⟨w₁, c₁⟩ : Σ w : Fin k₁ → Step, P k₁ w) (⟨w₂, c₂⟩ : Σ w : Fin k₂ → Step, P k₂ w) := by
  subst hk; have hweq : w₁ = w₂ := funext fun i ↦ hw i; subst hweq; cases eq_of_heq hc; rfl

private def wellLabelledRootEquiv (x : ℤ) :
    WellLabelledTree x ≃
      Σ k : ℕ, Σ w : Fin k → Step, ∀ i : Fin k, WellLabelledTree (x + (w i : ℤ)) where
  toFun t :=
    match ht1 : t.1 with
    | .node l cs =>
      have hl : l = x := by
        have := ((isWellLabelled_iff x t.1).mp t.2).1
        rw [ht1, OrderedTree.label_node] at this; exact this
      have hcs := (isWellIncrement_node_iff l cs).mp (by
        have := ((isWellLabelled_iff x t.1).mp t.2).2
        rw [ht1] at this; exact this)
      ⟨cs.length,
        fun i ↦ ⟨cs[i].label - x, by
          have hi := (hcs cs[i] (List.getElem_mem _)).1; rw [hl] at hi; exact hi⟩,
        fun i ↦ ⟨cs[i], (isWellLabelled_iff (x + (cs[i].label - x)) cs[i]).mpr
          ⟨by omega, (hcs cs[i] (List.getElem_mem _)).2⟩⟩⟩
  invFun p :=
    ⟨OrderedTree.node x (List.ofFn fun i : Fin p.1 ↦ (p.2.2 i).1),
      (isWellLabelled_iff x _).mpr ⟨rfl, (isWellIncrement_node_iff x _).mpr (by
        intro c hc
        rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩
        have hci := (isWellLabelled_iff (x + (p.2.1 i : ℤ)) (p.2.2 i).1).mp (p.2.2 i).2
        refine ⟨?_, hci.2⟩
        rw [hci.1]
        rcases (p.2.1 i).2 with hs | hs | hs
        · left; omega
        · right; left; omega
        · right; right; omega)⟩⟩
  left_inv t := by
    rcases t with ⟨⟨l, cs⟩, ht⟩
    have hlab : l = x := ((isWellLabelled_iff x (.node l cs)).mp ht).1
    subst hlab
    apply Subtype.ext
    dsimp only
    congr 1
    simp
  right_inv p := by
    rcases p with ⟨k, w, c⟩
    dsimp only
    have hlen : (List.ofFn fun i : Fin k ↦ (c i).1).length = k := List.length_ofFn
    refine Sigma.ext hlen (root_sigma_heq
      (P := fun m w ↦ ∀ i : Fin m, WellLabelledTree (x + (w i : ℤ))) hlen (fun i ↦ ?_) ?_)
    · apply Subtype.ext
      change (List.ofFn fun i : Fin k ↦ (c i).1)[i.1].label - x = (w (Fin.cast hlen i) : ℤ)
      rw [List.getElem_ofFn]
      have heqi : (⟨i.1, by omega⟩ : Fin k) = Fin.cast hlen i := Fin.ext rfl
      have hci := ((isWellLabelled_iff (x + (w (Fin.cast hlen i) : ℤ))
        (c (Fin.cast hlen i)).1).mp (c (Fin.cast hlen i)).2).1
      change (c ⟨i.1, by omega⟩).1.label - x = (w (Fin.cast hlen i) : ℤ)
      rw [heqi, hci]; omega
    · refine Function.hfunext (congrArg Fin hlen) fun i₁ i₂ hi ↦ ?_
      have hi1 : i₁.1 = i₂.1 := by
        have hcongr : ∀ {a b : ℕ} (hab : a = b) {u : Fin a} {v : Fin b},
            HEq u v → u.1 = v.1 := by
          intro a b hab u v huv; subst hab; cases eq_of_heq huv; rfl
        exact hcongr hlen hi
      have hidx : (List.ofFn fun i : Fin k ↦ (c i).1)[i₁.1] = (c i₂).1 := by
        rw [List.getElem_ofFn]; exact congrArg (fun idx ↦ (c idx).1) (Fin.ext hi1)
      exact Subtype.heq_iff_coe_eq (fun _ ↦ by
        have hstep : (List.ofFn fun i : Fin k ↦ (c i).1)[i₁.1].label - x = (w i₂ : ℤ) := by
          rw [List.getElem_ofFn]
          have heqi : (⟨i₁.1, by omega⟩ : Fin k) = i₂ := Fin.ext hi1
          have hci1 := ((isWellLabelled_iff (x + (w i₂ : ℤ)) (c i₂).1).mp (c i₂).2).1
          rw [heqi, hci1]; omega
        change IsWellLabelled (x + ((List.ofFn fun i : Fin k ↦ (c i).1)[i₁.1].label - x)) _ ↔ _
        rw [hstep]) |>.mpr hidx

private def heightRootEquiv (x : ℤ) (n : ℕ) :
    {t : WellLabelledTree x // treeHeight t.1 ≤ n + 1} ≃
      Σ k : ℕ, Σ w : Fin k → Step,
        ∀ i : Fin k, {u : WellLabelledTree (x + (w i : ℤ)) // treeHeight u.1 ≤ n} :=
  let e1 : {t : WellLabelledTree x // treeHeight t.1 ≤ n + 1} ≃
      {p : Σ k : ℕ, Σ w : Fin k → Step, ∀ i : Fin k, WellLabelledTree (x + (w i : ℤ)) //
        ∀ i : Fin p.1, treeHeight (p.2.2 i).1 ≤ n} :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨wellLabelledRootEquiv x t, by
        rcases t with ⟨⟨l, cs⟩, htl⟩
        have hl : l = x := ((isWellLabelled_iff x (.node l cs)).mp htl).1
        subst hl
        rw [treeHeight_node_le_succ_iff] at ht
        intro i
        exact ht cs[i.1] (List.getElem_mem _)⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨(wellLabelledRootEquiv x).symm p, by
        rcases p with ⟨k, w, c⟩
        change treeHeight (.node x (List.ofFn fun i : Fin k ↦ (c i).1)) ≤ n + 1
        rw [treeHeight_node_le_succ_iff]
        intro d hd
        rcases List.mem_ofFn.mp hd with ⟨i, rfl⟩
        exact hp i⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext ((wellLabelledRootEquiv x).left_inv t)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext ((wellLabelledRootEquiv x).right_inv p) }
  let e2 : {p : Σ k : ℕ, Σ w : Fin k → Step, ∀ i : Fin k, WellLabelledTree (x + (w i : ℤ)) //
      ∀ i : Fin p.1, treeHeight (p.2.2 i).1 ≤ n} ≃
      Σ k : ℕ, Σ w : Fin k → Step,
        ∀ i : Fin k, {u : WellLabelledTree (x + (w i : ℤ)) // treeHeight u.1 ≤ n} :=
    { toFun := fun ⟨⟨k, w, c⟩, hp⟩ ↦ ⟨k, w, fun i ↦ ⟨c i, hp i⟩⟩
      invFun := fun ⟨k, w, c⟩ ↦ ⟨⟨k, w, fun i ↦ (c i).1⟩, fun i ↦ (c i).2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  e1.trans e2

private theorem pmf_fin_congr {α : Type*} (η : ∀ k : ℕ, PMF (Fin k → α))
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (f₁ : Fin k₁ → α) (f₂ : Fin k₂ → α)
    (hf : ∀ i : Fin k₁, f₁ i = f₂ (Fin.cast hk i)) :
    η k₁ f₁ = η k₂ f₂ := by
  subst hk; congr 1; ext i; exact hf i

private theorem treeWeight_node_ofFn (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (x : ℤ) {k : ℕ} (w : Fin k → Step) (c : Fin k → OrderedTree ℤ)
    (hc : ∀ i : Fin k, (c i).label = x + (w i : ℤ)) :
    treeWeight ξ η (.node x (List.ofFn c)) =
      ξ k * η k w * ∏ i : Fin k, treeWeight ξ η (c i) := by
  have hstep :
      ∀ i : Fin (List.ofFn c).length,
        (List.ofFn c)[i].label - x = -1 ∨ (List.ofFn c)[i].label - x = 0 ∨
          (List.ofFn c)[i].label - x = 1 := by
    intro i
    have hi : i.1 < k := by simpa [List.length_ofFn] using i.2
    change (List.ofFn c)[i.1].label - x = -1 ∨ (List.ofFn c)[i.1].label - x = 0 ∨
      (List.ofFn c)[i.1].label - x = 1
    rw [List.getElem_ofFn, hc ⟨i.1, hi⟩]
    rcases (w ⟨i.1, hi⟩).2 with hs | hs | hs
    · left; omega
    · right; left; omega
    · right; right; omega
  rw [treeWeight_node ξ η x (List.ofFn c) hstep]
  have hlen : (List.ofFn c).length = k := List.length_ofFn
  have hη :
      η (List.ofFn c).length (fun i ↦ ⟨(List.ofFn c)[i].label - x, hstep i⟩) = η k w := by
    refine pmf_fin_congr η hlen _ _ fun i ↦ ?_
    apply Subtype.ext
    have hi : i.1 < k := by omega
    change (List.ofFn c)[i.1].label - x = (w (Fin.cast hlen i) : ℤ)
    rw [List.getElem_ofFn, hc ⟨i.1, hi⟩]
    have : (⟨i.1, hi⟩ : Fin k) = Fin.cast hlen i := Fin.ext rfl
    rw [this]; omega
  have hprod :
      (∏ i : Fin (List.ofFn c).length, treeWeight ξ η (List.ofFn c)[i]) =
        ∏ i : Fin k, treeWeight ξ η (c i) := by
    refine Fintype.prod_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i ↦ ?_
    change treeWeight ξ η (List.ofFn c)[i.1] = treeWeight ξ η (c (Fin.cast hlen i))
    rw [List.getElem_ofFn]
    rfl
  rw [hη, hprod, hlen]

private noncomputable def truncHeightMass (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (n : ℕ) (x : ℤ) : ℝ≥0∞ :=
  ∑' t : {t : WellLabelledTree x // treeHeight t.1 ≤ n}, treeWeight ξ η t.1

private theorem truncHeightMass_shift (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (n : ℕ) (x y : ℤ) :
    truncHeightMass ξ η n x = truncHeightMass ξ η n y := by
  rw [truncHeightMass, truncHeightMass]
  refine (tsum_congr fun (t : {t : WellLabelledTree x // treeHeight t.1 ≤ n}) ↦
    (treeWeight_shiftTree ξ η (y - x) t.1.1).symm).trans ?_
  exact Equiv.tsum_eq (shiftHeightEquiv x y n)
    (fun t : {t : WellLabelledTree y // treeHeight t.1 ≤ n} ↦ treeWeight ξ η t.1.1)

private theorem truncHeightMass_zero (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) (x : ℤ) :
    truncHeightMass ξ η 0 x = 0 := by
  rw [truncHeightMass]
  have : IsEmpty {t : WellLabelledTree x // treeHeight t.1 ≤ 0} :=
    ⟨fun t ↦ by have := one_le_treeHeight t.1.1; have := t.2; omega⟩
  exact tsum_empty

private theorem truncHeightMass_succ (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (n : ℕ) (x : ℤ) :
    truncHeightMass ξ η (n + 1) x = ∑' k : ℕ, ξ k * (truncHeightMass ξ η n 0) ^ k := by
  rw [truncHeightMass, (Equiv.tsum_eq (heightRootEquiv x n).symm _).symm, tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_sigma']
  have h2 :
      (∑' w : Fin k → Step,
          ∑' c : (∀ i : Fin k, {u : WellLabelledTree (x + (w i : ℤ)) // treeHeight u.1 ≤ n}),
            treeWeight ξ η ((heightRootEquiv x n).symm ⟨k, w, c⟩).1.1) =
        ∑' w : Fin k → Step, ξ k * η k w * (truncHeightMass ξ η n 0) ^ k := by
    refine tsum_congr fun w ↦ ?_
    have h3 :
        (∑' c : (∀ i : Fin k, {u : WellLabelledTree (x + (w i : ℤ)) // treeHeight u.1 ≤ n}),
            treeWeight ξ η ((heightRootEquiv x n).symm ⟨k, w, c⟩).1.1) =
          ∑' c : (∀ i : Fin k, {u : WellLabelledTree (x + (w i : ℤ)) // treeHeight u.1 ≤ n}),
            (ξ k * η k w) * ∏ i : Fin k, treeWeight ξ η (c i).1.1 :=
      tsum_congr fun c ↦ treeWeight_node_ofFn ξ η x w (fun i ↦ (c i).1.1) fun i ↦
        ((isWellLabelled_iff (x + (w i : ℤ)) (c i).1.1).mp (c i).1.2).1
    rw [h3, ENNReal.tsum_mul_left,
      tsum_pi_prod_ennreal (fun (i : Fin k)
        (a : {u : WellLabelledTree (x + (w i : ℤ)) // treeHeight u.1 ≤ n}) ↦
        treeWeight ξ η a.1.1)]
    congr 1
    have hprod :
        (∏ i : Fin k,
            ∑' a : {u : WellLabelledTree (x + (w i : ℤ)) // treeHeight u.1 ≤ n},
              treeWeight ξ η a.1.1) = ∏ _i : Fin k, truncHeightMass ξ η n 0 :=
      Finset.prod_congr rfl fun i _ ↦ truncHeightMass_shift ξ η n (x + (w i : ℤ)) 0
    rw [hprod, Finset.prod_const, Finset.card_fin]
  rw [h2]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, (η k).tsum_coe, one_mul]

private theorem truncHeightMass_le_one (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (n : ℕ) (x : ℤ) :
    truncHeightMass ξ η n x ≤ 1 := by
  rw [truncHeightMass_shift ξ η n x 0]
  induction n with
  | zero => rw [truncHeightMass_zero]; exact zero_le_one
  | succ n ih =>
    rw [truncHeightMass_succ]
    calc
      (∑' k : ℕ, ξ k * (truncHeightMass ξ η n 0) ^ k) ≤ ∑' k : ℕ, ξ k * 1 := by
        refine CompleteLattice.summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable
        gcongr; exact pow_le_one' ih k
      _ = 1 := by simp [ξ.tsum_coe]

private theorem truncHeightMass_monotone (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) (x : ℤ) :
    Monotone (fun n ↦ truncHeightMass ξ η n x) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [truncHeightMass, truncHeightMass]
  exact CompleteLattice.summable.tsum_le_tsum_of_inj
    (fun t ↦ ⟨t.1, Nat.le_succ_of_le t.2⟩)
    (fun _ _ hab ↦ Subtype.ext (Subtype.ext (congrArg (fun u ↦ u.1.1) hab)))
    (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl) CompleteLattice.summable

private theorem tsum_wellLabelledTree_eq_iSup (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (x : ℤ) :
    (∑' t : WellLabelledTree x, treeWeight ξ η t.1) = ⨆ n : ℕ, truncHeightMass ξ η n x := by
  refine le_antisymm ?_ (iSup_le fun n ↦ CompleteLattice.summable.tsum_le_tsum_of_inj
    Subtype.val Subtype.val_injective (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl)
    CompleteLattice.summable)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ le_iSup_of_le (s.sup fun t ↦ treeHeight t.1) ?_
  let M := s.sup fun t ↦ treeHeight t.1
  let s' : Finset {t : WellLabelledTree x // treeHeight t.1 ≤ M} :=
    s.subtype fun t ↦ treeHeight t.1 ≤ M
  have hsum : (∑ t ∈ s, treeWeight ξ η t.1) = ∑ t ∈ s', treeWeight ξ η t.1.1 := by
    dsimp only [s']
    rw [Finset.sum_subtype_eq_sum_filter (f := fun t : WellLabelledTree x ↦ treeWeight ξ η t)]
    exact (Finset.sum_congr (Finset.filter_true_of_mem fun t ht ↦
      Finset.le_sup (f := fun u : WellLabelledTree x ↦ treeHeight u.1) ht) fun _ _ ↦ rfl).symm
  rw [hsum, truncHeightMass]
  exact sum_le_tsum s'

private theorem tsum_iSup_of_monotone_ennreal {α : Type*} {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a)) :
    (∑' a : α, ⨆ n : ℕ, f a n) = ⨆ n : ℕ, ∑' a : α, f a n := by
  rw [tsum_eq_iSup_sum]
  calc
    (⨆ s : Finset α, ∑ a ∈ s, ⨆ n : ℕ, f a n)
        = ⨆ s : Finset α, ⨆ n : ℕ, ∑ a ∈ s, f a n :=
      iSup_congr fun _ ↦ ENNReal.finsetSum_iSup_of_monotone hf
    _ = ⨆ n : ℕ, ⨆ s : Finset α, ∑ a ∈ s, f a n := iSup_comm
    _ = ⨆ n : ℕ, ∑' a : α, f a n := iSup_congr fun _ ↦ (tsum_eq_iSup_sum).symm

private theorem iSup_pow_of_monotone_ennreal {f : ℕ → ℝ≥0∞} (hf : Monotone f) (k : ℕ) :
    (⨆ n : ℕ, f n) ^ k = ⨆ n : ℕ, f n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ENNReal.iSup_mul]
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
    · rw [ENNReal.mul_iSup]
      refine iSup_le fun j ↦ le_iSup_of_le (max i j) ?_
      rw [pow_succ]
      exact mul_le_mul' (pow_le_pow_left' (hf (le_max_left i j)) k) (hf (le_max_right i j))
    · refine le_iSup_of_le i ?_
      rw [ENNReal.mul_iSup]
      refine le_iSup_of_le i ?_
      rw [pow_succ]

private theorem geom_sum_real (x : ℝ) (k : ℕ) :
    (1 - x) * ∑ j ∈ Finset.range k, x ^ j = 1 - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem eq_one_of_tsum_pow_eq (ξ : PMF ℕ)
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {q : ℝ≥0∞} (hq : q ≤ 1) (hfp : ∑' k : ℕ, ξ k * q ^ k = q) :
    q = 1 := by
  by_contra hne
  have hlt : q < 1 := lt_of_le_of_ne hq hne
  let x : ℝ := q.toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hx1 : x < 1 := (ENNReal.toReal_lt_toReal hlt.ne_top ENNReal.one_ne_top).mpr hlt |>.trans_eq
    ENNReal.toReal_one
  have hξ_ne_top : ∀ k : ℕ, ξ k ≠ ∞ := fun k ↦ (ξ.coe_le_one k).trans_lt ENNReal.one_lt_top |>.ne
  have hξ_sum : Summable fun k : ℕ ↦ (ξ k).toReal :=
    ENNReal.summable_toReal (by rw [ξ.tsum_coe]; exact ENNReal.one_ne_top)
  have hξ_tsum : (∑' k : ℕ, (ξ k).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq hξ_ne_top, ξ.tsum_coe, ENNReal.toReal_one]
  have hξm_ne_top : (∑' k : ℕ, (k : ℝ≥0∞) * ξ k) ≠ ∞ := (hξm.trans_lt ENNReal.one_lt_top).ne
  have hξm_sum : Summable fun k : ℕ ↦ (k : ℝ) * (ξ k).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.summable_toReal hξm_ne_top
  have hξm_tsum : (∑' k : ℕ, (k : ℝ) * (ξ k).toReal) ≤ 1 := by
    have h1 := (ENNReal.toReal_le_toReal hξm_ne_top ENNReal.one_ne_top).mpr hξm
    rw [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun k ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (hξ_ne_top k))] at h1
    simpa [ENNReal.toReal_mul] using h1
  have hfp_real : (∑' k : ℕ, (ξ k).toReal * x ^ k) = x := by
    have hcongr := congrArg ENNReal.toReal hfp
    rw [ENNReal.tsum_toReal_eq (fun k ↦
      ENNReal.mul_ne_top (hξ_ne_top k) (ENNReal.pow_ne_top hlt.ne_top))] at hcongr
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hcongr
  have hpow_sum : Summable fun k : ℕ ↦ (ξ k).toReal * x ^ k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx0 k))
      (fun k ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx0 hx1.le)) hξ_sum
  have hdiff_tsum : (∑' k : ℕ, (ξ k).toReal * (1 - x ^ k)) = 1 - x := by
    have heq : (fun k : ℕ ↦ (ξ k).toReal * (1 - x ^ k)) =
        fun k : ℕ ↦ (ξ k).toReal - (ξ k).toReal * x ^ k := by ext k; ring
    rw [heq, hξ_sum.tsum_sub hpow_sum, hξ_tsum, hfp_real]
  let g : ℕ → ℝ := fun k ↦ (ξ k).toReal * ∑ j ∈ Finset.range k, x ^ j
  have hgeom : ∀ k : ℕ, (ξ k).toReal * (1 - x ^ k) = (1 - x) * g k := fun k ↦ by
    simp only [g]; rw [← geom_sum_real x k]; ring
  have hle_all : ∀ k : ℕ, g k ≤ (k : ℝ) * (ξ k).toReal := fun k ↦ by
    simp only [g]; rw [mul_comm (k : ℝ) ((ξ k).toReal)]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc (∑ j ∈ Finset.range k, x ^ j) ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hx0 hx1.le
      _ = k := by simp
  have hg_sum : Summable g := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg hx0 j)) hle_all hξm_sum
  have hg_tsum : (∑' k : ℕ, g k) = 1 := by
    have hmul : (1 - x) * ∑' k : ℕ, g k = 1 - x := by
      rw [← hg_sum.tsum_mul_left]; simpa [← hgeom] using hdiff_tsum
    exact mul_left_cancel₀ (by linarith : 1 - x ≠ 0) (by linarith)
  by_cases hge2 : ∃ k : ℕ, 2 ≤ k ∧ 0 < (ξ k).toReal
  · rcases hge2 with ⟨k₀, hk₀, hξk₀⟩
    have hlt_k₀ : g k₀ < (k₀ : ℝ) * (ξ k₀).toReal := by
      simp only [g]; rw [mul_comm (k₀ : ℝ) ((ξ k₀).toReal)]
      refine mul_lt_mul_of_pos_left ?_ hξk₀
      simpa using Finset.sum_lt_sum (fun j _ ↦ pow_le_one₀ hx0 hx1.le)
        ⟨1, Finset.mem_range.mpr (by omega), by simpa using hx1⟩
    have hstrict := Summable.tsum_lt_tsum_of_nonneg (fun k ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg hx0 j)) hle_all hlt_k₀ hξm_sum
    linarith
  · push Not at hge2
    have hzero : ∀ k : ℕ, 2 ≤ k → (ξ k).toReal = 0 := fun k hk ↦
      le_antisymm (hge2 k hk) ENNReal.toReal_nonneg
    have hsum1 : (∑' k : ℕ, g k) = g 1 := by
      refine tsum_eq_single 1 fun k hk ↦ ?_
      rcases lt_trichotomy k 1 with hlt0 | rfl | hgt1
      · have hk0 : k = 0 := by omega
        subst hk0; simp [g]
      · exact absurd rfl hk
      · simp [g, hzero k (by omega)]
    have hg1 : g 1 = (ξ 1).toReal := by simp [g]
    have hξ1_real : (ξ 1).toReal < 1 :=
      (ENNReal.toReal_lt_toReal (hξ_ne_top 1) ENNReal.one_ne_top).mpr hξ₁ |>.trans_eq
        ENNReal.toReal_one
    linarith

/-- For any critical or subcritical offspring distribution `ξ` with `ξ 1 < 1` and any
displacement laws `η`, the sum of `treeWeight ξ η` over `WellLabelledTree x` equals `1`. -/
theorem tsum_treeWeight_eq_one (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (x : ℤ) :
    ∑' t : WellLabelledTree x, treeWeight ξ η t.1 = 1 := by
  rw [tsum_wellLabelledTree_eq_iSup, iSup_congr fun n ↦ truncHeightMass_shift ξ η n x 0]
  let q : ℝ≥0∞ := ⨆ n : ℕ, truncHeightMass ξ η n 0
  have hmono := truncHeightMass_monotone ξ η 0
  have hq_le : q ≤ 1 := iSup_le fun n ↦ truncHeightMass_le_one ξ η n 0
  have hq_shift : q = ⨆ n : ℕ, truncHeightMass ξ η (n + 1) 0 := by
    refine le_antisymm (iSup_le fun n ↦ (hmono (Nat.le_succ n)).trans
      (le_iSup (fun m ↦ truncHeightMass ξ η (m + 1) 0) n))
      (iSup_le fun n ↦ le_iSup (fun m ↦ truncHeightMass ξ η m 0) (n + 1))
  have hfp : ∑' k : ℕ, ξ k * q ^ k = q := by
    calc (∑' k : ℕ, ξ k * q ^ k)
          = ∑' k : ℕ, ⨆ n : ℕ, ξ k * (truncHeightMass ξ η n 0) ^ k :=
        tsum_congr fun k ↦ by rw [iSup_pow_of_monotone_ennreal hmono k, ENNReal.mul_iSup]
      _ = ⨆ n : ℕ, ∑' k : ℕ, ξ k * (truncHeightMass ξ η n 0) ^ k :=
        tsum_iSup_of_monotone_ennreal fun k _ _ hmn ↦
          mul_le_mul_right (pow_le_pow_left' (hmono hmn) k) (ξ k)
      _ = ⨆ n : ℕ, truncHeightMass ξ η (n + 1) 0 :=
        iSup_congr fun n ↦ (truncHeightMass_succ ξ η n 0).symm
      _ = q := hq_shift.symm
  exact eq_one_of_tsum_pow_eq ξ hξ₁ hξm hq_le hfp

/-! ### 3. The BGW Law $\Pi_x$, Truncation Laws $\Pi_x^{[l]}$, and Excursions $\Pi^\pm$ -/

/-- The law $\Pi_x$ on `WellLabelledTree x` of a $(\xi, \eta)$-well-labelled
Bienaymé--Galton--Watson tree rooted at `x : ℤ`. -/
noncomputable def bgwLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (x : ℤ) :
    PMF (WellLabelledTree x) :=
  ⟨fun t ↦ treeWeight ξ η t.1,
    (tsum_treeWeight_eq_one ξ η hξ₁ hξm x) ▸ CompleteLattice.summable.hasSum⟩

@[simp]
theorem bgwLaw_apply (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (x : ℤ)
    (t : WellLabelledTree x) :
    bgwLaw ξ η hξ₁ hξm x t = treeWeight ξ η t.1 := by
  rw [bgwLaw]; rfl

/-- Shifting all labels by `d : ℤ` maps `bgwLaw ... x` to `bgwLaw ... (x + d)`. -/
theorem bgwLaw_map_shiftWellLabelled (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (x d : ℤ) :
    (bgwLaw ξ η hξ₁ hξm x).map (shiftWellLabelled d) = bgwLaw ξ η hξ₁ hξm (x + d) := by
  classical
  ext t
  rw [PMF.map_apply, bgwLaw_apply]
  let e : WellLabelledTree x ≃ WellLabelledTree (x + d) :=
    { toFun := shiftWellLabelled d
      invFun := fun u ↦ ⟨shiftTree (-d) u.1,
        (isWellLabelled_iff x (shiftTree (-d) u.1)).mpr
          ⟨by have hl := ((isWellLabelled_iff (x + d) u.1).mp u.2).1
              rw [shiftTree_label, hl]; omega,
            isWellIncrement_shiftTree (-d) ((isWellLabelled_iff (x + d) u.1).mp u.2).2⟩⟩
      left_inv := fun u ↦ by apply Subtype.ext; simp
      right_inv := fun u ↦ by apply Subtype.ext; simp }
  have hsingle :
      (∑' u : WellLabelledTree x,
          if t = shiftWellLabelled d u then bgwLaw ξ η hξ₁ hξm x u else 0) =
        bgwLaw ξ η hξ₁ hξm x (e.symm t) := by
    refine (tsum_eq_single (e.symm t) fun u hu ↦ ?_).trans ?_
    · have hne : t ≠ shiftWellLabelled d u := fun heq ↦ hu (e.injective (by
        rw [e.apply_symm_apply t]; exact heq.symm))
      simp [hne]
    · have heq : t = shiftWellLabelled d (e.symm t) := (e.apply_symm_apply t).symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd heq hn)]
  refine (tsum_congr fun u ↦
    ite_dec_congr (Classical.propDecidable _) _ _ _).trans (hsingle.trans ?_)
  rw [bgwLaw_apply]
  exact treeWeight_shiftTree ξ η (-d) t.1

/-- The truncation law $\Pi_x^{[l]}$: distribution of `truncateTree l t.1` when `t` is
sampled from `bgwLaw ξ η hξ₁ hξm x`. -/
noncomputable def truncLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (x l : ℤ) :
    PMF (OrderedTree ℤ) :=
  (bgwLaw ξ η hξ₁ hξm x).map (fun t ↦ truncateTree l t.1)

@[simp]
theorem truncLaw_apply (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (x l : ℤ)
    (τ : OrderedTree ℤ) :
    truncLaw ξ η hξ₁ hξm x l τ =
      ∑' t : WellLabelledTree x, if τ = truncateTree l t.1 then treeWeight ξ η t.1 else 0 := by
  rw [truncLaw, PMF.map_apply]
  refine tsum_congr fun t ↦ ?_; simp only [bgwLaw_apply]

/-- The positive tree excursion law $\Pi^+ := \Pi_1^{[0]}$. -/
noncomputable def posExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    PMF (OrderedTree ℤ) :=
  truncLaw ξ η hξ₁ hξm 1 0

/-- The negative tree excursion law $\Pi^- := \Pi_{-1}^{[0]}$. -/
noncomputable def negExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    PMF (OrderedTree ℤ) :=
  truncLaw ξ η hξ₁ hξm (-1) 0

theorem posExcLaw_def (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    posExcLaw ξ η hξ₁ hξm = truncLaw ξ η hξ₁ hξm 1 0 := by
  rw [posExcLaw]

theorem negExcLaw_def (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    negExcLaw ξ η hξ₁ hξm = truncLaw ξ η hξ₁ hξm (-1) 0 := by
  rw [negExcLaw]

private theorem allLabels_truncateTree_zero (P : ℤ → Prop) (hP0 : P 0)
    (hstep : ∀ a b, P a → a ≠ 0 → (b - a = -1 ∨ b - a = 0 ∨ b - a = 1) → P b)
    {t : OrderedTree ℤ} (ht : IsWellIncrement t) (h0 : P t.label) :
    AllLabels P (truncateTree 0 t) := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    rw [isWellIncrement_node_iff] at ht
    rw [OrderedTree.label_node] at h0
    rw [truncateTree_node]
    split_ifs with hx
    · simp [hx, hP0]
    · rw [allLabels_node_iff]
      refine ⟨h0, fun d hd ↦ ?_⟩
      rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
      exact ih c hc (ht c hc).2 (hstep x c.label h0 hx (ht c hc).1)

private theorem allLabels_nonneg_truncateTree_zero {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) (h0 : 0 ≤ t.label) :
    AllLabels (0 ≤ ·) (truncateTree 0 t) :=
  allLabels_truncateTree_zero (0 ≤ ·) le_rfl (fun _ _ ha hne hs ↦ by omega) ht h0

private theorem allLabels_nonpos_truncateTree_zero {t : OrderedTree ℤ}
    (ht : IsWellIncrement t) (h0 : t.label ≤ 0) :
    AllLabels (· ≤ 0) (truncateTree 0 t) :=
  allLabels_truncateTree_zero (· ≤ 0) le_rfl (fun _ _ ha hne hs ↦ by omega) ht h0

private theorem leavesAtLabel_truncateTree (l : ℤ) (t : OrderedTree ℤ) :
    LeavesAtLabel l (truncateTree l t) := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    rw [truncateTree_node]
    split_ifs with hx
    · simp [leavesAtLabel_node_iff]
    · rw [leavesAtLabel_node_iff]
      refine ⟨fun hxl ↦ absurd hxl hx, fun d hd ↦ ?_⟩
      rcases List.mem_map.mp hd with ⟨c, hc, rfl⟩
      exact ih c hc

/-- The support of `posExcLaw` is contained in `IsPosExcursion` ($\mathcal{E}_+$). -/
theorem mem_support_posExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {τ : OrderedTree ℤ} (hτ : τ ∈ (posExcLaw ξ η hξ₁ hξm).support) :
    IsPosExcursion τ := by
  rw [posExcLaw_def, truncLaw, PMF.mem_support_iff] at hτ
  by_contra hnot
  apply hτ
  rw [PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun t ↦ ?_
  split_ifs with heq
  · exfalso; apply hnot; subst heq
    have ht := (isWellLabelled_iff 1 t.1).mp t.2
    rw [isPosExcursion_def]
    exact ⟨(isWellLabelled_iff 1 (truncateTree 0 t.1)).mpr
      ⟨by rw [truncateTree_label, ht.1], isWellIncrement_truncateTree 0 ht.2⟩,
      allLabels_nonneg_truncateTree_zero ht.2 (by omega),
      leavesAtLabel_truncateTree 0 t.1⟩
  · rfl

/-- The support of `negExcLaw` is contained in `IsNegExcursion` ($\mathcal{E}_-$). -/
theorem mem_support_negExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {τ : OrderedTree ℤ} (hτ : τ ∈ (negExcLaw ξ η hξ₁ hξm).support) :
    IsNegExcursion τ := by
  rw [negExcLaw_def, truncLaw, PMF.mem_support_iff] at hτ
  by_contra hnot
  apply hτ
  rw [PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun t ↦ ?_
  split_ifs with heq
  · exfalso; apply hnot; subst heq
    have ht := (isWellLabelled_iff (-1) t.1).mp t.2
    rw [isNegExcursion_def]
    exact ⟨(isWellLabelled_iff (-1) (truncateTree 0 t.1)).mpr
      ⟨by rw [truncateTree_label, ht.1], isWellIncrement_truncateTree 0 ht.2⟩,
      allLabels_nonpos_truncateTree_zero ht.2 (by omega),
      leavesAtLabel_truncateTree 0 t.1⟩
  · rfl

mutual
  /-- Explicit excursion weight $\prod_{v \in V(\tau), \ell_\tau(v) \ne 0} \xi(c_\tau(v))
  \eta^{(c_\tau(v))}([v]_\tau)$ of a tree excursion `τ`. -/
  noncomputable def excTreeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) :
      OrderedTree ℤ → ℝ≥0∞
    | .node l cs =>
      if l = 0 then 1
      else if h : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 then
        ξ cs.length * η cs.length (fun i ↦ ⟨(cs[i]).label - l, h i⟩) *
          excTreeWeightList ξ η cs
      else 0

  /-- Product of `excTreeWeight ξ η` across a list of child subtrees. -/
  noncomputable def excTreeWeightList (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step)) :
      List (OrderedTree ℤ) → ℝ≥0∞
    | [] => 1
    | c :: cs => excTreeWeight ξ η c * excTreeWeightList ξ η cs
end

private theorem excTreeWeightList_eq_prod (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (cs : List (OrderedTree ℤ)) :
    excTreeWeightList ξ η cs = ∏ i : Fin cs.length, excTreeWeight ξ η cs[i] := by
  induction cs with
  | nil => simp [excTreeWeightList]
  | cons c cs ih => simp only [excTreeWeightList, ih, List.length_cons, Fin.prod_univ_succ]; rfl

@[simp]
theorem excTreeWeight_node_zero (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (cs : List (OrderedTree ℤ)) :
    excTreeWeight ξ η (.node 0 cs) = 1 := by
  rw [excTreeWeight]; simp

theorem excTreeWeight_node_ne_zero (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    {l : ℤ} (hl : l ≠ 0) (cs : List (OrderedTree ℤ))
    (h : ∀ i : Fin cs.length,
      (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1) :
    excTreeWeight ξ η (.node l cs) =
      ξ cs.length * η cs.length (fun i ↦ ⟨(cs[i]).label - l, h i⟩) *
        ∏ i : Fin cs.length, excTreeWeight ξ η cs[i] := by
  rw [excTreeWeight, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hl)]
  split_ifs with h'
  · rw [excTreeWeightList_eq_prod]
  · exact absurd h h'

private def truncZeroNodeEquiv {x : ℤ} (hx : x ≠ 0) (cs : List (OrderedTree ℤ))
    (hinc : ∀ i : Fin cs.length,
      (cs[i]).label - x = -1 ∨ (cs[i]).label - x = 0 ∨ (cs[i]).label - x = 1) :
    {t : WellLabelledTree x // truncateTree 0 t.1 = .node x cs} ≃
      (∀ i : Fin cs.length,
        {u : WellLabelledTree cs[i].label // truncateTree 0 u.1 = cs[i]}) where
  toFun t i :=
    match ht1 : t.1.1 with
    | .node l ts =>
      have hlab : l = x := by
        have := ((isWellLabelled_iff x t.1.1).mp t.1.2).1
        rw [ht1, OrderedTree.label_node] at this; exact this
      have hts_map : ts.map (truncateTree 0) = cs := by
        have htr : truncateTree 0 (.node l ts) = .node x cs := by rw [← ht1]; exact t.2
        rw [truncateTree_node, ite_eq_right_iff.mpr (fun h0 ↦ absurd (hlab ▸ h0) hx)] at htr
        exact (OrderedTree.node.inj htr).2
      have hlen : ts.length = cs.length := by
        simpa [List.length_map] using congrArg List.length hts_map
      have hti := ((isWellIncrement_node_iff l ts).mp (by
        have := ((isWellLabelled_iff x t.1.1).mp t.1.2).2; rw [ht1] at this; exact this))
        ts[i.1] (List.getElem_mem _)
      have hci_eq : truncateTree 0 ts[i.1] = cs[i] := by
        have := congrArg (fun l : List (OrderedTree ℤ) ↦ l[i.1]?) hts_map
        simpa [List.getElem?_map, List.getElem?_eq_getElem (by omega : i.1 < ts.length),
          List.getElem?_eq_getElem i.2] using this
      ⟨⟨ts[i.1], (isWellLabelled_iff cs[i].label ts[i.1]).mpr
        ⟨by rw [← hci_eq, truncateTree_label], hti.2⟩⟩, hci_eq⟩
  invFun u :=
    ⟨⟨.node x (List.ofFn fun i : Fin cs.length ↦ (u i).1.1),
      (isWellLabelled_iff x _).mpr ⟨rfl, (isWellIncrement_node_iff x _).mpr fun d hd ↦ by
        rcases List.mem_ofFn.mp hd with ⟨i, rfl⟩
        have hui := (isWellLabelled_iff cs[i].label (u i).1.1).mp (u i).1.2
        exact ⟨by rw [hui.1]; exact hinc i, hui.2⟩⟩⟩,
      by
        rw [truncateTree_node, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx), List.map_ofFn]
        congr 1; refine List.ext_getElem (by simp) fun j _ hj2 ↦ ?_
        simp only [List.getElem_ofFn, Function.comp_apply]; exact (u ⟨j, hj2⟩).2⟩
  left_inv t := by
    rcases t with ⟨⟨⟨l, ts⟩, ht⟩, htrunc⟩
    have hlab : l = x := ((isWellLabelled_iff x (.node l ts)).mp ht).1
    subst hlab; apply Subtype.ext; apply Subtype.ext; dsimp only
    rw [truncateTree_node, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx)] at htrunc
    have hlen : ts.length = cs.length := by
      simpa [List.length_map] using congrArg List.length (OrderedTree.node.inj htrunc).2
    congr 1; refine List.ext_getElem (by simpa using hlen.symm) fun j _ _ ↦ ?_
    simp [List.getElem_ofFn]
  right_inv u := by
    funext i; apply Subtype.ext; apply Subtype.ext; simp [List.getElem_ofFn]

private theorem truncLaw_zero_aux (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    ∀ τ : OrderedTree ℤ, ∀ x : ℤ, IsWellLabelled x τ → LeavesAtLabel 0 τ →
      (∑' t : {t : WellLabelledTree x // truncateTree 0 t.1 = τ}, treeWeight ξ η t.1.1) =
        excTreeWeight ξ η τ := by
  intro τ
  induction τ using OrderedTree.ind with
  | node l cs ih =>
    intro x hwl hleaves
    have hlx : l = x := ((isWellLabelled_iff x (.node l cs)).mp hwl).1; subst hlx
    by_cases hx0 : l = 0
    · subst hx0
      have hcs : cs = [] := ((leavesAtLabel_node_iff 0 0 cs).mp hleaves).1 rfl; subst hcs
      have heq :
          (∑' t : {t : WellLabelledTree 0 // truncateTree 0 t.1 = .node 0 []},
              treeWeight ξ η t.1.1) = ∑' t : WellLabelledTree 0, treeWeight ξ η t.1 :=
        Equiv.tsum_eq
          { toFun := Subtype.val
            invFun := fun (t : WellLabelledTree 0) ↦ ⟨t, by
              rcases t with ⟨⟨y, ts⟩, hy⟩
              have hy0 : y = 0 := ((isWellLabelled_iff 0 (.node y ts)).mp hy).1
              subst hy0; simp [truncateTree_node]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } (fun t ↦ treeWeight ξ η t.1)
      rw [heq, tsum_treeWeight_eq_one ξ η hξ₁ hξm 0, excTreeWeight_node_zero]
    · have hinc_node := (isWellIncrement_node_iff l cs).mp
        ((isWellLabelled_iff l (.node l cs)).mp hwl).2
      have hinc : ∀ i : Fin cs.length,
          (cs[i]).label - l = -1 ∨ (cs[i]).label - l = 0 ∨ (cs[i]).label - l = 1 :=
        fun i ↦ (hinc_node cs[i] (List.getElem_mem _)).1
      let e := truncZeroNodeEquiv hx0 cs hinc
      rw [(Equiv.tsum_eq e.symm _).symm]
      have hprod_eq :
          (∑' u : (∀ i : Fin cs.length,
              {u : WellLabelledTree cs[i].label // truncateTree 0 u.1 = cs[i]}),
              treeWeight ξ η (e.symm u).1.1) =
            ∑' u : (∀ i : Fin cs.length,
                {u : WellLabelledTree cs[i].label // truncateTree 0 u.1 = cs[i]}),
              (ξ cs.length * η cs.length (fun i ↦ ⟨cs[i].label - l, hinc i⟩)) *
                ∏ i : Fin cs.length, treeWeight ξ η (u i).1.1 := by
        refine tsum_congr fun u ↦ ?_
        change treeWeight ξ η (.node l (List.ofFn fun i : Fin cs.length ↦ (u i).1.1)) = _
        exact treeWeight_node_ofFn ξ η l
          (fun i ↦ ⟨cs[i].label - l, hinc i⟩) (fun i ↦ (u i).1.1) (fun i ↦ by
            have := ((isWellLabelled_iff cs[i].label (u i).1.1).mp (u i).1.2).1
            change (u i).1.1.label = l + (cs[i].label - l)
            omega)
      rw [hprod_eq, ENNReal.tsum_mul_left,
        tsum_pi_prod_ennreal (fun (i : Fin cs.length)
          (a : {u : WellLabelledTree cs[i].label // truncateTree 0 u.1 = cs[i]}) ↦
          treeWeight ξ η a.1.1),
        excTreeWeight_node_ne_zero ξ η hx0 cs hinc]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hci_wl : IsWellLabelled cs[i].label cs[i] :=
        (isWellLabelled_iff cs[i].label cs[i]).mpr
          ⟨rfl, (hinc_node cs[i] (List.getElem_mem _)).2⟩
      have hci_leaves : LeavesAtLabel 0 cs[i] :=
        ((leavesAtLabel_node_iff 0 l cs).mp hleaves).2 cs[i] (List.getElem_mem _)
      exact ih cs[i] (List.getElem_mem _) cs[i].label hci_wl hci_leaves

/-- Explicit product formula for `truncLaw ... x 0 τ` when `IsWellLabelled x τ` and
`LeavesAtLabel 0 τ`. -/
theorem truncLaw_zero_eq_excTreeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {x : ℤ} {τ : OrderedTree ℤ} (hτ : IsWellLabelled x τ) (hl : LeavesAtLabel 0 τ) :
    truncLaw ξ η hξ₁ hξm x 0 τ = excTreeWeight ξ η τ := by
  rw [truncLaw_apply]
  have hsub :
      (∑' t : WellLabelledTree x,
          if τ = truncateTree 0 t.1 then treeWeight ξ η t.1 else 0) =
        ∑' t : {t : WellLabelledTree x // truncateTree 0 t.1 = τ}, treeWeight ξ η t.1.1 := by
    have hts := tsum_subtype {t : WellLabelledTree x | truncateTree 0 t.1 = τ}
      (fun t ↦ treeWeight ξ η t.1)
    change (∑' t : {t : WellLabelledTree x // truncateTree 0 t.1 = τ}, treeWeight ξ η t.1.1) =
      ∑' t : WellLabelledTree x,
        Set.indicator {t : WellLabelledTree x | truncateTree 0 t.1 = τ}
          (fun t ↦ treeWeight ξ η t.1) t at hts
    rw [hts]
    refine tsum_congr fun t ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h : truncateTree 0 t.1 = τ <;> simp [h, Ne.symm]
  rw [hsub]
  exact truncLaw_zero_aux ξ η hξ₁ hξm τ x hτ hl

/-- Explicit product formula for `posExcLaw` on any positive tree excursion `τ ∈ \mathcal{E}_+`
(line 487 of `arXiv:2611.12525v1`). -/
theorem posExcLaw_eq_excTreeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {τ : OrderedTree ℤ} (hτ : IsPosExcursion τ) :
    posExcLaw ξ η hξ₁ hξm τ = excTreeWeight ξ η τ := by
  rw [posExcLaw_def]
  have h := (isPosExcursion_def τ).mp hτ
  exact truncLaw_zero_eq_excTreeWeight ξ η hξ₁ hξm h.1 h.2.2

/-- Explicit product formula for `negExcLaw` on any negative tree excursion `τ ∈ \mathcal{E}_-`. -/
theorem negExcLaw_eq_excTreeWeight (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {τ : OrderedTree ℤ} (hτ : IsNegExcursion τ) :
    negExcLaw ξ η hξ₁ hξm τ = excTreeWeight ξ η τ := by
  rw [negExcLaw_def]
  have h := (isNegExcursion_def τ).mp hτ
  exact truncLaw_zero_eq_excTreeWeight ξ η hξ₁ hξm h.1 h.2.2

/-! ### 4. Laws $\nu_+$, $\nu_-$, First Hitting Counts, and $\eta_*$ -/

/-- The law $\nu_+$ of the number of label-`0` leaves under `posExcLaw`. -/
noncomputable def nuPlusPMF (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) : PMF ℕ :=
  (posExcLaw ξ η hξ₁ hξm).map zeroLabelCount

/-- The law $\nu_-$ of the number of label-`0` leaves under `negExcLaw`. -/
noncomputable def nuMinusPMF (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) : PMF ℕ :=
  (negExcLaw ξ η hξ₁ hξm).map zeroLabelCount

@[simp]
theorem nuPlusPMF_apply (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (k : ℕ) :
    nuPlusPMF ξ η hξ₁ hξm k =
      ∑' τ : OrderedTree ℤ, if k = zeroLabelCount τ then posExcLaw ξ η hξ₁ hξm τ else 0 := by
  rw [nuPlusPMF]
  convert PMF.map_apply zeroLabelCount (posExcLaw ξ η hξ₁ hξm) k

@[simp]
theorem nuMinusPMF_apply (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (k : ℕ) :
    nuMinusPMF ξ η hξ₁ hξm k =
      ∑' τ : OrderedTree ℤ, if k = zeroLabelCount τ then negExcLaw ξ η hξ₁ hξm τ else 0 := by
  rw [nuMinusPMF]
  convert PMF.map_apply zeroLabelCount (negExcLaw ξ η hξ₁ hξm) k

mutual
  /-- Number of first hitting points of label `l` in `t : OrderedTree ℤ`, i.e., vertices `v` with
  `label v = l` and no strict ancestor with label `l`. -/
  def firstHitCount (l : ℤ) : OrderedTree ℤ → ℕ
    | .node x cs => if x = l then 1 else firstHitCountList l cs

  /-- Sum of `firstHitCount l` across a list of child subtrees. -/
  def firstHitCountList (l : ℤ) : List (OrderedTree ℤ) → ℕ
    | [] => 0
    | c :: cs => firstHitCount l c + firstHitCountList l cs
end

private theorem firstHitCountList_eq_sum (l : ℤ) (cs : List (OrderedTree ℤ)) :
    firstHitCountList l cs = (cs.map (firstHitCount l)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [firstHitCountList, ih]

@[simp, grind =]
theorem firstHitCount_node (l x : ℤ) (cs : List (OrderedTree ℤ)) :
    firstHitCount l (.node x cs) = if x = l then 1 else (cs.map (firstHitCount l)).sum := by
  rw [firstHitCount, firstHitCountList_eq_sum]

/-- `firstHitCount l t` equals the number of vertices labelled `l` in the truncation
`truncateTree l t`. -/
theorem firstHitCount_eq_vertexLabelCount_truncateTree (l : ℤ) (t : OrderedTree ℤ) :
    firstHitCount l t = vertexLabelCount l (truncateTree l t) := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    rw [firstHitCount_node, truncateTree_node]
    split_ifs with hxl
    · simp [hxl]
    · simp only [vertexLabelCount_node, hxl, ↓reduceIte, zero_add, List.map_map]
      congr 1; exact List.map_congr_left ih

@[simp]
theorem firstHitCount_shiftTree (d l : ℤ) (t : OrderedTree ℤ) :
    firstHitCount (l + d) (shiftTree d t) = firstHitCount l t := by
  induction t using OrderedTree.ind with
  | node x cs ih =>
    simp only [shiftTree_node, firstHitCount_node, List.map_map]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · congr 1; exact List.map_congr_left ih

/-- `nuPlusPMF` ($\nu_+$) equals the law under `bgwLaw ... 0` of `firstHitCount (-1)`, the
number of first hitting points of `-1` (lines 194 and 495 of `arXiv:2611.12525v1`). -/
theorem nuPlusPMF_eq_map_firstHitCount (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    nuPlusPMF ξ η hξ₁ hξm =
      (bgwLaw ξ η hξ₁ hξm 0).map (fun t ↦ firstHitCount (-1) t.1) := by
  have h0 : (bgwLaw ξ η hξ₁ hξm 1).map (shiftWellLabelled (-1)) =
      bgwLaw ξ η hξ₁ hξm 0 := by
    simpa using bgwLaw_map_shiftWellLabelled ξ η hξ₁ hξm 1 (-1)
  rw [← h0, PMF.map_comp, nuPlusPMF, posExcLaw_def, truncLaw, PMF.map_comp]
  congr 1; funext t
  simp only [Function.comp_apply, shiftWellLabelled_val, zeroLabelCount_def]
  rw [← firstHitCount_eq_vertexLabelCount_truncateTree 0 t.1]
  simpa using (firstHitCount_shiftTree (-1) 0 t.1).symm

/-- `nuMinusPMF` ($\nu_-$) equals the law under `bgwLaw ... 0` of `firstHitCount 1`, the
number of first hitting points of `1` (lines 200 and 497 of `arXiv:2611.12525v1`). -/
theorem nuMinusPMF_eq_map_firstHitCount (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    nuMinusPMF ξ η hξ₁ hξm =
      (bgwLaw ξ η hξ₁ hξm 0).map (fun t ↦ firstHitCount 1 t.1) := by
  have h0 : (bgwLaw ξ η hξ₁ hξm (-1)).map (shiftWellLabelled 1) =
      bgwLaw ξ η hξ₁ hξm 0 := by
    simpa using bgwLaw_map_shiftWellLabelled ξ η hξ₁ hξm (-1) 1
  rw [← h0, PMF.map_comp, nuMinusPMF, negExcLaw_def, truncLaw, PMF.map_comp]
  congr 1; funext t
  simp only [Function.comp_apply, shiftWellLabelled_val, zeroLabelCount_def]
  rw [← firstHitCount_eq_vertexLabelCount_truncateTree 0 t.1]
  simpa using (firstHitCount_shiftTree 1 0 t.1).symm

/-- Counts `(a, b, c)` of direct children of the root of `t` with increments `-1`, `0`, `1`
relative to `t.label` (for `t.label = 0`, children labelled `-1`, `0`, `1`). -/
def rootChildCounts (t : OrderedTree ℤ) : ℕ × ℕ × ℕ :=
  ((t.children.countP fun c ↦ decide (c.label - t.label = -1)),
   (t.children.countP fun c ↦ decide (c.label - t.label = 0)),
   (t.children.countP fun c ↦ decide (c.label - t.label = 1)))

@[simp]
theorem rootChildCounts_node (l : ℤ) (cs : List (OrderedTree ℤ)) :
    rootChildCounts (.node l cs) =
      ((cs.countP fun c ↦ decide (c.label - l = -1)),
       (cs.countP fun c ↦ decide (c.label - l = 0)),
       (cs.countP fun c ↦ decide (c.label - l = 1))) := by
  rw [rootChildCounts]; rfl

private theorem countP_ofFn_eq_card_filter {k : ℕ} (w : Fin k → Step) (s : Step) :
    ((List.ofFn fun i : Fin k ↦ w i).countP fun x ↦ decide (x = s)) =
      (Finset.univ.filter fun i : Fin k ↦ w i = s).card := by
  rw [List.countP_eq_length_filter]
  have h1 :
      (Finset.univ.filter fun i : Fin k ↦ w i = s).card =
        ((List.finRange k).filter fun i ↦ decide (w i = s)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    congr 1; ext i; simp
  rw [h1, List.ofFn_eq_map, List.filter_map, List.length_map]
  rfl

/-- `etaStarPMF ξ η` ($\eta_*$) equals the law under `bgwLaw ξ η hξ₁ hξm 0` of the root's child
label counts `(-1, 0, 1)` (line 203 of `arXiv:2611.12525v1`). -/
theorem bgwLaw_map_rootChildCounts (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    (bgwLaw ξ η hξ₁ hξm 0).map (fun t ↦ rootChildCounts t.1) = etaStarPMF ξ η := by
  ext ⟨a, b, c⟩
  rw [PMF.map_apply, etaStarPMF_apply]
  let e := (wellLabelledRootEquiv 0).symm
  rw [← Equiv.tsum_eq e _, tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_sigma']
  let triple : (Fin k → Step) → ℕ × ℕ × ℕ := fun w ↦
    ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
     (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
     (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card)
  have hinner : ∀ w : Fin k → Step,
      (∑' ch : (∀ i : Fin k, WellLabelledTree (0 + (w i : ℤ))),
          if (a, b, c) = rootChildCounts (e ⟨k, w, ch⟩).1
          then bgwLaw ξ η hξ₁ hξm 0 (e ⟨k, w, ch⟩) else 0) =
        if triple w = (a, b, c) then ξ k * η k w else 0 := by
    intro w
    have hrc : ∀ ch : (∀ i : Fin k, WellLabelledTree (0 + (w i : ℤ))),
        rootChildCounts (e ⟨k, w, ch⟩).1 = triple w := fun ch ↦ by
      change rootChildCounts (.node 0 (List.ofFn fun i : Fin k ↦ (ch i).1)) = _
      rw [rootChildCounts_node]
      have hl : ∀ i : Fin k, (ch i).1.label - 0 = (w i : ℤ) := fun i ↦ by
        have := ((isWellLabelled_iff (0 + (w i : ℤ)) (ch i).1).mp (ch i).2).1; omega
      have hsub : ∀ s : Step,
          ((List.ofFn fun i : Fin k ↦ (ch i).1).countP fun t ↦ decide (t.label - 0 = (s : ℤ))) =
            (Finset.univ.filter fun i : Fin k ↦ w i = s).card := fun s ↦ by
        rw [← countP_ofFn_eq_card_filter w s, List.ofFn_eq_map, List.ofFn_eq_map,
          List.countP_map, List.countP_map]
        congr 1; funext i; simp only [Function.comp_apply, hl i, Subtype.ext_iff]
      have h1 := hsub stepNegOne; rw [stepNegOne_val] at h1
      have h2 := hsub stepZero; rw [stepZero_val] at h2
      have h3 := hsub stepPosOne; rw [stepPosOne_val] at h3
      exact Prod.ext h1 (Prod.ext h2 h3)
    by_cases heq : triple w = (a, b, c)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd heq hn)]
      have hts :
          (∑' ch : (∀ i : Fin k, WellLabelledTree (0 + (w i : ℤ))),
              if (a, b, c) = rootChildCounts (e ⟨k, w, ch⟩).1
              then bgwLaw ξ η hξ₁ hξm 0 (e ⟨k, w, ch⟩) else 0) =
            ∑' ch : (∀ i : Fin k, WellLabelledTree (0 + (w i : ℤ))),
              (ξ k * η k w) * ∏ i : Fin k, treeWeight ξ η (ch i).1 := by
        refine tsum_congr fun ch ↦ ?_
        rw [hrc ch, ite_eq_left_iff.mpr (fun hn ↦ absurd heq.symm hn), bgwLaw_apply]
        change treeWeight ξ η (.node 0 (List.ofFn fun i : Fin k ↦ (ch i).1)) = _
        exact treeWeight_node_ofFn ξ η 0 w (fun i ↦ (ch i).1) fun i ↦
          ((isWellLabelled_iff (0 + (w i : ℤ)) (ch i).1).mp (ch i).2).1
      rw [hts, ENNReal.tsum_mul_left, tsum_pi_prod_ennreal (fun (i : Fin k)
        (u : WellLabelledTree (0 + (w i : ℤ))) ↦ treeWeight ξ η u.1)]
      rw [Finset.prod_eq_one (fun i _ ↦ tsum_treeWeight_eq_one ξ η hξ₁ hξm (0 + (w i : ℤ))),
        mul_one]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp heq)]
      refine tsum_eq_zero_iff.mpr fun ch ↦ ?_
      rw [hrc ch, ite_eq_right_iff.mpr (fun hp ↦ absurd hp.symm heq)]
  refine (tsum_congr fun w ↦ (tsum_congr fun ch ↦
    ite_dec_congr (Classical.propDecidable _) _ _ _).trans (hinner w)).trans ?_
  calc
    (∑' w : Fin k → Step, if triple w = (a, b, c) then ξ k * η k w else 0)
        = ∑' w : Fin k → Step, ξ k * (if triple w = (a, b, c) then η k w else 0) :=
      tsum_congr fun w ↦ by split_ifs <;> simp
    _ = ξ k * ∑' w : Fin k → Step, if triple w = (a, b, c) then η k w else 0 := by
      convert ENNReal.tsum_mul_left

/-! ### 5. Cyclic Lemma and Kemperman's Formula -/

private def shiftFin {n : ℕ} (j : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨(j.1 + i.1) % n, Nat.mod_lt _ (Fin.pos j)⟩
  invFun i := ⟨(n - j.1 + i.1) % n, Nat.mod_lt _ (Fin.pos j)⟩
  left_inv i := Fin.ext (by
    dsimp only; have hj := j.2; have hi := i.2
    rw [Nat.add_mod_mod, show n - j.1 + (j.1 + i.1) = n + i.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi])
  right_inv i := Fin.ext (by
    dsimp only; have hj := j.2; have hi := i.2
    rw [Nat.add_mod_mod, show j.1 + (n - j.1 + i.1) = n + i.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi])

/-- Cyclic shift of `x : Fin n → α` by `j : Fin n`, sending index `i` to `(j + i) mod n`. -/
def cyclicShift {α : Type*} {n : ℕ} (j : Fin n) (x : Fin n → α) : Fin n → α :=
  fun i ↦ x (shiftFin j i)

@[simp]
theorem cyclicShift_apply {α : Type*} {n : ℕ} (j i : Fin n) (x : Fin n → α) :
    cyclicShift j x i = x ⟨(j.1 + i.1) % n, Nat.mod_lt _ (Fin.pos j)⟩ := by
  rw [cyclicShift]; rfl

/-- Equivalence `Fin n → α ≃ Fin n → α` given by `cyclicShift j`. -/
def cyclicShiftEquiv {α : Type*} {n : ℕ} (j : Fin n) : (Fin n → α) ≃ (Fin n → α) where
  toFun := cyclicShift j
  invFun x i := x ((shiftFin j).symm i)
  left_inv x := by ext i; dsimp only [cyclicShift]; exact congrArg x ((shiftFin j).right_inv i)
  right_inv x := by ext i; dsimp only [cyclicShift]; exact congrArg x ((shiftFin j).left_inv i)

private def periodicWalk {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => periodicWalk hn d m + ((d ⟨m % n, Nat.mod_lt m hn⟩ : ℤ) - 1)

private theorem periodicWalk_add_n {n p : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (hsum : ∑ i : Fin n, ((d i : ℤ) - 1) = -(p : ℤ)) (m : ℕ) :
    periodicWalk hn d (m + n) = periodicWalk hn d m - (p : ℤ) := by
  induction m with
  | zero =>
    rw [zero_add]
    have hrange : ∀ k : ℕ, k ≤ n →
        periodicWalk hn d k = ∑ i ∈ Finset.range k,
          if h : i < n then ((d ⟨i, h⟩ : ℤ) - 1) else 0 := by
      intro k hk
      induction k with
      | zero => simp [periodicWalk]
      | succ k ihk =>
        have hkn : k < n := hk
        have hdite : (if h : k < n then ((d ⟨k, h⟩ : ℤ) - 1) else 0) =
            ((d ⟨k, hkn⟩ : ℤ) - 1) := by split_ifs; · rfl
        have hfin : (⟨k % n, Nat.mod_lt k hn⟩ : Fin n) = ⟨k, hkn⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hkn)
        have hstep_d : ((d ⟨k % n, Nat.mod_lt k hn⟩ : ℤ) - 1) = ((d ⟨k, hkn⟩ : ℤ) - 1) :=
          congrArg (fun idx ↦ (d idx : ℤ) - 1) hfin
        rw [periodicWalk, ihk (Nat.le_of_succ_le hk), Finset.sum_range_succ, hdite, hstep_d]
    rw [hrange n le_rfl]
    have hfin : (∑ i ∈ Finset.range n, if h : i < n then ((d ⟨i, h⟩ : ℤ) - 1) else 0) =
        ∑ i : Fin n, ((d i : ℤ) - 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
        if h : i < n then ((d ⟨i, h⟩ : ℤ) - 1) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hfin, hsum, periodicWalk]; ring
  | succ m ih =>
    rw [Nat.succ_add, periodicWalk, ih, periodicWalk]
    have hfin : (⟨(m + n) % n, Nat.mod_lt (m + n) hn⟩ : Fin n) =
        ⟨m % n, Nat.mod_lt m hn⟩ := Fin.ext (Nat.add_mod_right m n)
    rw [hfin]; ring

private theorem periodicWalk_diff {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) (j k : ℕ) :
    periodicWalk hn d (j + k) - periodicWalk hn d j =
      ∑ i ∈ Finset.range k, ((d ⟨(j + i) % n, Nat.mod_lt _ hn⟩ : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, periodicWalk, Finset.sum_range_succ, ← ih]; ring

private theorem periodicWalk_ivt {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {v : ℤ}
    (hv₂ : periodicWalk hn d m₂ ≤ v) (hv₁ : v ≤ periodicWalk hn d m₁) :
    ∃ m : ℕ, m₁ ≤ m ∧ m ≤ m₂ ∧ periodicWalk hn d m = v := by
  induction m₂ with
  | zero =>
    have hm0 : m₁ = 0 := by omega
    subst hm0; exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ m₂ ih =>
    by_cases heq : periodicWalk hn d (m₂ + 1) = v
    · exact ⟨m₂ + 1, hm, le_rfl, heq⟩
    · have hlt : periodicWalk hn d (m₂ + 1) < v := lt_of_le_of_ne hv₂ heq
      have hstep : periodicWalk hn d m₂ - 1 ≤ periodicWalk hn d (m₂ + 1) := by
        rw [periodicWalk]; omega
      have hm12 : m₁ ≤ m₂ := by
        by_contra hbad
        have hm' : m₁ = m₂ + 1 := by omega
        subst hm'; omega
      obtain ⟨m, hm1, hm2, hvm⟩ := ih hm12 (by omega)
      exact ⟨m, hm1, Nat.le_succ_of_le hm2, hvm⟩

private theorem valid_shift_iff_strict_record {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (d : Fin n → ℕ) (hsum : ∑ i : Fin n, ((d i : ℤ) - 1) = -(p : ℤ)) (j : Fin n) :
    (∀ k ∈ Finset.Ico 1 n,
      -(p : ℤ) < ∑ i ∈ Finset.range k, ((d ⟨(j.1 + i) % n, Nat.mod_lt _ hn⟩ : ℤ) - 1)) ↔
    (∀ m : ℕ, m < j.1 + n → periodicWalk hn d (j.1 + n) < periodicWalk hn d m) := by
  have hwn := periodicWalk_add_n hn d hsum j.1
  constructor
  · intro hvalid m hm
    rcases lt_trichotomy m j.1 with hmj | rfl | hjm
    · have hmn : m + n = j.1 + (n - (j.1 - m)) := by omega
      have hval := hvalid (n - (j.1 - m)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [← periodicWalk_diff hn d j.1 (n - (j.1 - m)), ← hmn,
        periodicWalk_add_n hn d hsum m] at hval
      linarith
    · rw [hwn]; omega
    · have hval := hvalid (m - j.1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [← periodicWalk_diff hn d j.1 (m - j.1), show j.1 + (m - j.1) = m by omega] at hval
      linarith
  · intro hrec k hk
    rw [Finset.mem_Ico] at hk
    rw [← periodicWalk_diff hn d j.1 k]
    have hlt := hrec (j.1 + k) (by omega)
    linarith

/-- **Deterministic Cyclic Lemma**: for `n ≥ 1`, `p ≥ 1`, and `d : Fin n → ℕ` with
`∑ i, ((d i : ℤ) - 1) = -p`, the number of cyclic shifts `j : Fin n` for which all proper
nonempty prefix sums strictly exceed `-p` equals `p`. -/
theorem cyclic_lemma {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (d : Fin n → ℕ)
    (hsum : ∑ i : Fin n, ((d i : ℤ) - 1) = -(p : ℤ)) :
    Nat.card {j : Fin n // ∀ k ∈ Finset.Ico 1 n,
      -(p : ℤ) < ∑ i ∈ Finset.range k,
        ((d ⟨(j.1 + i) % n, Nat.mod_lt _ hn⟩ : ℤ) - 1)} = p := by
  classical
  let W := periodicWalk hn d
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℤ := Finset.univ.inf' hne (fun i : Fin n ↦ W i.1)
  have hM_le : ∀ i : Fin n, M ≤ W i.1 := fun i ↦
    Finset.inf'_le (fun i : Fin n ↦ W i.1) (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin n ↦ W i.1)
  have hM_le_zero : M ≤ 0 := by simpa [W, periodicWalk] using hM_le ⟨0, hn⟩
  have ht_card : (Finset.Ico (M - (p : ℤ)) M).card = p := by simp only [Int.card_Ico]; omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Eq.trans (Finset.card_bij (fun (j : Fin n) _ ↦ W (j.1 + n)) ?_ ?_ ?_) ht_card
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hrec := (valid_shift_iff_strict_record hn hp d hsum j).mp hj.2
    have hj_le := hM_le j
    have hwn : W (j.1 + n) = W j.1 - (p : ℤ) := periodicWalk_add_n hn d hsum j.1
    refine Finset.mem_Ico.mpr ⟨by omega, ?_⟩
    dsimp only [M]; rw [hi₀]; exact hrec i₀.1 (lt_of_lt_of_le i₀.2 (Nat.le_add_left n j.1))
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_filter] at hj₁ hj₂
    have hrec₁ := (valid_shift_iff_strict_record hn hp d hsum j₁).mp hj₁.2
    have hrec₂ := (valid_shift_iff_strict_record hn hp d hsum j₂).mp hj₂.2
    change periodicWalk hn d (j₁.1 + n) = periodicWalk hn d (j₂.1 + n) at heq
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heqj | hgt
    · exact False.elim (lt_irrefl _ (heq ▸ hrec₂ (j₁.1 + n) (by omega)))
    · exact Fin.ext heqj
    · exact False.elim (lt_irrefl _ (heq ▸ hrec₁ (j₂.1 + n) (by omega)))
  · intro v hv
    rw [Finset.mem_Ico] at hv
    have hwn : W (i₀.1 + n) = W i₀.1 - (p : ℤ) := periodicWalk_add_n hn d hsum i₀.1
    have hv_reach : periodicWalk hn d (i₀.1 + n) ≤ v := by change W (i₀.1 + n) ≤ v; omega
    have hv_zero : v ≤ W 0 := by change v ≤ 0; omega
    obtain ⟨m_ex, _, hm_le, hwm_ex⟩ :=
      periodicWalk_ivt hn d (Nat.zero_le (i₀.1 + n)) hv_reach hv_zero
    let Pfind : ℕ → Prop := fun m ↦ W m = v
    let r := Nat.find (⟨m_ex, hwm_ex⟩ : ∃ m, Pfind m)
    have hwr : W r = v := Nat.find_spec (⟨m_ex, hwm_ex⟩ : ∃ m, Pfind m)
    have hr_le : r ≤ m_ex := Nat.find_min' (⟨m_ex, hwm_ex⟩ : ∃ m, Pfind m) hwm_ex
    have hr_lt_2n : r < 2 * n := lt_of_le_of_lt (hr_le.trans hm_le) (by omega)
    have hr_ge_n : n ≤ r := by
      by_contra hlt; have hle := hM_le ⟨r, by omega⟩; change M ≤ W r at hle; omega
    have hr_rec : ∀ m : ℕ, m < r → W r < W m := by
      intro m hm; by_contra hnot
      have hwm_le : periodicWalk hn d m ≤ v := by change W m ≤ v; omega
      obtain ⟨m', _, hm'm, hwm'⟩ := periodicWalk_ivt hn d (Nat.zero_le m) hwm_le hv_zero
      exact Nat.find_min (⟨m_ex, hwm_ex⟩ : ∃ m, Pfind m) (lt_of_le_of_lt hm'm hm) hwm'
    let j : Fin n := ⟨r - n, by omega⟩
    have hj_add : j.1 + n = r := by dsimp only [j]; omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, ?_⟩
    · rw [valid_shift_iff_strict_record hn hp d hsum j, hj_add]; exact hr_rec
    · rw [hj_add]; exact hwr

/-- Law of `n` i.i.d. draws from a `PMF α`. -/
noncomputable def iidPMF {α : Type*} (μ : PMF α) : (n : ℕ) → PMF (Fin n → α)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => μ.bind fun a ↦ (iidPMF μ n).map fun f ↦ Fin.cons a f

theorem iidPMF_zero {α : Type*} (μ : PMF α) (x : Fin 0 → α) :
    iidPMF μ 0 x = 1 := by
  have hx : x = Fin.elim0 := Subsingleton.elim _ _; subst hx; simp [iidPMF]

@[simp]
theorem iidPMF_apply {α : Type*} (μ : PMF α) (n : ℕ) (x : Fin n → α) :
    iidPMF μ n x = ∏ i : Fin n, μ (x i) := by
  classical
  induction n with
  | zero => simp [iidPMF_zero]
  | succ n ih =>
    rw [iidPMF, PMF.bind_apply]
    have hinner : ∀ a : α,
        ((iidPMF μ n).map (fun f ↦ Fin.cons a f) x) =
          if a = x 0 then iidPMF μ n (Fin.tail x) else 0 := by
      intro a; rw [PMF.map_apply]
      by_cases ha : a = x 0
      · subst ha
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        refine (tsum_eq_single (Fin.tail x) fun f hf ↦ ?_).trans ?_
        · have hne : x ≠ Fin.cons (x 0) f := fun heq ↦
            hf (by simpa using (congrArg Fin.tail heq).symm)
          exact (ite_dec_congr (Classical.propDecidable _) _ _ _).trans
            (ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne))
        · have hcons : x = Fin.cons (x 0) (Fin.tail x) := by
            ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
          exact (ite_dec_congr (Classical.propDecidable _) _ _ _).trans
            (ite_eq_left_iff.mpr (fun hn ↦ absurd hcons hn))
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp ha)]
        refine tsum_eq_zero_iff.mpr fun f ↦ ?_
        have hne : x ≠ Fin.cons a f := fun heq ↦
          ha (by simpa using (congrArg (fun g ↦ g 0) heq).symm)
        exact (ite_dec_congr (Classical.propDecidable _) _ _ _).trans
          (ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne))
    simp_rw [hinner]
    have houter : (∑' a : α, μ a * if a = x 0 then iidPMF μ n (Fin.tail x) else 0) =
        μ (x 0) * iidPMF μ n (Fin.tail x) :=
      (tsum_eq_single (x 0) fun a ha ↦ by simp [ha]).trans (by simp)
    rw [houter, ih (Fin.tail x), Fin.prod_univ_succ]; rfl

/-- `iidPMF μ n` is invariant under cyclic shifts. -/
theorem iidPMF_cyclicShift {α : Type*} (μ : PMF α) {n : ℕ} (j : Fin n) (x : Fin n → α) :
    iidPMF μ n (cyclicShift j x) = iidPMF μ n x := by
  simp only [iidPMF_apply, cyclicShift]
  exact Fintype.prod_equiv (shiftFin j) _ _ fun _ ↦ rfl

/-- Partial sum `S_k = ∑_{i < k} (deg (x i) - 1)` of the Łukasiewicz walk at step `k`. -/
def walkSum {α : Type*} (deg : α → ℕ) {n : ℕ} (x : Fin n → α) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, if h : i < n then ((deg (x ⟨i, h⟩) : ℤ) - 1) else 0

@[simp]
theorem walkSum_eq_sum {α : Type*} (deg : α → ℕ) {n : ℕ} (x : Fin n → α) :
    walkSum deg x n = ∑ i : Fin n, ((deg (x i) : ℤ) - 1) := by
  rw [walkSum, ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if h : i < n then ((deg (x ⟨i, h⟩) : ℤ) - 1) else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

@[simp]
theorem walkSum_zero {α : Type*} (deg : α → ℕ) {n : ℕ} (x : Fin n → α) :
    walkSum deg x 0 = 0 := by simp [walkSum]

theorem walkSum_succ {α : Type*} (deg : α → ℕ) {n : ℕ} (x : Fin n → α) {k : ℕ} (hk : k < n) :
    walkSum deg x (k + 1) = walkSum deg x k + ((deg (x ⟨k, hk⟩) : ℤ) - 1) := by
  simp [walkSum, Finset.sum_range_succ, hk]

theorem walkSum_cyclicShift_eq {α : Type*} (deg : α → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin n) (x : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    walkSum deg (cyclicShift j x) k =
      ∑ i ∈ Finset.range k, ((deg (x ⟨(j.1 + i) % n, Nat.mod_lt _ hn⟩) : ℤ) - 1) := by
  rw [walkSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk; simp [hi']

theorem walkSum_cyclicShift_full {α : Type*} (deg : α → ℕ) {n : ℕ}
    (j : Fin n) (x : Fin n → α) :
    walkSum deg (cyclicShift j x) n = walkSum deg x n := by
  simp only [walkSum_eq_sum, cyclicShift]
  exact Fintype.sum_equiv (shiftFin j) _ _ fun _ ↦ rfl

/-- Predicate that the Łukasiewicz walk `walkSum deg x` hits `-p` for the first time at `n`. -/
def walkFirstHit {α : Type*} (deg : α → ℕ) (p n : ℕ) (x : Fin n → α) : Prop :=
  walkSum deg x n = -(p : ℤ) ∧ ∀ k ∈ Finset.Ico 1 n, -(p : ℤ) < walkSum deg x k

theorem walkFirstHit_iff {α : Type*} (deg : α → ℕ) (p n : ℕ) (x : Fin n → α) :
    walkFirstHit deg p n x ↔
      walkSum deg x n = -(p : ℤ) ∧ ∀ k ∈ Finset.Ico 1 n, -(p : ℤ) < walkSum deg x k :=
  Iff.rfl

/-- **Kemperman's formula** for any cyclic-invariant predicate `P : (Fin n → α) → Prop` on
`n ≥ 1` i.i.d. draws from `μ : PMF α`. -/
theorem kemperman_formula_cyclicInvariant {α : Type*} (μ : PMF α) (deg : α → ℕ)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (P : (Fin n → α) → Prop) (hP : ∀ j x, P (cyclicShift j x) ↔ P x) :
    (iidPMF μ n).toOuterMeasure {x | walkFirstHit deg p n x ∧ P x} =
      ((p : ℝ≥0∞) / n) *
        (iidPMF μ n).toOuterMeasure {x | walkSum deg x n = -(p : ℤ) ∧ P x} := by
  classical
  simp only [PMF.toOuterMeasure_apply]
  let f₁ := Set.indicator {x : Fin n → α | walkFirstHit deg p n x ∧ P x} (iidPMF μ n)
  let f₂ := Set.indicator {x : Fin n → α | walkSum deg x n = -(p : ℤ) ∧ P x} (iidPMF μ n)
  have hpoint : ∀ x : Fin n → α, (∑ j : Fin n, f₁ (cyclicShift j x)) = (p : ℝ≥0∞) * f₂ x := by
    intro x
    simp only [f₁, f₂, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hgood : walkSum deg x n = -(p : ℤ) ∧ P x
    · rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd hgood hn')]
      have hcard := cyclic_lemma hn hp (fun i ↦ deg (x i)) (by simpa using hgood.1)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
      let pred : Fin n → Prop := fun j ↦ ∀ k ∈ Finset.Ico 1 n,
        -(p : ℤ) < ∑ i ∈ Finset.range k, ((deg (x ⟨(j.1 + i) % n, Nat.mod_lt _ hn⟩) : ℤ) - 1)
      have hsum_ite :
          (∑ j : Fin n, if walkFirstHit deg p n (cyclicShift j x) ∧ P (cyclicShift j x)
              then iidPMF μ n (cyclicShift j x) else 0) =
            ∑ j : Fin n, if pred j then iidPMF μ n x else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iidPMF_cyclicShift]
        refine ite_congr_prop ?_ (iidPMF μ n x) 0
        rw [walkFirstHit_iff, walkSum_cyclicShift_full, hP j x]
        simp only [hgood.1, hgood.2, true_and, and_true, pred]
        exact forall₂_congr fun k hk ↦ by
          rw [walkSum_cyclicShift_eq deg hn j x (Finset.mem_Ico.mp hk).2.le]
      rw [hsum_ite, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    · rw [ite_eq_right_iff.mpr (fun hp' ↦ absurd hp' hgood), mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hbad : ¬(walkFirstHit deg p n (cyclicShift j x) ∧ P (cyclicShift j x)) := by
        rintro ⟨hfh, hpx⟩; apply hgood
        exact ⟨by rw [← walkSum_cyclicShift_full deg j x]; exact hfh.1, (hP j x).mp hpx⟩
      exact ite_eq_right_iff.mpr (fun hp' ↦ absurd hp' hbad)
  have htsum := congrArg (fun f : (Fin n → α) → ℝ≥0∞ ↦ ∑' x, f x) (funext hpoint)
  have hswap : (∑' x : Fin n → α, ∑ j : Fin n, f₁ (cyclicShift j x)) =
      ∑ j : Fin n, ∑' x : Fin n → α, f₁ (cyclicShift j x) :=
    (tsum_congr fun _ ↦ (tsum_fintype _).symm).trans (tsum_comm.trans (tsum_fintype _))
  have hlhs : (∑ j : Fin n, ∑' x : Fin n → α, f₁ (cyclicShift j x)) =
      (n : ℝ≥0∞) * ∑' x : Fin n → α, f₁ x := by
    have hconst : ∀ j : Fin n, (∑' x : Fin n → α, f₁ (cyclicShift j x)) = ∑' x, f₁ x :=
      fun j ↦ Equiv.tsum_eq (cyclicShiftEquiv j) f₁
    simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hswap, hlhs, ENNReal.tsum_mul_left] at htsum
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  calc
    (∑' x : Fin n → α, f₁ x)
        = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ∑' x : Fin n → α, f₁ x) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop, one_mul]
    _ = (n : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * ∑' x : Fin n → α, f₂ x) := by rw [htsum]
    _ = ((p : ℝ≥0∞) / n) * ∑' x : Fin n → α, f₂ x := by
      rw [← mul_assoc, ENNReal.div_eq_inv_mul, mul_comm (n : ℝ≥0∞)⁻¹ (p : ℝ≥0∞)]

/-- **Kemperman's formula** for additive tag sums `∑ i, tag (X i) = y` under `n ≥ 1` i.i.d.
draws from `μ : PMF α`. -/
theorem kemperman_formula {α β : Type*} [AddCommMonoid β] (μ : PMF α)
    (deg : α → ℕ) (tag : α → β) {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (y : β) :
    (iidPMF μ n).toOuterMeasure {x | walkFirstHit deg p n x ∧ (∑ i : Fin n, tag (x i)) = y} =
      ((p : ℝ≥0∞) / n) *
        (iidPMF μ n).toOuterMeasure
          {x | walkSum deg x n = -(p : ℤ) ∧ (∑ i : Fin n, tag (x i)) = y} := by
  refine kemperman_formula_cyclicInvariant μ deg hn hp
    (fun x ↦ (∑ i : Fin n, tag (x i)) = y) fun j x ↦ ?_
  have hsum : (∑ i : Fin n, tag (cyclicShift j x i)) = ∑ i : Fin n, tag (x i) :=
    Fintype.sum_equiv (shiftFin j) _ _ fun _ ↦ rfl
  rw [hsum]

end Papers.arxiv_2611_12525
