module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Sym2

/-!
# Combinatorial Setup for DDGP Branch Codes and Pruning Constraints

This module formalizes the ordered predecessor system, backward fixing sets, forward dependency
cones, seed/discretization/pruning edge partition, and constrained/free branch decomposition
from Section 3 (`subproblems.tex`) of Souza, da Rocha, and Lavor (`arXiv:2607.27213`).

## Main declarations

- `Papers.arxiv_2607_27213.IsCombinatorialDDGPOrder`: Predicate specifying an ordered
  combinatorial DDGP predecessor system on `G : SimpleGraph (Fin n)`.
- `Papers.arxiv_2607_27213.fixingSet`: Backward closure `Fix(i)`.
- `Papers.arxiv_2607_27213.dependencyCone`: Forward closure `Cone(i)`.
- `Papers.arxiv_2607_27213.discretizationEdges`: Seed and predecessor edges `E_D`.
- `Papers.arxiv_2607_27213.pruningEdges`: Pruning edges `E_P = E \ E_D`.
- `Papers.arxiv_2607_27213.relevantVertices`: Pruning-relevant vertex set `L`.
- `Papers.arxiv_2607_27213.constrainedBranches`, `Papers.arxiv_2607_27213.freeBranches`:
  Partition `B = B_c ⊔ B_f` of non-seed branch vertices.
- `Papers.arxiv_2607_27213.activeEdges`: Active subsystem `F = E_D[L] ∪ E_P`.

## Source correspondence

- `subproblems.tex` Section 3, Definitions  and
  , and edge/vertex sets `V_0`, `E_D`, `E_P`, `B`, `L`, `B_c`, `B_f`, `f`, `F`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27213

/-- An ordered combinatorial DDGP predecessor family `U` on a finite simple graph `G` with
embedding dimension `K`. Seed vertices `{i | i.val < K}` induce a clique and have empty
predecessor sets; each non-seed vertex `i` (`K ≤ i.val`) has `K` predecessors strictly preceding
`i` that induce a clique in `G` and are adjacent to `i` in `G`. -/
structure IsCombinatorialDDGPOrder (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Fin n → Finset (Fin n)) : Prop where
  /-- Embedding dimension does not exceed the number of vertices. -/
  le_dim : K ≤ n
  /-- Initial seed vertices `{i | i.val < K}` form a clique in `G`. -/
  seed_clique : G.IsClique {i : Fin n | i.val < K}
  /-- Seed vertices have empty predecessor sets. -/
  seed_pred_empty : ∀ i : Fin n, i.val < K → U i = ∅
  /-- Every predecessor of a non-seed vertex strictly precedes it in the order. -/
  pred_lt : ∀ i : Fin n, K ≤ i.val → ∀ u ∈ U i, u < i
  /-- Every non-seed vertex has exactly `K` predecessors. -/
  pred_card : ∀ i : Fin n, K ≤ i.val → (U i).card = K
  /-- The predecessor set of each non-seed vertex induces a clique in `G`. -/
  pred_clique : ∀ i : Fin n, K ≤ i.val → G.IsClique (U i : Set (Fin n))
  /-- Every non-seed vertex is adjacent to all of its predecessors in `G`. -/
  pred_adj : ∀ i : Fin n, K ≤ i.val → ∀ u ∈ U i, G.Adj u i

/-- The initial seed clique `V₀ = {i : Fin n | i.val < K}`. -/
def seedVertices (K n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < K

/-- The full branch-decision vertex set `B = V \ V₀`. -/
def branchVertices (K n : ℕ) : Finset (Fin n) :=
  Finset.univ \ seedVertices K n

@[simp]
theorem mem_seedVertices {K n : ℕ} {i : Fin n} :
    i ∈ seedVertices K n ↔ i.val < K := by
  simp [seedVertices]

@[simp]
theorem mem_branchVertices {K n : ℕ} {i : Fin n} :
    i ∈ branchVertices K n ↔ K ≤ i.val := by
  simp [branchVertices, seedVertices]

theorem seedVertices_disjoint_branchVertices (K n : ℕ) :
    Disjoint (seedVertices K n) (branchVertices K n) := by
  rw [Finset.disjoint_left]
  intro i hi
  simp only [mem_seedVertices, mem_branchVertices] at hi ⊢
  lia

theorem seedVertices_union_branchVertices (K n : ℕ) :
    seedVertices K n ∪ branchVertices K n = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_seedVertices, mem_branchVertices, Finset.mem_univ, iff_true]
  exact Nat.lt_or_ge i.val K

/-- Canonical ascending enumeration of the `K` predecessors of a non-seed vertex `i`. -/
def predEnum {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i : Fin n} (hi : K ≤ i.val) : Fin K → Fin n :=
  fun j ↦ (U i).orderIsoOfFin (hU.pred_card i hi) j

theorem predEnum_mem {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i : Fin n} (hi : K ≤ i.val) (j : Fin K) :
    predEnum hU hi j ∈ U i :=
  ((U i).orderIsoOfFin (hU.pred_card i hi) j).2

theorem predEnum_injective {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i : Fin n} (hi : K ≤ i.val) :
    Function.Injective (predEnum hU hi) := by
  intro j₁ j₂ hj
  have hsub : (U i).orderIsoOfFin (hU.pred_card i hi) j₁ =
      (U i).orderIsoOfFin (hU.pred_card i hi) j₂ := Subtype.ext hj
  exact ((U i).orderIsoOfFin (hU.pred_card i hi)).injective hsub

theorem predEnum_lt {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i : Fin n} (hi : K ≤ i.val) (j : Fin K) :
    predEnum hU hi j < i :=
  hU.pred_lt i hi _ (predEnum_mem hU hi j)

theorem predEnum_strictMono {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i : Fin n} (hi : K ≤ i.val) :
    StrictMono (predEnum hU hi) :=
  fun _ _ h ↦ ((U i).orderIsoOfFin (hU.pred_card i hi)).strictMono h

theorem range_predEnum {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i : Fin n} (hi : K ≤ i.val) :
    Set.range (predEnum hU hi) = (U i : Set (Fin n)) := by
  ext u
  constructor
  · rintro ⟨j, rfl⟩
    exact predEnum_mem hU hi j
  · intro hu
    let e := (U i).orderIsoOfFin (hU.pred_card i hi)
    exact ⟨e.symm ⟨u, hu⟩, congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩

theorem mem_pred_lt {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i u : Fin n} (hu : u ∈ U i) : u < i := by
  by_cases hi : i.val < K
  · rw [hU.seed_pred_empty i hi] at hu
    simp at hu
  · exact hU.pred_lt i (Nat.le_of_not_lt hi) u hu

private def fixingSetAux {n : ℕ} (U : Fin n → Finset (Fin n)) (m : ℕ) : Finset (Fin n) :=
  if hm : m < n then
    let i : Fin n := ⟨m, hm⟩
    insert i
      (((U i).filter fun u ↦ u.val < m).attach.biUnion fun ⟨u, _hu⟩ ↦ fixingSetAux U u.val)
  else ∅
termination_by m
decreasing_by
  exact (Finset.mem_filter.mp _hu).2

/-- The backward fixing set `Fix(i) = {i} ∪ ⋃_{u ∈ U_i} Fix(u)` (Definition ),
implemented via well-founded recursion on predecessor labels `< i`. -/
def fixingSet {n : ℕ} (U : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  fixingSetAux U i.val

private lemma fixingSet_unfold {n : ℕ} (U : Fin n → Finset (Fin n)) (i : Fin n) :
    fixingSet U i =
      insert i (((U i).filter fun u ↦ u < i).biUnion fun u ↦ fixingSet U u) := by
  unfold fixingSet
  conv_lhs => rw [fixingSetAux, dite_eq_left_of_eq_true (eq_true i.isLt)]
  ext x
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Fin.eta]
  constructor
  · rintro (rfl | ⟨u, ⟨hu, hum⟩, hxu⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, ⟨hu, hum⟩, hxu⟩
  · rintro (rfl | ⟨u, ⟨hu, hum⟩, hxu⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, ⟨hu, hum⟩, hxu⟩

theorem fixingSet_eq {K n : ℕ} {G : SimpleGraph (Fin n)} (U : Fin n → Finset (Fin n))
    (hU : IsCombinatorialDDGPOrder K G U) (i : Fin n) :
    fixingSet U i = insert i ((U i).biUnion (fixingSet U)) := by
  rw [fixingSet_unfold]
  have hfilt : (U i).filter (fun u ↦ u < i) = U i :=
    Finset.filter_true_of_mem fun u hu ↦ mem_pred_lt hU hu
  rw [hfilt]

theorem self_mem_fixingSet {n : ℕ} (U : Fin n → Finset (Fin n)) (i : Fin n) :
    i ∈ fixingSet U i := by
  rw [fixingSet_unfold]
  exact Finset.mem_insert_self i _

theorem fixingSet_subset_of_mem {K n : ℕ} {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {i u : Fin n} (hu : u ∈ U i) :
    fixingSet U u ⊆ fixingSet U i := by
  intro w hw
  rw [fixingSet_eq U hU i]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hw⟩)

theorem mem_fixingSet_le {n : ℕ} (U : Fin n → Finset (Fin n)) {i w : Fin n}
    (hw : w ∈ fixingSet U i) : w ≤ i := by
  suffices h : ∀ m (hm : m < n) w, w ∈ fixingSetAux U m → w.val ≤ m from h i.val i.isLt w hw
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm w hw'
    rw [fixingSetAux, dite_eq_left_of_eq_true (eq_true hm)] at hw'
    rcases Finset.mem_insert.mp hw' with rfl | hmem
    · exact le_rfl
    · rcases Finset.mem_biUnion.mp hmem with ⟨⟨u, hu⟩, _, hwu⟩
      rw [Finset.mem_filter] at hu
      exact (ih u.val hu.2 u.isLt w hwu).trans (Nat.le_of_lt hu.2)

theorem fixingSet_seed {K n : ℕ} {G : SimpleGraph (Fin n)} (U : Fin n → Finset (Fin n))
    (hU : IsCombinatorialDDGPOrder K G U) {i : Fin n} (hi : i.val < K) :
    fixingSet U i = {i} := by
  rw [fixingSet_eq U hU i, hU.seed_pred_empty i hi, Finset.biUnion_empty]
  rfl

private def dependencyConeAux {n : ℕ} (U : Fin n → Finset (Fin n)) : ℕ → Fin n → Finset (Fin n)
  | 0, i => {i}
  | d + 1, i =>
    insert i
      ((Finset.univ.filter fun w : Fin n ↦ i < w ∧ i ∈ U w).biUnion fun w ↦
        dependencyConeAux U d w)

private lemma dependencyConeAux_mono {n : ℕ} (U : Fin n → Finset (Fin n)) :
    ∀ d₁ d₂ i, d₁ ≤ d₂ → dependencyConeAux U d₁ i ⊆ dependencyConeAux U d₂ i := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ i _
    cases d₂ with
    | zero => exact Finset.Subset.rfl
    | succ d₂ =>
      intro x hx
      rw [dependencyConeAux, Finset.mem_singleton] at hx
      subst hx
      rw [dependencyConeAux]
      exact Finset.mem_insert_self x _
  | succ d₁ ih =>
    intro d₂ i hle
    cases d₂ with
    | zero => lia
    | succ d₂ =>
      intro x hx
      rw [dependencyConeAux] at hx ⊢
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact Finset.mem_insert_self x _
      · rcases Finset.mem_biUnion.mp hmem with ⟨w, hw, hxw⟩
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨w, hw, ih d₂ w (Nat.le_of_succ_le_succ hle) hxw⟩)

private lemma dependencyConeAux_ge {n : ℕ} (U : Fin n → Finset (Fin n)) :
    ∀ d i x, x ∈ dependencyConeAux U d i → i ≤ x := by
  intro d
  induction d with
  | zero =>
    intro i x hx
    rw [dependencyConeAux, Finset.mem_singleton] at hx
    exact hx ▸ le_rfl
  | succ d ih =>
    intro i x hx
    rw [dependencyConeAux] at hx
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · exact le_rfl
    · rcases Finset.mem_biUnion.mp hmem with ⟨w, hw, hxw⟩
      rw [Finset.mem_filter] at hw
      exact (le_of_lt hw.2.1).trans (ih w x hxw)

private lemma dependencyConeAux_stab {n : ℕ} (U : Fin n → Finset (Fin n)) :
    ∀ d i, n - i.val ≤ d → dependencyConeAux U d i = dependencyConeAux U (n - i.val) i := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have hzero : n - i.val = 0 := Nat.eq_zero_of_le_zero hi
    rw [hzero]
  | succ d ih =>
    intro i hi
    by_cases heq : n - i.val = d + 1
    · rw [heq]
    · have hle : n - i.val ≤ d := Nat.le_of_lt_succ (lt_of_le_of_ne hi heq)
      have hsub : dependencyConeAux U d i ⊆ dependencyConeAux U (d + 1) i :=
        dependencyConeAux_mono U d (d + 1) i (Nat.le_succ d)
      refine (Finset.Subset.antisymm ?_ hsub).trans (ih i hle)
      intro x hx
      rw [dependencyConeAux] at hx
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · cases d with
        | zero => simp [dependencyConeAux]
        | succ d' =>
          rw [dependencyConeAux]
          exact Finset.mem_insert_self x _
      · rcases Finset.mem_biUnion.mp hmem with ⟨w, hw, hxw⟩
        rw [Finset.mem_filter] at hw
        have hwle : n - w.val ≤ d - 1 := by
          have : i.val < w.val := hw.2.1
          have : w.val < n := w.isLt
          lia
        cases d with
        | zero =>
          have : i.val < w.val := hw.2.1
          have : w.val < n := w.isLt
          lia
        | succ d' =>
          have hwle' : n - w.val ≤ d' := by
            simpa only [Nat.add_sub_cancel] using hwle
          have h1 : dependencyConeAux U (d' + 1) w = dependencyConeAux U (n - w.val) w :=
            ih w (hwle'.trans (Nat.le_succ d'))
          have h2 : dependencyConeAux U d' w = dependencyConeAux U (n - w.val) w := by
            have hsubw : dependencyConeAux U d' w ⊆ dependencyConeAux U (d' + 1) w :=
              dependencyConeAux_mono U d' (d' + 1) w (Nat.le_succ d')
            have hle1 : dependencyConeAux U (n - w.val) w ⊆ dependencyConeAux U d' w :=
              dependencyConeAux_mono U (n - w.val) d' w hwle'
            exact Finset.Subset.antisymm (hsubw.trans h1.le) hle1
          have hwx : x ∈ dependencyConeAux U d' w := by
            rw [h2, ← h1]
            exact hxw
          rw [dependencyConeAux]
          exact Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr hw, hwx⟩)

/-- The forward dependency cone `Cone(i) = {i} ∪ ⋃_{w : i ∈ U_w} Cone(w)`
(Definition ). -/
def dependencyCone {n : ℕ} (U : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  dependencyConeAux U (n - i.val) i

theorem dependencyCone_eq {K n : ℕ} {G : SimpleGraph (Fin n)} (U : Fin n → Finset (Fin n))
    (hU : IsCombinatorialDDGPOrder K G U) (i : Fin n) :
    dependencyCone U i =
      insert i ((Finset.univ.filter fun w : Fin n ↦ i ∈ U w).biUnion (dependencyCone U)) := by
  unfold dependencyCone
  have hlt : n - i.val ≤ (n - i.val) + 1 := Nat.le_succ _
  rw [← dependencyConeAux_stab U ((n - i.val) + 1) i hlt]
  rw [dependencyConeAux]
  congr 1
  have hfilt : (Finset.univ.filter fun w : Fin n ↦ i < w ∧ i ∈ U w) =
      Finset.univ.filter fun w : Fin n ↦ i ∈ U w := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hiw
    exact mem_pred_lt hU hiw
  rw [hfilt]
  refine Finset.biUnion_congr rfl ?_
  intro w hw
  rw [Finset.mem_filter] at hw
  have hwi : i < w := mem_pred_lt hU hw.2
  have hwle : n - w.val ≤ n - i.val := Nat.sub_le_sub_left (Nat.le_of_lt hwi) n
  exact dependencyConeAux_stab U (n - i.val) w hwle

theorem self_mem_dependencyCone {n : ℕ} (U : Fin n → Finset (Fin n)) (i : Fin n) :
    i ∈ dependencyCone U i := by
  unfold dependencyCone
  cases hn : n - i.val with
  | zero =>
    rw [dependencyConeAux, Finset.mem_singleton]
  | succ d =>
    rw [dependencyConeAux]
    exact Finset.mem_insert_self i _

theorem dependencyCone_subset_of_mem {K n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {i w : Fin n} (hiw : i ∈ U w) :
    dependencyCone U w ⊆ dependencyCone U i := by
  intro x hx
  rw [dependencyCone_eq U hU i]
  exact Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hiw⟩, hx⟩)

theorem mem_dependencyCone_le {n : ℕ} (U : Fin n → Finset (Fin n)) {i w : Fin n}
    (hw : w ∈ dependencyCone U i) : i ≤ w :=
  dependencyConeAux_ge U (n - i.val) i w hw

private lemma dependencyCone_trans {K n : ℕ} {G : SimpleGraph (Fin n)}
    (U : Fin n → Finset (Fin n)) (hU : IsCombinatorialDDGPOrder K G U)
    {a b c : Fin n} (hab : b ∈ dependencyCone U a) (hbc : c ∈ dependencyCone U b) :
    c ∈ dependencyCone U a := by
  suffices hd : ∀ d a, b ∈ dependencyConeAux U d a → c ∈ dependencyCone U a from
    hd (n - a.val) a hab
  intro d
  induction d with
  | zero =>
    intro a h1
    rw [dependencyConeAux, Finset.mem_singleton] at h1
    exact h1 ▸ hbc
  | succ d ih =>
    intro a h1
    rw [dependencyConeAux] at h1
    rcases Finset.mem_insert.mp h1 with rfl | hm'
    · exact hbc
    · rcases Finset.mem_biUnion.mp hm' with ⟨w, hw, hwb⟩
      rw [Finset.mem_filter] at hw
      exact dependencyCone_subset_of_mem hU hw.2.2 (ih w hwb)

theorem mem_dependencyCone_iff_mem_fixingSet {K n : ℕ} {G : SimpleGraph (Fin n)}
    (U : Fin n → Finset (Fin n)) (hU : IsCombinatorialDDGPOrder K G U) (i j : Fin n) :
    j ∈ dependencyCone U i ↔ i ∈ fixingSet U j := by
  constructor
  · intro hj
    suffices h : ∀ d a, j ∈ dependencyConeAux U d a → a ∈ fixingSet U j from
      h (n - i.val) i hj
    intro d
    induction d with
    | zero =>
      intro a h
      rw [dependencyConeAux, Finset.mem_singleton] at h
      subst h
      exact self_mem_fixingSet U j
    | succ d ih =>
      intro a h
      rw [dependencyConeAux] at h
      rcases Finset.mem_insert.mp h with rfl | hmem
      · exact self_mem_fixingSet U j
      · rcases Finset.mem_biUnion.mp hmem with ⟨w, hw, hwj⟩
        rw [Finset.mem_filter] at hw
        have hwa : w ∈ fixingSet U j := ih w hwj
        suffices htrans : ∀ x y z : Fin n, x ∈ fixingSet U y → y ∈ fixingSet U z →
            x ∈ fixingSet U z from htrans a w j (fixingSet_subset_of_mem hU hw.2.2
              (self_mem_fixingSet U a)) hwa
        intro x y z hxy hyz
        suffices hm : ∀ m (hm : m < n) z, z.val = m → y ∈ fixingSet U z → x ∈ fixingSet U y →
            x ∈ fixingSet U z from hm z.val z.isLt z rfl hyz hxy
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hm z hzval hyz hxy
          rw [fixingSet_eq U hU z] at hyz
          rcases Finset.mem_insert.mp hyz with rfl | hzmem
          · exact hxy
          · rcases Finset.mem_biUnion.mp hzmem with ⟨u, hu, hyu⟩
            have hlt : u.val < m := hzval ▸ mem_pred_lt hU hu
            exact fixingSet_subset_of_mem hU hu (ihm u.val hlt u.isLt u rfl hyu hxy)
  · intro hi
    suffices h : ∀ m (hm : m < n) (j : Fin n), j.val = m → i ∈ fixingSet U j →
        j ∈ dependencyCone U i from h j.val j.isLt j rfl hi
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm j hjval hij
      rw [fixingSet_eq U hU j] at hij
      rcases Finset.mem_insert.mp hij with rfl | hmem
      · exact self_mem_dependencyCone U i
      · rcases Finset.mem_biUnion.mp hmem with ⟨u, hu, hiu⟩
        have hlt : u.val < m := hjval ▸ mem_pred_lt hU hu
        have hu_cone : u ∈ dependencyCone U i := ih u.val hlt u.isLt u rfl hiu
        exact dependencyCone_trans U hU hu_cone
          (dependencyCone_subset_of_mem hU hu (self_mem_dependencyCone U j))

/-- The seed and discretization edge set `E_D = binom(V₀, 2) ∪ {{u, i} : i > K, u ∈ U_i}`. -/
def discretizationEdges (K n : ℕ) (U : Fin n → Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((seedVertices K n).offDiag.image fun p ↦ s(p.1, p.2)) ∪
    ((branchVertices K n).biUnion fun i ↦ (U i).image fun u ↦ s(u, i))

theorem mem_discretizationEdges {K n : ℕ} {U : Fin n → Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ discretizationEdges K n U ↔
      (∃ u ∈ seedVertices K n, ∃ v ∈ seedVertices K n, u ≠ v ∧ s(u, v) = e) ∨
        (∃ i ∈ branchVertices K n, ∃ u ∈ U i, s(u, i) = e) := by
  simp only [discretizationEdges, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag,
    Finset.mem_biUnion, Prod.exists]
  constructor
  · rintro (⟨u, v, ⟨hu, hv, huv⟩, rfl⟩ | ⟨i, hi, u, hu, rfl⟩)
    · exact Or.inl ⟨u, hu, v, hv, huv, rfl⟩
    · exact Or.inr ⟨i, hi, u, hu, rfl⟩
  · rintro (⟨u, hu, v, hv, huv, rfl⟩ | ⟨i, hi, u, hu, rfl⟩)
    · exact Or.inl ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩
    · exact Or.inr ⟨i, hi, u, hu, rfl⟩

theorem discretizationEdges_subset_edgeFinset {K n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) (hU : IsCombinatorialDDGPOrder K G U) :
    discretizationEdges K n U ⊆ G.edgeFinset := by
  intro e he
  rw [mem_discretizationEdges] at he
  rcases he with ⟨u, hu, v, hv, huv, rfl⟩ | ⟨i, hi, u, hu, rfl⟩
  · rw [mem_seedVertices] at hu hv
    rw [SimpleGraph.mem_edgeFinset]
    exact hU.seed_clique hu hv huv
  · rw [mem_branchVertices] at hi
    rw [SimpleGraph.mem_edgeFinset]
    exact hU.pred_adj i hi u hu

/-- The pruning edge set `E_P = E \ E_D`. -/
def pruningEdges (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset \ discretizationEdges K n U

@[simp]
theorem mem_pruningEdges {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ pruningEdges K G U ↔ e ∈ G.edgeFinset ∧ e ∉ discretizationEdges K n U :=
  Finset.mem_sdiff

/-- The pruning-relevant vertex set `L = ⋃_{{u,v} ∈ E_P} (Fix(u) ∪ Fix(v))`. -/
def relevantVertices (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  (pruningEdges K G U).biUnion fun e ↦ e.toFinset.biUnion (fixingSet U)

theorem mem_relevantVertices {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {w : Fin n} :
    w ∈ relevantVertices K G U ↔
      ∃ e ∈ pruningEdges K G U, ∃ a ∈ e, w ∈ fixingSet U a := by
  simp only [relevantVertices, Finset.mem_biUnion, Sym2.mem_toFinset]

theorem relevantVertices_backward_closed {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {i u : Fin n} (hi : i ∈ relevantVertices K G U) (hu : u ∈ U i) :
    u ∈ relevantVertices K G U := by
  rw [mem_relevantVertices] at hi ⊢
  rcases hi with ⟨e, he, a, ha, hia⟩
  rw [← mem_dependencyCone_iff_mem_fixingSet U hU] at hia
  have hui : i ∈ dependencyCone U u :=
    dependencyCone_subset_of_mem hU hu (self_mem_dependencyCone U i)
  have hua : a ∈ dependencyCone U u := dependencyCone_trans U hU hui hia
  rw [mem_dependencyCone_iff_mem_fixingSet U hU] at hua
  exact ⟨e, he, a, ha, hua⟩

theorem fixingSet_subset_relevantVertices {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {i : Fin n} (hi : i ∈ relevantVertices K G U) :
    fixingSet U i ⊆ relevantVertices K G U := by
  intro w hw
  suffices h : ∀ m (hm : m < n) (i : Fin n), i.val = m → i ∈ relevantVertices K G U →
      w ∈ fixingSet U i → w ∈ relevantVertices K G U from h i.val i.isLt i rfl hi hw
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm i hival hiL hwi
    rw [fixingSet_eq U hU i] at hwi
    rcases Finset.mem_insert.mp hwi with rfl | hmem
    · exact hiL
    · rcases Finset.mem_biUnion.mp hmem with ⟨u, hu, hwu⟩
      have hlt : u.val < m := hival ▸ mem_pred_lt hU hu
      exact ih u.val hlt u.isLt u rfl (relevantVertices_backward_closed hU hiL hu) hwu

/-- The pruning-constrained branch set `B_c = L \ V₀`. -/
def constrainedBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  relevantVertices K G U \ seedVertices K n

/-- The free branch set `B_f = B \ B_c`. -/
def freeBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  branchVertices K n \ constrainedBranches K G U

/-- The number of free branch decisions `f = |B_f|`. -/
def freeBranchCount (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : ℕ :=
  (freeBranches K G U).card

theorem freeBranchCount_def (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) :
    freeBranchCount K G U = (freeBranches K G U).card := by
  unfold freeBranchCount
  rfl

@[simp]
theorem mem_constrainedBranches {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {i : Fin n} :
    i ∈ constrainedBranches K G U ↔ i ∈ relevantVertices K G U ∧ K ≤ i.val := by
  simp [constrainedBranches, mem_seedVertices]

theorem constrainedBranches_subset_relevantVertices (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    constrainedBranches K G U ⊆ relevantVertices K G U :=
  Finset.sdiff_subset

theorem constrainedBranches_subset_branchVertices (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    constrainedBranches K G U ⊆ branchVertices K n := by
  intro i hi
  rw [mem_constrainedBranches] at hi
  exact mem_branchVertices.mpr hi.2

@[simp]
theorem mem_freeBranches {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {i : Fin n} :
    i ∈ freeBranches K G U ↔ K ≤ i.val ∧ i ∉ relevantVertices K G U := by
  simp only [freeBranches, Finset.mem_sdiff, mem_branchVertices, mem_constrainedBranches, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h _ ↦ h2 h⟩⟩

theorem disjoint_constrainedBranches_freeBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    Disjoint (constrainedBranches K G U) (freeBranches K G U) :=
  disjoint_sdiff_self_right

theorem constrainedBranches_union_freeBranches (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    constrainedBranches K G U ∪ freeBranches K G U = branchVertices K n :=
  Finset.union_sdiff_of_subset (constrainedBranches_subset_branchVertices K G U)

/-- The active edge set `F = E_D[L] ∪ E_P`. -/
def activeEdges (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((discretizationEdges K n U).filter fun e ↦ ∀ a ∈ e, a ∈ relevantVertices K G U) ∪
    pruningEdges K G U

theorem mem_activeEdges {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ activeEdges K G U ↔
      (e ∈ discretizationEdges K n U ∧ ∀ a ∈ e, a ∈ relevantVertices K G U) ∨
        e ∈ pruningEdges K G U := by
  simp [activeEdges]

theorem pruningEdges_subset_activeEdges (K : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Fin n → Finset (Fin n)) :
    pruningEdges K G U ⊆ activeEdges K G U :=
  Finset.subset_union_right

theorem activeEdges_subset_edgeFinset {K n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin n → Finset (Fin n)) (hU : IsCombinatorialDDGPOrder K G U) :
    activeEdges K G U ⊆ G.edgeFinset := by
  intro e he
  rw [mem_activeEdges] at he
  rcases he with ⟨heD, _⟩ | heP
  · exact discretizationEdges_subset_edgeFinset G U hU heD
  · exact (mem_pruningEdges.mp heP).1

theorem activeEdges_endpoints_mem {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {e : Sym2 (Fin n)} (he : e ∈ activeEdges K G U)
    {a : Fin n} (ha : a ∈ e) : a ∈ relevantVertices K G U := by
  rw [mem_activeEdges] at he
  rcases he with ⟨_, hL⟩ | heP
  · exact hL a ha
  · exact mem_relevantVertices.mpr ⟨e, heP, a, ha, self_mem_fixingSet U a⟩

theorem discretization_edge_mem_activeEdges {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {i u : Fin n} (hi : i ∈ relevantVertices K G U) (hu : u ∈ U i) :
    s(u, i) ∈ activeEdges K G U := by
  rw [mem_activeEdges]
  refine Or.inl ⟨?_, ?_⟩
  · rw [mem_discretizationEdges]
    refine Or.inr ⟨i, ?_, u, hu, rfl⟩
    rw [mem_branchVertices]
    by_contra hlt
    have hiK : i.val < K := Nat.lt_of_not_le hlt
    rw [hU.seed_pred_empty i hiK] at hu
    simp at hu
  · intro a ha
    rw [Sym2.mem_iff] at ha
    rcases ha with rfl | rfl
    · exact relevantVertices_backward_closed hU hi hu
    · exact hi

theorem relevantVertices_empty_of_pruningEdges_empty {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} (h : pruningEdges K G U = ∅) :
    relevantVertices K G U = ∅ := by
  simp [relevantVertices, h]

theorem constrainedBranches_empty_of_pruningEdges_empty {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} (h : pruningEdges K G U = ∅) :
    constrainedBranches K G U = ∅ := by
  simp [constrainedBranches, relevantVertices_empty_of_pruningEdges_empty h]

end Papers.arxiv_2607_27213
