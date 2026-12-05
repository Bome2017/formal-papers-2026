module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rooted-Tree Hook-Length Lower Bound and Working-Set Entropy

Establishes the purely combinatorial working-set entropy inequality used in Corollary 4
(`cor:dijkstra`, `main.tex:263-269`): for any rooted discovery tree `T` on `Fin k` in
topological order (root `0`, `p(v) < v` for `v ≠ 0`) and any monotone push-count prefix
`P : Fin k → ℕ` with `P 0 = 0`, `P v ≤ k - 1`, and `P (p v) < P v`, the sum of binary
logarithms of working-set age upper bounds `G v = P v - P (p v)` satisfies

  `∑ v : Fin k, Nat.log 2 (G v) ≤ 2 * k + Nat.log 2 |LinearExt T|`.

The proof combines three elementary ingredients under standard Lean axioms:
1. **Forest Hook-Length lower bound**: `S.card ! ≤ |LinearExt p S| * ∏ v ∈ S, sz p v` by strong
   induction on `S.card` (peeling the minimum root or interleaving disjoint subtrees via
   `Finset.orderEmbOfFin` and `Finset.powersetCard`).
2. **Exact subtree-size telescoping identity**:
   `∑_{v ≠ 0} sz(v) * (P v - P (p v)) = ∑_u P u ≤ (k - 1)^2`.
3. **AM-GM and `k^k ≤ 3^k * k!`**: yields `∏_v G v ≤ 3^k * |LinearExt T| ≤ 2^(2*k) * |LinearExt T|`.

## Main definitions

* `Papers.arxiv_2604_24134.TreeEntropy.ForestParent`: parent map on `Fin k` with `u < v`.
* `Papers.arxiv_2604_24134.TreeEntropy.LinearExt`: linear extensions of a subforest `S`.
* `Papers.arxiv_2604_24134.TreeEntropy.subtreeSize`: subtree size `sz p u`.

## Main results

* `Papers.arxiv_2604_24134.TreeEntropy.factorial_le_card_linearExt_mul_prod_subtreeSize`:
  forest Hook-Length lower bound `S.card ! ≤ Fintype.card (LinearExt p S) * ∏ v ∈ S, sz p v`.
* `Papers.arxiv_2604_24134.TreeEntropy.sum_log_ageBound_le`:
  working-set entropy bound `∑ v : Fin k, Nat.log 2 (G v) ≤ 2 * k + Nat.log 2 |LinearExt T|`.
-/

public section

namespace Papers.arxiv_2604_24134

namespace TreeEntropy

/-- A forest parent map on `Fin k` in topological order: every parent has strictly smaller
index than its child. -/
structure ForestParent (k : ℕ) where
  /-- Parent of each vertex, or `none` for a root. -/
  parent : Fin k → Option (Fin k)
  /-- Parents precede their children in `Fin k`. -/
  parent_lt : ∀ v u, parent v = some u → u.val < v.val

/-- Ancestor relation `IsAnc F u v`: `v` is reachable from `u` by following `F.parent`
downwards (reflexive and transitive). -/
def IsAnc {k : ℕ} (F : ForestParent k) (u v : Fin k) : Prop :=
  Relation.ReflTransGen (fun a b => F.parent b = some a) u v

private theorem isAnc_val_le {k : ℕ} (F : ForestParent k) {u v : Fin k}
    (h : IsAnc F u v) : u.val ≤ v.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (F.parent_lt _ _ hstep))

private theorem isAnc_parent_of_ne {k : ℕ} (F : ForestParent k) {u v : Fin k}
    (h : IsAnc F u v) (hne : u ≠ v) :
    ∃ w, F.parent v = some w ∧ IsAnc F u w := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨w, huw, hwv⟩
  · exact absurd rfl hne
  · exact ⟨w, hwv, huw⟩

private theorem isAnc_child_of_ne {k : ℕ} (F : ForestParent k) {u v : Fin k}
    (h : IsAnc F u v) (hne : u ≠ v) :
    ∃ c, F.parent c = some u ∧ IsAnc F c v := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, huc, hcv⟩
  · exact absurd rfl hne
  · exact ⟨c, huc, hcv⟩

private theorem isAnc_children_eq {k : ℕ} (F : ForestParent k) {u c₁ c₂ v : Fin k}
    (hc₁ : F.parent c₁ = some u) (hc₂ : F.parent c₂ = some u)
    (h₁ : IsAnc F c₁ v) (h₂ : IsAnc F c₂ v) : c₁ = c₂ := by
  obtain ⟨m, hm⟩ : ∃ m, v.val = m := ⟨v.val, rfl⟩
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    subst hm
    by_cases hv₁ : c₁ = v
    · subst hv₁
      by_cases hv₂ : c₂ = c₁
      · exact hv₂.symm
      · obtain ⟨w, hw, hc₂w⟩ := isAnc_parent_of_ne F h₂ hv₂
        rw [hc₁] at hw; cases hw
        have hlt := F.parent_lt c₂ u hc₂
        have hle := isAnc_val_le F hc₂w
        omega
    · by_cases hv₂ : c₂ = v
      · subst hv₂
        obtain ⟨w, hw, hc₁w⟩ := isAnc_parent_of_ne F h₁ hv₁
        rw [hc₂] at hw; cases hw
        have hlt := F.parent_lt c₁ u hc₁
        have hle := isAnc_val_le F hc₁w
        omega
      · obtain ⟨w₁, hw₁, hc₁w₁⟩ := isAnc_parent_of_ne F h₁ hv₁
        obtain ⟨w₂, hw₂, hc₂w₂⟩ := isAnc_parent_of_ne F h₂ hv₂
        rw [hw₁] at hw₂; cases hw₂
        exact ih w₁.val (F.parent_lt v w₁ hw₁) hc₁w₁ hc₂w₂ rfl

/-- The subtree rooted at `u`: all vertices `v` with `IsAnc F u v`. -/
noncomputable def subtree {k : ℕ} (F : ForestParent k) (u : Fin k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun v => IsAnc F u v

/-- Subtree size `sz F u = |(subtree F u)|`. -/
noncomputable def subtreeSize {k : ℕ} (F : ForestParent k) (u : Fin k) : ℕ :=
  (subtree F u).card

/-- Every vertex belongs to its own subtree. -/
theorem mem_subtree_self {k : ℕ} (F : ForestParent k) (u : Fin k) : u ∈ subtree F u := by
  classical
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

/-- Every subtree size is at least `1`. -/
theorem subtreeSize_pos {k : ℕ} (F : ForestParent k) (u : Fin k) : 0 < subtreeSize F u :=
  Finset.card_pos.mpr ⟨u, mem_subtree_self F u⟩

/-- Recursive subtree-size decomposition: `sz(u) = 1 + ∑_{c : p(c) = u} sz(c)`. -/
theorem subtreeSize_eq {k : ℕ} (F : ForestParent k) (u : Fin k) :
    subtreeSize F u =
      1 + ∑ c ∈ Finset.univ.filter (fun c => F.parent c = some u), subtreeSize F c := by
  classical
  set ch := Finset.univ.filter (fun c => F.parent c = some u)
  have hsub_eq : subtree F u = insert u (ch.biUnion (subtree F)) := by
    ext v
    simp only [subtree, ch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion]
    constructor
    · intro huv
      by_cases hvu : v = u
      · exact Or.inl hvu
      · right
        obtain ⟨c, hcu, hcv⟩ := isAnc_child_of_ne F huv (Ne.symm hvu)
        exact ⟨c, hcu, hcv⟩
    · rintro (rfl | ⟨c, hcu, hcv⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head hcu hcv
  have hu_not_mem : u ∉ ch.biUnion (subtree F) := by
    simp only [ch, subtree, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨c, hcu, hcv⟩
    have hlt := F.parent_lt c u hcu
    have hle := isAnc_val_le F hcv
    omega
  have hdisj : Set.PairwiseDisjoint (ch : Set (Fin k)) (subtree F) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (subtree F c₁) (subtree F c₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_coe, ch, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (isAnc_children_eq F hc₁ hc₂ hv₁ hv₂)
  rw [subtreeSize, hsub_eq, Finset.card_insert_of_notMem hu_not_mem,
    Finset.card_biUnion hdisj, Nat.add_comm]
  rfl

/-- A subset `S ⊆ Fin k` is descendant-closed under `F` if every child of a vertex in `S`
also lies in `S`. -/
def DescClosed {k : ℕ} (F : ForestParent k) (S : Finset (Fin k)) : Prop :=
  ∀ u ∈ S, ∀ v, F.parent v = some u → v ∈ S

private theorem subtree_subset_of_descClosed {k : ℕ} {F : ForestParent k} {S : Finset (Fin k)}
    (hS : DescClosed F S) {u : Fin k} (hu : u ∈ S) : subtree F u ⊆ S := by
  classical
  intro v hv
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  induction hv with
  | refl => exact hu
  | tail _ hstep ih => exact hS _ ih _ hstep

/-- Linear extensions of the subforest induced by `F` on `S`: bijections `π : S ≃ Fin S.card`
such that every parent-child edge inside `S` satisfies `π u < π v`. -/
@[expose] def LinearExt {k : ℕ} (F : ForestParent k) (S : Finset (Fin k)) : Type :=
  { π : { v : Fin k // v ∈ S } ≃ Fin S.card //
      ∀ (u v : { x : Fin k // x ∈ S }), F.parent v.1 = some u.1 → (π u).val < (π v).val }

/-- `LinearExt F S` is finite for every subforest `S`. -/
noncomputable instance instFintypeLinearExt {k : ℕ} (F : ForestParent k) (S : Finset (Fin k)) :
    Fintype (LinearExt F S) :=
  @Fintype.ofFinite _ (@Finite.of_injective _ _ Equiv.finite_right
    (fun e : LinearExt F S => e.1) fun _ _ h => Subtype.ext h)

/-- For any forest `F` on `Fin k`, `id` yields a linear extension, so `LinearExt F Finset.univ`
is nonempty. -/
theorem linearExt_univ_nonempty {k : ℕ} (F : ForestParent k) :
    Nonempty (LinearExt F Finset.univ) := by
  refine ⟨⟨(Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).trans
    (finCongr (Finset.card_univ.trans (Fintype.card_fin k)).symm), ?_⟩⟩
  intro u v huv
  simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply, Fin.val_cast]
  exact F.parent_lt v.1 u.1 huv

/-! ### Forest Hook-Length lower bound -/

private theorem card_linearExt_erase_le {k : ℕ} (F : ForestParent k) {S : Finset (Fin k)}
    {r : Fin k} (hr : r ∈ S) (hmin : ∀ v ∈ S, r.val ≤ v.val) :
    Fintype.card (LinearExt F (S.erase r)) ≤ Fintype.card (LinearExt F S) := by
  classical
  have hcard : (S.erase r).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hr]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  let embed : LinearExt F (S.erase r) → LinearExt F S := fun ⟨π', hπ'⟩ => by
    let f : { v : Fin k // v ∈ S } → Fin S.card := fun x =>
      if hx : x.1 = r then ⟨0, by omega⟩
      else ⟨(π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val + 1, by
        have hlt := (π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).isLt
        omega⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x.1 = r <;> by_cases hy : y.1 = r
      · exact Subtype.ext (hx.trans hy.symm)
      · simp only [f, hx, hy, ↓reduceDIte, Fin.mk.injEq] at hxy
        omega
      · simp only [f, hx, hy, ↓reduceDIte, Fin.mk.injEq] at hxy
        omega
      · simp only [f, hx, hy, ↓reduceDIte, Fin.mk.injEq] at hxy
        have hEq : π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ =
            π' ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := Fin.ext (by omega)
        have hsub := π'.injective hEq
        exact Subtype.ext (by simpa using congrArg Subtype.val hsub)
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hf_inj, by simp⟩
    refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
    intro u v huv
    change (f u).val < (f v).val
    have hv_ne : v.1 ≠ r := by
      intro hvr
      have hlt := F.parent_lt v.1 u.1 huv
      have hle := hmin u.1 u.2
      omega
    by_cases hu : u.1 = r
    · simp only [f, hu, hv_ne, ↓reduceDIte]
      omega
    · simp only [f, hu, hv_ne, ↓reduceDIte]
      have hord := hπ' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
        ⟨v.1, Finset.mem_erase.mpr ⟨hv_ne, v.2⟩⟩ huv
      omega
  have hembed_inj : Function.Injective embed := by
    intro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ heq
    apply Subtype.ext
    ext ⟨x, hx⟩
    have hx_ne : x ≠ r := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have hval := congrArg (fun e : LinearExt F S => (e.1 ⟨x, hxS⟩).val) heq
    simp only [embed, Equiv.ofBijective_apply, hx_ne, ↓reduceDIte] at hval
    exact Nat.succ.inj hval
  exact Fintype.card_le_of_injective embed hembed_inj

private theorem card_linearExt_disj_le {k : ℕ} (F : ForestParent k)
    {S S₁ S₂ : Finset (Fin k)}
    (hunion : S₁ ∪ S₂ = S) (hdisj : Disjoint S₁ S₂)
    (hclosed₁ : DescClosed F S₁) (hclosed₂ : DescClosed F S₂) :
    Nat.choose S.card S₁.card * Fintype.card (LinearExt F S₁) *
      Fintype.card (LinearExt F S₂) ≤ Fintype.card (LinearExt F S) := by
  classical
  have hS₁_sub : S₁ ⊆ S := hunion ▸ Finset.subset_union_left
  have hS₂_sub : S₂ ⊆ S := hunion ▸ Finset.subset_union_right
  have hcards : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  set PSet := (Finset.univ : Finset (Fin S.card)).powersetCard S₁.card
  let embed :
      (A : { A : Finset (Fin S.card) // A ∈ PSet }) ×
        LinearExt F S₁ × LinearExt F S₂ → LinearExt F S := fun ⟨⟨A, hA⟩, ⟨π₁, hπ₁⟩, ⟨π₂, hπ₂⟩⟩ => by
    have hAcard : A.card = S₁.card := (Finset.mem_powersetCard.mp hA).2
    have hAc_card : (Finset.univ \ A).card = S₂.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAcard]
      omega
    let e₁ : Fin S₁.card ↪o Fin S.card := A.orderEmbOfFin hAcard
    let e₂ : Fin S₂.card ↪o Fin S.card := (Finset.univ \ A).orderEmbOfFin hAc_card
    let f : { v : Fin k // v ∈ S } → Fin S.card := fun x =>
      if hx : x.1 ∈ S₁ then e₁ (π₁ ⟨x.1, hx⟩)
      else e₂ (π₂ ⟨x.1, by
        have hm : x.1 ∈ S₁ ∪ S₂ := hunion.symm ▸ x.2
        exact (Finset.mem_union.mp hm).resolve_left hx⟩)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x.1 ∈ S₁ <;> by_cases hy : y.1 ∈ S₁
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact Subtype.ext (by simpa using congrArg Subtype.val (π₁.injective (e₁.injective hxy)))
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        have hm₁ : e₁ (π₁ ⟨x.1, hx⟩) ∈ A := Finset.orderEmbOfFin_mem A hAcard _
        have hy₂ : y.1 ∈ S₂ := (Finset.mem_union.mp (hunion.symm ▸ y.2)).resolve_left hy
        have hm₂ : e₂ (π₂ ⟨y.1, hy₂⟩) ∈ Finset.univ \ A := Finset.orderEmbOfFin_mem _ hAc_card _
        rw [hxy] at hm₁
        exact absurd hm₁ (Finset.mem_sdiff.mp hm₂).2
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        have hm₁ : e₁ (π₁ ⟨y.1, hy⟩) ∈ A := Finset.orderEmbOfFin_mem A hAcard _
        have hx₂ : x.1 ∈ S₂ := (Finset.mem_union.mp (hunion.symm ▸ x.2)).resolve_left hx
        have hm₂ : e₂ (π₂ ⟨x.1, hx₂⟩) ∈ Finset.univ \ A := Finset.orderEmbOfFin_mem _ hAc_card _
        rw [← hxy] at hm₁
        exact absurd hm₁ (Finset.mem_sdiff.mp hm₂).2
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        exact Subtype.ext (by simpa using congrArg Subtype.val (π₂.injective (e₂.injective hxy)))
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hf_inj, by simp⟩
    refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
    intro u v huv
    change (f u).val < (f v).val
    by_cases hu : u.1 ∈ S₁
    · have hv : v.1 ∈ S₁ := hclosed₁ u.1 hu v.1 huv
      simp only [f, hu, hv, ↓reduceDIte]
      exact e₁.strictMono (hπ₁ ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv)
    · have hu₂ : u.1 ∈ S₂ := (Finset.mem_union.mp (hunion.symm ▸ u.2)).resolve_left hu
      have hv₂ : v.1 ∈ S₂ := hclosed₂ u.1 hu₂ v.1 huv
      have hv₁ : v.1 ∉ S₁ := Finset.disjoint_right.mp hdisj hv₂
      simp only [f, hu, hv₁, ↓reduceDIte]
      exact e₂.strictMono (hπ₂ ⟨u.1, hu₂⟩ ⟨v.1, hv₂⟩ huv)
  have hembed_inj : Function.Injective embed := by
    rintro ⟨⟨A, hA⟩, ⟨π₁, hπ₁⟩, ⟨π₂, hπ₂⟩⟩ ⟨⟨B, hB⟩, ⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩⟩ heq
    have hAcard : A.card = S₁.card := (Finset.mem_powersetCard.mp hA).2
    have hBcard : B.card = S₁.card := (Finset.mem_powersetCard.mp hB).2
    have hAB : A = B := by
      ext j
      constructor
      · intro hjA
        have hmem : j ∈ Set.range (A.orderEmbOfFin hAcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hjA
        obtain ⟨i, rfl⟩ := hmem
        let x : { v : Fin k // v ∈ S₁ } := π₁.symm i
        have hfx := congrArg (fun e : LinearExt F S => e.1 ⟨x.1, hS₁_sub x.2⟩) heq
        simp only [embed, Equiv.ofBijective_apply, x.2, ↓reduceDIte, Subtype.coe_eta] at hfx
        simp only [x, Equiv.apply_symm_apply] at hfx
        rw [hfx]
        exact Finset.orderEmbOfFin_mem B hBcard _
      · intro hjB
        have hmem : j ∈ Set.range (B.orderEmbOfFin hBcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hjB
        obtain ⟨i, rfl⟩ := hmem
        let x : { v : Fin k // v ∈ S₁ } := σ₁.symm i
        have hfx := congrArg (fun e : LinearExt F S => e.1 ⟨x.1, hS₁_sub x.2⟩) heq
        simp only [embed, Equiv.ofBijective_apply, x.2, ↓reduceDIte, Subtype.coe_eta] at hfx
        simp only [x, Equiv.apply_symm_apply] at hfx
        rw [← hfx]
        exact Finset.orderEmbOfFin_mem A hAcard _
    subst hAB
    have hπ₁_eq : π₁ = σ₁ := by
      ext ⟨x, hx⟩
      have hfx := congrArg (fun e : LinearExt F S => e.1 ⟨x, hS₁_sub hx⟩) heq
      simp only [embed, Equiv.ofBijective_apply, hx, ↓reduceDIte] at hfx
      exact congrArg Fin.val ((A.orderEmbOfFin hAcard).injective hfx)
    have hπ₂_eq : π₂ = σ₂ := by
      ext ⟨x, hx⟩
      have hx₁ : x ∉ S₁ := Finset.disjoint_right.mp hdisj hx
      have hfx := congrArg (fun e : LinearExt F S => e.1 ⟨x, hS₂_sub hx⟩) heq
      simp only [embed, Equiv.ofBijective_apply, hx₁, ↓reduceDIte] at hfx
      exact congrArg Fin.val (((Finset.univ \ A).orderEmbOfFin _).injective hfx)
    subst hπ₁_eq; subst hπ₂_eq; rfl
  have hle := Fintype.card_le_of_injective embed hembed_inj
  have hcard_dom :
      Fintype.card ((A : { A : Finset (Fin S.card) // A ∈ PSet }) ×
        LinearExt F S₁ × LinearExt F S₂) =
        Nat.choose S.card S₁.card * Fintype.card (LinearExt F S₁) *
          Fintype.card (LinearExt F S₂) := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      smul_eq_mul, mul_assoc]
  rw [hcard_dom] at hle
  exact hle

/-- **Forest Hook-Length lower bound**: for any descendant-closed subforest `S` of `F`,
`S.card ! ≤ |LinearExt F S| * ∏ v ∈ S, subtreeSize F v`. -/
theorem factorial_le_card_linearExt_mul_prod_subtreeSize {k : ℕ} (F : ForestParent k)
    (S : Finset (Fin k)) (hS : DescClosed F S) :
    S.card.factorial ≤ Fintype.card (LinearExt F S) * ∏ v ∈ S, subtreeSize F v := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, S.card = m := ⟨S.card, rfl⟩
  induction m using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    subst hm
    by_cases hne : S.Nonempty
    · let r : Fin k := S.min' hne
      have hr : r ∈ S := Finset.min'_mem S hne
      have hr_min : ∀ v ∈ S, r.val ≤ v.val := fun v hv => Finset.min'_le S v hv
      set S₁ := subtree F r
      have hS₁_sub : S₁ ⊆ S := subtree_subset_of_descClosed hS hr
      by_cases hall : S₁ = S
      · set S' := S.erase r
        have hS'_closed : DescClosed F S' := by
          intro u hu v huv
          have huS : u ∈ S := (Finset.mem_erase.mp hu).2
          have hvS : v ∈ S := hS u huS v huv
          have hvr : v ≠ r := by
            intro hEq
            have hlt := F.parent_lt v u huv
            have hle := hr_min u huS
            omega
          exact Finset.mem_erase.mpr ⟨hvr, hvS⟩
        have hS'_lt : S'.card < S.card := Finset.card_erase_lt_of_mem hr
        have hih := ih S'.card hS'_lt S' hS'_closed rfl
        have hL_le := card_linearExt_erase_le F hr hr_min
        have hsz_r : subtreeSize F r = S.card := by
          simp only [subtreeSize, ← hall]; rfl
        have hprod : ∏ v ∈ S, subtreeSize F v =
            S.card * ∏ v ∈ S', subtreeSize F v := by
          rw [← Finset.mul_prod_erase S (subtreeSize F) hr, hsz_r]
        have hfact : S.card.factorial = S.card * S'.card.factorial := by
          have hcard : S.card = S'.card + 1 := by
            rw [Finset.card_erase_of_mem hr]
            have hpos : 0 < S.card := Finset.card_pos.mpr hne
            omega
          rw [hcard, Nat.factorial_succ]
        calc S.card.factorial
            = S.card * S'.card.factorial := hfact
          _ ≤ S.card * (Fintype.card (LinearExt F S') * ∏ v ∈ S', subtreeSize F v) :=
              Nat.mul_le_mul_left _ hih
          _ = Fintype.card (LinearExt F S') * (S.card * ∏ v ∈ S', subtreeSize F v) := by
              ring
          _ ≤ Fintype.card (LinearExt F S) * (S.card * ∏ v ∈ S', subtreeSize F v) :=
              Nat.mul_le_mul_right _ hL_le
          _ = Fintype.card (LinearExt F S) * ∏ v ∈ S, subtreeSize F v := by
              rw [hprod]
      · set S₂ := S \ S₁
        have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁_sub
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
        have hS₁_ne : S₁.Nonempty := ⟨r, mem_subtree_self F r⟩
        have hS₂_ne : S₂.Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub
          exact hall (Finset.Subset.antisymm hS₁_sub hsub)
        have hcards : S₁.card + S₂.card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hS₁_lt : S₁.card < S.card := by
          have := Finset.card_pos.mpr hS₂_ne; omega
        have hS₂_lt : S₂.card < S.card := by
          have := Finset.card_pos.mpr hS₁_ne; omega
        have hS₁_closed : DescClosed F S₁ := by
          intro u hu v huv
          simp only [S₁, subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact Relation.ReflTransGen.tail hu huv
        have hS₂_closed : DescClosed F S₂ := by
          intro u hu v huv
          have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
          have hu1 : u ∉ S₁ := (Finset.mem_sdiff.mp hu).2
          refine Finset.mem_sdiff.mpr ⟨hS u huS v huv, ?_⟩
          intro hv1
          simp only [S₁, subtree, Finset.mem_filter, Finset.mem_univ, true_and] at hv1
          have hvr : v ≠ r := by
            intro hEq
            have hlt := F.parent_lt v u huv
            have hle := hr_min u huS
            omega
          obtain ⟨w, hw, hrw⟩ := isAnc_parent_of_ne F hv1 (Ne.symm hvr)
          rw [huv] at hw; cases hw
          exact hu1 (by
            simp only [S₁, subtree, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrw)
        have hih₁ := ih S₁.card hS₁_lt S₁ hS₁_closed rfl
        have hih₂ := ih S₂.card hS₂_lt S₂ hS₂_closed rfl
        have hL_le := card_linearExt_disj_le F hunion hdisj hS₁_closed hS₂_closed
        have hprod : ∏ v ∈ S, subtreeSize F v =
            (∏ v ∈ S₁, subtreeSize F v) * (∏ v ∈ S₂, subtreeSize F v) := by
          rw [← hunion, Finset.prod_union hdisj]
        have hfact : S.card.factorial =
            Nat.choose S.card S₁.card * S₁.card.factorial * S₂.card.factorial := by
          have hsub : S₁.card ≤ S.card := by omega
          have hcm := Nat.choose_mul_factorial_mul_factorial hsub
          have hsub_eq : S.card - S₁.card = S₂.card := by omega
          rw [hsub_eq] at hcm
          exact hcm.symm
        calc S.card.factorial
            = Nat.choose S.card S₁.card * S₁.card.factorial * S₂.card.factorial := hfact
          _ ≤ Nat.choose S.card S₁.card *
                (Fintype.card (LinearExt F S₁) * ∏ v ∈ S₁, subtreeSize F v) *
                (Fintype.card (LinearExt F S₂) * ∏ v ∈ S₂, subtreeSize F v) := by
              have h1 := Nat.mul_le_mul_left (Nat.choose S.card S₁.card) hih₁
              exact Nat.mul_le_mul h1 hih₂
          _ = (Nat.choose S.card S₁.card * Fintype.card (LinearExt F S₁) *
                Fintype.card (LinearExt F S₂)) *
                ((∏ v ∈ S₁, subtreeSize F v) * (∏ v ∈ S₂, subtreeSize F v)) := by ring
          _ ≤ Fintype.card (LinearExt F S) *
                ((∏ v ∈ S₁, subtreeSize F v) * (∏ v ∈ S₂, subtreeSize F v)) :=
              Nat.mul_le_mul_right _ hL_le
          _ = Fintype.card (LinearExt F S) * ∏ v ∈ S, subtreeSize F v := by
              rw [hprod]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.card_empty, Nat.factorial_zero, Finset.prod_empty, mul_one]
      have hneL : Nonempty (LinearExt F ∅) := by
        refine ⟨⟨⟨fun x => absurd x.2 (Finset.notMem_empty _),
          fun i => absurd i.isLt (by simp),
          fun x => absurd x.2 (Finset.notMem_empty _),
          fun i => absurd i.isLt (by simp)⟩, fun u => absurd u.2 (Finset.notMem_empty _)⟩⟩
      exact Fintype.card_pos_iff.mpr hneL

/-! ### Subtree-size telescoping identity, AM-GM, and working-set entropy bound -/

/-- Exact subtree-size telescoping identity: for a rooted tree `F` on `Fin k` (`0 < k`,
root `0` with `F.parent 0 = none`, `F.parent v = some u` for `v ≠ 0`) and any `P : Fin k → ℕ`
with `P 0 = 0` and `P u ≤ P v` along tree edges,
`∑_{v ≠ 0} sz(v) * (P v - P (p v)) = ∑_{u} P u`. -/
theorem sum_subtreeSize_mul_diff {k : ℕ} (hk : 0 < k) (F : ForestParent k)
    (hroot : F.parent ⟨0, hk⟩ = none)
    (hnonroot : ∀ v : Fin k, v ≠ ⟨0, hk⟩ → (F.parent v).isSome)
    (P : Fin k → ℕ) (hP0 : P ⟨0, hk⟩ = 0)
    (hPmono : ∀ v u, F.parent v = some u → P u ≤ P v) :
    ∑ v ∈ Finset.univ.erase ⟨0, hk⟩,
        subtreeSize F v *
          (match F.parent v with
          | none => 0
          | some u => P v - P u)
      = ∑ u : Fin k, P u := by
  classical
  have hterm : ∀ v ∈ Finset.univ.erase ⟨0, hk⟩,
      subtreeSize F v * (match F.parent v with | none => 0 | some u => P v - P u) +
        subtreeSize F v * (match F.parent v with | none => 0 | some u => P u) =
      subtreeSize F v * P v := by
    intro v hv
    have hv_ne : v ≠ ⟨0, hk⟩ := (Finset.mem_erase.mp hv).1
    cases hpv : F.parent v with
    | none =>
      have := hnonroot v hv_ne
      simp [hpv] at this
    | some u =>
      have hle := hPmono v u hpv
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hsum_add :
      (∑ v ∈ Finset.univ.erase ⟨0, hk⟩,
        subtreeSize F v * (match F.parent v with | none => 0 | some u => P v - P u)) +
      (∑ v ∈ Finset.univ.erase ⟨0, hk⟩,
        subtreeSize F v * (match F.parent v with | none => 0 | some u => P u)) =
      ∑ v ∈ Finset.univ.erase ⟨0, hk⟩, subtreeSize F v * P v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have hrhs_all :
      ∑ v ∈ Finset.univ.erase ⟨0, hk⟩, subtreeSize F v * P v =
      ∑ u : Fin k, subtreeSize F u * P u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hk⟩), hP0, mul_zero, zero_add]
  have hpar_sum :
      ∑ v ∈ Finset.univ.erase ⟨0, hk⟩,
        subtreeSize F v * (match F.parent v with | none => 0 | some u => P u) =
      ∑ u : Fin k, (subtreeSize F u - 1) * P u := by
    have hsplit :
        ∑ u : Fin k, (subtreeSize F u - 1) * P u =
        ∑ u : Fin k, ∑ c ∈ Finset.univ.filter (fun c => F.parent c = some u),
          subtreeSize F c * P u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsz := subtreeSize_eq F u
      have hsub : subtreeSize F u - 1 =
          ∑ c ∈ Finset.univ.filter (fun c => F.parent c = some u), subtreeSize F c := by omega
      rw [hsub, Finset.sum_mul]
    rw [hsplit]
    symm
    have hfilt : ∀ c : Fin k,
        ∑ u : Fin k, (if F.parent c = some u then subtreeSize F c * P u else 0) =
        subtreeSize F c * (match F.parent c with | none => 0 | some u => P u) := by
      intro c
      cases hpc : F.parent c with
      | none => simp
      | some u => simp
    calc ∑ u : Fin k, ∑ c ∈ Finset.univ.filter (fun c => F.parent c = some u),
            subtreeSize F c * P u
        = ∑ u : Fin k, ∑ c : Fin k,
            (if F.parent c = some u then subtreeSize F c * P u else 0) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
      _ = ∑ c : Fin k, ∑ u : Fin k,
            (if F.parent c = some u then subtreeSize F c * P u else 0) :=
          Finset.sum_comm
      _ = ∑ c : Fin k,
            subtreeSize F c * (match F.parent c with | none => 0 | some u => P u) :=
          Finset.sum_congr rfl fun c _ => hfilt c
      _ = ∑ c ∈ Finset.univ.erase ⟨0, hk⟩,
            subtreeSize F c * (match F.parent c with | none => 0 | some u => P u) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hk⟩), hroot, mul_zero, zero_add]
  have hdiff :
      ∑ u : Fin k, (subtreeSize F u - 1) * P u + ∑ u : Fin k, P u =
      ∑ u : Fin k, subtreeSize F u * P u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hpos := subtreeSize_pos F u
    calc (subtreeSize F u - 1) * P u + P u
        = (subtreeSize F u - 1 + 1) * P u := by ring
      _ = subtreeSize F u * P u := by rw [Nat.sub_add_cancel hpos]
  omega

/-- Elementary factorial inequality: `k ^ k ≤ 3 ^ k * k !` for every `k : ℕ`. -/
theorem pow_self_le_three_pow_mul_factorial (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have hreal : ((k : ℝ) ^ k) ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
      refine Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ)) ?_
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      intro i _
      positivity
    have hexp : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp k :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    have he3 : (Real.exp 1) ^ k ≤ (3 : ℝ) ^ k := by
      gcongr
      linarith [Real.exp_one_lt_d9]
    have hdiv : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (3 : ℝ) ^ k :=
      (hterm.trans hexp).trans (hexp_eq.le.trans he3)
    exact (div_le_iff₀ hfact_pos).mp hdiv
  exact_mod_cast hreal

private theorem real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Natural-number AM-GM inequality: if `∑ i ∈ s, f i ≤ s.card * M`, then
`∏ i ∈ s, f i ≤ M ^ s.card`. -/
theorem prod_le_pow_of_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hsum : ∑ i ∈ s, f i ≤ s.card * M) :
    ∏ i ∈ s, f i ≤ M ^ s.card := by
  by_cases hs : s.Nonempty
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    have hw_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => by positivity
    have hw_sum : ∑ _i ∈ s, ((s.card : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hz_nonneg : ∀ i ∈ s, (0 : ℝ) ≤ (f i : ℝ) := fun _ _ => Nat.cast_nonneg _
    have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹)
      (fun i => (f i : ℝ)) hw_nonneg hw_sum hz_nonneg
    have hrhs : ∑ i ∈ s, (s.card : ℝ)⁻¹ * (f i : ℝ) ≤ (M : ℝ) := by
      rw [← Finset.mul_sum]
      have hsumR : (∑ i ∈ s, (f i : ℝ)) ≤ (s.card : ℝ) * (M : ℝ) := by exact_mod_cast hsum
      calc (s.card : ℝ)⁻¹ * ∑ i ∈ s, (f i : ℝ)
          ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * (M : ℝ)) := by gcongr
        _ = (M : ℝ) := inv_mul_cancel_left₀ hcard_pos.ne' (M : ℝ)
    have hprod_rpow : (∏ i ∈ s, (f i : ℝ)) ^ (s.card : ℝ)⁻¹ =
        ∏ i ∈ s, (f i : ℝ) ^ (s.card : ℝ)⁻¹ :=
      real_prod_rpow s (fun i => (f i : ℝ)) (s.card : ℝ)⁻¹ hz_nonneg
    have hle_M : (∏ i ∈ s, (f i : ℝ)) ^ (s.card : ℝ)⁻¹ ≤ (M : ℝ) := by
      rw [hprod_rpow]; exact hamgm.trans hrhs
    have hpow : ((∏ i ∈ s, (f i : ℝ)) ^ (s.card : ℝ)⁻¹) ^ s.card ≤ (M : ℝ) ^ s.card :=
      pow_le_pow_left₀ (by positivity) hle_M s.card
    have hlhs_eq : ((∏ i ∈ s, (f i : ℝ)) ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ i ∈ s, (f i : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg hz_nonneg),
        inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one]
    rw [hlhs_eq] at hpow
    exact_mod_cast hpow
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs; simp

private theorem nat_pow_sum_eq_prod {ι : Type*} (s : Finset ι) (a : ℕ) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

/-- Sum of `Nat.log 2` is bounded by `Nat.log 2` of the product for positive factors. -/
theorem sum_log2_le_log2_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, Nat.log 2 (f i) ≤ Nat.log 2 (∏ i ∈ s, f i) := by
  have hpow : 2 ^ (∑ i ∈ s, Nat.log 2 (f i)) ≤ ∏ i ∈ s, f i := by
    rw [nat_pow_sum_eq_prod]
    exact Finset.prod_le_prod fun i hi => Nat.pow_log_le_self 2 (by have := hf i hi; omega)
  exact Nat.le_log_of_pow_le (by norm_num) hpow

private theorem log2_two_pow_mul (m L : ℕ) (hL : 0 < L) :
    Nat.log 2 (2 ^ m * L) = m + Nat.log 2 L := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : 2 ^ (m + 1) * L = (2 ^ m * L) * 2 := by ring
    rw [heq, Nat.log_mul_base (by norm_num) (by positivity), ih]
    omega

/-- **Working-set entropy bound on a rooted discovery tree**:
for a rooted tree `F` on `Fin k` (`0 < k`, root `0`, every `v ≠ 0` has `F.parent v = some u`
with `u < v`) and a monotone prefix count `P : Fin k → ℕ` (`P 0 = 0`, `P v ≤ k - 1`, and
`P u < P v` for every edge `p(v) = u`), let `G v = P v - P (p v)` for `v ≠ 0` and `G 0 = 1`.
Then
`∑ v : Fin k, Nat.log 2 (G v) ≤ 2 * k + Nat.log 2 (Fintype.card (LinearExt F Finset.univ))`. -/
theorem sum_log_ageBound_le {k : ℕ} (hk : 0 < k) (F : ForestParent k)
    (hroot : F.parent ⟨0, hk⟩ = none)
    (hnonroot : ∀ v : Fin k, v ≠ ⟨0, hk⟩ → (F.parent v).isSome)
    (P : Fin k → ℕ) (hP0 : P ⟨0, hk⟩ = 0)
    (hP_le : ∀ v : Fin k, P v ≤ k - 1)
    (hP_lt : ∀ v u, F.parent v = some u → P u < P v) :
    let G : Fin k → ℕ := fun v => match F.parent v with | none => 1 | some u => P v - P u
    ∑ v : Fin k, Nat.log 2 (G v) ≤
      2 * k + Nat.log 2 (Fintype.card (LinearExt F Finset.univ)) := by
  classical
  intro G
  have hG_pos : ∀ v : Fin k, 1 ≤ G v := by
    intro v
    cases hpv : F.parent v with
    | none => simp [G, hpv]
    | some u =>
      have hlt := hP_lt v u hpv
      simp [G, hpv]; omega
  have hall_anc : ∀ v : Fin k, IsAnc F ⟨0, hk⟩ v := by
    intro v
    obtain ⟨m, hm⟩ : ∃ m, v.val = m := ⟨v.val, rfl⟩
    induction m using Nat.strong_induction_on generalizing v with
    | ind m ih =>
      subst hm
      by_cases hv0 : v = ⟨0, hk⟩
      · subst hv0; exact Relation.ReflTransGen.refl
      · cases hpv : F.parent v with
        | none => have := hnonroot v hv0; simp [hpv] at this
        | some u =>
          exact Relation.ReflTransGen.tail (ih u.val (F.parent_lt v u hpv) u rfl) hpv
  have hsz0 : subtreeSize F ⟨0, hk⟩ = k := by
    have hsub : subtree F ⟨0, hk⟩ = Finset.univ := by
      ext v; simp [subtree, hall_anc v]
    rw [subtreeSize, hsub, Finset.card_univ, Fintype.card_fin]
  set s := (Finset.univ : Finset (Fin k)).erase ⟨0, hk⟩
  have hs_card : s.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_le : ∑ v ∈ s, subtreeSize F v * G v ≤ s.card * (k - 1) := by
    have hsum_eq :
        ∑ v ∈ s, subtreeSize F v * G v = ∑ u : Fin k, P u := by
      have hcongr : ∑ v ∈ s, subtreeSize F v * G v =
          ∑ v ∈ s, subtreeSize F v *
            (match F.parent v with | none => 0 | some u => P v - P u) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv_ne : v ≠ ⟨0, hk⟩ := (Finset.mem_erase.mp hv).1
        cases hpv : F.parent v with
        | none => have := hnonroot v hv_ne; simp [hpv] at this
        | some u => simp [G, hpv]
      rw [hcongr]
      exact sum_subtreeSize_mul_diff hk F hroot hnonroot P hP0
        (fun v u h => le_of_lt (hP_lt v u h))
    rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hk⟩), hP0, zero_add]
    calc ∑ u ∈ s, P u ≤ ∑ _u ∈ s, (k - 1) := Finset.sum_le_sum fun u _ => hP_le u
      _ = s.card * (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hprod_amgm : ∏ v ∈ s, (subtreeSize F v * G v) ≤ (k - 1) ^ (k - 1) := by
    simpa only [hs_card] using
      prod_le_pow_of_sum_le s (fun v => subtreeSize F v * G v) (k - 1) hsum_le
  have hG0 : G ⟨0, hk⟩ = 1 := by simp [G, hroot]
  have hprod_all :
      (∏ v : Fin k, subtreeSize F v) * (∏ v : Fin k, G v) ≤ k * (k - 1) ^ (k - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (subtreeSize F) (Finset.mem_univ ⟨0, hk⟩),
      ← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ ⟨0, hk⟩),
      hsz0, hG0, one_mul]
    calc k * (∏ v ∈ s, subtreeSize F v) * ∏ v ∈ s, G v
        = k * ((∏ v ∈ s, subtreeSize F v) * ∏ v ∈ s, G v) := by ring
      _ = k * ∏ v ∈ s, (subtreeSize F v * G v) := by rw [Finset.prod_mul_distrib]
      _ ≤ k * (k - 1) ^ (k - 1) := Nat.mul_le_mul_left k hprod_amgm
  have hkpow : k * (k - 1) ^ (k - 1) ≤ k ^ k := by
    rcases k with _ | k'
    · omega
    · simp only [Nat.add_sub_cancel, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k') k')
  have hhook : k.factorial ≤
      Fintype.card (LinearExt F Finset.univ) * ∏ v : Fin k, subtreeSize F v := by
    have hclosed : DescClosed F Finset.univ := fun _ _ _ _ => Finset.mem_univ _
    simpa only [Finset.card_univ, Fintype.card_fin] using
      factorial_le_card_linearExt_mul_prod_subtreeSize F Finset.univ hclosed
  have hprod_sz_pos : 0 < ∏ v : Fin k, subtreeSize F v :=
    Finset.prod_pos fun v _ => subtreeSize_pos F v
  have hprod_G_le : ∏ v : Fin k, G v ≤ 3 ^ k * Fintype.card (LinearExt F Finset.univ) := by
    have hmul : (∏ v : Fin k, subtreeSize F v) * (∏ v : Fin k, G v) ≤
        (∏ v : Fin k, subtreeSize F v) * (3 ^ k * Fintype.card (LinearExt F Finset.univ)) := by
      calc (∏ v : Fin k, subtreeSize F v) * (∏ v : Fin k, G v)
          ≤ k ^ k := hprod_all.trans hkpow
        _ ≤ 3 ^ k * k.factorial := pow_self_le_three_pow_mul_factorial k
        _ ≤ 3 ^ k * (Fintype.card (LinearExt F Finset.univ) * ∏ v : Fin k, subtreeSize F v) :=
            Nat.mul_le_mul_left _ hhook
        _ = (∏ v : Fin k, subtreeSize F v) * (3 ^ k * Fintype.card (LinearExt F Finset.univ)) := by
            ring
    exact Nat.le_of_mul_le_mul_left hmul hprod_sz_pos
  have hprod_G_le2 :
      ∏ v : Fin k, G v ≤ 2 ^ (2 * k) * Fintype.card (LinearExt F Finset.univ) := by
    have h34 : 3 ^ k ≤ 2 ^ (2 * k) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
    exact hprod_G_le.trans (Nat.mul_le_mul_right _ h34)
  have hL_pos : 0 < Fintype.card (LinearExt F Finset.univ) :=
    Fintype.card_pos_iff.mpr (linearExt_univ_nonempty F)
  calc ∑ v : Fin k, Nat.log 2 (G v)
      ≤ Nat.log 2 (∏ v : Fin k, G v) := sum_log2_le_log2_prod Finset.univ G (fun v _ => hG_pos v)
    _ ≤ Nat.log 2 (2 ^ (2 * k) * Fintype.card (LinearExt F Finset.univ)) :=
        Nat.log_mono_right hprod_G_le2
    _ = 2 * k + Nat.log 2 (Fintype.card (LinearExt F Finset.univ)) :=
        log2_two_pow_mul (2 * k) _ hL_pos

end TreeEntropy

end Papers.arxiv_2604_24134
