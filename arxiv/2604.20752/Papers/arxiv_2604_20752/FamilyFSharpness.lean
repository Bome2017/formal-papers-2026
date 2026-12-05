module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20752.Basic
public import Papers.arxiv_2604_20752.BasicGraphClasses
public import Papers.arxiv_2604_20752.BoundsAndEdgeDeletion

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge-Deletion Sharpness Family $\mathcal{F}$ (`prop:G-e` Upper Bound)

This module formalizes the sharpness graph family $\mathcal{F}$ for the upper edge-deletion
bound in `prop:G-e` (Section 2.2) from Csilla Bujtás, Magda Dettlaff, Hanna Furmańczyk, and
Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- `doubleOddCycleBridgeGraph`: the graph $F \in \mathcal{F}$ formed from two disjoint odd cycles
  $C_{2k+1}$ joined by the two bridge edges $u_1 v_1$ and $u_k v_k$.
- `majorityCChromaticNum_doubleOddCycleBridgeGraph_sharpness`:
  $\overline{\chi}_{\geqslant}(F) = 2k - 1$ and
  $\overline{\chi}_{\geqslant}(F - u_1 v_1) = 2k$ for all $k \ge 2$.

## Source correspondence

Corresponds to the upper-bound sharpness construction in Proposition `prop:G-e`
(lines 421–427) of `arXiv:2604.20752`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-- The graph $F \in \mathcal{F}$ on `Bool × Fin (2 * k + 1)` obtained from two disjoint odd
cycles $C_{2k+1}$ by adding the two cross edges `((false, 0), (true, 0))` and
`((false, k - 1), (true, k - 1))`. -/
def doubleOddCycleBridgeGraph (k : ℕ) : SimpleGraph (Bool × Fin (2 * k + 1)) where
  Adj u v :=
    (u.1 = v.1 ∧ (cycleGraph (2 * k + 1)).Adj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧ u.2 = v.2 ∧ (u.2.val = 0 ∨ u.2.val = k - 1))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, hadj⟩ | ⟨hne, h2, hval⟩
    · exact Or.inl ⟨h1.symm, hadj.symm⟩
    · exact Or.inr ⟨hne.symm, h2.symm, h2 ▸ hval⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨hne, _⟩
    · exact (cycleGraph (2 * k + 1)).loopless.irrefl u.2 h2
    · exact hne rfl⟩

/-- Adjacency characterization of `doubleOddCycleBridgeGraph`. -/
@[simp, grind =]
theorem doubleOddCycleBridgeGraph_adj {k : ℕ} {u v : Bool × Fin (2 * k + 1)} :
    (doubleOddCycleBridgeGraph k).Adj u v ↔
      (u.1 = v.1 ∧ (cycleGraph (2 * k + 1)).Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧ u.2 = v.2 ∧ (u.2.val = 0 ∨ u.2.val = k - 1)) :=
  Iff.rfl

/-- Decidable adjacency for `doubleOddCycleBridgeGraph`. -/
instance instDecidableRelDoubleOddCycleBridgeGraphAdj (k : ℕ) :
    DecidableRel (doubleOddCycleBridgeGraph k).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma doubleOddCycleBridgeGraph_triangleFree {k : ℕ} (hk : 2 ≤ k)
    {x y z : Bool × Fin (2 * k + 1)} :
    (doubleOddCycleBridgeGraph k).Adj x y →
    (doubleOddCycleBridgeGraph k).Adj y z →
    ¬ (doubleOddCycleBridgeGraph k).Adj x z := by
  intro hxy hyz hxz
  have hcyc_tf : ∀ {a b c : Fin (2 * k + 1)},
      (cycleGraph (2 * k + 1)).Adj a b →
      (cycleGraph (2 * k + 1)).Adj b c →
      ¬ (cycleGraph (2 * k + 1)).Adj a c := by
    intro a b c hab hbc hac
    have h2_ne_1 : (1 : Fin (2 * k + 1)) + 1 ≠ 1 := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_one' (2 * k + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1),
        Nat.mod_eq_of_lt (by omega : 2 < 2 * k + 1)] at hv
      omega
    have h3_ne_0 : (1 : Fin (2 * k + 1)) + 1 + 1 ≠ 0 := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_add, Fin.val_one' (2 * k + 1), Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1),
        Nat.mod_eq_of_lt (by omega : 2 < 2 * k + 1),
        Nat.mod_eq_of_lt (by omega : 3 < 2 * k + 1)] at hv
      omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hbc with rfl | hcb
      · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hac with h1 | h2
        · apply h2_ne_1
          calc (1 : Fin (2 * k + 1)) + 1
              = (a + 1 + 1) - a := by rw [add_assoc, add_sub_cancel_left]
            _ = (a + 1) - a := by rw [h1]
            _ = 1 := add_sub_cancel_left a 1
        · apply h3_ne_0
          calc (1 : Fin (2 * k + 1)) + 1 + 1
              = (a + 1 + 1 + 1) - a := by
                rw [add_assoc a 1 1, add_assoc a (1 + 1) 1, add_sub_cancel_left]
            _ = a - a := by rw [← h2]
            _ = 0 := sub_self a
      · have hca : (a + 1 : Fin (2 * k + 1)) = c + 1 := hcb
        have ha : a = c := add_right_cancel hca
        rw [ha] at hac
        exact (cycleGraph (2 * k + 1)).loopless.irrefl c hac
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hbc with rfl | hcb
      · exact (cycleGraph (2 * k + 1)).loopless.irrefl (b + 1) hac
      · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hac with h1 | h2
        · apply h3_ne_0
          calc (1 : Fin (2 * k + 1)) + 1 + 1
              = (c + 1 + 1 + 1) - c := by
                rw [add_assoc c 1 1, add_assoc c (1 + 1) 1, add_sub_cancel_left]
            _ = (b + 1 + 1) - c := by rw [← hcb]
            _ = c - c := by rw [← h1]
            _ = (b + 1) - (b + 1) := by rw [sub_self, sub_self]
            _ = 0 := sub_self (b + 1)
        · apply h2_ne_1
          calc (1 : Fin (2 * k + 1)) + 1
              = (c + 1 + 1) - c := by rw [add_assoc, add_sub_cancel_left]
            _ = (b + 1) - c := by rw [← hcb]
            _ = (c + 1) - c := by rw [h2]
            _ = 1 := add_sub_cancel_left c 1
  rcases hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2, _⟩ <;>
    rcases hyz with ⟨hyz1, hyz2⟩ | ⟨hyz1, hyz2, _⟩ <;>
    rcases hxz with ⟨hxz1, hxz2⟩ | ⟨hxz1, hxz2, _⟩
  · exact hcyc_tf hxy2 hyz2 hxz2
  · exact hxz1 (hxy1.trans hyz1)
  · exact hyz1 (hxy1.symm.trans hxz1)
  · rw [hyz2, ← hxz2] at hxy2
    exact (cycleGraph (2 * k + 1)).loopless.irrefl x.2 hxy2
  · exact hxy1 (hxz1.trans hyz1.symm)
  · rw [← hxy2, hxz2] at hyz2
    exact (cycleGraph (2 * k + 1)).loopless.irrefl z.2 hyz2
  · rw [hxy2, hyz2] at hxz2
    exact (cycleGraph (2 * k + 1)).loopless.irrefl z.2 hxz2
  · exact hxz1 (by cases hx : x.1 <;> cases hy : y.1 <;> cases hz : z.1 <;> simp_all)

private lemma degree_doubleOddCycleBridgeGraph {k : ℕ} (hk : 2 ≤ k)
    (v : Bool × Fin (2 * k + 1)) :
    (doubleOddCycleBridgeGraph k).degree v =
      if v.2.val = 0 ∨ v.2.val = k - 1 then 3 else 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcyc_nb : (cycleGraph (2 * k + 1)).neighborFinset v.2 = {v.2 - 1, v.2 + 1} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hprev
      · exact Or.inr rfl
      · exact Or.inl (by calc j = j + 1 - 1 := by simp
          _ = v.2 - 1 := by rw [hprev])
    · rintro (rfl | rfl)
      · have hcyc := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) (v.2 - 1)
        rw [sub_add_cancel] at hcyc
        exact hcyc.symm
      · exact TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) v.2
  have hne_cyc : (v.1, v.2 - 1) ≠ (v.1, v.2 + 1) := by
    intro h
    have hadd2 : v.2 + 1 = v.2 - 1 := (Prod.ext_iff.mp h).2.symm
    have h11 : (1 : Fin (2 * k + 1)) + 1 = 0 := by
      have hsub := congrArg (fun x ↦ x - (v.2 - 1)) hadd2
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
    have hv := congrArg Fin.val h11
    rw [Fin.val_add, Fin.val_one' (2 * k + 1), Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1),
      Nat.mod_eq_of_lt (by omega : 2 < 2 * k + 1)] at hv
    omega
  split_ifs with hbridge
  · have hset : (doubleOddCycleBridgeGraph k).neighborFinset v =
        {(!v.1, v.2), (v.1, v.2 - 1), (v.1, v.2 + 1)} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, doubleOddCycleBridgeGraph_adj, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨h1, hadj⟩ | ⟨h1, h2, _⟩)
        · have hw2 : w.2 ∈ (cycleGraph (2 * k + 1)).neighborFinset v.2 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
          rw [hcyc_nb] at hw2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw2 with hw2 | hw2
          · right; left; exact Prod.ext h1.symm hw2
          · right; right; exact Prod.ext h1.symm hw2
        · left
          have hbool : w.1 = !v.1 := by cases hv : v.1 <;> cases hw : w.1 <;> simp_all
          exact Prod.ext hbool h2.symm
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨by simp, rfl, hbridge⟩
        · refine Or.inl ⟨rfl, ?_⟩
          have hcyc := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) (v.2 - 1)
          rw [sub_add_cancel] at hcyc
          exact hcyc.symm
        · exact Or.inl ⟨rfl, TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) v.2⟩
    rw [hset, Finset.card_insert_of_notMem (by simp [Prod.ext_iff]), Finset.card_pair hne_cyc]
  · have hset : (doubleOddCycleBridgeGraph k).neighborFinset v =
        {(v.1, v.2 - 1), (v.1, v.2 + 1)} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, doubleOddCycleBridgeGraph_adj, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨h1, hadj⟩ | ⟨_, _, hval⟩)
        · have hw2 : w.2 ∈ (cycleGraph (2 * k + 1)).neighborFinset v.2 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
          rw [hcyc_nb] at hw2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw2 with hw2 | hw2
          · left; exact Prod.ext h1.symm hw2
          · right; exact Prod.ext h1.symm hw2
        · exact absurd hval hbridge
      · rintro (rfl | rfl)
        · refine Or.inl ⟨rfl, ?_⟩
          have hcyc := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) (v.2 - 1)
          rw [sub_add_cancel] at hcyc
          exact hcyc.symm
        · exact Or.inl ⟨rfl, TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) v.2⟩
    rw [hset, Finset.card_pair hne_cyc]

/-- For `k ≥ 2`, `doubleOddCycleBridgeGraph k` satisfies `majorityCChromaticNum F = 2 * k - 1`
and `majorityCChromaticNum (F.deleteEdges {s((false, 0), (true, 0))}) = 2 * k`, proving
sharpness of the upper bound in `prop:G-e`. -/
theorem majorityCChromaticNum_doubleOddCycleBridgeGraph_sharpness {k : ℕ} (hk : 2 ≤ k) :
    let F := doubleOddCycleBridgeGraph k
    let u₁ : Bool × Fin (2 * k + 1) := (false, ⟨0, by omega⟩)
    let v₁ : Bool × Fin (2 * k + 1) := (true, ⟨0, by omega⟩)
    majorityCChromaticNum F = 2 * k - 1 ∧
      majorityCChromaticNum (F.deleteEdges {s(u₁, v₁)}) = 2 * k := by
  classical
  have _ : NeZero k := ⟨by omega⟩
  dsimp only
  let F := doubleOddCycleBridgeGraph k
  let u₁ : Bool × Fin (2 * k + 1) := (false, ⟨0, by omega⟩)
  let v₁ : Bool × Fin (2 * k + 1) := (true, ⟨0, by omega⟩)
  let F' := F.deleteEdges {s(u₁, v₁)}
  have hadj : F.Adj u₁ v₁ := Or.inr ⟨by simp [u₁, v₁], rfl, Or.inl rfl⟩
  have hdeg_del_le : ∀ v : Bool × Fin (2 * k + 1), F'.degree v ≤ F.degree v := fun v ↦
    SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
  have hdeg_del_u1 : F'.degree u₁ + 1 = F.degree u₁ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hinsert : insert v₁ (F'.neighborFinset u₁) = F.neighborFinset u₁ := by
      ext w
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, F']
      constructor
      · rintro (rfl | ⟨h, _⟩)
        · exact hadj
        · exact h
      · intro h
        by_cases hw : w = v₁
        · exact Or.inl hw
        · refine Or.inr ⟨h, ?_⟩
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hw h2
          · exact hadj.ne h1
    have hnotMem : v₁ ∉ F'.neighborFinset u₁ := by
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, F']
    rw [← hinsert, Finset.card_insert_of_notMem hnotMem]
  have hdeg_del_v1 : F'.degree v₁ + 1 = F.degree v₁ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hinsert : insert u₁ (F'.neighborFinset v₁) = F.neighborFinset v₁ := by
      ext w
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, F']
      constructor
      · rintro (rfl | ⟨h, _⟩)
        · exact hadj.symm
        · exact h
      · intro h
        by_cases hw : w = u₁
        · exact Or.inl hw
        · refine Or.inr ⟨h, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hadj.ne h1.symm
          · exact hw h2
    have hnotMem : u₁ ∉ F'.neighborFinset v₁ := by
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, F']
    rw [← hinsert, Finset.card_insert_of_notMem hnotMem]
  have hF'_ge : 2 * k ≤ majorityCChromaticNum F' := by
    let shift : ℕ := k + 3
    let pos (j : Fin (2 * k + 1)) : ℕ := (j.val + shift) % (2 * k + 1)
    let sideColor (j : Fin (2 * k + 1)) : Fin k :=
      let p := pos j
      if p < 3 then 0
      else ⟨(p - 1) / 2, by have hp : p < 2 * k + 1 := Nat.mod_lt _ (by omega); omega⟩
    let φ' : Bool × Fin (2 * k + 1) → Fin (2 * k) := fun ⟨b, j⟩ ↦
      if b then ⟨(sideColor j).val + k, by omega⟩ else ⟨(sideColor j).val, by omega⟩
    have hsurj : Function.Surjective φ' := fun c ↦ by
      by_cases hc : c.val < k
      · let t : ℕ := if c.val = 0 then 0 else 2 * c.val + 1
        have ht_lt : t < 2 * k + 1 := by dsimp [t]; split_ifs <;> omega
        let j : Fin (2 * k + 1) := ⟨(t + (k - 2)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        refine ⟨(false, j), ?_⟩
        have hpos_j : pos j = t := by
          dsimp [pos, j, shift]
          rw [Nat.mod_add_mod]
          have heq : t + (k - 2) + (k + 3) = t + (2 * k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
        ext
        dsimp [φ', sideColor]
        have hp_lt : pos j < 2 * k + 1 := Nat.mod_lt _ (by omega)
        change (if pos j < 3 then (0 : Fin k) else ⟨(pos j - 1) / 2, by omega⟩).val = c.val
        split_ifs with hlt3
        · have ht3 : t < 3 := hpos_j ▸ hlt3
          dsimp [t] at ht3
          by_cases hc0 : c.val = 0
          · simp [hc0]
          · exfalso; split_ifs at ht3; omega
        · change (pos j - 1) / 2 = c.val
          rw [hpos_j]
          dsimp [t] at hpos_j hlt3 ⊢
          split_ifs with hc0
          · omega
          · omega
      · let c' := c.val - k
        let t : ℕ := if c' = 0 then 0 else 2 * c' + 1
        have ht_lt : t < 2 * k + 1 := by dsimp [t]; split_ifs <;> omega
        let j : Fin (2 * k + 1) := ⟨(t + (k - 2)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        refine ⟨(true, j), ?_⟩
        have hpos_j : pos j = t := by
          dsimp [pos, j, shift]
          rw [Nat.mod_add_mod]
          have heq : t + (k - 2) + (k + 3) = t + (2 * k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
        ext
        dsimp [φ', sideColor]
        change (if pos j < 3 then (0 : Fin k) else ⟨(pos j - 1) / 2, by omega⟩).val + k = c.val
        split_ifs with hlt3
        · have ht3 : t < 3 := hpos_j ▸ hlt3
          dsimp [t] at ht3
          by_cases hc0 : c' = 0
          · change (0 : Fin k).val + k = c.val
            rw [Fin.val_zero, zero_add]
            omega
          · exfalso; split_ifs at ht3; omega
        · change (pos j - 1) / 2 + k = c.val
          rw [hpos_j]
          dsimp [t] at hpos_j hlt3 ⊢
          split_ifs with hc0
          · omega
          · omega
    have hmaj : IsMajorityCColoring F' φ' := by
      rw [isMajorityCColoring_iff_card]
      rintro ⟨b, j⟩
      have hadj_F'_cyc : ∀ j₁ j₂ : Fin (2 * k + 1),
          (cycleGraph (2 * k + 1)).Adj j₁ j₂ → F'.Adj (b, j₁) (b, j₂) := by
        intro j₁ j₂ hadjc
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨Or.inl ⟨rfl, hadjc⟩, ?_⟩
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          have hfb := congrArg Prod.fst h1 <;>
          have hsb := congrArg Prod.fst h2 <;>
          cases b <;> simp_all [u₁, v₁]
      have hdeg_le : F'.degree (b, j) ≤ 3 := by
        have h1 := hdeg_del_le (b, j)
        have h2 := degree_doubleOddCycleBridgeGraph hk (b, j)
        have h3 : (doubleOddCycleBridgeGraph k).degree (b, j) ≤ 3 := by
          rw [h2]; split_ifs <;> omega
        exact h1.trans h3
      have hj_k1 : j.val = k - 1 →
          2 ≤ #{w ∈ F'.neighborFinset (b, j) | φ' w = φ' (b, j)} := by
        intro hjval
        have hpos_j : pos j = 1 := by
          dsimp [pos, shift]
          rw [hjval]
          have heq : k - 1 + (k + 3) = (2 * k + 1) + 1 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hjm_pos : pos (j - 1) = 0 := by
          have hj_nz : j ≠ 0 := fun h ↦ by
            have := congrArg Fin.val h
            change j.val = 0 at this
            omega
          dsimp [pos, shift]
          rw [Fin.val_sub_one_of_ne_zero hj_nz, hjval]
          have heq : k - 1 - 1 + (k + 3) = (2 * k + 1) + 0 := by omega
          rw [heq, Nat.add_mod_left]
          simp
        have hjp_pos : pos (j + 1) = 2 := by
          dsimp [pos, shift]
          have hadd : (j + 1).val = k := by
            rw [Fin.val_add, Fin.val_one' (2 * k + 1),
              Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1), hjval,
              Nat.mod_eq_of_lt (by omega : k - 1 + 1 < 2 * k + 1)]
            omega
          rw [hadd]
          have heq : k + (k + 3) = (2 * k + 1) + 2 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hadj_m : F'.Adj (b, j) (b, j - 1) := by
          refine hadj_F'_cyc j (j - 1) ?_
          have hcyc := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) (j - 1)
          rw [sub_add_cancel] at hcyc
          exact hcyc.symm
        have hadj_p : F'.Adj (b, j) (b, j + 1) :=
          hadj_F'_cyc j (j + 1) (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) j)
        have hcol_m : φ' (b, j - 1) = φ' (b, j) := by
          cases b <;> ext <;> simp [φ', sideColor, hpos_j, hjm_pos]
        have hcol_p : φ' (b, j + 1) = φ' (b, j) := by
          cases b <;> ext <;> simp [φ', sideColor, hpos_j, hjp_pos]
        have hsub : {(b, j - 1), (b, j + 1)} ⊆
            {w ∈ F'.neighborFinset (b, j) | φ' w = φ' (b, j)} := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_m, hcol_m⟩
          · exact Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_p, hcol_p⟩
        have hne_mp : (b, j - 1) ≠ (b, j + 1) := by
          intro h
          have hadd2 : j + 1 = j - 1 := (Prod.ext_iff.mp h).2.symm
          have h11 : (1 : Fin (2 * k + 1)) + 1 = 0 := by
            have hsub2 := congrArg (fun x ↦ x - (j - 1)) hadd2
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub2
          have hv := congrArg Fin.val h11
          rw [Fin.val_add, Fin.val_one' (2 * k + 1), Fin.val_zero,
            Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1),
            Nat.mod_eq_of_lt (by omega : 2 < 2 * k + 1)] at hv
          omega
        exact (Finset.card_pair hne_mp).symm.trans_le (Finset.card_le_card hsub)
      by_cases hjval : j.val = k - 1
      · have h2 := hj_k1 hjval
        omega
      · have hdeg2 : F'.degree (b, j) ≤ 2 := by
          by_cases hj0 : j.val = 0
          · have hF3 := degree_doubleOddCycleBridgeGraph hk (b, j)
            have hbridge : (b, j).2.val = 0 ∨ (b, j).2.val = k - 1 := Or.inl hj0
            split_ifs at hF3
            cases b
            · have hbj : (false, j) = u₁ := Prod.ext rfl (Fin.ext hj0)
              have hF3' : F.degree u₁ = 3 := by
                change (doubleOddCycleBridgeGraph k).degree u₁ = 3
                rw [← hbj]; exact hF3
              rw [hbj]
              change F'.degree u₁ ≤ 2
              omega
            · have hbj : (true, j) = v₁ := Prod.ext rfl (Fin.ext hj0)
              have hF3' : F.degree v₁ = 3 := by
                change (doubleOddCycleBridgeGraph k).degree v₁ = 3
                rw [← hbj]; exact hF3
              rw [hbj]
              change F'.degree v₁ ≤ 2
              omega
          · have h1 := hdeg_del_le (b, j)
            have hF2 := degree_doubleOddCycleBridgeGraph hk (b, j)
            have hnb : ¬ ((b, j).2.val = 0 ∨ (b, j).2.val = k - 1) := by
              push Not; exact ⟨hj0, hjval⟩
            split_ifs at hF2
            change F.degree (b, j) = 2 at hF2
            omega
        suffices ∃ j' : Fin (2 * k + 1),
            (cycleGraph (2 * k + 1)).Adj j j' ∧ sideColor j' = sideColor j by
          obtain ⟨j', hadj_j', hcol_j'⟩ := this
          have hadj_F' := hadj_F'_cyc j j' hadj_j'
          have hcol_F' : φ' (b, j') = φ' (b, j) := by
            cases b <;> simp [φ', hcol_j']
          have hmem : (b, j') ∈ {w ∈ F'.neighborFinset (b, j) | φ' w = φ' (b, j)} :=
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_F', hcol_F'⟩
          have hpos := Finset.card_pos.mpr ⟨(b, j'), hmem⟩
          omega
        have hpos_succ : pos (j + 1) = (pos j + 1) % (2 * k + 1) := by
          dsimp [pos, shift]
          rw [Fin.val_add, Fin.val_one' (2 * k + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1),
            Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (k + 3), ← Nat.add_assoc,
            ← Nat.mod_add_mod]
        have hpos_pred : pos j = (pos (j - 1) + 1) % (2 * k + 1) := by
          dsimp [pos, shift]
          have hsub : (j - 1 + 1 : Fin (2 * k + 1)) = j := sub_add_cancel j 1
          conv_lhs => rw [← hsub]
          rw [Fin.val_add, Fin.val_one' (2 * k + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1),
            Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (k + 3), ← Nat.add_assoc,
            ← Nat.mod_add_mod]
        have hlt_pos : pos j < 2 * k + 1 := Nat.mod_lt _ (by omega)
        have hne_pos1 : pos j ≠ 1 := fun h1 ↦ by
          dsimp [pos, shift] at h1
          have hjlt := j.isLt
          have hq_le : (j.val + (k + 3)) / (2 * k + 1) ≤ 1 := by
            rw [Nat.div_le_iff_le_mul (by omega)]
            omega
          have hdiv := Nat.div_add_mod (j.val + (k + 3)) (2 * k + 1)
          rw [h1] at hdiv
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq0 | hq1
          · rw [hq0, mul_zero, zero_add] at hdiv
            omega
          · rw [hq1, mul_one] at hdiv
            omega
        by_cases hp0 : pos j = 0
        · refine ⟨j + 1, TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) j, ?_⟩
          have hp1 : pos (j + 1) = 1 := by
            rw [hpos_succ, hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          simp [sideColor, hp0, hp1]
        · by_cases hp2 : pos j = 2
          · refine ⟨j - 1, ?_, ?_⟩
            · have hcyc := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) (j - 1)
              rw [sub_add_cancel] at hcyc
              exact hcyc.symm
            · have hlt_pred : pos (j - 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
              have hp1 : pos (j - 1) = 1 := by
                by_contra hne
                have hq_le : (pos (j - 1) + 1) / (2 * k + 1) ≤ 1 :=
                  Nat.div_le_of_le_mul (by omega)
                have hdiv := Nat.div_add_mod (pos (j - 1) + 1) (2 * k + 1)
                rw [← hpos_pred, hp2] at hdiv
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq0 | hq1
                · rw [hq0, mul_zero, zero_add] at hdiv; omega
                · rw [hq1, mul_one] at hdiv; omega
              simp [sideColor, hp2, hp1]
          · by_cases hodd : pos j % 2 = 1
            · refine ⟨j + 1, TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) j, ?_⟩
              have hp1 : pos (j + 1) = pos j + 1 := by
                rw [hpos_succ, Nat.mod_eq_of_lt (by omega)]
              ext
              dsimp [sideColor]
              change (if pos (j + 1) < 3 then (0 : Fin k)
                else ⟨(pos (j + 1) - 1) / 2, by omega⟩).val =
                (if pos j < 3 then (0 : Fin k) else ⟨(pos j - 1) / 2, by omega⟩).val
              have hge3 : 3 ≤ pos j := by omega
              split_ifs <;> dsimp <;> omega
            · refine ⟨j - 1, ?_, ?_⟩
              · have hcyc := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 2 * k + 1) (j - 1)
                rw [sub_add_cancel] at hcyc
                exact hcyc.symm
              · have hlt_pred : pos (j - 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
                have hge3 : 3 ≤ pos j := by omega
                have hpred_eq : pos (j - 1) + 1 = pos j := by
                  have hq_le : (pos (j - 1) + 1) / (2 * k + 1) ≤ 1 :=
                    Nat.div_le_of_le_mul (by omega)
                  have hdiv := Nat.div_add_mod (pos (j - 1) + 1) (2 * k + 1)
                  rw [← hpos_pred] at hdiv
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq0 | hq1
                  · rw [hq0, mul_zero, zero_add] at hdiv; omega
                  · rw [hq1, mul_one] at hdiv; omega
                have hge3_pred : 3 ≤ pos (j - 1) := by omega
                ext
                dsimp [sideColor]
                change (if pos (j - 1) < 3 then (0 : Fin k)
                  else ⟨(pos (j - 1) - 1) / 2, by omega⟩).val =
                  (if pos j < 3 then (0 : Fin k) else ⟨(pos j - 1) / 2, by omega⟩).val
                split_ifs <;> dsimp <;> omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩
  have hF_le : majorityCChromaticNum F ≤ 2 * k - 1 := by
    rw [majorityCChromaticNum_le_iff]
    intro m φ hφ
    by_contra hm_gt
    have hm_ge : 2 * k ≤ m := by omega
    have hcard_ge : ∀ c : Fin m, 2 ≤ #{v : Bool × Fin (2 * k + 1) | φ v = c} := fun c ↦ by
      obtain ⟨v, _, hv⟩ := hφ.card_colorClass_ge c
      have hdeg := degree_doubleOddCycleBridgeGraph hk v
      have h2le : 2 ≤ F.degree v := by
        change 2 ≤ (doubleOddCycleBridgeGraph k).degree v
        rw [hdeg]; split_ifs <;> omega
      omega
    have hsum_all : ∑ c : Fin m, #{v : Bool × Fin (2 * k + 1) | φ v = c} = 4 * k + 2 := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      omega
    have hm_le : m ≤ 2 * k + 1 := by
      have hle_sum : 2 * m ≤ 4 * k + 2 :=
        calc 2 * m
            = ∑ _c : Fin m, 2 := by simp [mul_comm]
          _ ≤ ∑ c : Fin m, #{v : Bool × Fin (2 * k + 1) | φ v = c} :=
              Finset.sum_le_sum fun c _ ↦ hcard_ge c
          _ = 4 * k + 2 := hsum_all
      omega
    have hdeg3_ge : ∀ v : Bool × Fin (2 * k + 1), (v.2.val = 0 ∨ v.2.val = k - 1) →
        3 ≤ #{u : Bool × Fin (2 * k + 1) | φ u = φ v} := fun v hv ↦ by
      have hdeg := degree_doubleOddCycleBridgeGraph hk v
      split_ifs at hdeg
      have hv_ge := hφ.2.card_colorClass_ge v
      change (F.degree v + 1) / 2 + 1 ≤ #{u : Bool × Fin (2 * k + 1) | φ u = φ v} at hv_ge
      change F.degree v = 3 at hdeg
      rw [hdeg] at hv_ge
      omega
    have hm_eq : m = 2 * k := by
      rcases eq_or_lt_of_le hm_le with rfl | hlt
      · exfalso
        have h3 := hdeg3_ge u₁ (Or.inl rfl)
        let c₀ : Fin (2 * k + 1) := φ u₁
        have hsum_split : #{v : Bool × Fin (2 * k + 1) | φ v = c₀} +
            ∑ c ∈ Finset.univ.erase c₀, #{v : Bool × Fin (2 * k + 1) | φ v = c} = 4 * k + 2 := by
          rw [Finset.add_sum_erase Finset.univ
            (fun c ↦ #{v : Bool × Fin (2 * k + 1) | φ v = c}) (Finset.mem_univ c₀)]
          exact hsum_all
        have hrest : 2 * (2 * k) ≤
            ∑ c ∈ Finset.univ.erase c₀, #{v : Bool × Fin (2 * k + 1) | φ v = c} := by
          calc 2 * (2 * k)
              = ∑ _c ∈ Finset.univ.erase c₀, 2 := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ c₀),
                  Finset.card_fin]
                omega
            _ ≤ ∑ c ∈ Finset.univ.erase c₀, #{v : Bool × Fin (2 * k + 1) | φ v = c} :=
                Finset.sum_le_sum fun c _ ↦ hcard_ge c
        change 3 ≤ #{v : Bool × Fin (2 * k + 1) | φ v = c₀} at h3
        omega
      · omega
    subst hm_eq
    have hexcess : ∑ c : Fin (2 * k), (#{v : Bool × Fin (2 * k + 1) | φ v = c} - 2) = 2 := by
      have hadd : ∑ c : Fin (2 * k), (#{v : Bool × Fin (2 * k + 1) | φ v = c} - 2 + 2) =
          ∑ c : Fin (2 * k), #{v : Bool × Fin (2 * k + 1) | φ v = c} := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have := hcard_ge c
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hsum_all] at hadd
      omega
    have hno_two_deg3_in_size3 : ∀ (c : Fin (2 * k)),
        #{v : Bool × Fin (2 * k + 1) | φ v = c} = 3 →
        ∀ x y : Bool × Fin (2 * k + 1), x ≠ y →
        (x.2.val = 0 ∨ x.2.val = k - 1) → (y.2.val = 0 ∨ y.2.val = k - 1) →
        φ x = c → φ y = c → False := by
      intro c hc3 x y hxy hx hy hφx hφy
      have hcard_x := isMajorityCColoring_iff_card.mp hφ.2 x
      have hcard_y := isMajorityCColoring_iff_card.mp hφ.2 y
      have hdx := degree_doubleOddCycleBridgeGraph hk x
      have hdy := degree_doubleOddCycleBridgeGraph hk y
      split_ifs at hdx
      split_ifs at hdy
      change (doubleOddCycleBridgeGraph k).degree x ≤ _ at hcard_x
      change (doubleOddCycleBridgeGraph k).degree y ≤ _ at hcard_y
      rw [hdx] at hcard_x
      rw [hdy] at hcard_y
      have hsub_x : {u ∈ F.neighborFinset x | φ u = φ x} ⊆
          (Finset.univ.filter fun u ↦ φ u = c).erase x := by
        intro u hu
        obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset x u).mp ha)).symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hc.trans hφx⟩⟩
      have hcard_er_x : #((Finset.univ.filter fun u ↦ φ u = c).erase x) = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hφx⟩)]
        change #{v : Bool × Fin (2 * k + 1) | φ v = c} - 1 = 2
        omega
      have heq_x : {u ∈ F.neighborFinset x | φ u = φ x} =
          (Finset.univ.filter fun u ↦ φ u = c).erase x :=
        Finset.eq_of_subset_of_card_le hsub_x (by omega)
      have hy_nb : F.Adj x y := by
        have hym : y ∈ (Finset.univ.filter fun u ↦ φ u = c).erase x :=
          Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hφy⟩⟩
        rw [← heq_x, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hym
        exact hym.1
      have hsub_y : {u ∈ F.neighborFinset y | φ u = φ y} ⊆
          (Finset.univ.filter fun u ↦ φ u = c).erase y := by
        intro u hu
        obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset y u).mp ha)).symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hc.trans hφy⟩⟩
      have hcard_er_y : #((Finset.univ.filter fun u ↦ φ u = c).erase y) = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hφy⟩)]
        change #{v : Bool × Fin (2 * k + 1) | φ v = c} - 1 = 2
        omega
      have heq_y : {u ∈ F.neighborFinset y | φ u = φ y} =
          (Finset.univ.filter fun u ↦ φ u = c).erase y :=
        Finset.eq_of_subset_of_card_le hsub_y (by omega)
      have hcard_er2 : #(((Finset.univ.filter fun u ↦ φ u = c).erase x).erase y) = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨hxy.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hφy⟩⟩), hcard_er_x]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_er2
      have hz_mem : z ∈ ((Finset.univ.filter fun u ↦ φ u = c).erase x).erase y := by
        rw [hz]; exact Finset.mem_singleton_self _
      have hxz : z ∈ (Finset.univ.filter fun u ↦ φ u = c).erase x :=
        (Finset.mem_erase.mp hz_mem).2
      have hyz : z ∈ (Finset.univ.filter fun u ↦ φ u = c).erase y :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz_mem).1, (Finset.mem_erase.mp hxz).2⟩
      rw [← heq_x, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hxz
      rw [← heq_y, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hyz
      exact doubleOddCycleBridgeGraph_triangleFree hk hy_nb hyz.1 hxz.1
    let D₃ : Finset (Bool × Fin (2 * k + 1)) :=
      {(false, ⟨0, by omega⟩), (false, ⟨k - 1, by omega⟩),
       (true, ⟨0, by omega⟩), (true, ⟨k - 1, by omega⟩)}
    have hD₃_card : #D₃ = 4 := by
      have hk1_ne0 : k - 1 ≠ 0 := by omega
      rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff, hk1_ne0]),
        Finset.card_insert_of_notMem (by simp [Prod.ext_iff]),
        Finset.card_pair (by simp [Prod.ext_iff, hk1_ne0])]
    have hD₃_mem : ∀ v ∈ D₃, v.2.val = 0 ∨ v.2.val = k - 1 := fun v hv ↦ by
      simp only [D₃, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp
    have hbig : ∀ v ∈ D₃, 3 ≤ #{u : Bool × Fin (2 * k + 1) | φ u = φ v} := fun v hv ↦
      hdeg3_ge v (hD₃_mem v hv)
    by_cases h4 : ∃ c₀ : Fin (2 * k), 4 ≤ #{v : Bool × Fin (2 * k + 1) | φ v = c₀}
    · obtain ⟨c₀, hc₀⟩ := h4
      have hrest_zero : ∀ c : Fin (2 * k), c ≠ c₀ →
          #{v : Bool × Fin (2 * k + 1) | φ v = c} = 2 := fun c hc ↦ by
        have hle_sum : #{v : Bool × Fin (2 * k + 1) | φ v = c₀} - 2 +
            (#{v : Bool × Fin (2 * k + 1) | φ v = c} - 2) ≤ 2 := by
          have hpair := Finset.sum_le_sum_of_subset
            (f := fun x ↦ #{v : Bool × Fin (2 * k + 1) | φ v = x} - 2)
            (s := ({c₀, c} : Finset (Fin (2 * k)))) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)
          rw [Finset.sum_pair hc.symm, hexcess] at hpair
          exact hpair
        have hgc := hcard_ge c
        omega
      have hc₀_eq4 : #{v : Bool × Fin (2 * k + 1) | φ v = c₀} = 4 := by
        have hle : #{v : Bool × Fin (2 * k + 1) | φ v = c₀} - 2 ≤ 2 := by
          calc #{v : Bool × Fin (2 * k + 1) | φ v = c₀} - 2
              ≤ ∑ c : Fin (2 * k), (#{v : Bool × Fin (2 * k + 1) | φ v = c} - 2) :=
                Finset.single_le_sum (f := fun c ↦ #{v : Bool × Fin (2 * k + 1) | φ v = c} - 2)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
            _ = 2 := hexcess
        omega
      have hD₃_in_c₀ : ∀ v ∈ D₃, φ v = c₀ := fun v hv ↦ by
        by_contra hne
        have h2 := hrest_zero (φ v) hne
        have h3 := hbig v hv
        omega
      have hV_c₀_eq_D₃ : (Finset.univ.filter fun v : Bool × Fin (2 * k + 1) ↦ φ v = c₀) = D₃ := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro v hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hD₃_in_c₀ v hv⟩
        · rw [hc₀_eq4, hD₃_card]
      let F_classes := Finset.univ.filter fun c : Fin (2 * k) ↦
        c ≠ c₀ ∧ ∃ j : Fin (2 * k + 1), φ (false, j) = c
      have hclass_side : ∀ c : Fin (2 * k), c ≠ c₀ →
          (∀ j : Fin (2 * k + 1), φ (false, j) = c → (false, j) ∉ D₃) ∧
          (∀ w₁ w₂ : Bool × Fin (2 * k + 1), φ w₁ = c → φ w₂ = c → w₁.1 = w₂.1) := by
        intro c hc
        refine ⟨fun j hj hm ↦ hc (hj.symm.trans (hD₃_in_c₀ _ hm)), fun w₁ w₂ hw1 hw2 ↦ ?_⟩
        by_cases heq : w₁ = w₂
        · rw [heq]
        · have hc2 := hrest_zero c hc
          have hw1_notD₃ : w₁ ∉ D₃ := fun hm ↦ hc (hw1.symm.trans (hD₃_in_c₀ w₁ hm))
          have hw2_notD₃ : w₂ ∉ D₃ := fun hm ↦ hc (hw2.symm.trans (hD₃_in_c₀ w₂ hm))
          have hclass_pair : (Finset.univ.filter fun u : Bool × Fin (2 * k + 1) ↦ φ u = c) =
              {w₁, w₂} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
            · rw [Finset.card_pair heq]
              exact hc2.le
          have hmaj1 := isMajorityCColoring_iff_card.mp hφ.2 w₁
          have hdeg1 := degree_doubleOddCycleBridgeGraph hk w₁
          have hnot_b1 : ¬ (w₁.2.val = 0 ∨ w₁.2.val = k - 1) := fun h ↦ by
            apply hw1_notD₃
            rcases w₁ with ⟨b₁, j₁⟩
            rcases h with h0 | hk1
            · have hj1 : j₁ = ⟨0, by omega⟩ := Fin.ext h0
              cases b₁ <;> simp [D₃, hj1]
            · have hj1 : j₁ = ⟨k - 1, by omega⟩ := Fin.ext hk1
              cases b₁ <;> simp [D₃, hj1]
          split_ifs at hdeg1
          change (doubleOddCycleBridgeGraph k).degree w₁ ≤ _ at hmaj1
          rw [hdeg1] at hmaj1
          have hpos : 0 < #{w ∈ F.neighborFinset w₁ | φ w = φ w₁} := by omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
          have hw_mem : w ∈ (Finset.univ.filter fun u ↦ φ u = c) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_col.trans hw1⟩
          rw [hclass_pair, Finset.mem_insert, Finset.mem_singleton] at hw_mem
          have hadj1 : F.Adj w₁ w := (F.mem_neighborFinset w₁ w).mp hw_adj
          rcases hw_mem with rfl | rfl
          · exact absurd rfl (F.ne_of_adj hadj1)
          · rcases hadj1 with ⟨hside, _⟩ | ⟨_, _, hbr⟩
            · exact hside
            · exact absurd hbr hnot_b1
      have hfalse_sum : ∑ c ∈ F_classes, #{v : Bool × Fin (2 * k + 1) | φ v = c} =
          #((Finset.univ.filter fun v : Bool × Fin (2 * k + 1) ↦ v.1 = false) \ D₃) := by
        have hbij : ((Finset.univ.filter fun v : Bool × Fin (2 * k + 1) ↦ v.1 = false) \ D₃) =
            F_classes.biUnion (fun c ↦ Finset.univ.filter fun v ↦ φ v = c) := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, F_classes]
          constructor
          · rintro ⟨hv_false, hv_notD₃⟩
            have hne_c₀ : φ v ≠ c₀ := by
              intro heq
              apply hv_notD₃
              rw [← hV_c₀_eq_D₃]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩
            rcases v with ⟨_ | _, j⟩
            · exact ⟨φ (false, j), ⟨hne_c₀, j, rfl⟩, rfl⟩
            · simp at hv_false
          · rintro ⟨c, ⟨hne_c₀, j, hj⟩, heqv⟩
            have hside := (hclass_side c hne_c₀).2 v (false, j) heqv hj
            refine ⟨hside, fun hm ↦ hne_c₀ (heqv ▸ hD₃_in_c₀ v hm)⟩
        rw [hbij, Finset.card_biUnion]
        intro c₁ _ c₂ _ hne
        change Disjoint (Finset.univ.filter fun v ↦ φ v = c₁)
          (Finset.univ.filter fun v ↦ φ v = c₂)
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hfalse_even : Even
          #((Finset.univ.filter fun v : Bool × Fin (2 * k + 1) ↦ v.1 = false) \ D₃) := by
        rw [← hfalse_sum]
        have heq_two :
            ∑ c ∈ F_classes, #{v : Bool × Fin (2 * k + 1) | φ v = c} = 2 * #F_classes := by
          calc ∑ c ∈ F_classes, #{v : Bool × Fin (2 * k + 1) | φ v = c}
              = ∑ _c ∈ F_classes, 2 :=
                Finset.sum_congr rfl fun c hc ↦ hrest_zero c (Finset.mem_filter.mp hc).2.1
            _ = 2 * #F_classes := by simp [mul_comm]
        rw [heq_two]
        exact even_two_mul #F_classes
      have hfalse_card : #((Finset.univ.filter fun v : Bool × Fin (2 * k + 1) ↦ v.1 = false) \ D₃) =
          2 * k - 1 := by
        let A := Finset.univ.filter fun v : Bool × Fin (2 * k + 1) ↦ v.1 = false
        have hA_card : #A = 2 * k + 1 := by
          have hbij : A = (Finset.univ : Finset (Fin (2 * k + 1))).image (fun j ↦ (false, j)) := by
            ext ⟨b, j⟩
            cases b <;> simp [A]
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
            Finset.card_fin]
        have hAD_eq : A ∩ D₃ = {(false, ⟨0, by omega⟩), (false, ⟨k - 1, by omega⟩)} := by
          ext ⟨b, j⟩
          cases b <;> simp [A, D₃, Prod.ext_iff]
        have h0k : (false, (⟨0, by omega⟩ : Fin (2 * k + 1))) ≠ (false, ⟨k - 1, by omega⟩) := by
          intro h
          have := Fin.mk.inj (Prod.ext_iff.mp h).2
          omega
        have hAD_card : #(A ∩ D₃) = 2 := by rw [hAD_eq, Finset.card_pair h0k]
        change #(A \ D₃) = 2 * k - 1
        rw [← Finset.card_sdiff_add_card_inter A D₃] at hA_card
        omega
      rw [hfalse_card] at hfalse_even
      obtain ⟨r, hr⟩ := hfalse_even
      omega
    · push Not at h4
      let C₃ : Finset (Fin (2 * k)) := D₃.image φ
      have hC₃_card : #C₃ = 4 := by
        rw [Finset.card_image_of_injOn]
        · exact hD₃_card
        · intro x hx y hy hxy
          by_contra hne
          have hx3 : #{v : Bool × Fin (2 * k + 1) | φ v = φ x} = 3 := by
            have h3 := hbig x hx
            have h4x := h4 (φ x)
            omega
          exact hno_two_deg3_in_size3 (φ x) hx3 x y hne
            (hD₃_mem x hx) (hD₃_mem y hy) rfl hxy.symm
      have hexcess_ge : 4 ≤ ∑ c : Fin (2 * k), (#{v : Bool × Fin (2 * k + 1) | φ v = c} - 2) := by
        calc 4
            = ∑ _c ∈ C₃, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hC₃_card]
          _ ≤ ∑ c ∈ C₃, (#{v : Bool × Fin (2 * k + 1) | φ v = c} - 2) := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
              have h3 := hbig v hv
              omega
          _ ≤ ∑ c : Fin (2 * k), (#{v : Bool × Fin (2 * k + 1) | φ v = c} - 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega
  have hF_ge : 2 * k - 1 ≤ majorityCChromaticNum F := by
    have hsub := majorityCChromaticNum_deleteEdge_le F hadj
    change majorityCChromaticNum F' ≤ majorityCChromaticNum F + 1 at hsub
    omega
  have hF_eq : majorityCChromaticNum F = 2 * k - 1 := le_antisymm hF_le hF_ge
  have hF'_le : majorityCChromaticNum F' ≤ 2 * k := by
    have hsub := majorityCChromaticNum_deleteEdge_le F hadj
    change majorityCChromaticNum F' ≤ majorityCChromaticNum F + 1 at hsub
    omega
  exact ⟨hF_eq, le_antisymm hF'_le hF'_ge⟩

end Papers.arxiv_2604_20752
