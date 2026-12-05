module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_08385.ConstituentWords

import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.GroupTheory.Perm.Partition

/-!
# Support Restriction, Word Defect, and Connected Decomposition

Formalization of support restriction, word defect, the connected-word defect bound, and
connected-component decomposition for constituent words from Section 1 of Andrei Smolensky,
*Cayley graph diameters for fixed cycle types are eventually quasipolynomial*
(`arXiv:2610.08385`):

1. **Support restriction**: `ConstituentWord.restrictToSupport`, restricting a constituent word to
   the subtype of its support `w.support` while preserving factor count, permutation value,
   resource vector, target cycle type, and connectivity.
2. **Word defect and connected-word bound**: `wordDefect` (`E(c, s) = δ(c) - (r + 1) s + 2`),
   nonvanishing of `resourceVec` for connected words, and the connected-word inequality
   `2 f ≤ E(c, s)` and `0 ≤ E(c, s)` via transposition expansion and
   `TauCeti.card_add_orbitCount_le_length_add_two`.
3. **Connected-component decomposition**: `exists_connected_decomposition`, decomposing any
   constituent word of target cycle type `r ^ s` into nonempty connected constituent words whose
   resource vectors and target-cycle counts sum to those of the original word.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».ConstituentWord.restrictToSupport`,
  `Papers.«arxiv-2610.08385».ConstituentWord.restrictToSupport_factors_length`,
  `Papers.«arxiv-2610.08385».ConstituentWord.restrictToSupport_val`,
  `Papers.«arxiv-2610.08385».ConstituentWord.restrictToSupport_resourceVec`,
  `Papers.«arxiv-2610.08385».ConstituentWord.restrictToSupport_hasTargetType_iff`,
  `Papers.«arxiv-2610.08385».ConstituentWord.restrictToSupport_isConnected_iff`.
- `Papers.«arxiv-2610.08385».wordDefect`,
  `Papers.«arxiv-2610.08385».mul_le_card_support_of_hasTargetType`,
  `Papers.«arxiv-2610.08385».ConstituentWord.IsConnected.resourceVec_ne_zero`,
  `Papers.«arxiv-2610.08385».connected_word_defect`.
- `Papers.«arxiv-2610.08385».exists_connected_decomposition`.

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Support restriction (`L177–L178`).
  - Word defect (`\label{def:ecs}`, `L179–L182`) and connected-word defect bound
    (`\label{lemma:connected-word-defect}`, `L183–L207`).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset SimpleGraph

/-! ### 1. Support Restriction -/

section SupportRestriction

variable {J : Finset ℕ} {α : Type*} [Fintype α] [DecidableEq α]

private lemma mem_support_subtypePerm_iff {s : Finset α} {a : Perm α} (hs : a.support ⊆ s)
    (u : s) :
    u ∈ (a.subtypePerm (Perm.isInvariant_of_support_le hs)).support ↔ (u : α) ∈ a.support := by
  simp [Perm.mem_support]

private lemma card_support_subtypePerm {s : Finset α} {a : Perm α} (hs : a.support ⊆ s) :
    #(a.subtypePerm (Perm.isInvariant_of_support_le hs)).support = #a.support := by
  refine Finset.card_bij (fun u _ ↦ (u : α)) (fun u hu ↦ (mem_support_subtypePerm_iff hs u).mp hu)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hs hx⟩, ?_, rfl⟩)
  exact (mem_support_subtypePerm_iff hs ⟨x, hs hx⟩).mpr hx

private lemma isCycle_subtypePerm {s : Finset α} {a : Perm α} (hs : a.support ⊆ s)
    (ha : a.IsCycle) : (a.subtypePerm (Perm.isInvariant_of_support_le hs)).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := ha
  have hx_s : x ∈ s := hs (Perm.mem_support.mpr hx)
  refine ⟨⟨x, hx_s⟩, ?_, fun u hu ↦ ?_⟩
  · simpa [Subtype.ext_iff] using hx
  · have hu' : a u.1 ≠ u.1 := by simpa [Subtype.ext_iff] using hu
    obtain ⟨k, hk⟩ := hsame hu'
    refine ⟨k, Subtype.ext ?_⟩
    rw [Equiv.Perm.subtypePerm_apply_zpow_of_mem, hk]

private lemma ofSubtype_subtypePerm {s : Finset α} {g : Perm α} (hs : g.support ⊆ s) :
    Equiv.Perm.ofSubtype (g.subtypePerm (Perm.isInvariant_of_support_le hs)) = g := by
  ext x
  by_cases hx : x ∈ s
  · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
  · have hfix : g x = x := Perm.notMem_support.mp fun h ↦ hx (hs h)
    simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, hfix]

private lemma cycleType_subtypePerm {s : Finset α} {g : Perm α} (hs : g.support ⊆ s) :
    (g.subtypePerm (Perm.isInvariant_of_support_le hs)).cycleType = g.cycleType := by
  rw [← Equiv.Perm.cycleType_ofSubtype, ofSubtype_subtypePerm hs]

/-- Restrict a constituent word `w` to the subtype `w.support`. -/
def ConstituentWord.restrictToSupport (w : ConstituentWord J α) :
    ConstituentWord J w.support where
  factors := w.factors.attach.map fun x ↦
    x.1.subtypePerm (Perm.isInvariant_of_support_le (w.subset_support_of_mem x.2))
  isCycle := by
    intro b hb
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := List.mem_map.mp hb
    exact isCycle_subtypePerm (w.subset_support_of_mem ha) (w.isCycle a ha)
  length_mem := by
    intro b hb
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := List.mem_map.mp hb
    rw [card_support_subtypePerm (w.subset_support_of_mem ha)]
    exact w.length_mem a ha

/-- Restricting to the support preserves the number of factors. -/
@[simp]
theorem ConstituentWord.restrictToSupport_factors_length (w : ConstituentWord J α) :
    w.restrictToSupport.factors.length = w.factors.length := by
  simp [restrictToSupport]

private lemma prod_attach_subtypePerm (s : Finset α) :
    ∀ (l : List (Perm α)) (hl : ∀ a ∈ l, a.support ⊆ s),
      (l.attach.map fun x ↦
          x.1.subtypePerm (Perm.isInvariant_of_support_le (hl x.1 x.2))).prod =
        l.prod.subtypePerm (Perm.isInvariant_of_support_le (by
          intro x hx
          rw [Perm.mem_support] at hx
          by_contra hnot
          apply hx
          exact list_prod_apply_eq_self_of_forall_fixed l fun a ha ↦
            Perm.notMem_support.mp fun hxa ↦ hnot (hl a ha hxa)))
  | [], _ => by
    ext u
    simp
  | a :: ls, hl => by
    have ih := prod_attach_subtypePerm s ls (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))
    have hcomp :
        ((fun x : {y // y ∈ a :: ls} ↦
            x.1.subtypePerm (Perm.isInvariant_of_support_le (hl x.1 x.2))) ∘
          fun x : {y // y ∈ ls} ↦ ⟨x.1, List.mem_cons_of_mem a x.2⟩) =
        fun x : {y // y ∈ ls} ↦
          x.1.subtypePerm
            (Perm.isInvariant_of_support_le (hl x.1 (List.mem_cons_of_mem a x.2))) :=
      rfl
    rw [List.attach_cons, List.map_cons, List.prod_cons, List.map_map, hcomp, ih,
      Perm.subtypePerm_mul]
    simp only [List.prod_cons]

/-- The value of `w.restrictToSupport` is `w.val` restricted to `w.support`. -/
theorem ConstituentWord.restrictToSupport_val (w : ConstituentWord J α) :
    w.restrictToSupport.val =
      w.val.subtypePerm (Perm.isInvariant_of_support_le w.val_support_subset) := by
  rw [val_def, restrictToSupport]
  convert prod_attach_subtypePerm w.support w.factors (fun a ha ↦ w.subset_support_of_mem ha)
  exact val_def w

/-- Restricting to the support preserves the resource vector. -/
@[simp]
theorem ConstituentWord.restrictToSupport_resourceVec (w : ConstituentWord J α) :
    w.restrictToSupport.resourceVec = w.resourceVec := by
  ext ℓ
  simp only [resourceVec_apply, resource_def, restrictToSupport, List.countP_map]
  have h1 : ∀ (l : List (Perm α)) (hl : ∀ a ∈ l, a.support ⊆ w.support),
      l.attach.countP (fun x ↦
        #(x.1.subtypePerm (Perm.isInvariant_of_support_le (hl x.1 x.2))).support == ℓ.1) =
        l.countP (fun a ↦ #a.support == ℓ.1) := by
    intro l hl
    have hfun :
        (fun x : {a // a ∈ l} ↦
          #(x.1.subtypePerm (Perm.isInvariant_of_support_le (hl x.1 x.2))).support == ℓ.1) =
        (fun a : Perm α ↦ #a.support == ℓ.1) ∘ fun x : {a // a ∈ l} ↦ id x.1 := by
      ext x
      simp only [Function.comp_apply, id_eq]
      rw [card_support_subtypePerm (hl x.1 x.2)]
    have hmap : (l.attach.map fun x : {a // a ∈ l} ↦ id x.1) = l := by
      rw [List.attach_map_val (f := id), List.map_id]
    rw [hfun, ← List.countP_map, hmap]
  exact h1 w.factors (fun a ha ↦ w.subset_support_of_mem ha)

/-- Restricting to the support preserves the target cycle type property. -/
theorem ConstituentWord.restrictToSupport_hasTargetType_iff (w : ConstituentWord J α)
    (r s : ℕ) : w.restrictToSupport.HasTargetType r s ↔ w.HasTargetType r s := by
  rw [hasTargetType_iff, hasTargetType_iff, restrictToSupport_val,
    cycleType_subtypePerm w.val_support_subset]

/-- Restricting to the support preserves connectivity of the support graph. -/
theorem ConstituentWord.restrictToSupport_isConnected_iff (w : ConstituentWord J α) :
    w.restrictToSupport.IsConnected ↔ w.IsConnected := by
  have hall : ∀ u : w.support, u ∈ w.restrictToSupport.support := fun u ↦ by
    obtain ⟨a, ha, hu⟩ := w.mem_support_iff.mp u.2
    rw [mem_support_iff, restrictToSupport]
    refine ⟨a.subtypePerm (Perm.isInvariant_of_support_le (w.subset_support_of_mem ha)),
      List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩,
      (mem_support_subtypePerm_iff (w.subset_support_of_mem ha) u).mpr hu⟩
  let iso : w.supportGraph ≃g w.restrictToSupport.supportGraph :=
    { toFun := fun u ↦ ⟨u, hall u⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro u v
        simp only [supportGraph_adj, ne_eq, restrictToSupport, List.mem_map,
          List.mem_attach, true_and, Subtype.exists]
        have hne : (⟨u, hall u⟩ : w.restrictToSupport.support) ≠ ⟨v, hall v⟩ ↔ u ≠ v :=
          not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
        refine and_congr hne ⟨?_, ?_⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hu, hv⟩
          exact ⟨a, ha, (mem_support_subtypePerm_iff (w.subset_support_of_mem ha) u).mp hu,
            (mem_support_subtypePerm_iff (w.subset_support_of_mem ha) v).mp hv⟩
        · rintro ⟨a, ha, hu, hv⟩
          exact ⟨_, ⟨a, ha, rfl⟩,
            (mem_support_subtypePerm_iff (w.subset_support_of_mem ha) u).mpr hu,
            (mem_support_subtypePerm_iff (w.subset_support_of_mem ha) v).mpr hv⟩ }
  rw [isConnected_iff, isConnected_iff]
  exact iso.connected_iff.symm

end SupportRestriction

/-! ### 2. Word Defect and Connected-Word Defect Inequality -/

section WordDefect

variable {J : Finset ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The word defect `E(c, s) = δ(c) - (r + 1) s + 2` of a resource vector `c` and target-cycle
count `s`. -/
def wordDefect (J : Finset ℕ) (r : ℕ) (c : J → ℕ) (s : ℕ) : ℤ :=
  (delta J c : ℤ) - ((r + 1 : ℕ) * s : ℤ) + 2

/-- Unfolding lemma for `wordDefect`. -/
theorem wordDefect_def (J : Finset ℕ) (r : ℕ) (c : J → ℕ) (s : ℕ) :
    wordDefect J r c s = (delta J c : ℤ) - ((r + 1 : ℕ) * s : ℤ) + 2 :=
  by rfl

/-- If `w` has target cycle type `r ^ s`, then `r * s ≤ #w.support`. -/
theorem mul_le_card_support_of_hasTargetType {w : ConstituentWord J α} {r s : ℕ}
    (hs : w.HasTargetType r s) : r * s ≤ #w.support := by
  have h1 : #w.val.support = r * s := by
    rw [← Equiv.Perm.sum_cycleType, (w.hasTargetType_iff r s).mp hs, Multiset.sum_replicate,
      smul_eq_mul, mul_comm]
  rw [← h1]
  exact Finset.card_le_card w.val_support_subset

/-- A connected constituent word has a nonzero resource vector. -/
theorem ConstituentWord.IsConnected.resourceVec_ne_zero {w : ConstituentWord J α}
    (hconn : w.IsConnected) : w.resourceVec ≠ 0 := by
  obtain ⟨⟨x, hx⟩⟩ := (w.isConnected_iff.mp hconn).nonempty
  rw [ne_eq, w.resourceVec_eq_zero_iff, ← w.support_eq_empty_iff]
  intro h
  rw [h] at hx
  exact Finset.notMem_empty x hx

private lemma exists_swap_list_of_word (w : ConstituentWord J α) :
    ∃ L : List (Perm w.support),
      (∀ t ∈ L, t.IsSwap) ∧
      L.length = delta J w.resourceVec ∧
      L.prod = w.restrictToSupport.val ∧
      (∀ u v : w.support, w.supportGraph.Adj u v →
        ∃ g ∈ Subgroup.closure {t : Perm w.support | t ∈ L}, g u = v) := by
  let V := w.support
  have hfactor : ∀ a ∈ w.restrictToSupport.factors,
      ∃ l : List (V × V),
        l.length = #a.support - 1 ∧
        (∀ p ∈ l, p.1 ≠ p.2 ∧ p.1 ∈ a.support ∧ p.2 ∈ a.support) ∧
        (l.map fun p ↦ Equiv.swap p.1 p.2).prod = a ∧
        let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | ∃ p ∈ l, e = s(p.1, p.2)}
        ∀ u ∈ a.support, ∀ v ∈ a.support, H.Reachable u v := fun a ha ↦
    exists_swap_pairs_of_isCycle (w.restrictToSupport.isCycle a ha)
  choose fl hlen hp hprod hreach using hfactor
  let blocks : List (List (V × V)) := w.restrictToSupport.factors.attach.map fun x ↦ fl x.1 x.2
  let P : List (V × V) := blocks.flatten
  let L : List (Perm V) := P.map fun p ↦ Equiv.swap p.1 p.2
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_flatten] at hp_mem
    obtain ⟨b, hb, hpb⟩ := hp_mem
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨p.1, p.2, (hp a ha p hpb).1, rfl⟩
  · have hsum : L.length = (w.restrictToSupport.factors.map fun a ↦ #a.support - 1).sum := by
      rw [List.length_map, List.length_flatten]
      have h1 : blocks.map List.length =
          w.restrictToSupport.factors.attach.map fun x ↦ #x.1.support - 1 := by
        simp only [blocks, List.map_map]
        refine List.map_congr_left fun x _ ↦ hlen x.1 x.2
      rw [h1, List.attach_map_val (f := fun a : Perm V ↦ #a.support - 1)]
    rw [hsum, ← delta_resourceVec_eq_sum, w.restrictToSupport_resourceVec]
  · rw [ConstituentWord.val_def]
    have hmap_flat : L = (blocks.map (List.map fun p : V × V ↦ Equiv.swap p.1 p.2)).flatten := by
      dsimp only [L, P]
      rw [List.map_flatten]
    rw [hmap_flat, List.prod_flatten, List.map_map]
    have hblk : blocks.map (List.prod ∘ List.map fun p : V × V ↦ Equiv.swap p.1 p.2) =
        w.restrictToSupport.factors.attach.map fun x ↦ id x.1 := by
      simp only [blocks, List.map_map]
      refine List.map_congr_left fun x _ ↦ hprod x.1 x.2
    rw [hblk, List.attach_map_val (f := id), List.map_id]
  · intro u v hadj
    obtain ⟨hne, a, ha, hu, hv⟩ := (w.supportGraph_adj u v).mp hadj
    let aV : Perm V := a.subtypePerm (Perm.isInvariant_of_support_le (w.subset_support_of_mem ha))
    have haV : aV ∈ w.restrictToSupport.factors := by
      rw [ConstituentWord.restrictToSupport]
      exact List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩
    have huV : u ∈ aV.support :=
      (mem_support_subtypePerm_iff (w.subset_support_of_mem ha) u).mpr hu
    have hvV : v ∈ aV.support :=
      (mem_support_subtypePerm_iff (w.subset_support_of_mem ha) v).mpr hv
    obtain ⟨walk⟩ := hreach aV haV u huV v hvV
    let K := Subgroup.closure {t : Perm V | t ∈ L}
    have hstep : ∀ {x y : V},
        (SimpleGraph.fromEdgeSet {e | ∃ p ∈ fl aV haV, e = s(p.1, p.2)}).Adj x y →
        ∃ g ∈ K, g x = y := by
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      obtain ⟨⟨p, hp_mem, hp_eq⟩, _⟩ := hxy
      have hswap_eq : Equiv.swap x y = Equiv.swap p.1 p.2 := by
        rcases Sym2.eq_iff.mp hp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Equiv.swap_comm p.2 p.1
      have hmemL : Equiv.swap x y ∈ L := by
        rw [hswap_eq]
        refine List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨fl aV haV, ?_, hp_mem⟩, rfl⟩
        exact List.mem_map.mpr ⟨⟨aV, haV⟩, List.mem_attach _ _, rfl⟩
      exact ⟨Equiv.swap x y, Subgroup.subset_closure hmemL, Equiv.swap_apply_left x y⟩
    clear hne hu hv huV hvV hadj
    induction walk with
    | nil => exact ⟨1, K.one_mem, rfl⟩
    | @cons x y z hxy _ ih =>
      obtain ⟨g₁, hg₁, h1⟩ := hstep hxy
      obtain ⟨g₂, hg₂, h2⟩ := ih
      exact ⟨g₂ * g₁, K.mul_mem hg₂ hg₁, by simp [h1, h2]⟩

/-- Connected-word defect inequality: if `w` is connected with target cycle type `r ^ s`
(`2 ≤ r`) and `#w.support = r * s + f`, then `2 * f ≤ wordDefect J r w.resourceVec s` and
`0 ≤ wordDefect J r w.resourceVec s`. -/
theorem connected_word_defect {w : ConstituentWord J α} {r s f : ℕ}
    (hr : 2 ≤ r) (hconn : w.IsConnected) (hs : w.HasTargetType r s)
    (hcard : #w.support = r * s + f) :
    2 * (f : ℤ) ≤ wordDefect J r w.resourceVec s ∧ 0 ≤ wordDefect J r w.resourceVec s := by
  obtain ⟨L, hswap, hlen, hprod, hstep⟩ := exists_swap_list_of_word w
  let K := Subgroup.closure {t : Perm w.support | t ∈ L}
  have htrans : MulAction.IsPretransitive K w.support := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨walk⟩ := (w.isConnected_iff.mp hconn) u v
    induction walk with
    | nil => exact ⟨1, rfl⟩
    | @cons x y z hxy _ ih =>
      obtain ⟨g₁, hg₁, h1⟩ := hstep x y hxy
      obtain ⟨g₂, hg₂⟩ := ih
      refine ⟨g₂ * ⟨g₁, hg₁⟩, ?_⟩
      change (g₂ : Perm w.support) (g₁ x) = z
      rw [h1]
      exact hg₂
  have hineq := TauCeti.card_add_orbitCount_le_length_add_two hswap htrans
  rw [hprod, hlen, Nat.card_eq_fintype_card, Fintype.card_coe] at hineq
  have horb := orbitCount_add_permTranspositionLength w.restrictToSupport.val
  rw [Fintype.card_coe] at horb
  have hct : w.restrictToSupport.val.cycleType = Multiset.replicate s r :=
    (w.restrictToSupport.hasTargetType_iff r s).mp
      ((w.restrictToSupport_hasTargetType_iff r s).mpr hs)
  have htau : permTranspositionLength w.restrictToSupport.val = (r - 1) * s := by
    rw [permTranspositionLength_def, hct, Multiset.sum_replicate, Multiset.card_replicate,
      smul_eq_mul]
    have hmul : s * r - s = (r - 1) * s := by
      have : r * s = (r - 1) * s + s := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        ring
      rw [mul_comm s r]
      omega
    exact hmul
  have horb_val : TauCeti.orbitCount w.restrictToSupport.val = s + f := by
    have : (r - 1) * s + s = r * s := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega]
      ring
    omega
  rw [horb_val, hcard] at hineq
  have hbound : (r + 1) * s + 2 * f ≤ delta J w.resourceVec + 2 := by
    have : (r + 1) * s = r * s + s := by ring
    omega
  rw [wordDefect_def]
  have h2f : 2 * (f : ℤ) ≤ (delta J w.resourceVec : ℤ) - ((r + 1 : ℕ) * s : ℤ) + 2 := by
    omega
  exact ⟨h2f, by omega⟩

end WordDefect

/-! ### 3. Connected-Component Decomposition -/

section ConnectedDecomposition

private lemma noncommProd_eq_list_prod_of_partition {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (f : G → ι) :
    ∀ (l : List G), (∀ a ∈ l, ∀ b ∈ l, f a ≠ f b → Commute a b) →
      ∃ hcomm : ((Finset.univ : Finset ι) : Set ι).Pairwise
          (fun i j ↦ Commute ((l.filter fun a ↦ decide (f a = i)).prod)
            ((l.filter fun a ↦ decide (f a = j)).prod)),
        (Finset.univ : Finset ι).noncommProd
          (fun i ↦ (l.filter fun a ↦ decide (f a = i)).prod) hcomm = l.prod := by
  intro l hcomm_l
  have hpw : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j ↦ Commute ((l.filter fun a ↦ decide (f a = i)).prod)
        ((l.filter fun a ↦ decide (f a = j)).prod)) := by
    intro i _ j _ hij
    refine Commute.list_prod_left _ _ fun a ha ↦ ?_
    refine Commute.list_prod_right _ _ fun b hb ↦ ?_
    rw [List.mem_filter] at ha hb
    have hfa : f a = i := of_decide_eq_true ha.2
    have hfb : f b = j := of_decide_eq_true hb.2
    exact hcomm_l a ha.1 b hb.1 (by rw [hfa, hfb]; exact hij)
  refine ⟨hpw, ?_⟩
  induction l with
  | nil =>
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ by simp), one_pow, List.prod_nil]
  | cons a ls ih =>
    have hcomm_ls : ∀ x ∈ ls, ∀ y ∈ ls, f x ≠ f y → Commute x y := fun x hx y hy hne ↦
      hcomm_l x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne
    have hpw_ls : ((Finset.univ : Finset ι) : Set ι).Pairwise
        (fun i j ↦ Commute ((ls.filter fun x ↦ decide (f x = i)).prod)
          ((ls.filter fun x ↦ decide (f x = j)).prod)) := by
      intro i _ j _ hij
      refine Commute.list_prod_left _ _ fun x hx ↦ Commute.list_prod_right _ _ fun y hy ↦ ?_
      rw [List.mem_filter] at hx hy
      exact hcomm_ls x hx.1 y hy.1 (by
        rw [of_decide_eq_true hx.2, of_decide_eq_true hy.2]; exact hij)
    have hih := ih hcomm_ls hpw_ls
    set i₀ := f a
    have huniv : (Finset.univ : Finset ι) = insert i₀ (Finset.univ.erase i₀) :=
      (Finset.insert_erase (Finset.mem_univ i₀)).symm
    have hnot : i₀ ∉ Finset.univ.erase i₀ := Finset.notMem_erase i₀ _
    have hcongr : (Finset.univ.erase i₀).noncommProd
          (fun i ↦ ((a :: ls).filter fun x ↦ decide (f x = i)).prod)
          (hpw.mono (by simp)) =
        (Finset.univ.erase i₀).noncommProd
          (fun i ↦ (ls.filter fun x ↦ decide (f x = i)).prod)
          (hpw_ls.mono (by simp)) := by
      refine Finset.noncommProd_congr rfl (fun i hi ↦ ?_) _
      have hne : f a ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp [hne]
    calc
      (Finset.univ : Finset ι).noncommProd
          (fun i ↦ ((a :: ls).filter fun x ↦ decide (f x = i)).prod) hpw
        = (insert i₀ (Finset.univ.erase i₀)).noncommProd
            (fun i ↦ ((a :: ls).filter fun x ↦ decide (f x = i)).prod)
            (huniv ▸ hpw) := by
          refine Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) _
      _ = ((a :: ls).filter fun x ↦ decide (f x = i₀)).prod *
            (Finset.univ.erase i₀).noncommProd
              (fun i ↦ ((a :: ls).filter fun x ↦ decide (f x = i)).prod)
              ((huniv ▸ hpw).mono (Finset.subset_insert _ _)) :=
          Finset.noncommProd_insert_of_notMem _ _ _ _ hnot
      _ = (a * (ls.filter fun x ↦ decide (f x = i₀)).prod) *
            (Finset.univ.erase i₀).noncommProd
              (fun i ↦ (ls.filter fun x ↦ decide (f x = i)).prod)
              (hpw_ls.mono (by simp)) := by
          rw [hcongr]
          simp [i₀]
      _ = a * ((ls.filter fun x ↦ decide (f x = i₀)).prod *
            (Finset.univ.erase i₀).noncommProd
              (fun i ↦ (ls.filter fun x ↦ decide (f x = i)).prod)
              (hpw_ls.mono (by simp))) := by rw [mul_assoc]
      _ = a * (insert i₀ (Finset.univ.erase i₀)).noncommProd
            (fun i ↦ (ls.filter fun x ↦ decide (f x = i)).prod)
            (huniv ▸ hpw_ls) := by
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnot]
      _ = a * (Finset.univ : Finset ι).noncommProd
            (fun i ↦ (ls.filter fun x ↦ decide (f x = i)).prod) hpw_ls := by
          congr 1
          exact Finset.noncommProd_congr huniv.symm (fun _ _ ↦ rfl) _
      _ = (a :: ls).prod := by rw [hih, List.prod_cons]

private lemma sum_countP_filter_eq {γ ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : γ → ι) (p : γ → Bool) :
    ∀ l : List γ, ∑ i : ι, (l.filter fun a ↦ decide (f a = i)).countP p = l.countP p
  | [] => by simp
  | a :: ls => by
    have ih := sum_countP_filter_eq f p ls
    have hsplit : ∑ i : ι, ((a :: ls).filter fun x ↦ decide (f x = i)).countP p =
        (∑ i : ι, if f a = i then (if p a then 1 else 0) else 0) +
          ∑ i : ι, (ls.filter fun x ↦ decide (f x = i)).countP p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : f a = i
      · simp [h, List.countP_cons, add_comm]
      · simp [h]
    rw [hsplit, Finset.sum_ite_eq]
    simp [ih, List.countP_cons, add_comm]

/-- Every constituent word `w` of target cycle type `r ^ s` decomposes into finitely many nonempty
connected constituent words whose resource vectors sum to `w.resourceVec` and whose target-cycle
counts sum to `s`. -/
theorem exists_connected_decomposition {J : Finset ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (w : ConstituentWord J α) {r s : ℕ} (hs : w.HasTargetType r s) :
    ∃ (k : ℕ) (deg : Fin k → ℕ) (comp : ∀ i : Fin k, ConstituentWord J (Fin (deg i)))
      (s_comp : Fin k → ℕ),
      (∀ i, (comp i).factors ≠ [] ∧ (comp i).IsConnected ∧ (comp i).HasTargetType r (s_comp i)) ∧
      (∑ i, (comp i).resourceVec = w.resourceVec) ∧
      (∑ i, s_comp i = s) := by
  classical
  by_cases hw : w.factors = []
  · have hval : w.val = 1 := by rw [ConstituentWord.val_def, hw, List.prod_nil]
    have hs0 : s = 0 := by
      have hct := (w.hasTargetType_iff r s).mp hs
      rw [hval, Equiv.Perm.cycleType_one] at hct
      have hcard := congrArg Multiset.card hct
      simpa using hcard.symm
    have hres0 : w.resourceVec = 0 := w.resourceVec_eq_zero_iff.mpr hw
    exact ⟨0, Fin.elim0, fun i ↦ i.elim0, Fin.elim0, fun i ↦ i.elim0,
      by simp [hres0], by simp [hs0]⟩
  · let G := w.supportGraph
    let CC := G.ConnectedComponent
    have hfinCC : Finite CC := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
    let _ : Fintype CC := Fintype.ofFinite CC
    have hsupp_ne : w.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt w.support_eq_empty_iff.mp hw)
    obtain ⟨x₀, hx₀⟩ := hsupp_ne
    let C₀ : CC := G.connectedComponentMk ⟨x₀, hx₀⟩
    have hfactor_comp : ∀ a ∈ w.factors, ∃ C : CC,
        ∀ u : w.support, (u : α) ∈ a.support → G.connectedComponentMk u = C := by
      intro a ha
      obtain ⟨x, hx, _⟩ := w.isCycle a ha
      have hx_supp : x ∈ a.support := Perm.mem_support.mpr hx
      let u₀ : w.support := ⟨x, w.subset_support_of_mem ha hx_supp⟩
      refine ⟨G.connectedComponentMk u₀, fun u hu ↦ ?_⟩
      by_cases heq : u = u₀
      · subst heq; rfl
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((w.supportGraph_adj u u₀).mpr ⟨heq, a, ha, hu, hx_supp⟩)
    let compOf : Perm α → CC := fun a ↦
      if ha : a ∈ w.factors then (hfactor_comp a ha).choose else C₀
    have hcompOf_spec : ∀ {a : Perm α} (ha : a ∈ w.factors) (u : w.support),
        (u : α) ∈ a.support → G.connectedComponentMk u = compOf a := by
      intro a ha u hu
      have hdef : compOf a = (hfactor_comp a ha).choose := dite_eq_left ha
      rw [hdef]
      exact (hfactor_comp a ha).choose_spec u hu
    let wC : CC → ConstituentWord J α := fun C ↦
      { factors := w.factors.filter fun a ↦ decide (compOf a = C)
        isCycle := fun a ha ↦ w.isCycle a (List.mem_filter.mp ha).1
        length_mem := fun a ha ↦ w.length_mem a (List.mem_filter.mp ha).1 }
    have hwC_ne : ∀ C : CC, (wC C).factors ≠ [] := by
      intro C
      obtain ⟨u, hu⟩ := Quot.exists_rep C
      obtain ⟨a, ha, hua⟩ := w.mem_support_iff.mp u.2
      have hmem : a ∈ (wC C).factors :=
        List.mem_filter.mpr ⟨ha, decide_eq_true ((hcompOf_spec ha u hua).symm.trans hu)⟩
      exact List.ne_nil_of_mem hmem
    have hwC_mem_support : ∀ (C : CC) (x : α),
        x ∈ (wC C).support ↔ ∃ hx : x ∈ w.support, G.connectedComponentMk ⟨x, hx⟩ = C := by
      intro C x
      rw [ConstituentWord.mem_support_iff]
      constructor
      · rintro ⟨a, ha, hxa⟩
        rw [List.mem_filter] at ha
        have hx : x ∈ w.support := w.subset_support_of_mem ha.1 hxa
        exact ⟨hx, (hcompOf_spec ha.1 ⟨x, hx⟩ hxa).trans (of_decide_eq_true ha.2)⟩
      · rintro ⟨hx, hCx⟩
        obtain ⟨a, ha, hxa⟩ := w.mem_support_iff.mp hx
        refine ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true ?_⟩, hxa⟩
        exact (hcompOf_spec ha ⟨x, hx⟩ hxa).symm.trans hCx
    have hwC_conn : ∀ C : CC, (wC C).IsConnected := by
      intro C
      rw [ConstituentWord.isConnected_iff]
      obtain ⟨u₀, hu₀⟩ := Quot.exists_rep C
      have hu₀_mem : (u₀ : α) ∈ (wC C).support := (hwC_mem_support C u₀.1).mpr ⟨u₀.2, hu₀⟩
      have hne_supp : Nonempty (wC C).support := ⟨⟨u₀.1, hu₀_mem⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨hxw, hCx⟩ := (hwC_mem_support C x.1).mp x.2
      obtain ⟨hyw, hCy⟩ := (hwC_mem_support C y.1).mp y.2
      have hreach : G.Reachable ⟨x.1, hxw⟩ ⟨y.1, hyw⟩ :=
        SimpleGraph.ConnectedComponent.exact (hCx.trans hCy.symm)
      obtain ⟨walk⟩ := hreach
      suffices ∀ {u v : w.support} (p : G.Walk u v)
          (hu : G.connectedComponentMk u = C) (hv : G.connectedComponentMk v = C),
          (wC C).supportGraph.Reachable
            ⟨u.1, (hwC_mem_support C u.1).mpr ⟨u.2, hu⟩⟩
            ⟨v.1, (hwC_mem_support C v.1).mpr ⟨v.2, hv⟩⟩ by
        exact this walk hCx hCy
      intro u v p hu hv
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p₁ p₂ p₃ hadj _ ih =>
        have hp₂ : G.connectedComponentMk p₂ = C :=
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hu
        obtain ⟨hne, a, ha, ha₁, ha₂⟩ := (w.supportGraph_adj p₁ p₂).mp hadj
        have haC : a ∈ (wC C).factors :=
          List.mem_filter.mpr ⟨ha, decide_eq_true ((hcompOf_spec ha p₁ ha₁).symm.trans hu)⟩
        have hadjC : (wC C).supportGraph.Adj
            ⟨p₁.1, (hwC_mem_support C p₁.1).mpr ⟨p₁.2, hu⟩⟩
            ⟨p₂.1, (hwC_mem_support C p₂.1).mpr ⟨p₂.2, hp₂⟩⟩ := by
          rw [ConstituentWord.supportGraph_adj]
          exact ⟨fun h ↦ hne (Subtype.ext (by simpa using congrArg Subtype.val h)),
            a, haC, ha₁, ha₂⟩
        exact hadjC.reachable.trans (ih hp₂ hv)
    have hwC_disj : ∀ C₁ C₂ : CC, C₁ ≠ C₂ → Equiv.Perm.Disjoint (wC C₁).val (wC C₂).val := by
      intro C₁ C₂ hne
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (hwC_mem_support C₁ x).mp ((wC C₁).val_support_subset hx₁)
      have h2 := (hwC_mem_support C₂ x).mp ((wC C₂).val_support_subset hx₂)
      obtain ⟨hxw, hC₁⟩ := h1
      obtain ⟨_, hC₂⟩ := h2
      exact hne (hC₁.symm.trans hC₂)
    have hcomm_factors : ∀ a ∈ w.factors, ∀ b ∈ w.factors, compOf a ≠ compOf b → Commute a b := by
      intro a ha b hb hne
      refine Equiv.Perm.Disjoint.commute ?_
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hxa hxb
      have hxw : x ∈ w.support := w.subset_support_of_mem ha hxa
      exact hne ((hcompOf_spec ha ⟨x, hxw⟩ hxa).symm.trans (hcompOf_spec hb ⟨x, hxw⟩ hxb))
    obtain ⟨_, hprod_eq⟩ :=
      noncommProd_eq_list_prod_of_partition compOf w.factors hcomm_factors
    have hct_sum : ∑ C : CC, (wC C).val.cycleType = Multiset.replicate s r := by
      have hpw_disj : ((Finset.univ : Finset CC) : Set CC).Pairwise
          fun C₁ C₂ ↦ Equiv.Perm.Disjoint (wC C₁).val (wC C₂).val :=
        fun C₁ _ C₂ _ hne ↦ hwC_disj C₁ C₂ hne
      have h1 := Equiv.Perm.Disjoint.cycleType_noncommProd (k := fun C ↦ (wC C).val) hpw_disj
      have h2 : (Finset.univ : Finset CC).noncommProd (fun C ↦ (wC C).val)
            (hpw_disj.imp fun _ _ h ↦ h.commute) = w.val := by
        simpa only [ConstituentWord.val_def] using hprod_eq
      rw [← h1, h2]
      exact (w.hasTargetType_iff r s).mp hs
    let sC : CC → ℕ := fun C ↦ (wC C).val.cycleType.card
    have hwC_target : ∀ C : CC, (wC C).HasTargetType r (sC C) := by
      intro C
      rw [ConstituentWord.hasTargetType_iff, Multiset.eq_replicate]
      refine ⟨rfl, fun m hm ↦ ?_⟩
      have hle : (wC C).val.cycleType ≤ ∑ D : CC, (wC D).val.cycleType := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C)]
        exact Multiset.le_add_right _ _
      have hmem_rep : m ∈ Multiset.replicate s r := by
        rw [← hct_sum]
        exact Multiset.mem_of_le hle hm
      exact (Multiset.mem_replicate.mp hmem_rep).2
    have hsC_sum : ∑ C : CC, sC C = s := by
      have hcard : Multiset.cardHom (∑ C : CC, (wC C).val.cycleType) =
          Multiset.cardHom (Multiset.replicate s r) := congrArg Multiset.cardHom hct_sum
      simpa [sC] using hcard
    have hres_sum : ∑ C : CC, (wC C).resourceVec = w.resourceVec := by
      ext ℓ
      simp only [Finset.sum_apply, ConstituentWord.resourceVec_apply,
        ConstituentWord.resource_def]
      exact sum_countP_filter_eq compOf (fun a ↦ #a.support == ℓ.1) w.factors
    let k := Fintype.card CC
    let eCC : CC ≃ Fin k := Fintype.equivFin CC
    let deg : Fin k → ℕ := fun i ↦ Fintype.card (wC (eCC.symm i)).support
    let comp : ∀ i : Fin k, ConstituentWord J (Fin (deg i)) := fun i ↦
      (wC (eCC.symm i)).restrictToSupport.relabel (Fintype.equivFin (wC (eCC.symm i)).support)
    let s_comp : Fin k → ℕ := fun i ↦ sC (eCC.symm i)
    refine ⟨k, deg, comp, s_comp, ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_, ?_⟩
      · intro hemp
        have hlen : (comp i).factors.length = 0 := by rw [hemp]; rfl
        rw [ConstituentWord.relabel_factors_length,
          ConstituentWord.restrictToSupport_factors_length] at hlen
        exact hwC_ne (eCC.symm i) (List.eq_nil_of_length_eq_zero hlen)
      · rw [ConstituentWord.relabel_isConnected_iff,
          ConstituentWord.restrictToSupport_isConnected_iff]
        exact hwC_conn (eCC.symm i)
      · rw [ConstituentWord.relabel_hasTargetType_iff,
          ConstituentWord.restrictToSupport_hasTargetType_iff]
        exact hwC_target (eCC.symm i)
    · have hsum_eq : ∑ i : Fin k, (comp i).resourceVec =
          ∑ i : Fin k, (wC (eCC.symm i)).resourceVec :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [ConstituentWord.relabel_resourceVec, ConstituentWord.restrictToSupport_resourceVec]
      rw [hsum_eq, Equiv.sum_comp eCC.symm (fun C ↦ (wC C).resourceVec), hres_sum]
    · exact (Equiv.sum_comp eCC.symm sC).trans hsC_sum

end ConnectedDecomposition

end Papers.arxiv_2610_08385
