module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26599.CanonicalRoutes

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multigraph Path Decomposition and Switching Inequality

This module proves the near-perfect matching switching inequality
$\lambda(x, a) Z_{ua} Z_{xz} \le 2 Z_{uz} Z_\emptyset$ for $u \neq x$, $a \neq z$, and
nonnegative activities $\lambda$, via an explicit injective multigraph path-switching map
$\mathcal{N}(u, a) \times \mathcal{N}(x, z) \to \mathcal{N}(u, z) \times \mathcal{P}$ under
standard Lean axioms.

## Main declarations

* `switchingMap`: injective map resolving the unique $u$--$z$ alternating path in the three-colored
  multigraph $M_1 \uplus M_2 \uplus \{(x, a)\}$ for $M_1 \in \mathcal{N}(u, a)$ and
  $M_2 \in \mathcal{N}(x, z)$ when $u \neq x$ and $a \neq z$.
* `switchingMap_val_add`, `matchingWeight_switchingMap`: multiset conservation
  $N_1 \uplus N_2 = M_1 \uplus M_2 \uplus \{(x, a)\}$ and multiplicative activity conservation.
* `switchingMap_injective`: injectivity of `switchingMap`, reconstructing the colored walk and
  off-path matchings from $(N_1, N_2)$.
* `bsvv_switching_inequality`: partition-function inequality
  $\lambda(x, a) Z_{ua} Z_{xz} \le 2 Z_{uz} Z_\emptyset$.

## Source correspondence

* `arXiv:2608.26599v1` (`main.tex`):
  * Switching inequality (, lines 1287–1292, citing
    Bezáková–Štefankovič–Vazirani–Vigoda 2008, Lemma 6.2(2))

## Formalization Notes

None.
-/

public section

open Finset Equiv

namespace Papers.arxiv_2608_26599

/-! ### Three-Colored Switching Multigraph and Walk -/

private abbrev ColoredEdge (n : ℕ) := (Fin n × Fin n) × Fin 3

private def switchGraph {n : ℕ} {u x a z : Fin n}
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) : Finset (ColoredEdge n) :=
  M₁.1.image (fun e ↦ (e, (0 : Fin 3))) ∪ M₂.1.image (fun e ↦ (e, (1 : Fin 3))) ∪
    {((x, a), (2 : Fin 3))}

private theorem mem_switchGraph_iff {n : ℕ} {u x a z : Fin n}
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    (e : Fin n × Fin n) (c : Fin 3) :
    (e, c) ∈ switchGraph M₁ M₂ ↔
      (c = 0 ∧ e ∈ M₁.1) ∨ (c = 1 ∧ e ∈ M₂.1) ∨ (c = 2 ∧ e = (x, a)) := by
  simp only [switchGraph, mem_union, mem_image, mem_singleton, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ((⟨e', he', rfl, hc⟩ | ⟨e', he', rfl, hc⟩) | ⟨he, hc⟩)
    · exact Or.inl ⟨hc.symm, he'⟩
    · exact Or.inr (Or.inl ⟨hc.symm, he'⟩)
    · exact Or.inr (Or.inr ⟨hc, he⟩)
  · rintro (⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨e, he, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨e, he, rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩

private def ceInc {n : ℕ} : Fin n ⊕ Fin n → ColoredEdge n → Prop
  | Sum.inl v, ce => ce.1.1 = v
  | Sum.inr w, ce => ce.1.2 = w

private instance instDecidablePredCeInc {n : ℕ} (q : Fin n ⊕ Fin n) :
    DecidablePred (@ceInc n q) := fun ce ↦ match q with
  | Sum.inl v => inferInstanceAs (Decidable (ce.1.1 = v))
  | Sum.inr w => inferInstanceAs (Decidable (ce.1.2 = w))

private def incEdges {n : ℕ} (E : Finset (ColoredEdge n)) (q : Fin n ⊕ Fin n) :
    Finset (ColoredEdge n) := E.filter (ceInc q)

private def ceOther {n : ℕ} (ce : ColoredEdge n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl _ => Sum.inr ce.1.2
  | Sum.inr _ => Sum.inl ce.1.1

private theorem ceOther_ne {n : ℕ} (ce : ColoredEdge n) (q : Fin n ⊕ Fin n) :
    ceOther ce q ≠ q := by cases q <;> simp [ceOther]

private theorem ceInc_ceOther {n : ℕ} {ce : ColoredEdge n} {q : Fin n ⊕ Fin n}
    (h : ceInc q ce) : ceInc (ceOther ce q) ce := by cases q <;> simp_all [ceInc, ceOther]

private theorem ceOther_ceOther {n : ℕ} {ce : ColoredEdge n} {q : Fin n ⊕ Fin n}
    (h : ceInc q ce) : ceOther ce (ceOther ce q) = q := by cases q <;> simp_all [ceInc, ceOther]

private theorem incEdges_inl_u {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    incEdges (switchGraph M₁ M₂) (Sum.inl u) = {((u, M₂.partnerLeft hux), 1)} := by
  ext ⟨⟨v, w⟩, c⟩
  simp only [incEdges, mem_filter, mem_switchGraph_iff, ceInc, mem_singleton, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, rfl, rfl⟩), rfl⟩
    · exact absurd rfl (M₁.avoids_holes hm).1
    · exact ⟨⟨rfl, (M₂.partnerLeft_eq_of_mem hm).symm⟩, rfl⟩
    · exact absurd rfl hux.symm
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨Or.inr (Or.inl ⟨rfl, M₂.partnerLeft_mem hux⟩), rfl⟩

private theorem incEdges_inr_z {n : ℕ} {u x a z : Fin n} (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    incEdges (switchGraph M₁ M₂) (Sum.inr z) = {((M₁.partnerRight haz.symm, z), 0)} := by
  ext ⟨⟨v, w⟩, c⟩
  simp only [incEdges, mem_filter, mem_switchGraph_iff, ceInc, mem_singleton, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, rfl, rfl⟩), rfl⟩
    · exact ⟨⟨(M₁.partnerRight_eq_of_mem hm).symm, rfl⟩, rfl⟩
    · exact absurd rfl (M₂.avoids_holes hm).2
    · exact absurd rfl haz
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨Or.inl ⟨rfl, M₁.partnerRight_mem haz.symm⟩, rfl⟩

private theorem incEdges_inl_x {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    incEdges (switchGraph M₁ M₂) (Sum.inl x) =
      {((x, M₁.partnerLeft hux.symm), 0), ((x, a), 2)} := by
  ext ⟨⟨v', w'⟩, c⟩
  simp only [incEdges, mem_filter, mem_switchGraph_iff, ceInc, mem_insert, mem_singleton,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hx, ha⟩), rfl⟩
    · exact Or.inl ⟨⟨rfl, (M₁.partnerLeft_eq_of_mem hm).symm⟩, rfl⟩
    · exact absurd rfl (M₂.avoids_holes hm).1
    · exact Or.inr ⟨⟨hx, ha⟩, rfl⟩
  · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, M₁.partnerLeft_mem hux.symm⟩, rfl⟩
    · exact ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), rfl⟩

private theorem incEdges_inr_a {n : ℕ} {u x a z : Fin n} (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    incEdges (switchGraph M₁ M₂) (Sum.inr a) =
      {((M₂.partnerRight haz, a), 1), ((x, a), 2)} := by
  ext ⟨⟨v', w'⟩, c⟩
  simp only [incEdges, mem_filter, mem_switchGraph_iff, ceInc, mem_insert, mem_singleton,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hx, ha⟩), rfl⟩
    · exact absurd rfl (M₁.avoids_holes hm).2
    · exact Or.inl ⟨⟨(M₂.partnerRight_eq_of_mem hm).symm, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨hx, ha⟩, rfl⟩
  · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨Or.inr (Or.inl ⟨rfl, M₂.partnerRight_mem haz⟩), rfl⟩
    · exact ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), rfl⟩

private theorem incEdges_inl_other_card {n : ℕ} {u x a z v : Fin n} (hvu : v ≠ u)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    (incEdges (switchGraph M₁ M₂) (Sum.inl v)).card = 2 := by
  by_cases hvx : v = x
  · subst hvx; rw [incEdges_inl_x hvu.symm M₁ M₂, card_pair (by simp)]
  · have heq : incEdges (switchGraph M₁ M₂) (Sum.inl v) =
        {((v, M₁.partnerLeft hvu), 0), ((v, M₂.partnerLeft hvx), 1)} := by
      ext ⟨⟨v', w'⟩, c⟩
      simp only [incEdges, mem_filter, mem_switchGraph_iff, ceInc, mem_insert, mem_singleton,
        Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨(⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hx, _⟩), rfl⟩
        · exact Or.inl ⟨⟨rfl, (M₁.partnerLeft_eq_of_mem hm).symm⟩, rfl⟩
        · exact Or.inr ⟨⟨rfl, (M₂.partnerLeft_eq_of_mem hm).symm⟩, rfl⟩
        · exact absurd hx hvx
      · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, M₁.partnerLeft_mem hvu⟩, rfl⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, M₂.partnerLeft_mem hvx⟩), rfl⟩
    rw [heq, card_pair (by simp)]

private theorem incEdges_inr_other_card {n : ℕ} {u x a z w : Fin n} (hwz : w ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    (incEdges (switchGraph M₁ M₂) (Sum.inr w)).card = 2 := by
  by_cases hwa : w = a
  · subst hwa; rw [incEdges_inr_a hwz M₁ M₂, card_pair (by simp)]
  · have heq : incEdges (switchGraph M₁ M₂) (Sum.inr w) =
        {((M₁.partnerRight hwa, w), 0), ((M₂.partnerRight hwz, w), 1)} := by
      ext ⟨⟨v', w'⟩, c⟩
      simp only [incEdges, mem_filter, mem_switchGraph_iff, ceInc, mem_insert, mem_singleton,
        Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨(⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, _, ha⟩), rfl⟩
        · exact Or.inl ⟨⟨(M₁.partnerRight_eq_of_mem hm).symm, rfl⟩, rfl⟩
        · exact Or.inr ⟨⟨(M₂.partnerRight_eq_of_mem hm).symm, rfl⟩, rfl⟩
        · exact absurd ha hwa
      · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, M₁.partnerRight_mem hwa⟩, rfl⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, M₂.partnerRight_mem hwz⟩), rfl⟩
    rw [heq, card_pair (by simp)]

private noncomputable def switchWalk {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    ℕ → (Fin n ⊕ Fin n) × ColoredEdge n
  | 0 => (Sum.inl u, ((u, M₂.partnerLeft hux), 1))
  | m + 1 =>
    let st := switchWalk hux M₁ M₂ m
    let q' := ceOther st.2 st.1
    if q' = Sum.inr z then (q', st.2)
    else if hne : ((incEdges (switchGraph M₁ M₂) q').erase st.2).Nonempty then (q', hne.choose)
    else (q', st.2)

private noncomputable def swV {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) (m : ℕ) : Fin n ⊕ Fin n :=
  (switchWalk hux M₁ M₂ m).1

private noncomputable def swE {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) (m : ℕ) : ColoredEdge n :=
  (switchWalk hux M₁ M₂ m).2

private theorem swV_succ {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) (m : ℕ) :
    swV hux M₁ M₂ (m + 1) = ceOther (swE hux M₁ M₂ m) (swV hux M₁ M₂ m) := by
  dsimp only [swV, swE, switchWalk]; split_ifs <;> rfl

private theorem swE_succ_mem_erase {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) {m : ℕ}
    (hz : swV hux M₁ M₂ (m + 1) ≠ Sum.inr z)
    (hne : ((incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (m + 1))).erase
      (swE hux M₁ M₂ m)).Nonempty) :
    swE hux M₁ M₂ (m + 1) ∈
      (incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (m + 1))).erase (swE hux M₁ M₂ m) := by
  rw [swV_succ] at hz hne ⊢; dsimp only [swE, swV, switchWalk] at hz hne ⊢
  simp only [hz, ↓reduceIte, hne, ↓reduceDIte]; exact hne.choose_spec

private theorem switchWalk_props {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    ∀ m : ℕ, (∀ j < m, swV hux M₁ M₂ (j + 1) ≠ Sum.inr z) →
      (∀ j ≤ m, swE hux M₁ M₂ j ∈ switchGraph M₁ M₂ ∧
        ceInc (swV hux M₁ M₂ j) (swE hux M₁ M₂ j) ∧
        ceInc (swV hux M₁ M₂ (j + 1)) (swE hux M₁ M₂ j)) ∧
      (∀ j < m, swV hux M₁ M₂ (j + 1) ≠ Sum.inl u ∧
        incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (j + 1)) =
          {swE hux M₁ M₂ j, swE hux M₁ M₂ (j + 1)} ∧
        swE hux M₁ M₂ (j + 1) ≠ swE hux M₁ M₂ j) ∧
      (∀ i ≤ m + 1, ∀ j ≤ m + 1, swV hux M₁ M₂ i = swV hux M₁ M₂ j → i = j)
  | 0, _ => by
    have hE0 : swE hux M₁ M₂ 0 ∈ switchGraph M₁ M₂ :=
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (M₂.partnerLeft_mem hux)))
    have hI0 : ceInc (swV hux M₁ M₂ 0) (swE hux M₁ M₂ 0) := rfl
    refine ⟨fun j hj ↦ ?_, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun i hi j hj heq ↦ ?_⟩
    · cases Nat.le_zero.mp hj; rw [swV_succ]; exact ⟨hE0, hI0, ceInc_ceOther hI0⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · rfl
      · exact absurd heq.symm (by rw [swV_succ]; exact ceOther_ne _ _)
      · exact absurd heq (by rw [swV_succ]; exact ceOther_ne _ _)
      · rfl
  | m + 1, hprev => by
    obtain ⟨hE_m, hdeg_m, hinj_m⟩ :=
      switchWalk_props hux M₁ M₂ m fun r hr ↦ hprev r (Nat.lt_succ_of_lt hr)
    have hm_ne_z : swV hux M₁ M₂ (m + 1) ≠ Sum.inr z := hprev m (Nat.lt_succ_self m)
    have hm_ne_u : swV hux M₁ M₂ (m + 1) ≠ Sum.inl u := fun hu ↦ by
      have := hinj_m (m + 1) le_rfl 0 (Nat.zero_le _) hu; omega
    have hcard2 : (incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (m + 1))).card = 2 := by
      cases hq : swV hux M₁ M₂ (m + 1) with
      | inl v => exact incEdges_inl_other_card (fun h ↦ hm_ne_u (hq ▸ congrArg Sum.inl h)) M₁ M₂
      | inr w => exact incEdges_inr_other_card (fun h ↦ hm_ne_z (hq ▸ congrArg Sum.inr h)) M₁ M₂
    have hmem_inc : swE hux M₁ M₂ m ∈ incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (m + 1)) :=
      mem_filter.mpr ⟨(hE_m m le_rfl).1, (hE_m m le_rfl).2.2⟩
    have herase_card : ((incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (m + 1))).erase
        (swE hux M₁ M₂ m)).card = 1 := by rw [card_erase_of_mem hmem_inc, hcard2]
    have hEm1_spec := swE_succ_mem_erase hux M₁ M₂ hm_ne_z (Finset.card_pos.mp (by omega))
    obtain ⟨hEm1_ne, hEm1_inc⟩ := mem_erase.mp hEm1_spec
    have hinc_pair : incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (m + 1)) =
        {swE hux M₁ M₂ m, swE hux M₁ M₂ (m + 1)} := by
      apply Finset.eq_of_subset_of_card_le _ (by rw [card_pair hEm1_ne.symm, hcard2])
      intro ce hce
      by_cases hceq : ce = swE hux M₁ M₂ m
      · exact mem_insert.mpr (Or.inl hceq)
      · rcases Finset.card_eq_one.mp herase_card with ⟨e₀, he₀⟩
        have hce' : ce ∈ ({e₀} : Finset _) := he₀ ▸ mem_erase.mpr ⟨hceq, hce⟩
        have hsp' : swE hux M₁ M₂ (m + 1) ∈ ({e₀} : Finset _) := he₀ ▸ hEm1_spec
        rw [mem_singleton] at hce' hsp'
        exact mem_insert_of_mem (mem_singleton.mpr (hce'.trans hsp'.symm))
    have hE_m1 : ∀ j ≤ m + 1, swE hux M₁ M₂ j ∈ switchGraph M₁ M₂ ∧
        ceInc (swV hux M₁ M₂ j) (swE hux M₁ M₂ j) ∧
        ceInc (swV hux M₁ M₂ (j + 1)) (swE hux M₁ M₂ j) := fun j hj ↦ by
      rcases Nat.of_le_succ hj with hj_le | rfl
      · exact hE_m j hj_le
      · have hinc2 := ceInc_ceOther (mem_filter.mp hEm1_inc).2
        rw [← swV_succ hux M₁ M₂ (m + 1)] at hinc2
        exact ⟨(mem_filter.mp hEm1_inc).1, (mem_filter.mp hEm1_inc).2, hinc2⟩
    have hdeg_m1 : ∀ j < m + 1, swV hux M₁ M₂ (j + 1) ≠ Sum.inl u ∧
        incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (j + 1)) =
          {swE hux M₁ M₂ j, swE hux M₁ M₂ (j + 1)} ∧
        swE hux M₁ M₂ (j + 1) ≠ swE hux M₁ M₂ j := fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · exact hdeg_m j hj_lt
      · exact ⟨hm_ne_u, hinc_pair, hEm1_ne⟩
    have hinj_last : ∀ i ≤ m + 1, swV hux M₁ M₂ i ≠ swV hux M₁ M₂ (m + 2) := by
      intro i hi_le heq
      have hEm1_in_vi : swE hux M₁ M₂ (m + 1) ∈
          incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ i) := by
        rw [heq]; exact mem_filter.mpr ⟨(hE_m1 (m + 1) le_rfl).1, (hE_m1 (m + 1) le_rfl).2.2⟩
      have hback : ceOther (swE hux M₁ M₂ (m + 1)) (swV hux M₁ M₂ (m + 2)) =
          swV hux M₁ M₂ (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, swV_succ]
        exact ceOther_ceOther (hE_m1 (m + 1) le_rfl).2.1
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · change swE hux M₁ M₂ (m + 1) ∈ incEdges (switchGraph M₁ M₂) (Sum.inl u) at hEm1_in_vi
        rw [incEdges_inl_u hux M₁ M₂, mem_singleton] at hEm1_in_vi
        change swE hux M₁ M₂ (m + 1) = swE hux M₁ M₂ 0 at hEm1_in_vi
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact hEm1_ne hEm1_in_vi
        · have hv_eq : swV hux M₁ M₂ (m + 1) = swV hux M₁ M₂ 1 := by
            rw [← hback, swV_succ hux M₁ M₂ 0, hEm1_in_vi, heq]
          have := hinj_m (m + 1) le_rfl 1 (Nat.succ_le_succ (Nat.zero_le _)) hv_eq; omega
      · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hipos) with ⟨i', rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hi_le) with hi'_lt | hi'_eq
        · rw [(hdeg_m i' hi'_lt).2.1, mem_insert, mem_singleton] at hEm1_in_vi
          rcases hEm1_in_vi with h_eq | h_eq
          · have hv_eq : swV hux M₁ M₂ (m + 1) = swV hux M₁ M₂ i' := by
              have h2 := ceOther_ceOther (hE_m i' (Nat.le_of_lt hi'_lt)).2.1
              rw [← swV_succ hux M₁ M₂ i'] at h2; rw [← hback, ← h2, h_eq, heq]
            have := hinj_m (m + 1) le_rfl i' (by omega) hv_eq; omega
          · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi'_lt) with hi'1_lt | hi'1_eq
            · have hv_eq : swV hux M₁ M₂ (m + 1) = swV hux M₁ M₂ (i' + 2) := by
                rw [← hback, show i' + 2 = (i' + 1) + 1 by omega,
                  swV_succ hux M₁ M₂ (i' + 1), h_eq, heq]
              have := hinj_m (m + 1) le_rfl (i' + 2) (by omega) hv_eq; omega
            · exact hEm1_ne (hi'1_eq ▸ h_eq)
        · rw [hi'_eq, show m + 2 = (m + 1) + 1 by omega, swV_succ hux M₁ M₂ (m + 1)] at heq
          exact ceOther_ne _ _ heq.symm
    refine ⟨hE_m1, hdeg_m1, fun i hi j hj heq ↦ ?_⟩
    rcases Nat.of_le_succ hi with hi_le | rfl <;> rcases Nat.of_le_succ hj with hj_le | rfl
    · exact hinj_m i hi_le j hj_le heq
    · exact absurd heq (hinj_last i hi_le)
    · exact absurd heq.symm (hinj_last j hj_le)
    · rfl

private theorem exists_switchWalk_z {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    ∃ L < 2 * n, swV hux M₁ M₂ (L + 1) = Sum.inr z := by
  by_contra h; push Not at h
  have hinj : Set.InjOn (swV hux M₁ M₂) ↑(Finset.range (2 * n + 1)) := by
    intro i hi j hj heq; rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact (switchWalk_props hux M₁ M₂ (2 * n) h).2.2 i (Nat.le_of_lt hi)
      j (Nat.le_of_lt hj) heq
  have hcard : ((Finset.range (2 * n + 1)).image (swV hux M₁ M₂)).card ≤
      Fintype.card (Fin n ⊕ Fin n) := card_le_univ _
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_sum,
    Fintype.card_fin] at hcard; omega

private noncomputable def switchWalkLen {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) : ℕ :=
  Nat.find (exists_switchWalk_z hux M₁ M₂)

private theorem switchWalkLen_lt {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    switchWalkLen hux M₁ M₂ < 2 * n :=
  (Nat.find_spec (exists_switchWalk_z hux M₁ M₂)).1

private theorem swV_switchWalkLen_succ {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    swV hux M₁ M₂ (switchWalkLen hux M₁ M₂ + 1) = Sum.inr z :=
  (Nat.find_spec (exists_switchWalk_z hux M₁ M₂)).2

private theorem swV_isLeft_of_even {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    ∀ m : ℕ, (Even m → ∃ v, swV hux M₁ M₂ m = Sum.inl v) ∧
      (Odd m → ∃ w, swV hux M₁ M₂ m = Sum.inr w)
  | 0 => ⟨fun _ ↦ ⟨u, rfl⟩, fun h ↦ by simp at h⟩
  | m + 1 => by
    obtain ⟨he, ho⟩ := swV_isLeft_of_even hux M₁ M₂ m
    rw [swV_succ]
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rcases ho (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h1)) with ⟨w, hw⟩
      rw [hw]; exact ⟨_, rfl⟩
    · rcases he (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h2)) with ⟨v, hv⟩
      rw [hv]; exact ⟨_, rfl⟩

private theorem switchWalkLen_even {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    Even (switchWalkLen hux M₁ M₂) := by
  have hz := swV_switchWalkLen_succ hux M₁ M₂
  rcases Nat.even_or_odd (switchWalkLen hux M₁ M₂) with he | ho
  · exact he
  · rcases (swV_isLeft_of_even hux M₁ M₂ _).1 (ho.add_odd odd_one) with ⟨v, hv⟩
    rw [hz] at hv; cases hv

private theorem switchGraph_card {n : ℕ} {u x a z : Fin n}
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    (switchGraph M₁ M₂).card = 2 * n - 1 := by
  have hd01 : Disjoint (M₁.1.image (fun e ↦ (e, (0 : Fin 3))))
      (M₂.1.image (fun e ↦ (e, (1 : Fin 3)))) := by
    rw [Finset.disjoint_left]; intro ce h1 h2
    rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, h⟩
    cases (Prod.mk.inj h).2
  have hd012 : Disjoint (M₁.1.image (fun e ↦ (e, (0 : Fin 3))) ∪
      M₂.1.image (fun e ↦ (e, (1 : Fin 3)))) {((x, a), (2 : Fin 3))} := by
    rw [Finset.disjoint_singleton_right, mem_union, not_or]
    refine ⟨?_, ?_⟩ <;>
      (intro h; rcases mem_image.mp h with ⟨_, _, h'⟩; cases (Prod.mk.inj h').2)
  rw [switchGraph, card_union_of_disjoint hd012, card_union_of_disjoint hd01,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
    M₁.card_eq, M₂.card_eq, card_singleton]
  have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; omega

private noncomputable def switchPathCE {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    Finset (ColoredEdge n) :=
  (Finset.range (switchWalkLen hux M₁ M₂ + 1)).image (swE hux M₁ M₂)

private theorem switchWalk_no_prev {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    ∀ j < switchWalkLen hux M₁ M₂, swV hux M₁ M₂ (j + 1) ≠ Sum.inr z :=
  fun _ hj h ↦ Nat.find_min (exists_switchWalk_z hux M₁ M₂) hj
    ⟨lt_trans hj (switchWalkLen_lt hux M₁ M₂), h⟩

private theorem swE_injOn {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    Set.InjOn (swE hux M₁ M₂) ↑(Finset.range (switchWalkLen hux M₁ M₂ + 1)) := by
  obtain ⟨hE, hdeg, hinj⟩ := switchWalk_props hux M₁ M₂ _ (switchWalk_no_prev hux M₁ M₂)
  intro j₁ hj₁ j₂ hj₂ heq
  have hj₁' := Nat.lt_succ_iff.mp (mem_range.mp hj₁)
  have hj₂' := Nat.lt_succ_iff.mp (mem_range.mp hj₂)
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hj₂ hj₁ heq.symm hj₂' hj₁' hgt).symm
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | rfl
  · exfalso
    have ha := (hE j₁ hj₁').2.1; have hb := (hE j₂ hj₂').2.1; rw [heq] at ha
    cases hq1 : swV hux M₁ M₂ j₁ <;> cases hq2 : swV hux M₁ M₂ j₂ <;> rw [hq1, ceInc] at ha <;>
      rw [hq2, ceInc] at hb
    · have := hinj j₁ (by omega) j₂ (by omega)
        (hq1.trans ((congrArg Sum.inl (ha.symm.trans hb)).trans hq2.symm)); omega
    · have := hinj (j₁ + 1) (by omega) j₂ (by omega)
        (by rw [swV_succ, heq, hq1, ceOther, hb, hq2]); omega
    · have := hinj (j₁ + 1) (by omega) j₂ (by omega)
        (by rw [swV_succ, heq, hq1, ceOther, hb, hq2]); omega
    · have := hinj j₁ (by omega) j₂ (by omega)
        (hq1.trans ((congrArg Sum.inr (ha.symm.trans hb)).trans hq2.symm)); omega
  · exact absurd heq.symm (hdeg j₁ (by omega)).2.2

private theorem swE_flip_color {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {m : ℕ} (hm : m < switchWalkLen hux M₁ M₂)
    (hne2 : swE hux M₁ M₂ (m + 1) ≠ ((x, a), 2)) :
    ((swE hux M₁ M₂ m).2 = 1 → (swE hux M₁ M₂ (m + 1)).2 = 0) ∧
    ((swE hux M₁ M₂ m).2 = 0 → (swE hux M₁ M₂ (m + 1)).2 = 1) := by
  obtain ⟨hE, hdeg, _⟩ := switchWalk_props hux M₁ M₂ _ (switchWalk_no_prev hux M₁ M₂)
  have hmem1 := (mem_switchGraph_iff M₁ M₂ (swE hux M₁ M₂ m).1 (swE hux M₁ M₂ m).2).mp
    (hE m (by omega)).1
  have hmem2 := (mem_switchGraph_iff M₁ M₂ (swE hux M₁ M₂ (m + 1)).1 (swE hux M₁ M₂ (m + 1)).2).mp
    (hE (m + 1) (by omega)).1
  have hne2_c : (swE hux M₁ M₂ (m + 1)).2 ≠ 2 := fun hc2 ↦ by
    rcases hmem2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he⟩
    · exact absurd (hc2.symm.trans h) (by decide)
    · exact absurd (hc2.symm.trans h) (by decide)
    · exact hne2 (Prod.ext he hc2)
  have hinc1 := (hE m (by omega)).2.2; have hinc2 := (hE (m + 1) (by omega)).2.1
  have hsame : ∀ {S : Finset (Fin n × Fin n)}, IsBipartiteMatching S →
      (swE hux M₁ M₂ m).1 ∈ S → (swE hux M₁ M₂ (m + 1)).1 ∈ S →
      (swE hux M₁ M₂ (m + 1)).2 ≠ (swE hux M₁ M₂ m).2 := fun hM h1 h2 hc ↦ by
    cases hv : swV hux M₁ M₂ (m + 1) <;> rw [hv, ceInc] at hinc1 hinc2
    · exact (hdeg m hm).2.2 (Prod.ext (hM.eq_of_fst_eq h2 h1 (hinc2.trans hinc1.symm)) hc)
    · exact (hdeg m hm).2.2 (Prod.ext (hM.eq_of_snd_eq h2 h1 (hinc2.trans hinc1.symm)) hc)
  have h0_in : ∀ {ce : ColoredEdge n}, ce ∈ switchGraph M₁ M₂ → ce.2 = 0 → ce.1 ∈ M₁.1 := by
    intro ⟨e, c⟩ h hc; subst hc
    rcases (mem_switchGraph_iff M₁ M₂ e 0).mp h with ⟨_, hm'⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact hm'
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
  have h1_in : ∀ {ce : ColoredEdge n}, ce ∈ switchGraph M₁ M₂ → ce.2 = 1 → ce.1 ∈ M₂.1 := by
    intro ⟨e, c⟩ h hc; subst hc
    rcases (mem_switchGraph_iff M₁ M₂ e 1).mp h with ⟨h', _⟩ | ⟨_, hm'⟩ | ⟨h', _⟩
    · exact absurd h' (by decide)
    · exact hm'
    · exact absurd h' (by decide)
  refine ⟨fun hm1 ↦ ?_, fun hm0 ↦ ?_⟩
  · have hne1 : (swE hux M₁ M₂ (m + 1)).2 ≠ 1 := fun hc1 ↦ hsame M₂.isMatching
      (h1_in (hE m (by omega)).1 hm1) (h1_in (hE (m + 1) (by omega)).1 hc1) (hc1.trans hm1.symm)
    exact (by intro c h1 h2; fin_cases c <;> first | rfl | contradiction :
      ∀ c : Fin 3, c ≠ 1 → c ≠ 2 → c = 0) _ hne1 hne2_c
  · have hne0 : (swE hux M₁ M₂ (m + 1)).2 ≠ 0 := fun hc0 ↦ hsame M₁.isMatching
      (h0_in (hE m (by omega)).1 hm0) (h0_in (hE (m + 1) (by omega)).1 hc0) (hc0.trans hm0.symm)
    exact (by intro c h0 h2; fin_cases c <;> first | rfl | contradiction :
      ∀ c : Fin 3, c ≠ 0 → c ≠ 2 → c = 1) _ hne0 hne2_c

private theorem swE_color_before {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    ∀ j ≤ switchWalkLen hux M₁ M₂,
      (∀ i ≤ j, swE hux M₁ M₂ i ≠ ((x, a), 2)) →
      (swE hux M₁ M₂ j).2 = if Even j then 1 else 0
  | 0, _, _ => rfl
  | m + 1, hm, hno => by
    have ih := swE_color_before hux M₁ M₂ m (Nat.le_of_succ_le hm)
      (fun i hi ↦ hno i (Nat.le_succ_of_le hi))
    have hflip := swE_flip_color hux M₁ M₂ hm (hno (m + 1) le_rfl)
    by_cases he : Even m
    · simp only [he, ↓reduceIte] at ih
      simp only [show ¬Even (m + 1) from fun h ↦ (Nat.even_add_one.mp h) he, ↓reduceIte]
      exact hflip.1 ih
    · simp only [he, ↓reduceIte] at ih; simp only [Nat.even_add_one.mpr he, ↓reduceIte]
      exact hflip.2 ih

private theorem xa_mem_switchPathCE {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    ((x, a), (2 : Fin 3)) ∈ switchPathCE hux M₁ M₂ := by
  by_contra hnot
  set L := switchWalkLen hux M₁ M₂
  obtain ⟨hE, _, _⟩ := switchWalk_props hux M₁ M₂ L (switchWalk_no_prev hux M₁ M₂)
  have hcol := swE_color_before hux M₁ M₂ L le_rfl
    (fun i hi h ↦ hnot (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), h⟩))
  have heL : Even L := switchWalkLen_even hux M₁ M₂
  simp only [heL, ↓reduceIte] at hcol
  have hmemz : swE hux M₁ M₂ L ∈ incEdges (switchGraph M₁ M₂) (Sum.inr z) := by
    rw [← swV_switchWalkLen_succ hux M₁ M₂]
    exact mem_filter.mpr ⟨(hE L le_rfl).1, (hE L le_rfl).2.2⟩
  rw [incEdges_inr_z haz M₁ M₂, mem_singleton] at hmemz; rw [hmemz] at hcol; cases hcol

private theorem swE_color_after {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {j₀ : ℕ} (hj₀ : j₀ ≤ switchWalkLen hux M₁ M₂) (hxa : swE hux M₁ M₂ j₀ = ((x, a), 2)) :
    ∀ j, j₀ < j → j ≤ switchWalkLen hux M₁ M₂ → (swE hux M₁ M₂ j).2 = if Even j then 0 else 1 := by
  set L := switchWalkLen hux M₁ M₂
  obtain ⟨_, hdeg, _⟩ := switchWalk_props hux M₁ M₂ L (switchWalk_no_prev hux M₁ M₂)
  intro j hgt hj; obtain ⟨d, rfl⟩ : ∃ d, j = j₀ + 1 + d := ⟨j - (j₀ + 1), by omega⟩
  induction d with
  | zero =>
    have hj0_lt : j₀ < L := by omega
    have hne_e : swE hux M₁ M₂ (j₀ + 1) ≠ ((x, a), 2) := hxa ▸ (hdeg j₀ hj0_lt).2.2
    have hinc : swE hux M₁ M₂ (j₀ + 1) ∈ incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ (j₀ + 1)) := by
      rw [(hdeg j₀ hj0_lt).2.1]; exact mem_insert_of_mem (mem_singleton_self _)
    by_cases he : Even j₀
    · simp only [Nat.add_zero, show ¬Even (j₀ + 1) from fun h ↦ (Nat.even_add_one.mp h) he,
        ↓reduceIte]
      rcases (swV_isLeft_of_even hux M₁ M₂ j₀).1 he with ⟨v, hv⟩
      have hv1 : swV hux M₁ M₂ (j₀ + 1) = Sum.inr a := by rw [swV_succ, hv, hxa]; rfl
      rw [hv1, incEdges_inr_a haz M₁ M₂, mem_insert, mem_singleton] at hinc
      exact hinc.elim (fun h1 ↦ by rw [h1]) (fun h2 ↦ absurd h2 hne_e)
    · simp only [Nat.add_zero, Nat.even_add_one.mpr he, ↓reduceIte]
      rcases (swV_isLeft_of_even hux M₁ M₂ j₀).2 (Nat.not_even_iff_odd.mp he) with ⟨w, hw⟩
      have hv1 : swV hux M₁ M₂ (j₀ + 1) = Sum.inl x := by rw [swV_succ, hw, hxa]; rfl
      rw [hv1, incEdges_inl_x hux M₁ M₂, mem_insert, mem_singleton] at hinc
      exact hinc.elim (fun h1 ↦ by rw [h1]) (fun h2 ↦ absurd h2 hne_e)
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    rw [show j₀ + 1 + (d + 1) = j₀ + 1 + d + 1 by omega]
    have hne_e : swE hux M₁ M₂ (j₀ + 1 + d + 1) ≠ ((x, a), 2) := fun h ↦ by
      have := swE_injOn hux M₁ M₂ (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (h.trans hxa.symm); omega
    have hflip := swE_flip_color hux M₁ M₂ (by omega) hne_e
    by_cases he : Even (j₀ + 1 + d)
    · simp only [he, ↓reduceIte] at ih'
      simp only [show ¬Even (j₀ + 1 + d + 1) from fun h ↦ (Nat.even_add_one.mp h) he, ↓reduceIte]
      exact hflip.2 ih'
    · simp only [he, ↓reduceIte] at ih'; simp only [Nat.even_add_one.mpr he, ↓reduceIte]
      exact hflip.1 ih'

/-! ### Path Switching Output, Multiset Conservation, and Injectivity -/

private noncomputable def switchOff0 {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) : Finset (Fin n × Fin n) :=
  ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = 0)).image Prod.fst

private noncomputable def switchOff1 {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) : Finset (Fin n × Fin n) :=
  ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = 1)).image Prod.fst

private noncomputable def switchPOdd {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) : Finset (Fin n × Fin n) :=
  (Finset.range (switchWalkLen hux M₁ M₂ / 2)).image (fun r ↦ (swE hux M₁ M₂ (2 * r + 1)).1)

private noncomputable def switchPEven {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) : Finset (Fin n × Fin n) :=
  (Finset.range (switchWalkLen hux M₁ M₂ / 2 + 1)).image (fun r ↦ (swE hux M₁ M₂ (2 * r)).1)

private theorem finset_count_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    Multiset.count x s.val = if x ∈ s then 1 else 0 := by
  by_cases hx : x ∈ s
  · simp [hx, Multiset.count_eq_one_of_mem s.nodup hx]
  · simp [hx]

private theorem ite_or_of_not_and (p q : Prop) [Decidable p] [Decidable q] (h : ¬(p ∧ q)) :
    (if p ∨ q then 1 else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

private theorem ite_mem_image_fst_coloredEdge {n : ℕ} (s : Finset ℕ) (f : ℕ → ColoredEdge n)
    (hinj : Set.InjOn (fun r ↦ (f r).1) ↑s) (e : Fin n × Fin n) :
    (if e ∈ s.image (fun r ↦ (f r).1) then 1 else 0) =
      (if (e, (0 : Fin 3)) ∈ s.image f then 1 else 0) +
      (if (e, (1 : Fin 3)) ∈ s.image f then 1 else 0) +
      (if (e, (2 : Fin 3)) ∈ s.image f then 1 else 0) := by
  by_cases hp : e ∈ s.image (fun r ↦ (f r).1)
  · rcases mem_image.mp hp with ⟨r, hr, rfl⟩
    have huniq : ∀ c : Fin 3, ((f r).1, c) ∈ s.image f ↔ (f r).2 = c := fun c ↦ by
      simp only [mem_image]
      refine ⟨fun ⟨r', hr', heq⟩ ↦ ?_, fun hc ↦ ⟨r, hr, Prod.ext rfl hc⟩⟩
      obtain rfl : r' = r := hinj hr' hr (by simpa using congrArg Prod.fst heq)
      simpa using congrArg Prod.snd heq
    simp only [hp, ↓reduceIte, huniq]; generalize (f r).2 = c; fin_cases c <;> simp
  · have hnp : ∀ c : Fin 3, (e, c) ∉ s.image f := fun c hc ↦ by
      rcases mem_image.mp hc with ⟨r, hr, heq⟩
      exact hp (mem_image.mpr ⟨r, hr, congrArg Prod.fst heq⟩)
    simp [hp, hnp 0, hnp 1, hnp 2]

private theorem switchWalk_not_inc_offPath {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {ce : ColoredEdge n} (hce : ce ∈ switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂)
    {j : ℕ} (hj : j ≤ switchWalkLen hux M₁ M₂ + 1) : ¬ceInc (swV hux M₁ M₂ j) ce := by
  intro hinc
  set L := switchWalkLen hux M₁ M₂
  obtain ⟨hE, hdeg, _⟩ := switchWalk_props hux M₁ M₂ L (switchWalk_no_prev hux M₁ M₂)
  obtain ⟨hceE, hceNotP⟩ := mem_sdiff.mp hce
  have hceInc : ce ∈ incEdges (switchGraph M₁ M₂) (swV hux M₁ M₂ j) := mem_filter.mpr ⟨hceE, hinc⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · change ce ∈ incEdges (switchGraph M₁ M₂) (Sum.inl u) at hceInc
    rw [incEdges_inl_u hux M₁ M₂, mem_singleton] at hceInc
    exact hceNotP (mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), hceInc.symm⟩)
  · rcases lt_or_eq_of_le hj with hj_lt | rfl
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hjpos) with ⟨j', rfl⟩
      rw [(hdeg j' (Nat.lt_of_succ_lt_succ hj_lt)).2.1, mem_insert, mem_singleton] at hceInc
      rcases hceInc with rfl | rfl
      · exact hceNotP (mem_image.mpr ⟨j', mem_range.mpr (by omega), rfl⟩)
      · exact hceNotP (mem_image.mpr ⟨j' + 1, mem_range.mpr (by omega), rfl⟩)
    · rw [swV_switchWalkLen_succ hux M₁ M₂, incEdges_inr_z haz M₁ M₂, mem_singleton] at hceInc
      have hm : swE hux M₁ M₂ L ∈ incEdges (switchGraph M₁ M₂) (Sum.inr z) := by
        rw [← swV_switchWalkLen_succ hux M₁ M₂]
        exact mem_filter.mpr ⟨(hE L le_rfl).1, (hE L le_rfl).2.2⟩
      rw [incEdges_inr_z haz M₁ M₂, mem_singleton] at hm
      exact hceNotP (mem_image.mpr ⟨L, mem_range.mpr (Nat.lt_succ_self _), hm.trans hceInc.symm⟩)

private theorem swV_even_eq_fst {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {r : ℕ} (hr : 2 * r ≤ switchWalkLen hux M₁ M₂) :
    swV hux M₁ M₂ (2 * r) = Sum.inl (swE hux M₁ M₂ (2 * r)).1.1 := by
  rcases (swV_isLeft_of_even hux M₁ M₂ (2 * r)).1 (even_two_mul r) with ⟨v, hv⟩
  have hi := ((switchWalk_props hux M₁ M₂ _ (switchWalk_no_prev hux M₁ M₂)).1 _ hr).2.1
  rw [hv, ceInc] at hi; exact hv.trans (congrArg Sum.inl hi.symm)

private theorem swV_odd_eq_snd {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {r : ℕ} (hr : 2 * r ≤ switchWalkLen hux M₁ M₂) :
    swV hux M₁ M₂ (2 * r + 1) = Sum.inr (swE hux M₁ M₂ (2 * r)).1.2 := by
  rw [swV_succ, swV_even_eq_fst hux M₁ M₂ hr]; rfl

private theorem swV_odd_eq_snd_self {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {r : ℕ} (hr : 2 * r + 1 ≤ switchWalkLen hux M₁ M₂) :
    swV hux M₁ M₂ (2 * r + 1) = Sum.inr (swE hux M₁ M₂ (2 * r + 1)).1.2 := by
  rcases (swV_isLeft_of_even hux M₁ M₂ (2 * r + 1)).2 ⟨r, rfl⟩ with ⟨w, hw⟩
  have hi := ((switchWalk_props hux M₁ M₂ _ (switchWalk_no_prev hux M₁ M₂)).1 _ hr).2.1
  rw [hw, ceInc] at hi; exact hw.trans (congrArg Sum.inr hi.symm)

private theorem swV_even_succ_eq_fst {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {r : ℕ} (hr : 2 * r + 1 ≤ switchWalkLen hux M₁ M₂) :
    swV hux M₁ M₂ (2 * r + 2) = Sum.inl (swE hux M₁ M₂ (2 * r + 1)).1.1 := by
  rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, swV_succ, swV_odd_eq_snd_self hux M₁ M₂ hr]; rfl

private theorem switchWalkLen_eq_two_mul {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    switchWalkLen hux M₁ M₂ = 2 * (switchWalkLen hux M₁ M₂ / 2) := by
  rcases switchWalkLen_even hux M₁ M₂ with ⟨r, hr⟩; omega

private theorem switchPOdd_injOn {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    Set.InjOn (fun r ↦ (swE hux M₁ M₂ (2 * r + 1)).1)
      ↑(Finset.range (switchWalkLen hux M₁ M₂ / 2)) := by
  have hL := switchWalkLen_eq_two_mul hux M₁ M₂
  obtain ⟨_, _, hinj⟩ := switchWalk_props hux M₁ M₂ _ (switchWalk_no_prev hux M₁ M₂)
  intro r₁ hr₁ r₂ hr₂ heq; dsimp only at heq
  have hr₁' := mem_range.mp hr₁; have hr₂' := mem_range.mp hr₂
  have h1 := swV_odd_eq_snd_self hux M₁ M₂ (r := r₁) (by omega)
  have h2 := swV_odd_eq_snd_self hux M₁ M₂ (r := r₂) (by omega)
  have := hinj (2 * r₁ + 1) (by omega) (2 * r₂ + 1) (by omega) (by rw [h1, h2, heq]); omega

private theorem switchPEven_injOn {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    Set.InjOn (fun r ↦ (swE hux M₁ M₂ (2 * r)).1)
      ↑(Finset.range (switchWalkLen hux M₁ M₂ / 2 + 1)) := by
  have hL := switchWalkLen_eq_two_mul hux M₁ M₂
  obtain ⟨_, _, hinj⟩ := switchWalk_props hux M₁ M₂ _ (switchWalk_no_prev hux M₁ M₂)
  intro r₁ hr₁ r₂ hr₂ heq; dsimp only at heq
  have hr₁' := Nat.lt_succ_iff.mp (mem_range.mp hr₁)
  have hr₂' := Nat.lt_succ_iff.mp (mem_range.mp hr₂)
  have h1 := swV_even_eq_fst hux M₁ M₂ (r := r₁) (by omega)
  have h2 := swV_even_eq_fst hux M₁ M₂ (r := r₂) (by omega)
  have := hinj (2 * r₁) (by omega) (2 * r₂) (by omega) (by rw [h1, h2, heq]); omega

private theorem switchOut_disjoint_off0_pOdd {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    Disjoint (switchOff0 hux M₁ M₂) (switchPOdd hux M₁ M₂) := by
  have hL := switchWalkLen_eq_two_mul hux M₁ M₂
  rw [Finset.disjoint_left]; intro e h1 h2
  rcases mem_image.mp h1 with ⟨ce, hce, rfl⟩; rcases mem_image.mp h2 with ⟨r, hr, h⟩
  have hr' := mem_range.mp hr
  have hv := swV_odd_eq_snd_self hux M₁ M₂ (r := r) (by omega)
  exact switchWalk_not_inc_offPath hux haz M₁ M₂ (mem_filter.mp hce).1
    (j := 2 * r + 1) (by omega) (by rw [hv, h, ceInc])

private theorem switchOut_disjoint_off1_pEven {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    Disjoint (switchOff1 hux M₁ M₂) (switchPEven hux M₁ M₂) := by
  have hL := switchWalkLen_eq_two_mul hux M₁ M₂
  rw [Finset.disjoint_left]; intro e h1 h2
  rcases mem_image.mp h1 with ⟨ce, hce, rfl⟩; rcases mem_image.mp h2 with ⟨r, hr, h⟩
  have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hv := swV_even_eq_fst hux M₁ M₂ (r := r) (by omega)
  exact switchWalk_not_inc_offPath hux haz M₁ M₂ (mem_filter.mp hce).1
    (j := 2 * r) (by omega) (by rw [hv, h, ceInc])

private theorem switchPathCE_subset {n : ℕ} {u x a z : Fin n} (hux : u ≠ x)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    switchPathCE hux M₁ M₂ ⊆ switchGraph M₁ M₂ := fun _ hce ↦ by
  rcases mem_image.mp hce with ⟨j, hj, rfl⟩
  exact ((switchWalk_props hux M₁ M₂ _ (switchWalk_no_prev hux M₁ M₂)).1
    j (Nat.lt_succ_iff.mp (mem_range.mp hj))).1

private theorem switchOut_matchings_and_cards {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    IsBipartiteMatching (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂) ∧
    (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).card = n - 1 ∧
    (∀ e ∈ switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂, e.1 ≠ u ∧ e.2 ≠ z) ∧
    IsBipartiteMatching (switchOff1 hux M₁ M₂ ∪ switchPEven hux M₁ M₂) ∧
    (switchOff1 hux M₁ M₂ ∪ switchPEven hux M₁ M₂).card = n := by
  set L := switchWalkLen hux M₁ M₂
  set k := L / 2
  have hL : L = 2 * k := switchWalkLen_eq_two_mul hux M₁ M₂
  obtain ⟨_, _, hinj⟩ := switchWalk_props hux M₁ M₂ L (switchWalk_no_prev hux M₁ M₂)
  have hoff0_sub : switchOff0 hux M₁ M₂ ⊆ M₁.1 := fun _ he ↦ by
    rcases mem_image.mp he with ⟨⟨e', c⟩, hce, rfl⟩
    obtain ⟨hceS, hc0⟩ := mem_filter.mp hce; subst hc0
    rcases (mem_switchGraph_iff M₁ M₂ e' 0).mp (mem_sdiff.mp hceS).1 with ⟨_, hm⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hm
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hoff1_sub : switchOff1 hux M₁ M₂ ⊆ M₂.1 := fun _ he ↦ by
    rcases mem_image.mp he with ⟨⟨e', c⟩, hce, rfl⟩
    obtain ⟨hceS, hc1⟩ := mem_filter.mp hce; subst hc1
    rcases (mem_switchGraph_iff M₁ M₂ e' 1).mp (mem_sdiff.mp hceS).1 with ⟨h, _⟩ | ⟨_, hm⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact hm
    · exact absurd h (by decide)
  have hpOdd_m : IsBipartiteMatching (switchPOdd hux M₁ M₂) := by
    rw [isBipartiteMatching_def]; intro _ he₁ _ he₂
    rcases mem_image.mp he₁ with ⟨r₁, hr₁, rfl⟩; rcases mem_image.mp he₂ with ⟨r₂, hr₂, rfl⟩
    have hr₁' := mem_range.mp hr₁; have hr₂' := mem_range.mp hr₂
    refine ⟨fun hfst ↦ ?_, fun hsnd ↦ ?_⟩
    · have := hinj (2 * r₁ + 2) (by omega) (2 * r₂ + 2) (by omega)
        (by rw [swV_even_succ_eq_fst hux M₁ M₂ (by omega),
          swV_even_succ_eq_fst hux M₁ M₂ (by omega), hfst])
      exact congrArg (fun r ↦ (swE hux M₁ M₂ (2 * r + 1)).1.2) (by omega : r₁ = r₂)
    · have := hinj (2 * r₁ + 1) (by omega) (2 * r₂ + 1) (by omega)
        (by rw [swV_odd_eq_snd_self hux M₁ M₂ (by omega),
          swV_odd_eq_snd_self hux M₁ M₂ (by omega), hsnd])
      exact congrArg (fun r ↦ (swE hux M₁ M₂ (2 * r + 1)).1.1) (by omega : r₁ = r₂)
  have hpEven_m : IsBipartiteMatching (switchPEven hux M₁ M₂) := by
    rw [isBipartiteMatching_def]; intro _ he₁ _ he₂
    rcases mem_image.mp he₁ with ⟨r₁, hr₁, rfl⟩; rcases mem_image.mp he₂ with ⟨r₂, hr₂, rfl⟩
    have hr₁' := Nat.lt_succ_iff.mp (mem_range.mp hr₁)
    have hr₂' := Nat.lt_succ_iff.mp (mem_range.mp hr₂)
    refine ⟨fun hfst ↦ ?_, fun hsnd ↦ ?_⟩
    · have := hinj (2 * r₁) (by omega) (2 * r₂) (by omega)
        (by rw [swV_even_eq_fst hux M₁ M₂ (by omega), swV_even_eq_fst hux M₁ M₂ (by omega), hfst])
      exact congrArg (fun r ↦ (swE hux M₁ M₂ (2 * r)).1.2) (by omega : r₁ = r₂)
    · have := hinj (2 * r₁ + 1) (by omega) (2 * r₂ + 1) (by omega)
        (by rw [swV_odd_eq_snd hux M₁ M₂ (by omega), swV_odd_eq_snd hux M₁ M₂ (by omega), hsnd])
      exact congrArg (fun r ↦ (swE hux M₁ M₂ (2 * r)).1.1) (by omega : r₁ = r₂)
  have hN1_m : IsBipartiteMatching (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂) := by
    refine (M₁.isMatching.mono hoff0_sub).union_of_disjoint hpOdd_m ?_ ?_
    · intro _ he₁ _ he₂ hfst
      rcases mem_image.mp he₁ with ⟨ce, hce, rfl⟩; rcases mem_image.mp he₂ with ⟨r, hr, rfl⟩
      have hr' := mem_range.mp hr; have hv := swV_even_succ_eq_fst hux M₁ M₂ (r := r) (by omega)
      exact switchWalk_not_inc_offPath hux haz M₁ M₂ (mem_filter.mp hce).1
        (j := 2 * r + 2) (by omega) (by rw [hv, ceInc, hfst])
    · intro _ he₁ _ he₂ hsnd
      rcases mem_image.mp he₁ with ⟨ce, hce, rfl⟩; rcases mem_image.mp he₂ with ⟨r, hr, rfl⟩
      have hr' := mem_range.mp hr; have hv := swV_odd_eq_snd_self hux M₁ M₂ (r := r) (by omega)
      exact switchWalk_not_inc_offPath hux haz M₁ M₂ (mem_filter.mp hce).1
        (j := 2 * r + 1) (by omega) (by rw [hv, ceInc, hsnd])
  have hN2_m : IsBipartiteMatching (switchOff1 hux M₁ M₂ ∪ switchPEven hux M₁ M₂) := by
    refine (M₂.isMatching.mono hoff1_sub).union_of_disjoint hpEven_m ?_ ?_
    · intro _ he₁ _ he₂ hfst
      rcases mem_image.mp he₁ with ⟨ce, hce, rfl⟩; rcases mem_image.mp he₂ with ⟨r, hr, rfl⟩
      have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hv := swV_even_eq_fst hux M₁ M₂ (r := r) (by omega)
      exact switchWalk_not_inc_offPath hux haz M₁ M₂ (mem_filter.mp hce).1
        (j := 2 * r) (by omega) (by rw [hv, ceInc, hfst])
    · intro _ he₁ _ he₂ hsnd
      rcases mem_image.mp he₁ with ⟨ce, hce, rfl⟩; rcases mem_image.mp he₂ with ⟨r, hr, rfl⟩
      have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hv := swV_odd_eq_snd hux M₁ M₂ (r := r) (by omega)
      exact switchWalk_not_inc_offPath hux haz M₁ M₂ (mem_filter.mp hce).1
        (j := 2 * r + 1) (by omega) (by rw [hv, ceInc, hsnd])
  have hN1_avoids : ∀ e ∈ switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂, e.1 ≠ u ∧ e.2 ≠ z := by
    intro e he; rcases mem_union.mp he with he0 | heP
    · refine ⟨(M₁.avoids_holes (hoff0_sub he0)).1, fun hz ↦ ?_⟩
      rcases mem_image.mp he0 with ⟨ce, hce, rfl⟩
      exact switchWalk_not_inc_offPath hux haz M₁ M₂ (mem_filter.mp hce).1 le_rfl
        (by rw [swV_switchWalkLen_succ hux M₁ M₂, ceInc]; exact hz)
    · rcases mem_image.mp heP with ⟨r, hr, rfl⟩; have hr' := mem_range.mp hr
      refine ⟨fun hu ↦ ?_, fun hz ↦ ?_⟩
      · have hv := swV_even_succ_eq_fst hux M₁ M₂ (r := r) (by omega)
        have := hinj (2 * r + 2) (by omega) 0 (Nat.zero_le _) (by rw [hv, hu]; rfl); omega
      · have hv := swV_odd_eq_snd_self hux M₁ M₂ (r := r) (by omega)
        exact switchWalk_no_prev hux M₁ M₂ (2 * r) (by omega) (by rw [hv, hz])
  have hN1_le : (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).card ≤ n - 1 := by
    have hsub : (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).image Prod.fst ⊆
        Finset.univ.erase u := fun _ hv ↦ by
      rcases mem_image.mp hv with ⟨e, he, rfl⟩
      exact mem_erase.mpr ⟨(hN1_avoids e he).1, mem_univ _⟩
    calc (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).card
        = ((switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).image Prod.fst).card :=
          hN1_m.card_image_fst.symm
      _ ≤ (Finset.univ.erase u).card := card_le_card hsub
      _ = n - 1 := by rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  have hP_sub := switchPathCE_subset hux M₁ M₂
  have hpart_off : (switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂) =
      ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = 0)) ∪
      ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = 1)) := by
    ext ⟨e, c⟩; simp only [mem_union, mem_filter, mem_sdiff]
    refine ⟨fun ⟨hceE, hceP⟩ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases (mem_switchGraph_iff M₁ M₂ e c).mp hceE with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨⟨hceE, hceP⟩, rfl⟩
    · exact Or.inr ⟨⟨hceE, hceP⟩, rfl⟩
    · exact absurd (xa_mem_switchPathCE hux haz M₁ M₂) hceP
  have hdisj_off : Disjoint
      ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = 0))
      ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = 1)) := by
    rw [Finset.disjoint_left]; intro _ h1 h2
    have h := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; cases h
  have hoff_card : ∀ c : Fin 3,
      (((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = c)).image
        Prod.fst).card =
      ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter (fun ce ↦ ce.2 = c)).card :=
    fun _ ↦ Finset.card_image_of_injOn fun _ h1 _ h2 heq ↦
      Prod.ext heq ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have hP_card : (switchPathCE hux M₁ M₂).card = 2 * k + 1 := by
    rw [switchPathCE, Finset.card_image_of_injOn (swE_injOn hux M₁ M₂), Finset.card_range]
    change L + 1 = 2 * k + 1; omega
  have hP_le : 2 * k + 1 ≤ 2 * n - 1 := by
    have hle := card_le_card hP_sub; rw [hP_card, switchGraph_card M₁ M₂] at hle; exact hle
  have hsum_card : (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).card +
      (switchOff1 hux M₁ M₂ ∪ switchPEven hux M₁ M₂).card = 2 * n - 1 := by
    rw [card_union_of_disjoint (switchOut_disjoint_off0_pOdd hux haz M₁ M₂),
      card_union_of_disjoint (switchOut_disjoint_off1_pEven hux haz M₁ M₂),
      switchOff0, hoff_card 0, switchOff1, hoff_card 1,
      switchPOdd, Finset.card_image_of_injOn (switchPOdd_injOn hux M₁ M₂), Finset.card_range,
      switchPEven, Finset.card_image_of_injOn (switchPEven_injOn hux M₁ M₂), Finset.card_range]
    have h1 := congrArg Finset.card hpart_off
    rw [card_union_of_disjoint hdisj_off, card_sdiff_of_subset hP_sub,
      switchGraph_card M₁ M₂, hP_card] at h1
    change _ + k + (_ + (k + 1)) = 2 * n - 1; omega
  have hN1_card : (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).card = n - 1 := by
    have h2 := hN2_m.card_le; have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; omega
  exact ⟨hN1_m, hN1_card, hN1_avoids, hN2_m, by omega⟩

private theorem switchOut_val_add {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂).val +
        (switchOff1 hux M₁ M₂ ∪ switchPEven hux M₁ M₂).val =
      M₁.1.val + M₂.1.val + {(x, a)} := by
  set L := switchWalkLen hux M₁ M₂
  set k := L / 2
  have hL : L = 2 * k := switchWalkLen_eq_two_mul hux M₁ M₂
  have hP_sub := switchPathCE_subset hux M₁ M₂
  ext e
  simp only [Multiset.count_add, Multiset.count_singleton, finset_count_val, mem_union]
  have hoff_iff : ∀ c : Fin 3,
      (e ∈ ((switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂).filter
        (fun ce ↦ ce.2 = c)).image Prod.fst) ↔
        (e, c) ∈ switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂ := fun c ↦ by
    simp only [mem_image, mem_filter]
    exact ⟨fun ⟨ce, ⟨hs, hc⟩, he⟩ ↦ by cases ce; cases he; cases hc; exact hs,
      fun hs ↦ ⟨(e, c), ⟨hs, rfl⟩, rfl⟩⟩
  have h0 : (e ∈ switchOff0 hux M₁ M₂) ↔
      (e, (0 : Fin 3)) ∈ switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂ := hoff_iff 0
  have h1 : (e ∈ switchOff1 hux M₁ M₂) ↔
      (e, (1 : Fin 3)) ∈ switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂ := hoff_iff 1
  have hodd := ite_mem_image_fst_coloredEdge (Finset.range k)
    (fun r ↦ swE hux M₁ M₂ (2 * r + 1)) (switchPOdd_injOn hux M₁ M₂) e
  have heven := ite_mem_image_fst_coloredEdge (Finset.range (k + 1))
    (fun r ↦ swE hux M₁ M₂ (2 * r)) (switchPEven_injOn hux M₁ M₂) e
  change (if e ∈ switchPOdd hux M₁ M₂ then 1 else 0) = _ at hodd
  change (if e ∈ switchPEven hux M₁ M₂ then 1 else 0) = _ at heven
  have hP_split : ∀ c : Fin 3,
      (if (e, c) ∈ switchPathCE hux M₁ M₂ then 1 else 0) =
        (if (e, c) ∈ (Finset.range k).image (fun r ↦ swE hux M₁ M₂ (2 * r + 1))
          then 1 else 0) +
        (if (e, c) ∈ (Finset.range (k + 1)).image (fun r ↦ swE hux M₁ M₂ (2 * r))
          then 1 else 0) := fun c ↦ by
    have hiff : ((e, c) ∈ switchPathCE hux M₁ M₂) ↔
        ((e, c) ∈ (Finset.range k).image (fun r ↦ swE hux M₁ M₂ (2 * r + 1))) ∨
        ((e, c) ∈ (Finset.range (k + 1)).image (fun r ↦ swE hux M₁ M₂ (2 * r))) := by
      simp only [switchPathCE, mem_image, mem_range]
      refine ⟨fun ⟨j, hj, heq⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact Or.inr ⟨r, by omega, by rw [hr] at heq; ring_nf at heq ⊢; exact heq⟩
        · exact Or.inl ⟨r, by omega, by rw [hr] at heq; exact heq⟩
      · rcases h with ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
        · exact ⟨2 * r + 1, by omega, heq⟩
        · exact ⟨2 * r, by omega, heq⟩
    have hdisj : ¬(((e, c) ∈ (Finset.range k).image (fun r ↦ swE hux M₁ M₂ (2 * r + 1))) ∧
        ((e, c) ∈ (Finset.range (k + 1)).image (fun r ↦ swE hux M₁ M₂ (2 * r)))) := by
      rintro ⟨hc1, hc2⟩
      rcases mem_image.mp hc1 with ⟨r₁, hr₁, heq1⟩; rcases mem_image.mp hc2 with ⟨r₂, hr₂, heq2⟩
      have hr₁' := mem_range.mp hr₁; have hr₂' := Nat.lt_succ_iff.mp (mem_range.mp hr₂)
      have := swE_injOn hux M₁ M₂ (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (heq1.trans heq2.symm); omega
    rw [if_congr hiff rfl rfl]; exact ite_or_of_not_and _ _ hdisj
  have hG_split : ∀ c : Fin 3,
      (if (e, c) ∈ switchGraph M₁ M₂ then 1 else 0) =
        (if (e, c) ∈ switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂ then 1 else 0) +
        (if (e, c) ∈ switchPathCE hux M₁ M₂ then 1 else 0) := fun c ↦ by
    have hiff : ((e, c) ∈ switchGraph M₁ M₂) ↔
        ((e, c) ∈ switchGraph M₁ M₂ \ switchPathCE hux M₁ M₂ ∨
          (e, c) ∈ switchPathCE hux M₁ M₂) := by
      rw [mem_sdiff]
      exact ⟨fun h ↦ by by_cases hp : (e, c) ∈ switchPathCE hux M₁ M₂ <;> tauto,
        fun h ↦ h.elim And.left fun hp ↦ hP_sub hp⟩
    rw [if_congr hiff rfl rfl]; exact ite_or_of_not_and _ _ (fun h ↦ (mem_sdiff.mp h.1).2 h.2)
  have hG2 : (e = (x, a)) ↔ (e, (2 : Fin 3)) ∈ switchPathCE hux M₁ M₂ := by
    refine ⟨fun heq ↦ heq ▸ xa_mem_switchPathCE hux haz M₁ M₂, fun hp ↦ ?_⟩
    rcases (mem_switchGraph_iff M₁ M₂ e 2).mp (hP_sub hp) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact he
  rw [ite_or_of_not_and _ _ (fun h ↦
      Finset.disjoint_left.mp (switchOut_disjoint_off0_pOdd hux haz M₁ M₂) h.1 h.2),
    ite_or_of_not_and _ _ (fun h ↦
      Finset.disjoint_left.mp (switchOut_disjoint_off1_pEven hux haz M₁ M₂) h.1 h.2),
    if_congr h0 rfl rfl, if_congr h1 rfl rfl, hodd, heven,
    if_congr (by simp [mem_switchGraph_iff] : (e ∈ M₁.1) ↔
      (e, (0 : Fin 3)) ∈ switchGraph M₁ M₂) rfl rfl,
    if_congr (by simp [mem_switchGraph_iff] : (e ∈ M₂.1) ↔
      (e, (1 : Fin 3)) ∈ switchGraph M₁ M₂) rfl rfl,
    if_congr hG2 rfl rfl, hG_split 0, hG_split 1, hP_split 0, hP_split 1, hP_split 2]
  ring

/-- Path-switching map
$\mathcal{N}(u, a) \times \mathcal{N}(x, z) \to \mathcal{N}(u, z) \times \mathcal{P}$ for
$u \neq x$ and $a \neq z$, resolving the unique $u$--$z$ alternating path in the multigraph
$M_1 \uplus M_2 \uplus \{(x, a)\}$. -/
noncomputable def switchingMap {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (p : NearPerfectMatching n u a × NearPerfectMatching n x z) :
    NearPerfectMatching n u z × PerfectMatching n :=
  (⟨switchOff0 hux p.1 p.2 ∪ switchPOdd hux p.1 p.2,
      by exact (switchOut_matchings_and_cards hux haz p.1 p.2).1,
      by exact (switchOut_matchings_and_cards hux haz p.1 p.2).2.1,
      by exact (switchOut_matchings_and_cards hux haz p.1 p.2).2.2.1⟩,
   ⟨switchOff1 hux p.1 p.2 ∪ switchPEven hux p.1 p.2,
      by exact (switchOut_matchings_and_cards hux haz p.1 p.2).2.2.2.1,
      by exact (switchOut_matchings_and_cards hux haz p.1 p.2).2.2.2.2⟩)

/-- Multiset edge conservation for `switchingMap`:
$N_1 \uplus N_2 = M_1 \uplus M_2 \uplus \{(x, a)\}$. -/
theorem switchingMap_val_add {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (p : NearPerfectMatching n u a × NearPerfectMatching n x z) :
    (switchingMap hux haz p).1.1.val + (switchingMap hux haz p).2.1.val =
      p.1.1.val + p.2.1.val + {(x, a)} := by
  exact switchOut_val_add hux haz p.1 p.2

/-- Multiplicative activity conservation for `switchingMap`:
$w(N_1) w(N_2) = \lambda(x, a) w(M_1) w(M_2)$. -/
theorem matchingWeight_switchingMap {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (p : NearPerfectMatching n u a × NearPerfectMatching n x z) :
    matchingWeight lam (switchingMap hux haz p).1.1 *
        matchingWeight lam (switchingMap hux haz p).2.1 =
      lam x a * matchingWeight lam p.1.1 * matchingWeight lam p.2.1 := by
  have hxa_not1 : (x, a) ∉ p.1.1 := fun h ↦ (p.1.avoids_holes h).2 rfl
  have hval_ins : (insert (x, a) p.1.1).val + p.2.1.val =
      p.1.1.val + p.2.1.val + {(x, a)} := by
    rw [Finset.insert_val_of_notMem hxa_not1, ← Multiset.singleton_add]; ac_rfl
  rw [matchingWeight_mul_eq_of_val_add lam
    ((switchingMap_val_add hux haz p).trans hval_ins.symm),
    matchingWeight_insert lam hxa_not1, mul_assoc]

private theorem switchWalk_eq_altWalk {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z)
    (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z) :
    let res := switchingMap hux haz (M₁, M₂)
    switchWalkLen hux M₁ M₂ = 2 * altPathLen res.1 res.2 ∧
    ∀ r ≤ altPathLen res.1 res.2,
      swV hux M₁ M₂ (2 * r) = Sum.inl (altWalkLeft res.1 res.2 r) ∧
      (swE hux M₁ M₂ (2 * r)).1 = (altWalkLeft res.1 res.2 r, altWalkRight res.1 res.2 r) ∧
      swV hux M₁ M₂ (2 * r + 1) = Sum.inr (altWalkRight res.1 res.2 r) ∧
      (r < altPathLen res.1 res.2 →
        (swE hux M₁ M₂ (2 * r + 1)).1 =
          (altWalkLeft res.1 res.2 (r + 1), altWalkRight res.1 res.2 r)) := by
  dsimp only
  set N₁ := (switchingMap hux haz (M₁, M₂)).1
  set N₂ := (switchingMap hux haz (M₁, M₂)).2
  set L := switchWalkLen hux M₁ M₂
  set k := L / 2
  have hL : L = 2 * k := switchWalkLen_eq_two_mul hux M₁ M₂
  have hstep : ∀ r ≤ k,
      swV hux M₁ M₂ (2 * r) = Sum.inl (altWalkLeft N₁ N₂ r) ∧
      (swE hux M₁ M₂ (2 * r)).1 = (altWalkLeft N₁ N₂ r, altWalkRight N₁ N₂ r) ∧
      swV hux M₁ M₂ (2 * r + 1) = Sum.inr (altWalkRight N₁ N₂ r) ∧
      (r < k → (swE hux M₁ M₂ (2 * r + 1)).1 =
        (altWalkLeft N₁ N₂ (r + 1), altWalkRight N₁ N₂ r)) := by
    intro r
    have hnext : ∀ r ≤ k, swV hux M₁ M₂ (2 * r) = Sum.inl (altWalkLeft N₁ N₂ r) →
        (swE hux M₁ M₂ (2 * r)).1 = (altWalkLeft N₁ N₂ r, altWalkRight N₁ N₂ r) ∧
        swV hux M₁ M₂ (2 * r + 1) = Sum.inr (altWalkRight N₁ N₂ r) ∧
        (r < k → (swE hux M₁ M₂ (2 * r + 1)).1 =
          (altWalkLeft N₁ N₂ (r + 1), altWalkRight N₁ N₂ r)) := fun r hr hv ↦ by
      have hfst : (swE hux M₁ M₂ (2 * r)).1.1 = altWalkLeft N₁ N₂ r :=
        Sum.inl.inj ((swV_even_eq_fst hux M₁ M₂ (by omega)).symm.trans hv)
      have he2r : (swE hux M₁ M₂ (2 * r)).1 ∈ N₂.1 :=
        mem_union_right _ (mem_image.mpr ⟨r, mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩)
      have hb : altWalkRight N₁ N₂ r = (swE hux M₁ M₂ (2 * r)).1.2 := by
        rw [altWalkRight_def]
        exact (mem_iff_perfectMatchingEquivPerm_eq N₂ _ _).mp (hfst ▸ he2r)
      have hv1 : swV hux M₁ M₂ (2 * r + 1) = Sum.inr (altWalkRight N₁ N₂ r) := by
        rw [swV_odd_eq_snd hux M₁ M₂ (by omega), hb]
      refine ⟨Prod.ext hfst hb.symm, hv1, fun hrk ↦ ?_⟩
      have he1 : (swE hux M₁ M₂ (2 * r + 1)).1 ∈ N₁.1 :=
        mem_union_right _ (mem_image.mpr ⟨r, mem_range.mpr hrk, rfl⟩)
      have hsnd : (swE hux M₁ M₂ (2 * r + 1)).1.2 = altWalkRight N₁ N₂ r :=
        Sum.inr.inj ((swV_odd_eq_snd_self hux M₁ M₂ (by omega)).symm.trans hv1)
      have hne_z : altWalkRight N₁ N₂ r ≠ z := fun hz ↦
        switchWalk_no_prev hux M₁ M₂ (2 * r) (by omega) (hv1.trans (congrArg Sum.inr hz))
      rw [altWalkLeft_succ_of_ne N₁ N₂ hne_z]
      exact Prod.ext (N₁.partnerRight_eq_of_mem (hsnd ▸ he1)).symm hsnd
    induction r with
    | zero =>
      intro hr; have hv0 : swV hux M₁ M₂ 0 = Sum.inl (altWalkLeft N₁ N₂ 0) := by
        rw [altWalkLeft_zero]; rfl
      exact ⟨hv0, hnext 0 hr hv0⟩
    | succ r ih =>
      intro hr; have he2r1 := (ih (Nat.le_of_succ_le hr)).2.2.2 hr
      have hv : swV hux M₁ M₂ (2 * (r + 1)) = Sum.inl (altWalkLeft N₁ N₂ (r + 1)) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, swV_even_succ_eq_fst hux M₁ M₂ (by omega),
          (Prod.mk.inj he2r1).1]
      exact ⟨hv, hnext (r + 1) hr hv⟩
  have hk_eq : k = altPathLen N₁ N₂ := by
    have hzk : altWalkRight N₁ N₂ k = z := by
      have hz : swV hux M₁ M₂ (2 * k + 1) = Sum.inr z := hL ▸ swV_switchWalkLen_succ hux M₁ M₂
      exact (Sum.inr.inj (hz.symm.trans (hstep k le_rfl).2.2.1)).symm
    refine le_antisymm ?_ (by
      have hk_lt : k < n := by have := switchWalkLen_lt hux M₁ M₂; omega
      rw [altPathLen_def]; exact Nat.find_min' _ ⟨hk_lt, hzk⟩)
    by_contra hgt; push Not at hgt
    have hv := (hstep (altPathLen N₁ N₂) (Nat.le_of_lt hgt)).2.2.1
    rw [altWalkRight_altPathLen] at hv
    exact switchWalk_no_prev hux M₁ M₂ (2 * altPathLen N₁ N₂) (by omega) hv
  rw [hk_eq] at hL hstep; exact ⟨hL, hstep⟩

private theorem mem_switchGraph_zero_of_notMem_path {n : ℕ} {u x a z : Fin n}
    (hux : u ≠ x) (haz : a ≠ z) (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {e : Fin n × Fin n} (hp : (e, (0 : Fin 3)) ∉ switchPathCE hux M₁ M₂) :
    (e, (0 : Fin 3)) ∈ switchGraph M₁ M₂ ↔
      e ∈ (switchingMap hux haz (M₁, M₂)).1.1 \ switchPOdd hux M₁ M₂ := by
  change (e, (0 : Fin 3)) ∈ switchGraph M₁ M₂ ↔
    e ∈ (switchOff0 hux M₁ M₂ ∪ switchPOdd hux M₁ M₂) \ switchPOdd hux M₁ M₂
  rw [union_sdiff_cancel_right (switchOut_disjoint_off0_pOdd hux haz M₁ M₂), switchOff0, mem_image]
  refine ⟨fun hm ↦ ⟨(e, 0), mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm, hp⟩, rfl⟩, rfl⟩,
    fun ⟨⟨e', c⟩, hce, heq⟩ ↦ ?_⟩
  obtain ⟨hs, hc⟩ := mem_filter.mp hce; subst heq; subst hc; exact (mem_sdiff.mp hs).1

private theorem mem_switchGraph_one_of_notMem_path {n : ℕ} {u x a z : Fin n}
    (hux : u ≠ x) (haz : a ≠ z) (M₁ : NearPerfectMatching n u a) (M₂ : NearPerfectMatching n x z)
    {e : Fin n × Fin n} (hp : (e, (1 : Fin 3)) ∉ switchPathCE hux M₁ M₂) :
    (e, (1 : Fin 3)) ∈ switchGraph M₁ M₂ ↔
      e ∈ (switchingMap hux haz (M₁, M₂)).2.1 \ switchPEven hux M₁ M₂ := by
  change (e, (1 : Fin 3)) ∈ switchGraph M₁ M₂ ↔
    e ∈ (switchOff1 hux M₁ M₂ ∪ switchPEven hux M₁ M₂) \ switchPEven hux M₁ M₂
  rw [union_sdiff_cancel_right (switchOut_disjoint_off1_pEven hux haz M₁ M₂), switchOff1, mem_image]
  refine ⟨fun hm ↦ ⟨(e, 1), mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm, hp⟩, rfl⟩, rfl⟩,
    fun ⟨⟨e', c⟩, hce, heq⟩ ↦ ?_⟩
  obtain ⟨hs, hc⟩ := mem_filter.mp hce; subst heq; subst hc; exact (mem_sdiff.mp hs).1

/-- Injectivity of `switchingMap` for $u \neq x$ and $a \neq z$. -/
theorem switchingMap_injective {n : ℕ} {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z) :
    Function.Injective (switchingMap hux haz) := by
  intro ⟨M₁, M₂⟩ ⟨M₁', M₂'⟩ heq
  set N₁ := (switchingMap hux haz (M₁, M₂)).1 with hN1_def
  set N₂ := (switchingMap hux haz (M₁, M₂)).2 with hN2_def
  have hN1 : N₁ = (switchingMap hux haz (M₁', M₂')).1 := congrArg Prod.fst heq
  have hN2 : N₂ = (switchingMap hux haz (M₁', M₂')).2 := congrArg Prod.snd heq
  obtain ⟨hL1, hwalk1⟩ := switchWalk_eq_altWalk hux haz M₁ M₂
  obtain ⟨hL2, hwalk2⟩ := switchWalk_eq_altWalk hux haz M₁' M₂'
  rw [← hN1_def, ← hN2_def] at hL1 hwalk1; rw [← hN1, ← hN2] at hL2 hwalk2
  have hedge_eq : ∀ j ≤ 2 * altPathLen N₁ N₂,
      (swE hux M₁ M₂ j).1 = (swE hux M₁' M₂' j).1 := fun j hj ↦ by
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show r + r = 2 * r by omega] at hj ⊢
      exact (hwalk1 r (by omega)).2.1.trans (hwalk2 r (by omega)).2.1.symm
    · exact ((hwalk1 r (by omega)).2.2.2 (by omega)).trans
        ((hwalk2 r (by omega)).2.2.2 (by omega)).symm
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := mem_image.mp (xa_mem_switchPathCE hux haz M₁ M₂)
  have hj₀_le : j₀ ≤ 2 * altPathLen N₁ N₂ := by
    have := Nat.lt_succ_iff.mp (mem_range.mp hj₀_mem); omega
  have hj₀_eq' : swE hux M₁' M₂' j₀ = ((x, a), 2) := by
    have hmem' := ((switchWalk_props hux M₁' M₂' _ (switchWalk_no_prev hux M₁' M₂')).1
      j₀ (by omega)).1
    have hfst' : (swE hux M₁' M₂' j₀).1 = (x, a) :=
      (hedge_eq j₀ hj₀_le).symm.trans (congrArg Prod.fst hj₀_eq)
    rcases (mem_switchGraph_iff M₁' M₂' _ _).mp hmem' with ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨hc, _⟩
    · exact absurd rfl (M₁'.avoids_holes (hfst' ▸ hm)).2
    · exact absurd rfl (M₂'.avoids_holes (hfst' ▸ hm)).1
    · exact Prod.ext hfst' hc
  have hcol_eq : ∀ j ≤ 2 * altPathLen N₁ N₂,
      (swE hux M₁ M₂ j).2 = (swE hux M₁' M₂' j).2 := fun j hj ↦ by
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · have h1 := swE_color_before hux M₁ M₂ j (by omega) fun i hi h ↦ by
        have := swE_injOn hux M₁ M₂ (mem_range.mpr (by omega)) hj₀_mem (h.trans hj₀_eq.symm); omega
      have h2 := swE_color_before hux M₁' M₂' j (by omega) fun i hi h ↦ by
        have := swE_injOn hux M₁' M₂' (mem_range.mpr (by omega))
          (mem_range.mpr (by omega)) (h.trans hj₀_eq'.symm); omega
      exact h1.trans h2.symm
    · rw [hj₀_eq, hj₀_eq']
    · exact (swE_color_after hux haz M₁ M₂ (by omega) hj₀_eq j hgt (by omega)).trans
        (swE_color_after hux haz M₁' M₂' (by omega) hj₀_eq' j hgt (by omega)).symm
  have hP_eq : switchPathCE hux M₁ M₂ = switchPathCE hux M₁' M₂' := by
    simp only [switchPathCE, hL1, hL2]
    exact Finset.image_congr fun j hj ↦
      Prod.ext (hedge_eq j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
        (hcol_eq j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  have hpOdd_eq : switchPOdd hux M₁ M₂ = switchPOdd hux M₁' M₂' := by
    simp only [switchPOdd, hL1, hL2]
    exact Finset.image_congr fun r hr ↦ hedge_eq (2 * r + 1) (by have := mem_range.mp hr; omega)
  have hpEven_eq : switchPEven hux M₁ M₂ = switchPEven hux M₁' M₂' := by
    simp only [switchPEven, hL1, hL2]
    exact Finset.image_congr fun r hr ↦ hedge_eq (2 * r) (by have := mem_range.mp hr; omega)
  have hgraph : switchGraph M₁ M₂ = switchGraph M₁' M₂' := by
    ext ⟨e, c⟩
    by_cases hp : (e, c) ∈ switchPathCE hux M₁ M₂
    · exact ⟨fun _ ↦ switchPathCE_subset hux M₁' M₂' (hP_eq ▸ hp),
        fun _ ↦ switchPathCE_subset hux M₁ M₂ hp⟩
    · have hp' : (e, c) ∉ switchPathCE hux M₁' M₂' := hP_eq ▸ hp
      fin_cases c
      · change (e, (0 : Fin 3)) ∈ switchGraph M₁ M₂ ↔ (e, (0 : Fin 3)) ∈ switchGraph M₁' M₂'
        rw [mem_switchGraph_zero_of_notMem_path hux haz M₁ M₂ hp,
          mem_switchGraph_zero_of_notMem_path hux haz M₁' M₂' hp', ← hN1_def, ← hN1, hpOdd_eq]
      · change (e, (1 : Fin 3)) ∈ switchGraph M₁ M₂ ↔ (e, (1 : Fin 3)) ∈ switchGraph M₁' M₂'
        rw [mem_switchGraph_one_of_notMem_path hux haz M₁ M₂ hp,
          mem_switchGraph_one_of_notMem_path hux haz M₁' M₂' hp', ← hN2_def, ← hN2, hpEven_eq]
      · have hnot2 : ∀ (A : NearPerfectMatching n u a) (B : NearPerfectMatching n x z),
            (e, (2 : Fin 3)) ∉ switchPathCE hux A B → (e, (2 : Fin 3)) ∉ switchGraph A B :=
          fun A B hnp hm ↦ by
            rcases (mem_switchGraph_iff A B e 2).mp hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact hnp (xa_mem_switchPathCE hux haz A B)
        exact ⟨fun hm ↦ absurd hm (hnot2 M₁ M₂ hp), fun hm ↦ absurd hm (hnot2 M₁' M₂' hp')⟩
  ext1 <;> (apply NearPerfectMatching.ext; ext e)
  · have hmem : (e, (0 : Fin 3)) ∈ switchGraph M₁ M₂ ↔ (e, (0 : Fin 3)) ∈ switchGraph M₁' M₂' := by
      rw [hgraph]
    simpa [mem_switchGraph_iff] using hmem
  · have hmem : (e, (1 : Fin 3)) ∈ switchGraph M₁ M₂ ↔ (e, (1 : Fin 3)) ∈ switchGraph M₁' M₂' := by
      rw [hgraph]
    simpa [mem_switchGraph_iff] using hmem

/-- Partition-function switching inequality: for $u \neq x$, $a \neq z$, and nonnegative
activities $\lambda$, $\lambda(x, a) Z_{ua} Z_{xz} \le 2 Z_{uz} Z_\emptyset$. -/
theorem bsvv_switching_inequality {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (hlam : ∀ i j, 0 ≤ lam i j) {u x a z : Fin n} (hux : u ≠ x) (haz : a ≠ z) :
    lam x a * nearPerfectPartFn lam u a * nearPerfectPartFn lam x z ≤
      2 * nearPerfectPartFn lam u z * perfectPartFn lam := by
  have hprod : lam x a * nearPerfectPartFn lam u a * nearPerfectPartFn lam x z =
      ∑ p : NearPerfectMatching n u a × NearPerfectMatching n x z,
        lam x a * matchingWeight lam p.1.1 * matchingWeight lam p.2.1 := by
    rw [Fintype.sum_prod_type, nearPerfectPartFn_def, nearPerfectPartFn_def]
    calc lam x a * (∑ M₁ : NearPerfectMatching n u a, matchingWeight lam M₁.1) *
          (∑ M₂ : NearPerfectMatching n x z, matchingWeight lam M₂.1)
        = (∑ M₁ : NearPerfectMatching n u a, lam x a * matchingWeight lam M₁.1) *
          (∑ M₂ : NearPerfectMatching n x z, matchingWeight lam M₂.1) :=
            congrArg (· * _) (Finset.mul_sum ..)
      _ = ∑ M₁ : NearPerfectMatching n u a, ∑ M₂ : NearPerfectMatching n x z,
          lam x a * matchingWeight lam M₁.1 * matchingWeight lam M₂.1 := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  have hrhs : nearPerfectPartFn lam u z * perfectPartFn lam =
      ∑ q : NearPerfectMatching n u z × PerfectMatching n,
        matchingWeight lam q.1.1 * matchingWeight lam q.2.1 := by
    rw [Fintype.sum_prod_type, nearPerfectPartFn_def, perfectPartFn_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  have h1 : lam x a * nearPerfectPartFn lam u a * nearPerfectPartFn lam x z ≤
      nearPerfectPartFn lam u z * perfectPartFn lam := by
    rw [hprod, hrhs]
    exact Finset.sum_le_sum_of_injOn (switchingMap hux haz) (switchingMap_injective hux haz).injOn
      (Finset.subset_univ _) (fun p _ ↦ le_of_eq (matchingWeight_switchingMap lam hux haz p).symm)
      (fun _ _ _ ↦ mul_nonneg (matchingWeight_nonneg hlam _) (matchingWeight_nonneg hlam _))
  have hnonneg := mul_nonneg (nearPerfectPartFn_nonneg hlam u z) (perfectPartFn_nonneg hlam)
  linarith

end Papers.arxiv_2608_26599
