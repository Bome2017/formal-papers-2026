module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.CorePruning

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Replacement Core Potential Bookkeeping

This module establishes the edgeless-core potential lower bound
(`one_le_graphPotential_of_survivingLinks_empty`) and the core-vs-restored subgraph potential
identity (`graphPotential_core_sub_restored_eq`, `\eqref{eq:triangle-star-diff}`) from
Section 2 of Qi Wu and Yong Lu,
*A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `one_le_graphPotential_of_survivingLinks_empty`: when no fresh links survive in the pruned core
  `S_K`, `F_K` embeds into `G` and has positive potential.
- `graphPotential_core_sub_restored_eq`: expresses `graphPotential F_K k - graphPotential H k`
  in terms of surviving link degrees and cyclomatic surplus.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`,
Section 2 (, `\eqref{eq:triangle-star-diff}`, lines 325--349).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 3. Potential Bookkeeping for the Core and Restored Subgraphs -/

section CorePotentialBookkeeping

section CoreBookkeepingSection

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w)
  (hnocyc : ¬ HasPendentCycle G) {v : V} (hv : 3 ≤ G.degree v)
  {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) {Λ : SimpleGraph (Fin d)}

/-- When no fresh links survive in `S_K`, the subgraph `F_K` embeds into `G` and therefore has
potential `1 ≤ graphPotential F_K k` whenever `G.maxAverageDegree < 2 + 1 / k`. -/
theorem one_le_graphPotential_of_survivingLinks_empty {k : ℕ} (hk : 1 ≤ k)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ))
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)} (hS_K : S_K.Nonempty)
    {F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))}
    [DecidableRel F_K.Adj]
    (hF_KR : F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
    (hE : survivingLinks hconn hmin hthree hnocyc hv idx S_K = ∅) :
    1 ≤ graphPotential F_K k := by
  let := Classical.decEq V
  have hno_inr : ∀ u ∈ S_K, ∃ x : OldVert hconn hmin hthree hnocyc hv, u = Sum.inl x := by
    rintro (x | ⟨ℓ, m⟩) hu
    · exact ⟨x, rfl⟩
    · exact False.elim (Finset.notMem_empty _ (hE ▸ mem_survivingLinks.mpr ⟨m, hu⟩))
  let S_B : Finset V :=
    S_K.biUnion fun u ↦ match u with | Sum.inl x => {x.1} | Sum.inr _ => ∅
  have hS_B_ne : S_B.Nonempty := by
    obtain ⟨u, hu⟩ := hS_K; obtain ⟨x, rfl⟩ := hno_inr u hu
    exact ⟨x.1, Finset.mem_biUnion.mpr ⟨Sum.inl x, hu, Finset.mem_singleton_self x.1⟩⟩
  have hmem_S_B : ∀ {u : ReplVert hconn hmin hthree hnocyc hv idx Λ}, u ∈ S_K →
      ∃ x : OldVert hconn hmin hthree hnocyc hv, u = Sum.inl x ∧ x.1 ∈ S_B := fun hu ↦ by
    obtain ⟨x, rfl⟩ := hno_inr _ hu
    exact ⟨x, rfl, Finset.mem_biUnion.mpr ⟨Sum.inl x, hu, Finset.mem_singleton_self x.1⟩⟩
  have hS_B_mem : ∀ {w : V}, w ∈ S_B →
      ∃ hw : w ∉ removedVerts hconn hmin hthree hnocyc hv, Sum.inl ⟨w, hw⟩ ∈ S_K := fun hw ↦ by
    obtain ⟨x | z, hu, hw'⟩ := Finset.mem_biUnion.mp hw
    · rw [Finset.mem_singleton] at hw'; subst hw'; exact ⟨x.2, hu⟩
    · simp at hw'
  have hright : ∀ w : (S_B : Set V),
      (hmem_S_B (hS_B_mem w.2).choose_spec).choose.1 = w.1 := fun w ↦
    congrArg Subtype.val
      (Sum.inl.inj (hmem_S_B (hS_B_mem w.2).choose_spec).choose_spec.1).symm
  let e_KB : (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) ≃ (S_B : Set V) :=
    { toFun := fun u ↦ ⟨(hmem_S_B u.2).choose.1, (hmem_S_B u.2).choose_spec.2⟩
      invFun := fun w ↦ ⟨Sum.inl ⟨w.1, (hS_B_mem w.2).choose⟩, (hS_B_mem w.2).choose_spec⟩
      left_inv := fun u ↦ Subtype.ext (by rw [(hmem_S_B u.2).choose_spec.1]; rfl)
      right_inv := fun w ↦ Subtype.ext (hright w) }
  let B : SimpleGraph (S_B : Set V) := F_K.comap e_KB.symm
  have hBG : B ≤ G.induce (S_B : Set V) := fun {a b} hab ↦ by
    have hab_R := hF_KR hab
    dsimp only [e_KB] at hab_R
    exact (replacementGraph_adj_inl_inl hconn hmin hthree hnocyc hv idx Λ _ _).mp hab_R
  have h1 := one_le_graphPotential_of_le_induce_of_maxAverageDegree_lt hk hmad hS_B_ne hBG
  rwa [← iso_graphPotential_eq (Iso.comap e_KB.symm F_K) k]

private lemma linkVert_mem_inr_cases {ℓ : LinkIdx Λ} {r : ℕ}
    (hr : r < linkLen hconn hmin hthree hnocyc hv idx ℓ) :
    (∃ m, linkVert hconn hmin hthree hnocyc hv idx ℓ r = Sum.inr ⟨ℓ, m⟩) ∨
      (∃ m, linkVert hconn hmin hthree hnocyc hv idx ℓ (r + 1) = Sum.inr ⟨ℓ, m⟩) := by
  have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ
  by_cases hr0 : r = 0
  · right; subst hr0
    exact ⟨⟨0, by omega⟩, linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)⟩
  · left
    exact ⟨⟨r - 1, by omega⟩, linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) hr⟩

private lemma inr_adj_linkVert_edge {ℓ : LinkIdx Λ}
    {m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1)}
    {w : ReplVert hconn hmin hthree hnocyc hv idx Λ}
    (hadj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr ⟨ℓ, m⟩) w) :
    ∃ r : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ),
      s(Sum.inr ⟨ℓ, m⟩, w) =
        s(linkVert hconn hmin hthree hnocyc hv idx ℓ r.1,
          linkVert hconn hmin hthree hnocyc hv idx ℓ (r.1 + 1)) := by
  have hmlt := m.isLt
  rcases (adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ m w).mp hadj with rfl | rfl
  · refine ⟨⟨m.1, by omega⟩, ?_⟩
    rw [← linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ m, Sym2.eq_swap]
  · refine ⟨⟨m.1 + 1, by omega⟩, ?_⟩
    rw [show m.1 + 1 + 1 = m.1 + 2 by omega,
      ← linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ m]

private lemma eq_linkVert_inr_iff {ℓ : LinkIdx Λ}
    {m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1)} {s : ℕ}
    (hs : s ≤ linkLen hconn hmin hthree hnocyc hv idx ℓ)
    (heq : Sum.inr ⟨ℓ, m⟩ = linkVert hconn hmin hthree hnocyc hv idx ℓ s) :
    0 < s ∧ s < linkLen hconn hmin hthree hnocyc hv idx ℓ ∧ s - 1 = m.1 := by
  by_cases hs0 : s = 0
  · subst hs0; rw [linkVert_zero] at heq; cases heq
  · by_cases hsl : s = linkLen hconn hmin hthree hnocyc hv idx ℓ
    · subst hsl; rw [linkVert_end] at heq; cases heq
    · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)] at heq
      have hm_eq := congrArg (fun z : FreshVert hconn hmin hthree hnocyc hv idx Λ ↦ z.2.1)
        (Sum.inr.inj heq)
      exact ⟨by omega, by omega, hm_eq.symm⟩

private lemma linkVert_edge_pair_inj {ℓ₁ ℓ₂ : LinkIdx Λ} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < linkLen hconn hmin hthree hnocyc hv idx ℓ₁)
    (hr₂ : r₂ < linkLen hconn hmin hthree hnocyc hv idx ℓ₂)
    (heq : s(linkVert hconn hmin hthree hnocyc hv idx ℓ₁ r₁,
        linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (r₁ + 1)) =
      s(linkVert hconn hmin hthree hnocyc hv idx ℓ₂ r₂,
        linkVert hconn hmin hthree hnocyc hv idx ℓ₂ (r₂ + 1))) :
    ℓ₁ = ℓ₂ ∧ r₁ = r₂ := by
  have hℓ : ℓ₁ = ℓ₂ := by
    have hin_rhs : ∀ {z : FreshVert hconn hmin hthree hnocyc hv idx Λ},
        Sum.inr z = linkVert hconn hmin hthree hnocyc hv idx ℓ₂ r₂ ∨
          Sum.inr z = linkVert hconn hmin hthree hnocyc hv idx ℓ₂ (r₂ + 1) → z.1 = ℓ₂ := by
      rintro z (h | h)
      · by_cases hr20 : r₂ = 0
        · rw [hr20, linkVert_zero] at h; cases h
        · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ₂ (by omega) hr₂] at h
          exact congrArg Sigma.fst (Sum.inr.inj h)
      · by_cases hr2e : r₂ + 1 = linkLen hconn hmin hthree hnocyc hv idx ℓ₂
        · rw [hr2e, linkVert_end] at h; cases h
        · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ₂ (by omega) (by omega)] at h
          exact congrArg Sigma.fst (Sum.inr.inj h)
    rcases linkVert_mem_inr_cases hconn hmin hthree hnocyc hv idx hr₁ with ⟨_, hm⟩ | ⟨_, hm⟩
    · have hmem : linkVert hconn hmin hthree hnocyc hv idx ℓ₁ r₁ ∈
          s(linkVert hconn hmin hthree hnocyc hv idx ℓ₂ r₂,
            linkVert hconn hmin hthree hnocyc hv idx ℓ₂ (r₂ + 1)) :=
        heq ▸ Sym2.mem_mk_left _ _
      rw [hm, Sym2.mem_iff] at hmem; exact hin_rhs hmem
    · have hmem : linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (r₁ + 1) ∈
          s(linkVert hconn hmin hthree hnocyc hv idx ℓ₂ r₂,
            linkVert hconn hmin hthree hnocyc hv idx ℓ₂ (r₂ + 1)) :=
        heq ▸ Sym2.mem_mk_right _ _
      rw [hm, Sym2.mem_iff] at hmem; exact hin_rhs hmem
  subst hℓ; refine ⟨rfl, ?_⟩
  have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ₁
  have hzero_case : ∀ {a b : ℕ},
      b < linkLen hconn hmin hthree hnocyc hv idx ℓ₁ → a = 0 →
      s(linkVert hconn hmin hthree hnocyc hv idx ℓ₁ a,
          linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (a + 1)) =
        s(linkVert hconn hmin hthree hnocyc hv idx ℓ₁ b,
          linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (b + 1)) → b = 0 := by
    intro a b hb ha heq'; subst ha
    have h1_inr : linkVert hconn hmin hthree hnocyc hv idx ℓ₁ 1 =
        Sum.inr ⟨ℓ₁, ⟨0, by omega⟩⟩ :=
      linkVert_internal hconn hmin hthree hnocyc hv idx ℓ₁ (by omega) (by omega)
    have hmem : Sum.inr ⟨ℓ₁, ⟨0, by omega⟩⟩ ∈
        s(linkVert hconn hmin hthree hnocyc hv idx ℓ₁ b,
          linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (b + 1)) := by
      rw [← heq', ← h1_inr]; exact Sym2.mem_mk_right _ _
    rw [Sym2.mem_iff] at hmem
    rcases hmem with hmem | hmem
    · obtain ⟨_, _, hsub⟩ := eq_linkVert_inr_iff hconn hmin hthree hnocyc hv idx (by omega) hmem
      dsimp only at hsub
      have hb1 : b = 1 := by omega
      subst hb1
      rw [linkVert_zero, h1_inr, Sym2.eq_iff] at heq'
      rcases heq' with ⟨h, _⟩ | ⟨h02, _⟩
      · cases h
      · have h2_eq : 2 = linkLen hconn hmin hthree hnocyc hv idx ℓ₁ := by
          by_contra hne
          rw [show (1 : ℕ) + 1 = 2 by rfl,
            linkVert_internal hconn hmin hthree hnocyc hv idx ℓ₁ (by omega) (by omega)] at h02
          cases h02
        rw [show (1 : ℕ) + 1 = 2 by rfl, h2_eq, linkVert_end] at h02
        have hlen3 := three_le_linkLen_of_oldEnd_eq hconn hmin hthree hnocyc hv idx ℓ₁
          (Sum.inl.inj h02)
        omega
    · obtain ⟨_, _, hsub⟩ := eq_linkVert_inr_iff hconn hmin hthree hnocyc hv idx (by omega) hmem
      dsimp only at hsub; omega
  by_cases hr1_0 : r₁ = 0
  · exact hr1_0 ▸ (hzero_case hr₂ hr1_0 heq).symm
  · by_cases hr2_0 : r₂ = 0
    · exact hr2_0 ▸ hzero_case hr₁ hr2_0 heq.symm
    · have hrel : ∀ {x y : ℕ}, 0 < x → x < linkLen hconn hmin hthree hnocyc hv idx ℓ₁ →
          y < linkLen hconn hmin hthree hnocyc hv idx ℓ₁ →
          s(linkVert hconn hmin hthree hnocyc hv idx ℓ₁ x,
              linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (x + 1)) =
            s(linkVert hconn hmin hthree hnocyc hv idx ℓ₁ y,
              linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (y + 1)) →
          y = x ∨ y + 1 = x := by
        intro x y hx0 hx hy heq'
        have hx_inr := linkVert_internal hconn hmin hthree hnocyc hv idx ℓ₁ hx0 hx
        have hmem : Sum.inr ⟨ℓ₁, ⟨x - 1, by omega⟩⟩ ∈
            s(linkVert hconn hmin hthree hnocyc hv idx ℓ₁ y,
              linkVert hconn hmin hthree hnocyc hv idx ℓ₁ (y + 1)) := by
          rw [← heq', ← hx_inr]; exact Sym2.mem_mk_left _ _
        rw [Sym2.mem_iff] at hmem
        rcases hmem with h | h
        · obtain ⟨_, _, hs⟩ := eq_linkVert_inr_iff hconn hmin hthree hnocyc hv idx (by omega) h
          dsimp only at hs; left; omega
        · obtain ⟨_, _, hs⟩ := eq_linkVert_inr_iff hconn hmin hthree hnocyc hv idx (by omega) h
          dsimp only at hs; right; omega
      have h1 := hrel (by omega) hr₁ hr₂ heq
      have h2' := hrel (by omega) hr₂ hr₁ heq.symm
      omega

private lemma core_card_and_edge_eq
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)}
    {F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))}
    [DecidableRel F_K.Adj]
    (hF_KR : F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
    (hdeg2 : ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S_K),
      2 ≤ F_K.degree ⟨Sum.inr z, hz⟩) :
    ∃ (S_B : Finset V) (B : SimpleGraph (S_B : Set V)) (_ : DecidableRel B.Adj),
      B ≤ G.induce (S_B : Set V) ∧
      (∀ w ∈ S_B, w ∉ removedVerts hconn hmin hthree hnocyc hv) ∧
      (∀ i ∈ linkEnds (survivingLinks hconn hmin hthree hnocyc hv idx S_K),
        incidentEnd hconn hmin hthree hnocyc hv (idx i) ∈ S_B) ∧
      S_K.card = S_B.card +
        ∑ ℓ ∈ survivingLinks hconn hmin hthree hnocyc hv idx S_K,
          (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1) ∧
      F_K.edgeFinset.card = B.edgeFinset.card +
        ∑ ℓ ∈ survivingLinks hconn hmin hthree hnocyc hv idx S_K,
          linkLen hconn hmin hthree hnocyc hv idx ℓ := by
  let := Classical.decEq V
  let E_surv := survivingLinks hconn hmin hthree hnocyc hv idx S_K
  let S_B_old : Finset (OldVert hconn hmin hthree hnocyc hv) :=
    S_K.biUnion fun u ↦ match u with | Sum.inl x => {x} | Sum.inr _ => ∅
  have hmem_old : ∀ x : OldVert hconn hmin hthree hnocyc hv, x ∈ S_B_old ↔ Sum.inl x ∈ S_K := by
    intro x; simp only [S_B_old, Finset.mem_biUnion]; constructor
    · rintro ⟨y | z, hy, hxy⟩
      · rw [Finset.mem_singleton] at hxy; subst hxy; exact hy
      · simp at hxy
    · intro hx; exact ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩
  let S_B : Finset V := S_B_old.image Subtype.val
  have hS_B_mem : ∀ {w : V}, w ∈ S_B →
      ∃ hw : w ∉ removedVerts hconn hmin hthree hnocyc hv, Sum.inl ⟨w, hw⟩ ∈ S_K := fun hw ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw; exact ⟨x.2, (hmem_old x).mp hx⟩
  let toK : (S_B : Set V) ↪ (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) :=
    ⟨fun w ↦ ⟨Sum.inl ⟨w.1, (hS_B_mem w.2).choose⟩, (hS_B_mem w.2).choose_spec⟩,
      fun _ _ hab ↦ Subtype.ext (congrArg
        (fun u : (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) ↦
          match u.1 with | Sum.inl x => x.1 | Sum.inr _ => v) hab)⟩
  let B : SimpleGraph (S_B : Set V) := F_K.comap toK
  have hBG : B ≤ G.induce (S_B : Set V) := fun {a b} hab ↦ by
    have hab_R := hF_KR hab
    dsimp only [toK] at hab_R
    exact (replacementGraph_adj_inl_inl hconn hmin hthree hnocyc hv idx Λ _ _).mp hab_R
  have hEnds_mem : ∀ i ∈ linkEnds E_surv,
      incidentEnd hconn hmin hthree hnocyc hv (idx i) ∈ S_B := by
    intro i hi; obtain ⟨ℓ, hℓ, hinc⟩ := mem_linkEnds.mp hi
    have hcomp := (core_linkVert_mem_and_adj hconn hmin hthree hnocyc hv idx hF_KR hdeg2 hℓ).2.1
    rcases hinc with rfl | rfl
    · have h0 := hcomp 0 (Nat.zero_le _); rw [linkVert_zero] at h0
      exact Finset.mem_image.mpr ⟨oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1,
        (hmem_old _).mpr h0, oldEnd_val _ _ _ _ _ _ _⟩
    · have hl := hcomp (linkLen hconn hmin hthree hnocyc hv idx ℓ) le_rfl; rw [linkVert_end] at hl
      exact Finset.mem_image.mpr ⟨oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2,
        (hmem_old _).mpr hl, oldEnd_val _ _ _ _ _ _ _⟩
  let freshFin (ℓ : LinkIdx Λ) : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ) :=
    Finset.univ.image fun m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1) ↦ Sum.inr ⟨ℓ, m⟩
  have hS_K_eq : S_K = S_B_old.image Sum.inl ∪ E_surv.biUnion freshFin := by
    ext (x | ⟨ℓ, m⟩)
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, hmem_old,
        freshFin, Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_right]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, _, _, h⟩)
        · exact h
        · cases h
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, freshFin,
        Finset.mem_univ, true_and, Sum.inr.injEq, E_surv]
      constructor
      · intro hu
        exact Or.inr ⟨ℓ, mem_survivingLinks.mpr ⟨m, hu⟩, m, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨ℓ', hℓ', m', hm'⟩)
        · cases h
        · have := (core_linkVert_mem_and_adj hconn hmin hthree hnocyc hv idx hF_KR hdeg2 hℓ').1 m'
          rwa [hm'] at this
  have hV_card : S_K.card = S_B.card +
      ∑ ℓ ∈ E_surv, (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1) := by
    have hdisj_SF : Disjoint (S_B_old.image Sum.inl) (E_surv.biUnion freshFin) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h3⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨_, _, h4⟩ := Finset.mem_image.mp h3; cases h4
    have hdisj_F : (E_surv : Set (LinkIdx Λ)).PairwiseDisjoint freshFin := by
      intro ℓ₁ _ ℓ₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Sigma.fst (Sum.inr.inj h3)).symm
    have hfcard : ∀ ℓ ∈ E_surv, (freshFin ℓ).card =
        linkLen hconn hmin hthree hnocyc hv idx ℓ - 1 := fun ℓ _ ↦ by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by cases Sum.inr.inj h; rfl,
        Finset.card_fin]
    rw [hS_K_eq, Finset.card_union_of_disjoint hdisj_SF,
      Finset.card_image_of_injective _ Sum.inl_injective,
      ← Finset.card_image_of_injective S_B_old Subtype.val_injective, Finset.card_biUnion hdisj_F]
    congr 1; exact Finset.sum_congr rfl hfcard
  let liftK : Sym2 (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) ↪
      Sym2 (ReplVert hconn hmin hthree hnocyc hv idx Λ) :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let liftB : Sym2 (S_B : Set V) ↪ Sym2 (ReplVert hconn hmin hthree hnocyc hv idx Λ) :=
    ⟨Sym2.map (fun w ↦ (toK w).1), Sym2.map.injective (Subtype.val_injective.comp toK.injective)⟩
  let linkEdges (ℓ : LinkIdx Λ) : Finset (Sym2 (ReplVert hconn hmin hthree hnocyc hv idx Λ)) :=
    Finset.univ.image fun r : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ) ↦
      s(linkVert hconn hmin hthree hnocyc hv idx ℓ r.1,
        linkVert hconn hmin hthree hnocyc hv idx ℓ (r.1 + 1))
  have hE_eq : F_K.edgeFinset.map liftK = B.edgeFinset.map liftB ∪ E_surv.biUnion linkEdges := by
    ext e; rw [Finset.mem_union, Finset.mem_biUnion]
    induction e using Sym2.ind with
    | _ u₁ u₂ =>
      constructor
      · intro he
        obtain ⟨e₀, he₀, he_map⟩ := Finset.mem_map.mp he
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hadj : F_K.Adj a b := mem_edgeFinset.mp he₀
          have hpair : s(a.1, b.1) = s(u₁, u₂) := by simpa [liftK] using he_map
          rcases a with ⟨x | ⟨ℓ, m⟩, ha⟩ <;> rcases b with ⟨y | ⟨ℓ', m'⟩, hb⟩
          · left
            have hxB : x.1 ∈ S_B := Finset.mem_image.mpr ⟨x, (hmem_old x).mpr ha, rfl⟩
            have hyB : y.1 ∈ S_B := Finset.mem_image.mpr ⟨y, (hmem_old y).mpr hb, rfl⟩
            refine Finset.mem_map.mpr ⟨s(⟨x.1, hxB⟩, ⟨y.1, hyB⟩), mem_edgeFinset.mpr hadj, ?_⟩
            have hx_eq : (⟨x.1, (hS_B_mem hxB).choose⟩ :
                OldVert hconn hmin hthree hnocyc hv) = x := rfl
            have hy_eq : (⟨y.1, (hS_B_mem hyB).choose⟩ :
                OldVert hconn hmin hthree hnocyc hv) = y := rfl
            simpa [liftB, toK, hx_eq, hy_eq] using hpair
          · right
            obtain ⟨r, hr⟩ := inr_adj_linkVert_edge hconn hmin hthree hnocyc hv idx
              (hF_KR hadj).symm
            exact ⟨ℓ', mem_survivingLinks.mpr ⟨m', hb⟩,
              Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr.symm.trans (Sym2.eq_swap.trans hpair)⟩⟩
          · right
            obtain ⟨r, hr⟩ := inr_adj_linkVert_edge hconn hmin hthree hnocyc hv idx (hF_KR hadj)
            exact ⟨ℓ, mem_survivingLinks.mpr ⟨m, ha⟩,
              Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr.symm.trans hpair⟩⟩
          · right
            obtain ⟨r, hr⟩ := inr_adj_linkVert_edge hconn hmin hthree hnocyc hv idx (hF_KR hadj)
            exact ⟨ℓ, mem_survivingLinks.mpr ⟨m, ha⟩,
              Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr.symm.trans hpair⟩⟩
      · rintro (heB | ⟨ℓ, hℓ, heℓ⟩)
        · obtain ⟨e₀, he₀, he_map⟩ := Finset.mem_map.mp heB
          induction e₀ using Sym2.ind with
          | _ a b =>
            have hadjB : B.Adj a b := mem_edgeFinset.mp he₀
            refine Finset.mem_map.mpr ⟨s(toK a, toK b), mem_edgeFinset.mpr hadjB, ?_⟩
            simpa [liftK, liftB] using he_map
        · obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp heℓ
          have hstep := core_linkVert_mem_and_adj hconn hmin hthree hnocyc hv idx hF_KR hdeg2 hℓ
          have hr1 := hstep.2.1 r.1 r.isLt.le
          have hr2 := hstep.2.1 (r.1 + 1) r.isLt
          refine Finset.mem_map.mpr
            ⟨s(⟨_, hr1⟩, ⟨_, hr2⟩), mem_edgeFinset.mpr (hstep.2.2 r.1 hr1 hr2 r.isLt), ?_⟩
          simpa [liftK] using hr_eq
  have hdisj_B_links : Disjoint (B.edgeFinset.map liftB) (E_surv.biUnion linkEdges) := by
    rw [Finset.disjoint_left]; intro e heB heL
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp heB
    obtain ⟨ℓ, _, heℓ⟩ := Finset.mem_biUnion.mp heL
    obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp heℓ
    induction e₀ using Sym2.ind with
    | _ a b =>
      rcases linkVert_mem_inr_cases hconn hmin hthree hnocyc hv idx r.isLt with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmem : Sum.inr ⟨ℓ, m⟩ ∈ liftB s(a, b) :=
          hr_eq ▸ hm ▸ Sym2.mem_mk_left _ _
        simp only [liftB, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.mem_iff] at hmem
        rcases hmem with h | h <;> cases h
      · have hmem : Sum.inr ⟨ℓ, m⟩ ∈ liftB s(a, b) :=
          hr_eq ▸ hm ▸ Sym2.mem_mk_right _ _
        simp only [liftB, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.mem_iff] at hmem
        rcases hmem with h | h <;> cases h
  have hdisj_links : (E_surv : Set (LinkIdx Λ)).PairwiseDisjoint linkEdges := by
    intro ℓ₁ _ ℓ₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨r₂, _, he₂_eq⟩ := Finset.mem_image.mp he₂
    exact hne (linkVert_edge_pair_inj hconn hmin hthree hnocyc hv idx r₁.isLt r₂.isLt
      he₂_eq.symm).1
  have hlink_card : ∀ ℓ ∈ E_surv, (linkEdges ℓ).card = linkLen hconn hmin hthree hnocyc hv idx ℓ :=
    fun ℓ _ ↦ by
      rw [Finset.card_image_of_injective _ fun r₁ r₂ h ↦ Fin.ext
        (linkVert_edge_pair_inj hconn hmin hthree hnocyc hv idx r₁.isLt r₂.isLt h).2,
        Finset.card_fin]
  have hE_card : F_K.edgeFinset.card = B.edgeFinset.card +
      ∑ ℓ ∈ E_surv, linkLen hconn hmin hthree hnocyc hv idx ℓ := by
    calc
      F_K.edgeFinset.card = (F_K.edgeFinset.map liftK).card := (Finset.card_map _).symm
      _ = (B.edgeFinset.map liftB ∪ E_surv.biUnion linkEdges).card := by rw [hE_eq]
      _ = (B.edgeFinset.map liftB).card + (E_surv.biUnion linkEdges).card :=
          Finset.card_union_of_disjoint hdisj_B_links
      _ = B.edgeFinset.card + ∑ ℓ ∈ E_surv, (linkEdges ℓ).card := by
          rw [Finset.card_map, Finset.card_biUnion hdisj_links]
      _ = B.edgeFinset.card + ∑ ℓ ∈ E_surv, linkLen hconn hmin hthree hnocyc hv idx ℓ := by
          congr 1; exact Finset.sum_congr rfl hlink_card
  exact ⟨S_B, B, inferInstance, hBG, fun w hw ↦ (hS_B_mem hw).choose, hEnds_mem, hV_card, hE_card⟩

private lemma restored_subgraph_card_and_edge_eq {V_surv : Finset (Fin d)}
    {S_B : Finset V} (B : SimpleGraph (S_B : Set V)) [DecidableRel B.Adj]
    (hBG : B ≤ G.induce (S_B : Set V))
    (hS_B_not_rem : ∀ w ∈ S_B, w ∉ removedVerts hconn hmin hthree hnocyc hv)
    (hEnds_mem : ∀ i ∈ V_surv, incidentEnd hconn hmin hthree hnocyc hv (idx i) ∈ S_B) :
    ∃ (V_H : Finset V) (_ : V_H.Nonempty) (H : SimpleGraph (V_H : Set V)) (_ : DecidableRel H.Adj),
      H ≤ G.induce (V_H : Set V) ∧
      V_H.card = S_B.card + 1 +
        ∑ i ∈ V_surv, (incidentLen hconn hmin hthree hnocyc hv (idx i) - 1) ∧
      H.edgeFinset.card = B.edgeFinset.card +
        ∑ i ∈ V_surv, incidentLen hconn hmin hthree hnocyc hv (idx i) := by
  classical
  let D_sub : Finset V := deletedSubVerts hconn hmin hthree hnocyc hv (V_surv.image idx)
  let V_H : Finset V := S_B ∪ D_sub
  have hv_mem_D : v ∈ D_sub := (mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr (Or.inl rfl)
  have hdisj_V : Disjoint S_B D_sub := Finset.disjoint_left.mpr fun w hwB hwD ↦ by
    apply hS_B_not_rem w hwB
    rw [removedVerts_def, mem_deletedSubVerts]
    rw [mem_deletedSubVerts] at hwD
    exact hwD.elim Or.inl fun ⟨u, _, hwu⟩ ↦ Or.inr ⟨u, Finset.mem_univ _, hwu⟩
  have hV_card : V_H.card = S_B.card + 1 +
      ∑ i ∈ V_surv, (incidentLen hconn hmin hthree hnocyc hv (idx i) - 1) := by
    have hD_card : D_sub.card =
        1 + ∑ i ∈ V_surv, (incidentLen hconn hmin hthree hnocyc hv (idx i) - 1) := by
      rw [card_deletedSubVerts, Finset.sum_image (fun a _ b _ hab ↦ idx.injective hab)]
    rw [Finset.card_union_of_disjoint hdisj_V, hD_card]; omega
  let H : SimpleGraph (V_H : Set V) :=
    { Adj := fun a b ↦
        (∃ x y : (S_B : Set V), x.1 = a.1 ∧ y.1 = b.1 ∧ B.Adj x y) ∨
          (∃ i ∈ V_surv, s(a.1, b.1) ∈ (incidentWalk hconn hmin hthree hnocyc hv (idx i)).edgeSet)
      symm := ⟨by
        rintro a b (⟨x, y, hx, hy, hxy⟩ | ⟨i, hi, he⟩)
        · exact Or.inl ⟨y, x, hy, hx, hxy.symm⟩
        · exact Or.inr ⟨i, hi, Sym2.eq_swap (a := b.1) (b := a.1) ▸ he⟩⟩
      loopless := ⟨by
        rintro a (⟨x, y, hx, hy, hxy⟩ | ⟨i, _, he⟩)
        · exact B.loopless.irrefl x ((congrArg (B.Adj x) (Subtype.ext (hy.trans hx.symm))).mp hxy)
        · exact G.loopless.irrefl a.1
            ((incidentWalk hconn hmin hthree hnocyc hv (idx i)).edges_subset_edgeSet he)⟩ }
  have hHG : H ≤ G.induce (V_H : Set V) := by
    rintro a b (⟨x, y, hx, hy, hxy⟩ | ⟨i, _, he⟩)
    · change G.Adj a.1 b.1; rw [← hx, ← hy]; exact hBG hxy
    · exact (incidentWalk hconn hmin hthree hnocyc hv (idx i)).edges_subset_edgeSet he
  have hsupp_VH : ∀ i ∈ V_surv,
      ∀ w ∈ (incidentWalk hconn hmin hthree hnocyc hv (idx i)).support, w ∈ V_H := by
    intro i hi w hw
    have hp := incidentWalk_isStrongThread hconn hmin hthree hnocyc hv (idx i)
    by_cases hwv : w = v
    · exact Finset.mem_union_right _ (hwv ▸ hv_mem_D)
    · by_cases hwe : w = incidentEnd hconn hmin hthree hnocyc hv (idx i)
      · exact Finset.mem_union_left _ (hwe ▸ hEnds_mem i hi)
      · exact Finset.mem_union_right _ ((mem_deletedSubVerts hconn hmin hthree hnocyc hv).mpr
          (Or.inr ⟨idx i, Finset.mem_image_of_mem _ hi,
            (mem_walkInternalVerts_iff_of_isPath hp.isPath).mpr ⟨hw, hwv, hwe⟩⟩))
  let liftH : Sym2 (V_H : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let liftB : Sym2 (S_B : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let walkEdges (i : Fin d) : Finset (Sym2 V) :=
    (incidentWalk hconn hmin hthree hnocyc hv (idx i)).edges.toFinset
  have hE_eq : H.edgeFinset.map liftH = B.edgeFinset.map liftB ∪ V_surv.biUnion walkEdges := by
    ext e; rw [Finset.mem_union, Finset.mem_biUnion]
    induction e using Sym2.ind with
    | _ w₁ w₂ =>
      constructor
      · intro he
        obtain ⟨e₀, he₀, he_map⟩ := Finset.mem_map.mp he
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hpair : s(a.1, b.1) = s(w₁, w₂) := by simpa [liftH] using he_map
          rcases mem_edgeFinset.mp he₀ with ⟨x, y, hx, hy, hxy⟩ | ⟨i, hi, he_w⟩
          · left; refine Finset.mem_map.mpr ⟨s(x, y), mem_edgeFinset.mpr hxy, ?_⟩
            simpa [liftB, hx, hy] using hpair
          · right; refine ⟨i, hi, ?_⟩; rw [← hpair]
            simpa [walkEdges, List.mem_toFinset] using he_w
      · rintro (heB | ⟨i, hi, he_w⟩)
        · obtain ⟨e₀, he₀, he_map⟩ := Finset.mem_map.mp heB
          induction e₀ using Sym2.ind with
          | _ x y =>
            refine Finset.mem_map.mpr ⟨s(⟨x.1, Finset.mem_union_left _ x.2⟩,
                ⟨y.1, Finset.mem_union_left _ y.2⟩),
              mem_edgeFinset.mpr (Or.inl ⟨x, y, rfl, rfl, mem_edgeFinset.mp he₀⟩), ?_⟩
            simpa [liftH, liftB] using he_map
        · have he_set : s(w₁, w₂) ∈
              (incidentWalk hconn hmin hthree hnocyc hv (idx i)).edgeSet := by
            simpa [walkEdges, List.mem_toFinset] using he_w
          exact Finset.mem_map.mpr ⟨s(⟨w₁, hsupp_VH i hi w₁
              (Walk.fst_mem_support_of_mem_edges _ he_set)⟩,
            ⟨w₂, hsupp_VH i hi w₂ (Walk.snd_mem_support_of_mem_edges _ he_set)⟩),
            mem_edgeFinset.mpr (Or.inr ⟨i, hi, he_set⟩), rfl⟩
  have hdisj_BW : Disjoint (B.edgeFinset.map liftB) (V_surv.biUnion walkEdges) := by
    rw [Finset.disjoint_left]; intro e heB heW
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp heB
    obtain ⟨i, _, he_w⟩ := Finset.mem_biUnion.mp heW
    induction e₀ using Sym2.ind with
    | _ x y =>
      have he_set : s(x.1, y.1) ∈ (incidentWalk hconn hmin hthree hnocyc hv (idx i)).edgeSet := by
        simpa [walkEdges, liftB, List.mem_toFinset] using he_w
      rcases (adj_hits_removedVerts_iff hconn hmin hthree hnocyc hv
          (hBG (mem_edgeFinset.mp he₀))).mpr ⟨idx i, he_set⟩ with hx | hy
      · exact hS_B_not_rem x.1 x.2 hx
      · exact hS_B_not_rem y.1 y.2 hy
  have hdisj_W : (V_surv : Set (Fin d)).PairwiseDisjoint walkEdges := fun _ _ _ _ hne ↦
    disjoint_edges_incidentWalk hconn hmin hthree hnocyc hv (fun h ↦ hne (idx.injective h))
  have hE_card : H.edgeFinset.card = B.edgeFinset.card +
      ∑ i ∈ V_surv, incidentLen hconn hmin hthree hnocyc hv (idx i) := by
    calc
      H.edgeFinset.card = (H.edgeFinset.map liftH).card := (Finset.card_map _).symm
      _ = (B.edgeFinset.map liftB ∪ V_surv.biUnion walkEdges).card := by rw [hE_eq]
      _ = (B.edgeFinset.map liftB).card + (V_surv.biUnion walkEdges).card :=
          Finset.card_union_of_disjoint hdisj_BW
      _ = B.edgeFinset.card + ∑ i ∈ V_surv, (walkEdges i).card := by
          rw [Finset.card_map, Finset.card_biUnion hdisj_W]
      _ = B.edgeFinset.card + ∑ i ∈ V_surv, incidentLen hconn hmin hthree hnocyc hv (idx i) := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [incidentLen_def]
          exact (incidentWalk_isStrongThread hconn hmin hthree hnocyc hv
            (idx i)).card_edges_eq_length
  exact ⟨V_H, ⟨v, Finset.mem_union_right _ hv_mem_D⟩, H, inferInstance, hHG, hV_card, hE_card⟩

end CoreBookkeepingSection

private lemma sum_linkLen_eq_sum_linkDeg_mul {d : ℕ} {Λ : SimpleGraph (Fin d)}
    (E : Finset (LinkIdx Λ)) (t : Fin d → ℕ) :
    ∑ ℓ ∈ E, (t ℓ.1.1 + t ℓ.1.2) = ∑ i ∈ linkEnds E, linkDeg E i * t i := by
  have hleft : ∀ ℓ ∈ E,
      t ℓ.1.1 + t ℓ.1.2 = ∑ i ∈ linkEnds E, (if i = ℓ.1.1 ∨ i = ℓ.1.2 then t i else 0) := by
    intro ℓ hℓ
    have h1 : ℓ.1.1 ∈ linkEnds E := mem_linkEnds.mpr ⟨ℓ, hℓ, Or.inl rfl⟩
    have h2 : ℓ.1.2 ∈ linkEnds E := mem_linkEnds.mpr ⟨ℓ, hℓ, Or.inr rfl⟩
    have hne : ℓ.1.1 ≠ ℓ.1.2 := ℓ.2.1.ne
    have hsplit : ∀ i ∈ linkEnds E,
        (if i = ℓ.1.1 ∨ i = ℓ.1.2 then t i else 0) =
          (if i = ℓ.1.1 then t ℓ.1.1 else 0) + (if i = ℓ.1.2 then t ℓ.1.2 else 0) := by
      intro i _
      by_cases hi1 : i = ℓ.1.1
      · subst hi1; simp [hne]
      · by_cases hi2 : i = ℓ.1.2
        · subst hi2; simp [hi1]
        · simp [hi1, hi2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp [h1, h2]
  have hright : ∀ i ∈ linkEnds E,
      linkDeg E i * t i = ∑ ℓ ∈ E, (if i = ℓ.1.1 ∨ i = ℓ.1.2 then t i else 0) := fun i _ ↦ by
    rw [linkDeg_def, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hleft, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi ↦ (hright i hi).symm

/-- **Core-vs-restored potential identity (`\eqref{eq:triangle-star-diff}`)**: for any nonempty core
subgraph `F_K` of `replacementGraph` whose fresh internal vertices all have degree at least `2`,
there exists a nonempty subgraph `H ≤ G.induce V_H` such that `graphPotential F_K k - graphPotential
H k` equals the link-graph degree-surplus sum minus `(2k + 1) * (|E_surv| - |V_surv| + 1)`. -/
theorem graphPotential_core_sub_restored_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G) {v : V} (hv : 3 ≤ G.degree v)
    {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) (Λ : SimpleGraph (Fin d)) (k : ℕ)
    {S_K : Finset (ReplVert hconn hmin hthree hnocyc hv idx Λ)}
    {F_K : SimpleGraph (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ))}
    [DecidableRel F_K.Adj]
    (hF_KR : F_K ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)))
    (hdeg2 : ∀ (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) (hz : Sum.inr z ∈ S_K),
      2 ≤ F_K.degree ⟨Sum.inr z, hz⟩) :
    let E_surv := survivingLinks hconn hmin hthree hnocyc hv idx S_K
    let V_surv := linkEnds E_surv
    ∃ (V_H : Finset V) (_ : V_H.Nonempty) (H : SimpleGraph (V_H : Set V)) (_ : DecidableRel H.Adj),
      H ≤ G.induce (V_H : Set V) ∧
      graphPotential F_K k - graphPotential H k =
        ∑ i ∈ V_surv, ((linkDeg E_surv i : ℤ) - 1) *
          (incidentLen hconn hmin hthree hnocyc hv (idx i) : ℤ) -
          (2 * (k : ℤ) + 1) * ((E_surv.card : ℤ) - (V_surv.card : ℤ) + 1) := by
  classical
  let E_surv := survivingLinks hconn hmin hthree hnocyc hv idx S_K
  let V_surv := linkEnds E_surv
  let t : Fin d → ℕ := fun i ↦ incidentLen hconn hmin hthree hnocyc hv (idx i)
  obtain ⟨S_B, B, _, hBG, hS_B_not_rem, hEnds_mem, hK_V, hK_E⟩ :=
    core_card_and_edge_eq hconn hmin hthree hnocyc hv idx hF_KR hdeg2
  obtain ⟨V_H, hV_H_ne, H, instH, hHG, hH_V, hH_E⟩ :=
    restored_subgraph_card_and_edge_eq hconn hmin hthree hnocyc hv idx B hBG hS_B_not_rem hEnds_mem
  refine ⟨V_H, hV_H_ne, H, instH, hHG, ?_⟩
  have hsum_t : (∑ ℓ ∈ E_surv, (linkLen hconn hmin hthree hnocyc hv idx ℓ : ℤ)) =
      ∑ i ∈ V_surv, (linkDeg E_surv i : ℤ) * (t i : ℤ) := by
    have hL : (∑ ℓ ∈ E_surv, linkLen hconn hmin hthree hnocyc hv idx ℓ) =
        ∑ ℓ ∈ E_surv, (t ℓ.1.1 + t ℓ.1.2) :=
      Finset.sum_congr rfl fun ℓ _ ↦ linkLen_def hconn hmin hthree hnocyc hv idx ℓ
    have hnat := sum_linkLen_eq_sum_linkDeg_mul E_surv t
    rw [← hL] at hnat; exact_mod_cast hnat
  have hK_V_int : (Fintype.card
      (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) : ℤ) = (S_B.card : ℤ) +
      ((∑ i ∈ V_surv, (linkDeg E_surv i : ℤ) * (t i : ℤ)) - (E_surv.card : ℤ)) := by
    rw [show Fintype.card (S_K : Set (ReplVert hconn hmin hthree hnocyc hv idx Λ)) = S_K.card from
      Fintype.card_coe S_K, hK_V]; push_cast
    have h1 : (∑ ℓ ∈ E_surv, ((linkLen hconn hmin hthree hnocyc hv idx ℓ - 1 : ℕ) : ℤ)) =
        (∑ ℓ ∈ E_surv, (linkLen hconn hmin hthree hnocyc hv idx ℓ : ℤ)) - (E_surv.card : ℤ) := by
      have hc : (E_surv.card : ℤ) = ∑ _ℓ ∈ E_surv, (1 : ℤ) := by simp
      rw [hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ; omega
    rw [h1, hsum_t]
  have hK_E_int : (F_K.edgeFinset.card : ℤ) = (B.edgeFinset.card : ℤ) +
      ∑ i ∈ V_surv, (linkDeg E_surv i : ℤ) * (t i : ℤ) := by
    rw [hK_E]; push_cast; rw [hsum_t]
  have hH_V_int : (Fintype.card (V_H : Set V) : ℤ) = (S_B.card : ℤ) + 1 +
      ((∑ i ∈ V_surv, (t i : ℤ)) - (V_surv.card : ℤ)) := by
    rw [show Fintype.card (V_H : Set V) = V_H.card from Fintype.card_coe V_H, hH_V]; push_cast
    have h1 : (∑ i ∈ V_surv, ((t i - 1 : ℕ) : ℤ)) =
        (∑ i ∈ V_surv, (t i : ℤ)) - (V_surv.card : ℤ) := by
      have hc : (V_surv.card : ℤ) = ∑ _i ∈ V_surv, (1 : ℤ) := by simp
      rw [hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hti : 1 ≤ t i := one_le_incidentLen hconn hmin hthree hnocyc hv (idx i); omega
    rw [h1]
  have hH_E_int : (H.edgeFinset.card : ℤ) = (B.edgeFinset.card : ℤ) + ∑ i ∈ V_surv, (t i : ℤ) := by
    rw [hH_E]; push_cast; rfl
  have hdeg_diff : (∑ i ∈ V_surv, ((linkDeg E_surv i : ℤ) - 1) * (t i : ℤ)) =
      (∑ i ∈ V_surv, (linkDeg E_surv i : ℤ) * (t i : ℤ)) - ∑ i ∈ V_surv, (t i : ℤ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [graphPotential_def, graphPotential_def, hK_V_int, hK_E_int, hH_V_int, hH_E_int, hdeg_diff]
  ring

end CorePotentialBookkeeping

end Papers.arxiv_2608_15257
