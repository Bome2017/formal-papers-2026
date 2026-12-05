module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa-Marie Jaser, Jacobo Torán, "The blue
   pebbling cost and the space in tree-like and negative Resolution", arXiv:2608.06443,
   https://arxiv.org/abs/2608.06443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06443.PebbleGames
public import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
public import CslibFrontier.Logics.Propositional.Resolution.ProverDelayer
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.Finset.Card

/-!
# Blue Pebbling and Tree-Like Resolution Clause Space

This module proves that the blue pebbling cost coincides with black pebbling on arbitrary finite
binary in-trees (`lem:bin-tree`), formalizes the Prover–Delayer characterization of tree-like
Resolution clause space (`ET03`), and proves the exact characterization
`treeClauseSpace F = min_π Blue(G_π)` over all DAG Resolution refutation graphs `π` of `F`
(`thm:TreeCS-leq-min-RMc-RefGraph`).

## Main definitions

* `Papers.arxiv_2608_06443.IsBinaryInTree`: finite acyclic digraph of in-degree `≤ 2` and
  out-degree `≤ 1`.
* `Papers.arxiv_2608_06443.PDWins`, `Papers.arxiv_2608_06443.pdValue`: the Prover–Delayer game
  and its optimal Delayer score `PD(F)`.
* `Papers.arxiv_2608_06443.treeClauseSpace`: minimum tree-like Resolution clause space `T-CS(F)`.
* `Papers.arxiv_2608_06443.RefutationGraph`: DAG Resolution refutation graph (allowing weakening).

## Main results

* `Papers.arxiv_2608_06443.bluePrice_eq_blackPebblingPrice_of_isBinaryInTree`: Lemma
  `lem:bin-tree`, `Blue(T, z) = Black(T, z)` on every finite binary in-tree `T`.
* `Papers.arxiv_2608_06443.treeClauseSpace_eq_pdValue_add_two`: Theorem `ET03`,
  `T-CS(F) = PD(F) + 2` for unsatisfiable `F` with `[] ∉ F`.
* `Papers.arxiv_2608_06443.treeClauseSpace_eq_min_bluePrice_refutationGraph`: Theorem
  `thm:TreeCS-leq-min-RMc-RefGraph`, `T-CS(F) = min_π Blue(G_π)`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling Cslib.Logic.PL

section BinaryTreeLemma

variable {V : Type*}

/-- A digraph `G` is a **binary in-tree** (forest of rooted binary in-trees) if its predecessor
relation is well-founded, every vertex has at most `2` predecessors, and every vertex has at most
`1` successor. -/
structure IsBinaryInTree (G : Digraph V) : Prop where
  /-- Acyclicity / well-foundedness of the predecessor relation. -/
  wf : WellFounded G.Adj
  /-- Every vertex has at most two immediate predecessors. -/
  inDeg_le_two : ∀ v : V, ∃ ps : Finset V, ps.card ≤ 2 ∧ ∀ u, G.Adj u v → u ∈ ps
  /-- Every vertex has at most one immediate successor. -/
  outDeg_le_one : ∀ u v₁ v₂ : V, G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂

/-- The ancestor cone (subtree rooted at `v`) in `G`. -/
private def subtreeSet (G : Digraph V) (v : V) : Set V :=
  {w | Relation.ReflTransGen G.Adj w v}

/-- In a graph with out-degree `≤ 1`, if `w` reaches both `x` and `y`, then one of `x, y` reaches
the other. -/
private theorem reflTransGen_comparable_of_outDeg_le_one {G : Digraph V}
    (hout : ∀ u v₁ v₂, G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂) {w x y : V}
    (hx : Relation.ReflTransGen G.Adj w x) (hy : Relation.ReflTransGen G.Adj w y) :
    Relation.ReflTransGen G.Adj x y ∨ Relation.ReflTransGen G.Adj y x := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hy
  | @head a b hab _ ih =>
    rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, hac, hcy⟩
    · exact Or.inr (.head hab ‹_›)
    · have hbc : b = c := hout a b c hab hac
      exact ih (hbc ▸ hcy)

/-- In a binary in-tree, distinct predecessors `u₁ ≠ u₂` of `v` have disjoint ancestor subtrees. -/
private theorem disjoint_subtreeSet_of_adj {G : Digraph V} (hT : IsBinaryInTree G)
    {v u₁ u₂ : V} (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v) (hne : u₁ ≠ u₂) :
    Disjoint (subtreeSet G u₁) (subtreeSet G u₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rcases reflTransGen_comparable_of_outDeg_le_one hT.outDeg_le_one hw₁ hw₂ with h12 | h21
  · rcases Relation.ReflTransGen.cases_head h12 with rfl | ⟨x, hux, hxu₂⟩
    · exact hne rfl
    · have hxv : x = v := hT.outDeg_le_one u₁ x v hux h₁
      rw [hxv] at hxu₂
      exact not_transGen_self hT.wf v (Relation.TransGen.tail' hxu₂ h₂)
  · rcases Relation.ReflTransGen.cases_head h21 with rfl | ⟨x, hux, hxu₁⟩
    · exact hne rfl
    · have hxv : x = v := hT.outDeg_le_one u₂ x v hux h₂
      rw [hxv] at hxu₁
      exact not_transGen_self hT.wf v (Relation.TransGen.tail' hxu₁ h₁)

/-- `ForcesFromEmpty G R v n` states that any black-pebbling run starting with `R` completely
empty and ending with `v` pebbled must hold at least `n` pebbles simultaneously on `R`. -/
private def ForcesFromEmpty [DecidableEq V] (G : Digraph V) (R : Set V) (v : V) (n : ℕ) : Prop :=
  ∀ (C : ℕ → Finset V) (t₀ t₁ : ℕ), t₀ ≤ t₁ →
    (∀ t, t₀ ≤ t → t < t₁ → ∃ m, BlackStep G (C t) m (C (t + 1))) →
    (∀ w ∈ C t₀, w ∉ R) → v ∈ C t₁ →
    ∃ t, t₀ < t ∧ t ≤ t₁ ∧ ∃ S : Finset V, S ⊆ C t ∧ ↑S ⊆ R ∧ n ≤ S.card

private theorem exists_flip_nat {p : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : ¬ p a) (hb : p b) :
    ∃ s, a ≤ s ∧ s < b ∧ ¬ p s ∧ p (s + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd hb ha
  | succ b hab ih =>
    by_cases hpb : p b
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hpb
      exact ⟨s, h1, by omega, h3, h4⟩
    · exact ⟨b, hab, by omega, hpb, hb⟩

private theorem exists_last_nat {p : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : p a) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ p c ∧ ∀ t, c < t → t ≤ b → ¬ p t := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, ha, by omega⟩
  | succ b hab ih =>
    by_cases hpb : p (b + 1)
    · exact ⟨b + 1, by omega, le_rfl, hpb, by omega⟩
    · obtain ⟨c, h1, h2, h3, h4⟩ := ih
      exact ⟨c, h1, by omega, h3, fun t ht1 ht2 =>
        (Nat.lt_or_eq_of_le ht2).elim (fun ht => h4 t ht1 (by omega)) (· ▸ hpb)⟩

private theorem ForcesFromEmpty.le_of_blackPebblable [DecidableEq V] {G : Digraph V} {R : Set V}
    {v : V} {n s : ℕ} (hF : ForcesFromEmpty G R v n) (h : BlackPebblable G s v) : n ≤ s := by
  obtain ⟨ms, D, hD, hvD⟩ := h
  have hseq : ∀ {C D : Finset V} {ms : List (Move V)},
      (blackPebbleGame G s).MTr C ms D →
      ∃ (f : ℕ → Finset V) (N : ℕ), f 0 = C ∧ f N = D ∧
        ∀ t < N, ∃ m, (blackPebbleGame G s).Tr (f t) m (f (t + 1)) := by
    intro C D ms hm
    induction hm with
    | @refl C => exact ⟨fun _ => C, 0, rfl, rfl, by simp⟩
    | @stepL C₁ m _ _ _ htr _ ih =>
      obtain ⟨f, N, rfl, rfl, hf⟩ := ih
      exact ⟨fun t => Nat.casesOn t C₁ f, N + 1, rfl, rfl,
        fun | 0, _ => ⟨m, htr⟩ | t + 1, ht => hf t (by omega)⟩
  obtain ⟨f, N, hf0, hfN, hf⟩ := hseq hD
  obtain ⟨t, ht0, htN, S, hSf, -, hS⟩ := hF f 0 N (Nat.zero_le N)
    (fun t _ ht => (hf t ht).imp fun _ h => h.1) (by rw [hf0]; simp) (hfN ▸ hvD)
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨m, -, hcard⟩ := hf t' (by omega)
  exact hS.trans ((Finset.card_le_card hSf).trans hcard)

private theorem ForcesFromEmpty.mono_region [DecidableEq V] {G : Digraph V} {R₁ R₂ : Set V}
    {v : V} {n : ℕ} (hsub : R₁ ⊆ R₂) (hF : ForcesFromEmpty G R₁ v n) :
    ForcesFromEmpty G R₂ v n := by
  intro C t₀ t₁ ht hstep hemp hv
  obtain ⟨t, ht1, ht2, S, hSC, hSR, hS⟩ :=
    hF C t₀ t₁ ht hstep (fun w hw hR => hemp w hw (hsub hR)) hv
  exact ⟨t, ht1, ht2, S, hSC, hSR.trans hsub, hS⟩

private theorem ForcesFromEmpty.of_pred [DecidableEq V] {G : Digraph V} {R : Set V} {u v : V}
    {n : ℕ} (huv : G.Adj u v) (hvR : v ∈ R) (hFu : ForcesFromEmpty G R u n) :
    ForcesFromEmpty G R v n := by
  intro C t₀ t₁ ht hstep hemp hv₁
  obtain ⟨s, hs0, hs1, hvs, hvs'⟩ := exists_flip_nat (p := fun t => v ∈ C t) ht
    (fun h => hemp v h hvR) hv₁
  obtain ⟨m, hm⟩ := hstep s hs0 hs1
  obtain ⟨hpred, -⟩ := hm.eq_insert_of_mem hvs' hvs
  obtain ⟨t, ht1, ht2, S, hSC, hSR, hS⟩ :=
    hFu C t₀ s hs0 (fun t a b => hstep t a (by omega)) hemp (hpred u huv)
  exact ⟨t, ht1, by omega, S, hSC, hSR, hS⟩

private theorem ForcesFromEmpty.of_two_preds_eq [DecidableEq V] {G : Digraph V} {Rx R₁ R₂ : Set V}
    {v u₁ u₂ : V} {n : ℕ} (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v) (hvRx : v ∈ Rx)
    (hR₁ : R₁ ⊆ Rx) (hR₂ : R₂ ⊆ Rx) (hdisj : Disjoint R₁ R₂)
    (hF₁ : ForcesFromEmpty G R₁ u₁ n) (hF₂ : ForcesFromEmpty G R₂ u₂ n) :
    ForcesFromEmpty G Rx v (n + 1) := by
  intro C t₀ t₁ ht hstep hemp hv₁
  obtain ⟨s, hs0, hs1, hvs, hvs'⟩ := exists_flip_nat (p := fun t => v ∈ C t) ht
    (fun h => hemp v h hvRx) hv₁
  obtain ⟨m, hm⟩ := hstep s hs0 hs1
  obtain ⟨hpred, -⟩ := hm.eq_insert_of_mem hvs' hvs
  have h0 : (∀ w ∈ C t₀, w ∉ R₁) ∨ (∀ w ∈ C t₀, w ∉ R₂) :=
    Or.inl fun w hw hR => hemp w hw (hR₁ hR)
  obtain ⟨c, hc0, hcs, hc, hlast⟩ :=
    exists_last_nat (p := fun t => (∀ w ∈ C t, w ∉ R₁) ∨ (∀ w ∈ C t, w ∉ R₂)) hs0 h0
  have branch : ∀ {u : V} {Ru Rv : Set V}, Ru ⊆ Rx → Rv ⊆ Rx → Disjoint Ru Rv →
      ForcesFromEmpty G Ru u n → (∀ w ∈ C c, w ∉ Ru) → u ∈ C s →
      (∀ t, c < t → t ≤ s → ¬ ∀ w ∈ C t, w ∉ Rv) →
      ∃ t, t₀ < t ∧ t ≤ t₁ ∧ ∃ S : Finset V, S ⊆ C t ∧ ↑S ⊆ Rx ∧ n + 1 ≤ S.card := by
    intro u Ru Rv hRu hRv hd hFu hcu hus hne
    obtain ⟨t, ht1, ht2, S, hSC, hSR, hS⟩ :=
      hFu C c s hcs (fun t a b => hstep t (by omega) (by omega)) hcu hus
    have hne_t := hne t ht1 ht2
    push Not at hne_t
    obtain ⟨w, hwC, hwRv⟩ := hne_t
    have hw_notS : w ∉ S := fun hwS => Set.disjoint_left.1 hd (hSR hwS) hwRv
    exact ⟨t, by omega, by omega, insert w S, Finset.insert_subset hwC hSC,
      Finset.coe_insert w S ▸ Set.insert_subset (hRv hwRv) (hSR.trans hRu),
      by rw [Finset.card_insert_of_notMem hw_notS]; omega⟩
  exact hc.elim
    (fun hc₁ => branch hR₁ hR₂ hdisj hF₁ hc₁ (hpred u₁ h₁)
      fun t h1 h2 h => hlast t h1 h2 (Or.inr h))
    (fun hc₂ => branch hR₂ hR₁ hdisj.symm hF₂ hc₂ (hpred u₂ h₂)
      fun t h1 h2 h => hlast t h1 h2 (Or.inl h))

/-- Simultaneous induction on a binary in-tree: every vertex `v` satisfies
`ForcesFromEmpty G (subtreeSet G v) v (blackPebblingPrice G v)` and
`bluePrice G v ≤ blackPebblingPrice G v`. -/
private theorem forcesFromEmpty_and_bluePrice_le_of_isBinaryInTree [DecidableEq V] [Finite V]
    {G : Digraph V} (hT : IsBinaryInTree G) (v : V) :
    ForcesFromEmpty G (subtreeSet G v) v (blackPebblingPrice G v) ∧
      bluePrice G v ≤ blackPebblingPrice G v := by
  have := Fintype.ofFinite V
  induction v using hT.wf.induction with
  | _ v ih =>
    obtain ⟨ps, hps_card, hps⟩ := hT.inDeg_le_two v
    by_cases hpred1 : ∃ u₁, G.Adj u₁ v
    · obtain ⟨u₁, hu₁⟩ := hpred1
      have hne1 : u₁ ≠ v := fun heq => by
        subst heq; exact not_transGen_self hT.wf u₁ (Relation.TransGen.single hu₁)
      by_cases hpred2 : ∃ u₂, G.Adj u₂ v ∧ u₂ ≠ u₁
      · obtain ⟨u₂, hu₂, hne12⟩ := hpred2
        have hne2 : u₂ ≠ v := fun heq => by
          subst heq; exact not_transGen_self hT.wf u₂ (Relation.TransGen.single hu₂)
        have hpair : ∀ u, G.Adj u v → u = u₁ ∨ u = u₂ := by
          intro u huv
          have hsub : {u₁, u₂} ⊆ ps := Finset.insert_subset (hps u₁ hu₁)
            (Finset.singleton_subset_iff.2 (hps u₂ hu₂))
          have heq : {u₁, u₂} = ps := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hne12.symm]; exact hps_card)
          have hu_in := hps u huv
          rw [← heq] at hu_in
          rcases Finset.mem_insert.1 hu_in with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_singleton.1 h2)
        obtain ⟨hF₁, hbl₁⟩ := ih u₁ hu₁
        obtain ⟨hF₂, hbl₂⟩ := ih u₂ hu₂
        set b₁ := blackPebblingPrice G u₁
        set b₂ := blackPebblingPrice G u₂
        have hb₁_peb : BlackPebblable G b₁ u₁ :=
          blackPebblable_blackPebblingPrice (blackPebblable_fintypeCard hT.wf u₁)
        have hb₂_peb : BlackPebblable G b₂ u₂ :=
          blackPebblable_blackPebblingPrice (blackPebblable_fintypeCard hT.wf u₂)
        have hsub₁ : subtreeSet G u₁ ⊆ subtreeSet G v := fun w hw => hw.tail hu₁
        have hsub₂ : subtreeSet G u₂ ⊆ subtreeSet G v := fun w hw => hw.tail hu₂
        have hdisj : Disjoint (subtreeSet G u₁) (subtreeSet G u₂) :=
          disjoint_subtreeSet_of_adj hT hu₁ hu₂ hne12.symm
        have hF3 : ForcesFromEmpty G (subtreeSet G v) v 3 := by
          intro C t₀ t₁ ht hstep hemp hv₁
          obtain ⟨s, hs0, hs1, hvs, hvs'⟩ := exists_flip_nat (p := fun t => v ∈ C t) ht
            (fun h => hemp v h .refl) hv₁
          obtain ⟨m, hm⟩ := hstep s hs0 hs1
          obtain ⟨hpr, hD⟩ := hm.eq_insert_of_mem hvs' hvs
          refine ⟨s + 1, by omega, by omega, {v, u₁, u₂}, ?_, ?_, ?_⟩
          · rw [hD]; simp [Finset.insert_subset_iff, hpr u₁ hu₁, hpr u₂ hu₂]
          · intro x hx
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl
            · exact .refl
            · exact Relation.ReflTransGen.single hu₁
            · exact Relation.ReflTransGen.single hu₂
          · exact (Finset.card_eq_three.2
              ⟨v, u₁, u₂, hne1.symm, hne2.symm, hne12.symm, rfl⟩).symm.le
        let k := if b₁ = b₂ then max 3 (b₁ + 1) else max 3 (max b₁ b₂)
        have hk_black : BlackPebblable G k v := by
          have hcomp : ∀ {a c : V} {ba bc : ℕ}, (∀ u, G.Adj u v → u = a ∨ u = c) →
              BlackPebblable G ba a → BlackPebblable G bc c →
              ba ≤ k → bc + 1 ≤ k → 3 ≤ k → BlackPebblable G k v := by
            intro a c ba bc hpr ha hc hba hbc hk3
            obtain ⟨ms₁, h₁⟩ := blackPebblable_iff_exists_mTr_singleton.1 ha
            obtain ⟨ms₂, h₂⟩ := blackPebblable_iff_exists_mTr_singleton.1 hc
            obtain ⟨ms₂', h₂'⟩ := exists_blackPebbleGame_mTr_union h₂ {a}
            rw [Finset.empty_union, Finset.card_singleton] at h₂'
            have hstep_v :
                (blackPebbleGame G k).Tr ({c} ∪ {a}) (.place v) (insert v ({c} ∪ {a})) := by
              refine ⟨.place fun u huv => ?_, ?_⟩
              · rcases hpr u huv with rfl | rfl
                · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
                · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
              · have hcard : ({c} ∪ {a} : Finset V).card ≤ 2 :=
                  (Finset.card_union_le _ _).trans (by simp)
                exact (Finset.card_insert_le _ _).trans (by omega)
            refine ⟨ms₁ ++ ms₂' ++ [.place v], insert v ({c} ∪ {a}),
              Cslib.LTS.MTr.stepR _ (Cslib.LTS.MTr.comp _
                (blackPebbleGame_mTr_mono hba h₁) (blackPebbleGame_mTr_mono hbc h₂')) hstep_v,
              Finset.mem_insert_self _ _⟩
          by_cases hle : b₂ ≤ b₁
          · exact hcomp hpair hb₁_peb hb₂_peb (by dsimp [k]; split_ifs <;> omega)
              (by dsimp [k]; split_ifs <;> omega) (by dsimp [k]; split_ifs <;> omega)
          · exact hcomp (fun u hu => (hpair u hu).symm) hb₂_peb hb₁_peb
              (by dsimp [k]; split_ifs <;> omega) (by dsimp [k]; split_ifs <;> omega)
              (by dsimp [k]; split_ifs <;> omega)
        have hFk : ForcesFromEmpty G (subtreeSet G v) v k := by
          dsimp only [k]
          split_ifs with heq
          · by_cases h3 : b₁ + 1 ≤ 3
            · rw [show max 3 (b₁ + 1) = 3 by omega]; exact hF3
            · rw [show max 3 (b₁ + 1) = b₁ + 1 by omega]
              exact ForcesFromEmpty.of_two_preds_eq hu₁ hu₂ .refl hsub₁ hsub₂ hdisj hF₁ (heq ▸ hF₂)
          · by_cases h3 : max b₁ b₂ ≤ 3
            · rw [show max 3 (max b₁ b₂) = 3 by omega]; exact hF3
            · rw [show max 3 (max b₁ b₂) = max b₁ b₂ by omega]
              rcases le_total b₁ b₂ with hle | hle
              · rw [max_eq_right hle]; exact (hF₂.mono_region hsub₂).of_pred hu₂ .refl
              · rw [max_eq_left hle]; exact (hF₁.mono_region hsub₁).of_pred hu₁ .refl
        have hbv_eq : blackPebblingPrice G v = k :=
          blackPebblingPrice_eq hk_black fun _ hs => hFk.le_of_blackPebblable hs
        rw [hbv_eq]
        refine ⟨hFk, ?_⟩
        have hblue_pair : ∀ {a c : V} {ba bc : ℕ}, (∀ u, G.Adj u v → u = a ∨ u = c) →
            bluePrice G a ≤ ba → bluePrice G c ≤ bc →
            ba ≤ k → bc + 1 ≤ k → 3 ≤ k → bluePrice G v ≤ k := by
          intro a c ba bc hpr hba_bl hbc_bl hba hbc hk3
          obtain ⟨_, hwa⟩ := blueWins_bluePriceFrom_sub_one (Finset.notMem_empty a)
            (exists_blueWins hT.wf ∅ a).choose_spec
          obtain ⟨_, hwc⟩ := blueWins_bluePriceFrom_sub_one (Finset.notMem_empty c)
            (exists_blueWins hT.wf ∅ c).choose_spec
          have hwin : BlueWins G (k - 1) ∅ {v} := by
            rw [show k - 1 = (k - 2) + 1 by omega]
            refine .step_any a ?_
              ((hwa.mono (by rw [bluePrice_eq_bluePriceFrom] at hba_bl; omega)).mono_sets
                subset_rfl (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
            rw [show k - 2 = (k - 3) + 1 by omega]
            refine .step_any c ?_
              ((hwc.mono (by rw [bluePrice_eq_bluePriceFrom] at hbc_bl; omega)).mono_sets
                (Finset.empty_subset _)
                (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
            refine .win (Finset.mem_singleton_self v) fun u huv => ?_
            rcases hpr u huv with rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_self _ _
          exact (bluePriceFrom_le hwin).trans (by omega)
        by_cases hle : b₂ ≤ b₁
        · exact hblue_pair hpair hbl₁ hbl₂ (by dsimp [k]; split_ifs <;> omega)
            (by dsimp [k]; split_ifs <;> omega) (by dsimp [k]; split_ifs <;> omega)
        · exact hblue_pair (fun u hu => (hpair u hu).symm) hbl₂ hbl₁
            (by dsimp [k]; split_ifs <;> omega) (by dsimp [k]; split_ifs <;> omega)
            (by dsimp [k]; split_ifs <;> omega)
      · push Not at hpred2
        have huniq : ∀ u, G.Adj u v → u = u₁ := fun u huv => hpred2 u huv
        obtain ⟨hF₁, hbl₁⟩ := ih u₁ hu₁
        set b₁ := blackPebblingPrice G u₁
        have hb₁_peb : BlackPebblable G b₁ u₁ :=
          blackPebblable_blackPebblingPrice (blackPebblable_fintypeCard hT.wf u₁)
        have hsub₁ : subtreeSet G u₁ ⊆ subtreeSet G v := fun w hw => hw.tail hu₁
        let k := max 2 b₁
        have hk_black : BlackPebblable G k v := by
          obtain ⟨ms₁, h₁⟩ := blackPebblable_iff_exists_mTr_singleton.1 hb₁_peb
          refine ⟨ms₁ ++ [.place v], insert v {u₁}, Cslib.LTS.MTr.stepR _
            (blackPebbleGame_mTr_mono (le_max_right 2 b₁) h₁)
            ⟨.place fun u huv => (huniq u huv) ▸ Finset.mem_singleton_self u₁,
              (Finset.card_insert_le _ _).trans (by simp [k])⟩, Finset.mem_insert_self _ _⟩
        have hF2 : ForcesFromEmpty G (subtreeSet G v) v 2 := by
          intro C t₀ t₁ ht hstep hemp hv₁
          obtain ⟨s, hs0, hs1, hvs, hvs'⟩ := exists_flip_nat (p := fun t => v ∈ C t) ht
            (fun h => hemp v h .refl) hv₁
          obtain ⟨m, hm⟩ := hstep s hs0 hs1
          obtain ⟨hpr, hD⟩ := hm.eq_insert_of_mem hvs' hvs
          refine ⟨s + 1, by omega, by omega, {u₁, v}, ?_, ?_, by rw [Finset.card_pair hne1]⟩
          · rw [hD]; exact Finset.insert_subset (Finset.mem_insert_of_mem (hpr u₁ hu₁))
              (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
          · intro x hx
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact Relation.ReflTransGen.single hu₁
            · exact .refl
        have hFk : ForcesFromEmpty G (subtreeSet G v) v k := by
          rcases le_total 2 b₁ with hle | hle
          · rw [show k = b₁ from max_eq_right hle]
            exact (hF₁.mono_region hsub₁).of_pred hu₁ .refl
          · rw [show k = 2 from max_eq_left hle]
            exact hF2
        have hbv_eq : blackPebblingPrice G v = k :=
          blackPebblingPrice_eq hk_black fun _ hs => hFk.le_of_blackPebblable hs
        rw [hbv_eq]
        refine ⟨hFk, ?_⟩
        obtain ⟨_, hwa⟩ := blueWins_bluePriceFrom_sub_one (Finset.notMem_empty u₁)
          (exists_blueWins hT.wf ∅ u₁).choose_spec
        have hwin : BlueWins G (k - 1) ∅ {v} := by
          rw [show k - 1 = (k - 2) + 1 by dsimp [k]; omega]
          refine .step_any u₁
            (.win (Finset.mem_singleton_self v) fun u huv =>
              (huniq u huv) ▸ Finset.mem_insert_self _ _)
            ((hwa.mono (by rw [bluePrice_eq_bluePriceFrom] at hbl₁; dsimp [k]; omega)).mono_sets
              subset_rfl (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
        exact (bluePriceFrom_le hwin).trans (by dsimp [k]; omega)
    · push Not at hpred1
      rw [blackPebblingPrice_eq_one_of_source hpred1]
      refine ⟨?_, ?_⟩
      · intro C t₀ t₁ ht _ hemp hv₁
        obtain ⟨s, hs0, hs1, -, hvs'⟩ := exists_flip_nat (p := fun t => v ∈ C t) ht
          (fun h => hemp v h .refl) hv₁
        exact ⟨s + 1, by omega, by omega, {v}, Finset.singleton_subset_iff.2 hvs',
          fun x hx => by
            rw [Finset.mem_coe, Finset.mem_singleton] at hx
            exact hx ▸ .refl, by simp⟩
      · exact (bluePriceFrom_eq_one_of_pred_subset (B := ∅) (t := v)
          fun u hu => (hpred1 u hu).elim).le

/-- **Lemma `lem:bin-tree`**: on any finite binary in-tree `G`, the blue pebbling cost of every
vertex equals its black pebbling price: `Blue(G, z) = Black(G, z)`. -/
theorem bluePrice_eq_blackPebblingPrice_of_isBinaryInTree [DecidableEq V] [Finite V]
    {G : Digraph V} (hT : IsBinaryInTree G) (z : V) : bluePrice G z = blackPebblingPrice G z :=
  le_antisymm (forcesFromEmpty_and_bluePrice_le_of_isBinaryInTree hT z).2
    (blackPebblingPrice_le_bluePrice hT.wf z)

end BinaryTreeLemma

section ProverDelayerAndTreeSpace

variable {V : Type*} [DecidableEq V]

/-- `PDWins φ k ρ` holds when Prover has a winning strategy in the Prover–Delayer game on `φ` from
partial assignment `ρ` guaranteeing that Delayer scores at most `k` points (answering `*`). -/
inductive PDWins (φ : CNF V) : ℕ → (V → Option Bool) → Prop where
  /-- Game ends immediately: `ρ` falsifies a clause `c ∈ φ`. -/
  | win {k : ℕ} {ρ : V → Option Bool} {c : Clause V} (hc : c ∈ φ)
      (hf : Clause.FalsifiedBy ρ c) : PDWins φ k ρ
  /-- Prover queries an unset variable `v`: if Delayer answers `false` or `true` (0 points),
  Prover wins within `k + 1` points; if Delayer answers `*` (1 point), Prover chooses `b : Bool`
  and wins within `k` remaining points. -/
  | query {k : ℕ} {ρ : V → Option Bool} (v : V) (hv : ρ v = none)
      (h0 : PDWins φ (k + 1) (Function.update ρ v (some false)))
      (h1 : PDWins φ (k + 1) (Function.update ρ v (some true)))
      (b : Bool) (hstar : PDWins φ k (Function.update ρ v (some b))) :
      PDWins φ (k + 1) ρ

/-- `PDWins` is monotone in the point budget `k`. -/
theorem PDWins.mono {φ : CNF V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {ρ : V → Option Bool}
    (h : PDWins φ k₁ ρ) : PDWins φ k₂ ρ := by
  induction h generalizing k₂ with
  | win hc hf => exact .win hc hf
  | query v hv _ _ b _ ih0 ih1 ihs =>
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
    exact .query v hv (ih0 (by omega)) (ih1 (by omega)) b (ihs (by omega))

/-- The optimal Prover–Delayer value `PD(φ)`: the least `k` such that `PDWins φ k (fun _ => none)`.
-/
noncomputable def pdValue (φ : CNF V) : ℕ :=
  sInf {k | PDWins φ k (fun _ => none)}

/-- The **tree-like Resolution clause space** `T-CS(φ)`: `1` if `[] ∈ φ`, and otherwise the minimum
of `d.strahler + 2` (= `Black(T_d)` = `Blue(T_d)`) over all tree-like Resolution refutations
`d : φ.Derivation []` (and `0` if `φ` is satisfiable). -/
noncomputable def treeClauseSpace (φ : CNF V) : ℕ :=
  if [] ∈ φ then 1 else sInf {s | ∃ d : φ.Derivation [], s = d.strahler + 2}

/-- Helper: a total assignment `σ` agrees with a partial assignment `ρ` on its domain. -/
private def Extends (σ : V → Bool) (ρ : V → Option Bool) : Prop :=
  ∀ v b, ρ v = some b → σ v = b

private theorem PDWins.exists_decisionTree {φ : CNF V} {k : ℕ} {ρ : V → Option Bool}
    (h : PDWins φ k ρ) :
    ∃ t : Cslib.DecisionTree V (Clause V), t.rank ≤ k ∧
      ∀ σ : V → Bool, Extends σ ρ → t.eval σ ∈ φ ∧ (t.eval σ).eval σ = false := by
  induction h with
  | @win k ρ c hc hf =>
    refine ⟨.leaf c, Nat.zero_le _, fun σ hσ =>
      ⟨hc, (Clause.eval_eq_false_iff σ c).2 fun ⟨u, a⟩ hl => ?_⟩⟩
    have := hσ u (!a) (hf (u, a) hl)
    cases a <;> simp_all
  | @query k ρ v hv _ _ b _ ih0 ih1 ihs =>
    obtain ⟨t₀, hr₀, he₀⟩ := ih0
    obtain ⟨t₁, hr₁, he₁⟩ := ih1
    obtain ⟨ts, hrs, hes⟩ := ihs
    cases b
    · refine ⟨.node v ts t₁, ?_, fun σ hσ => ?_⟩
      · rw [Cslib.DecisionTree.rank_node]; split_ifs <;> omega
      · simp only [Cslib.DecisionTree.eval]
        cases hσv : σ v
        · exact hes σ fun w a hw => by
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self] at hw; cases hw; exact hσv
            · rw [Function.update_of_ne hwv] at hw; exact hσ w a hw
        · exact he₁ σ fun w a hw => by
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self] at hw; cases hw; exact hσv
            · rw [Function.update_of_ne hwv] at hw; exact hσ w a hw
    · refine ⟨.node v t₀ ts, ?_, fun σ hσ => ?_⟩
      · rw [Cslib.DecisionTree.rank_node]; split_ifs <;> omega
      · simp only [Cslib.DecisionTree.eval]
        cases hσv : σ v
        · exact he₀ σ fun w a hw => by
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self] at hw; cases hw; exact hσv
            · rw [Function.update_of_ne hwv] at hw; exact hσ w a hw
        · exact hes σ fun w a hw => by
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self] at hw; cases hw; exact hσv
            · rw [Function.update_of_ne hwv] at hw; exact hσ w a hw

private theorem pdWins_of_decisionTree {φ : CNF V} :
    ∀ (t : Cslib.DecisionTree V (Clause V)) (ρ : V → Option Bool),
      (∀ σ : V → Bool, Extends σ ρ → t.eval σ ∈ φ ∧ (t.eval σ).eval σ = false) →
      PDWins φ t.rank ρ := by
  intro t
  induction t with
  | leaf c =>
    intro ρ ht
    let σ₀ : V → Bool := fun v => (ρ v).getD false
    have hσ₀ : Extends σ₀ ρ := fun v b hv => by simp [σ₀, hv]
    have hc : c ∈ φ := (ht σ₀ hσ₀).1
    refine .win hc fun ⟨v, s⟩ hl => ?_
    cases hρv : ρ v with
    | none =>
      let σ₁ := Function.update σ₀ v s
      have hσ₁ : Extends σ₁ ρ := fun w a hw => by
        by_cases hwv : w = v
        · subst hwv; simp [hρv] at hw
        · dsimp only [σ₁]; rw [Function.update_of_ne hwv]; exact hσ₀ w a hw
      have hfal := (Clause.eval_eq_false_iff σ₁ c).1 (ht σ₁ hσ₁).2 (v, s) hl
      simp [σ₁] at hfal
    | some a =>
      have hfal := (Clause.eval_eq_false_iff σ₀ c).1 (ht σ₀ hσ₀).2 (v, s) hl
      have : σ₀ v = a := hσ₀ v a hρv
      cases a <;> cases s <;> simp_all
  | node v t₀ t₁ ih0 ih1 =>
    intro ρ ht
    cases hρv : ρ v with
    | some b =>
      cases b
      · exact (ih0 ρ fun σ hσ => by
          simpa [Cslib.DecisionTree.eval, hσ v false hρv] using ht σ hσ).mono
          (Cslib.DecisionTree.rank_left_le_rank_node v t₀ t₁)
      · exact (ih1 ρ fun σ hσ => by
          simpa [Cslib.DecisionTree.eval, hσ v true hρv] using ht σ hσ).mono
          (Cslib.DecisionTree.rank_right_le_rank_node v t₀ t₁)
    | none =>
      have h0 := ih0 (Function.update ρ v (some false)) fun σ hσ => by
        have hσv : σ v = false := hσ v false (Function.update_self ..)
        simpa [Cslib.DecisionTree.eval, hσv] using ht σ fun w a hw =>
          hσ w a (by
            by_cases hwv : w = v
            · subst hwv; simp [hρv] at hw
            · rw [Function.update_of_ne hwv]; exact hw)
      have h1 := ih1 (Function.update ρ v (some true)) fun σ hσ => by
        have hσv : σ v = true := hσ v true (Function.update_self ..)
        simpa [Cslib.DecisionTree.eval, hσv] using ht σ fun w a hw =>
          hσ w a (by
            by_cases hwv : w = v
            · subst hwv; simp [hρv] at hw
            · rw [Function.update_of_ne hwv]; exact hw)
      have hr : (Cslib.DecisionTree.node v t₀ t₁).rank =
          if t₀.rank = t₁.rank then t₀.rank + 1 else max t₀.rank t₁.rank := rfl
      rw [hr]
      by_cases heq : t₀.rank = t₁.rank
      · simp only [heq, ↓reduceIte]
        exact .query v hρv (h0.mono (by omega)) (h1.mono (by omega)) false (heq ▸ h0)
      · simp only [heq, ↓reduceIte]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt)]
          obtain ⟨r, hr1⟩ : ∃ r, t₁.rank = r + 1 := ⟨t₁.rank - 1, by omega⟩
          rw [hr1]
          exact .query v hρv (h0.mono (by omega)) (hr1 ▸ h1) false (h0.mono (by omega))
        · rw [max_eq_left (le_of_lt hgt)]
          obtain ⟨r, hr0⟩ : ∃ r, t₀.rank = r + 1 := ⟨t₀.rank - 1, by omega⟩
          rw [hr0]
          exact .query v hρv (hr0 ▸ h0) (h1.mono (by omega)) true (h1.mono (by omega))

/-- Exact equivalence between Prover–Delayer winnability in `k` points and tree-like Resolution
derivations of Strahler number at most `k`. -/
theorem pdWins_iff_exists_derivation_strahler_le {φ : CNF V} {k : ℕ} :
    PDWins φ k (fun _ => none) ↔ ∃ d : φ.Derivation [], d.strahler ≤ k := by
  constructor
  · intro h
    obtain ⟨t, hr, ht⟩ := h.exists_decisionTree
    have hff : t.FindsFalsifiedClause φ := fun σ => ht σ fun _ _ h => by simp at h
    obtain ⟨d, -, hdr⟩ := hff.exists_derivation_rank_le
    exact ⟨d, by rw [CNF.Derivation.strahler_eq_rank_toDecisionTree]; omega⟩
  · rintro ⟨d, hd⟩
    have hff := d.findsFalsifiedClause_toDecisionTree
    exact (pdWins_of_decisionTree d.toDecisionTree (fun _ => none) fun σ _ => hff σ).mono
      (by rw [← CNF.Derivation.strahler_eq_rank_toDecisionTree]; exact hd)

/-- **Theorem `ET03`** (Esteban–Torán 2003): for every unsatisfiable CNF formula `φ` not containing
the empty clause, `treeClauseSpace φ = pdValue φ + 2`. -/
theorem treeClauseSpace_eq_pdValue_add_two {φ : CNF V} (hunsat : ¬ φ.Satisfiable)
    (hnil : [] ∉ φ) : treeClauseSpace φ = pdValue φ + 2 := by
  unfold treeClauseSpace pdValue
  simp only [hnil, ↓reduceIte]
  obtain ⟨d₀, -⟩ := CNF.exists_derivation_strahler_le hunsat
  have hne1 : {s | ∃ d : φ.Derivation [], s = d.strahler + 2}.Nonempty := ⟨_, d₀, rfl⟩
  have hne2 : {k | PDWins φ k (fun _ => none)}.Nonempty :=
    ⟨d₀.strahler, pdWins_iff_exists_derivation_strahler_le.2 ⟨d₀, le_rfl⟩⟩
  apply le_antisymm
  · obtain ⟨d, hd⟩ := pdWins_iff_exists_derivation_strahler_le.1 (Nat.sInf_mem hne2)
    have hle : sInf {s | ∃ d : φ.Derivation [], s = d.strahler + 2} ≤ d.strahler + 2 :=
      Nat.sInf_le ⟨d, rfl⟩
    omega
  · obtain ⟨d, hd⟩ := Nat.sInf_mem hne1
    have hle : sInf {k | PDWins φ k (fun _ => none)} ≤ d.strahler :=
      Nat.sInf_le (pdWins_iff_exists_derivation_strahler_le.2 ⟨d, le_rfl⟩)
    omega

/-- Tree-like clause space upper bound from a `PDWins` strategy. -/
theorem treeClauseSpace_le_of_pdWins {φ : CNF V} {k : ℕ} (h : PDWins φ k (fun _ => none)) :
    treeClauseSpace φ ≤ k + 2 := by
  by_cases hnil : [] ∈ φ
  · simp [treeClauseSpace, hnil]
  · obtain ⟨d, hd⟩ := pdWins_iff_exists_derivation_strahler_le.1 h
    unfold treeClauseSpace
    simp only [hnil, ↓reduceIte]
    have hle : sInf {s | ∃ d : φ.Derivation [], s = d.strahler + 2} ≤ d.strahler + 2 :=
      Nat.sInf_le ⟨d, rfl⟩
    omega

/-- Lower bound on `treeClauseSpace` from `¬ PDWins` (for unsatisfiable `φ` with `[] ∉ φ`). -/
theorem le_treeClauseSpace_of_not_pdWins {φ : CNF V} (hunsat : ¬ φ.Satisfiable) (hnil : [] ∉ φ)
    {k : ℕ} (h : ∀ k' < k, ¬ PDWins φ k' (fun _ => none)) : k + 2 ≤ treeClauseSpace φ := by
  rw [treeClauseSpace_eq_pdValue_add_two hunsat hnil]
  obtain ⟨d₀, -⟩ := CNF.exists_derivation_strahler_le hunsat
  have hmem : PDWins φ (pdValue φ) (fun _ => none) :=
    Nat.sInf_mem (s := {m | PDWins φ m (fun _ => none)})
      ⟨d₀.strahler, pdWins_iff_exists_derivation_strahler_le.2 ⟨d₀, le_rfl⟩⟩
  by_contra hlt
  exact h (pdValue φ) (by omega) hmem

/-- Every unsatisfiable formula has clause space bounded above by its tree-like clause space. -/
theorem refutableInSpace_treeClauseSpace {φ : CNF V} (hunsat : ¬ φ.Satisfiable) :
    φ.RefutableInSpace (treeClauseSpace φ) := by
  by_cases hnil : [] ∈ φ
  · unfold treeClauseSpace
    simp only [hnil, ↓reduceIte]
    exact ⟨[.download []], {[]}, .single _ ⟨.download hnil, by simp⟩, Finset.mem_singleton_self _⟩
  · unfold treeClauseSpace
    simp only [hnil, ↓reduceIte]
    obtain ⟨d₀, -⟩ := CNF.exists_derivation_strahler_le hunsat
    obtain ⟨d, hd⟩ := Nat.sInf_mem
      (s := {s | ∃ d : φ.Derivation [], s = d.strahler + 2}) ⟨_, d₀, rfl⟩
    rw [hd]
    exact d.refutableInSpace

end ProverDelayerAndTreeSpace

section RefutationGraphCharacterization

variable {V : Type*}

/-- A partial assignment `ρ` **satisfies** clause `c` if some literal of `c` is set to true by `ρ`.
-/
def ClauseSatisfiedBy (ρ : V → Option Bool) (c : Clause V) : Prop :=
  ∃ l ∈ c, ρ l.1 = some l.2

private theorem ClauseSatisfiedBy.update [DecidableEq V] {ρ : V → Option Bool} {c : Clause V}
    (h : ClauseSatisfiedBy ρ c) {v : V} (hv : ρ v = none) (b : Bool) :
    ClauseSatisfiedBy (Function.update ρ v (some b)) c := by
  obtain ⟨l, hl, hρl⟩ := h
  have hne : l.1 ≠ v := fun he => by rw [he, hv] at hρl; cases hρl
  exact ⟨l, hl, by rw [Function.update_of_ne hne]; exact hρl⟩

/-- A **DAG Resolution refutation graph** of a CNF formula `φ` (allowing arbitrary weakening steps
and DAG sharing of clauses). -/
structure RefutationGraph (φ : CNF V) where
  /-- Number of vertices of the refutation DAG. -/
  numVertices : ℕ
  /-- The underlying directed graph on `Fin numVertices`. -/
  graph : Digraph (Fin numVertices)
  /-- Acyclicity (well-foundedness of the predecessor relation). -/
  wf : WellFounded graph.Adj
  /-- Clause label at each vertex. -/
  clause : Fin numVertices → Clause V
  /-- Every source is an axiom of `φ`. -/
  source_mem : ∀ w : Fin numVertices, (∀ u, ¬ graph.Adj u w) → clause w ∈ φ
  /-- Soundness at every non-source vertex: any total assignment satisfying all immediate
  predecessors satisfies the vertex's clause (covers both resolution and weakening). -/
  step_sound : ∀ w : Fin numVertices, (∃ u, graph.Adj u w) → ∀ σ : V → Bool,
    (∀ u, graph.Adj u w → (clause u).eval σ = true) → (clause w).eval σ = true
  /-- The sink vertex labeled by the empty clause. -/
  sink : Fin numVertices
  /-- The sink carries the empty clause `[]`. -/
  sink_clause : clause sink = []

private theorem exists_total_extension (ρ : V → Option Bool) :
    ∃ σ : V → Bool,
      (∀ c, ClauseSatisfiedBy ρ c → c.eval σ = true) ∧
      (∀ c, Clause.FalsifiedBy ρ c → c.eval σ = false) := by
  refine ⟨fun v => (ρ v).getD false, fun c ⟨l, hl, hρl⟩ => ?_, fun c hf => ?_⟩
  · refine (Clause.eval_eq_true_iff _ c).2 ⟨l, hl, ?_⟩
    simp [hρl]
  · refine (Clause.eval_eq_false_iff _ c).2 fun ⟨u, a⟩ hl => ?_
    have := hf (u, a) hl
    cases a <;> simp_all

/-- Simulating a single blue-game query on clause `C` inside `PDWins`. -/
private theorem pdWins_query_clause [DecidableEq V] {φ : CNF V} {k : ℕ} :
    ∀ (ls : List (Literal V)) (ρ : V → Option Bool) (C : Clause V),
      (∀ l ∈ C, l ∈ ls ∨ ρ l.1 = some (!l.2)) →
      (∀ ρ', (∀ v b, ρ v = some b → ρ' v = some b) →
        ClauseSatisfiedBy ρ' C → PDWins φ k ρ') →
      (∀ ρ', (∀ v b, ρ v = some b → ρ' v = some b) →
        Clause.FalsifiedBy ρ' C → PDWins φ (k + 1) ρ') →
      PDWins φ (k + 1) ρ := by
  intro ls
  induction ls with
  | nil =>
    intro ρ C hcov _ hred
    exact hred ρ (fun _ _ h => h) fun l hl => (hcov l hl).resolve_left List.not_mem_nil
  | cons a rest ih =>
    intro ρ C hcov hblue hred
    by_cases haC : a ∈ C
    · cases hρa : ρ a.1 with
      | some val =>
        by_cases hsat : val = a.2
        · exact (hblue ρ (fun _ _ h => h) ⟨a, haC, hsat ▸ hρa⟩).mono (Nat.le_succ _)
        · have hneg : val = !a.2 := by cases val <;> cases h : a.2 <;> simp_all
          refine ih ρ C (fun l hl => ?_) hblue hred
          rcases hcov l hl with hmem | hfal
          · rcases List.mem_cons.1 hmem with rfl | hrest
            · exact Or.inr (hneg ▸ hρa)
            · exact Or.inl hrest
          · exact Or.inr hfal
      | none =>
        have hext : ∀ b : Bool, ∀ v c,
            ρ v = some c → Function.update ρ a.1 (some b) v = some c := by
          intro b v c hvc
          have hne : v ≠ a.1 := fun he => by rw [he, hρa] at hvc; cases hvc
          rw [Function.update_of_ne hne]; exact hvc
        have hsat_step : PDWins φ k (Function.update ρ a.1 (some a.2)) :=
          hblue _ (hext a.2) ⟨a, haC, Function.update_self ..⟩
        have hfal_step : PDWins φ (k + 1) (Function.update ρ a.1 (some (!a.2))) := by
          refine ih (Function.update ρ a.1 (some (!a.2))) C (fun l hl => ?_)
            (fun ρ' hρ' hs => hblue ρ' (fun v c hvc => hρ' v c (hext (!a.2) v c hvc)) hs)
            (fun ρ' hρ' hf => hred ρ' (fun v c hvc => hρ' v c (hext (!a.2) v c hvc)) hf)
          rcases hcov l hl with hmem | hfal
          · rcases List.mem_cons.1 hmem with rfl | hrest
            · exact Or.inr (Function.update_self ..)
            · exact Or.inl hrest
          · exact Or.inr (hext (!a.2) l.1 (!l.2) hfal)
        cases ha2 : a.2
        · rw [ha2] at hsat_step hfal_step
          exact .query a.1 hρa (hsat_step.mono (Nat.le_succ _)) hfal_step false hsat_step
        · rw [ha2] at hsat_step hfal_step
          exact .query a.1 hρa hfal_step (hsat_step.mono (Nat.le_succ _)) true hsat_step
    · refine ih ρ C (fun l hl => ?_) hblue hred
      rcases hcov l hl with hmem | hfal
      · rcases List.mem_cons.1 hmem with rfl | hrest
        · exact absurd hl haC
        · exact Or.inl hrest
      · exact Or.inr hfal

/-- **Core simulation for `thm:TreeCS-leq-min-RMc-RefGraph`**: `BlueWins π.graph b B R` simulates
to `PDWins φ (b - 1) ρ` whenever `ρ` satisfies every `u ∈ B` and falsifies every `r ∈ R`. -/
private theorem pdWins_of_blueWins_refutationGraph [DecidableEq V] {φ : CNF V}
    (π : RefutationGraph φ) {b : ℕ} {B R : Finset (Fin π.numVertices)}
    (h : BlueWins π.graph b B R) :
    ∀ (ρ : V → Option Bool),
      (∀ u ∈ B, ClauseSatisfiedBy ρ (π.clause u)) →
      (∀ r ∈ R, Clause.FalsifiedBy ρ (π.clause r)) →
      PDWins φ (b - 1) ρ := by
  induction h with
  | @win b B R r hr hpred =>
    intro ρ hB hR
    by_cases hsrc : ∀ u, ¬ π.graph.Adj u r
    · exact .win (π.source_mem r hsrc) (hR r hr)
    · exfalso
      push Not at hsrc
      obtain ⟨σ, hσ_sat, hσ_fal⟩ := exists_total_extension ρ
      have hsat_r := π.step_sound r hsrc σ fun u hur => hσ_sat _ (hB u (hpred u hur))
      have hfal_r := hσ_fal _ (hR r hr)
      rw [hsat_r] at hfal_r
      cases hfal_r
  | @step b B R v hvB hvR hblue hred ihB ihR =>
    intro ρ hB hR
    cases b with
    | zero =>
      cases hblue with
      | @win _ _ _ r hr hpred =>
        by_cases hsrc : ∀ u, ¬ π.graph.Adj u r
        · exact .win (π.source_mem r hsrc) (hR r hr)
        · push Not at hsrc
          have hv_fal : Clause.FalsifiedBy ρ (π.clause v) := by
            intro l hl
            cases hρl : ρ l.1 with
            | some a =>
              by_cases ha : a = !l.2
              · exact congrArg some ha
              · exfalso
                have ha' : a = l.2 := by cases a <;> cases h : l.2 <;> simp_all
                obtain ⟨σ, hσ_sat, hσ_fal⟩ := exists_total_extension ρ
                have hsat_r := π.step_sound r hsrc σ fun u hur => by
                  rcases Finset.mem_insert.1 (hpred u hur) with rfl | huB
                  · exact hσ_sat _ ⟨l, hl, ha' ▸ hρl⟩
                  · exact hσ_sat _ (hB u huB)
                have hfal_r := hσ_fal _ (hR r hr)
                rw [hsat_r] at hfal_r; cases hfal_r
            | none =>
              exfalso
              let ρ' := Function.update ρ l.1 (some l.2)
              obtain ⟨σ, hσ_sat, hσ_fal⟩ := exists_total_extension ρ'
              have hsat_r := π.step_sound r hsrc σ fun u hur => by
                rcases Finset.mem_insert.1 (hpred u hur) with rfl | huB
                · exact hσ_sat _ ⟨l, hl, Function.update_self ..⟩
                · exact hσ_sat _ ((hB u huB).update hρl l.2)
              have hfal_r := hσ_fal _ ((hR r hr).update hρl l.2)
              rw [hsat_r] at hfal_r; cases hfal_r
          refine ihR ρ hB fun r' hr' => ?_
          rcases Finset.mem_insert.1 hr' with rfl | hr''
          · exact hv_fal
          · exact hR r' hr''
    | succ b' =>
      change PDWins φ (b' + 1) ρ
      refine pdWins_query_clause (π.clause v) ρ (π.clause v) (fun l hl => Or.inl hl)
        (fun ρ' hρ' hsat => ?_) (fun ρ' hρ' hfal => ?_)
      · refine ihB ρ' (fun u hu => ?_) (fun r hr l hl => hρ' l.1 (!l.2) (hR r hr l hl))
        rcases Finset.mem_insert.1 hu with rfl | huB
        · exact hsat
        · obtain ⟨l, hl, hρl⟩ := hB u huB
          exact ⟨l, hl, hρ' l.1 l.2 hρl⟩
      · refine ihR ρ' (fun u hu => ?_) (fun r hr => ?_)
        · obtain ⟨l, hl, hρl⟩ := hB u hu
          exact ⟨l, hl, hρ' l.1 l.2 hρl⟩
        · rcases Finset.mem_insert.1 hr with rfl | hr'
          · exact hfal
          · exact fun l hl => hρ' l.1 (!l.2) (hR r hr' l hl)

/-- Turning a tree-like `φ.Derivation c` into a finite binary in-tree refutation graph whose black
pebbling price is `1` at a leaf and at most `d.strahler + 2` at an internal node. -/
private def derivationToGraphAux [DecidableEq V] {φ : CNF V} :
    {c : Clause V} → (d : φ.Derivation c) →
      Σ (n : ℕ) (G : Digraph (Fin n)) (cl : Fin n → Clause V) (root : Fin n),
        PLift (IsBinaryInTree G ∧ cl root = c ∧
          (∀ w, (∀ u, ¬ G.Adj u w) → cl w ∈ φ) ∧
          (∀ w, (∃ u, G.Adj u w) → ∀ σ, (∀ u, G.Adj u w → (cl u).eval σ = true) →
            (cl w).eval σ = true) ∧
          (∀ w, ¬ G.Adj root w) ∧
          blackPebblingPrice G root ≤ (if d.strahler = 0 then 1 else d.strahler + 2))
  | c, .mem hc =>
    ⟨1, ⟨fun _ _ => False⟩, fun _ => c, ⟨0, Nat.zero_lt_one⟩, PLift.up
      ⟨⟨⟨fun x => Acc.intro x fun _ h => h.elim⟩,
        fun _ => ⟨∅, by simp, fun _ h => h.elim⟩,
        fun _ _ _ h => h.elim⟩,
        rfl, fun _ _ => hc, fun _ ⟨_, h⟩ => h.elim, fun _ h => h.elim,
        by rw [CNF.Derivation.strahler_mem]; simp [blackPebblingPrice_eq_one_of_source]⟩⟩
  | _, .resolvent (c₁ := c₁) (c₂ := c₂) v d₁ d₂ hv₁ hv₂ => by
    obtain ⟨n₁, G₁, cl₁, r₁, ⟨hT₁, hcl₁, hsrc₁, hsnd₁, hroot₁, hbk₁⟩⟩ := derivationToGraphAux d₁
    obtain ⟨n₂, G₂, cl₂, r₂, ⟨hT₂, hcl₂, hsrc₂, hsnd₂, hroot₂, hbk₂⟩⟩ := derivationToGraphAux d₂
    let n := n₁ + n₂ + 1
    let emb₁ : Fin n₁ → Fin n := fun i => ⟨i.val, by omega⟩
    let emb₂ : Fin n₂ → Fin n := fun j => ⟨n₁ + j.val, by omega⟩
    let root : Fin n := ⟨n₁ + n₂, by omega⟩
    let G : Digraph (Fin n) :=
      ⟨fun u w =>
        (∃ a b : Fin n₁, u = emb₁ a ∧ w = emb₁ b ∧ G₁.Adj a b) ∨
        (∃ a b : Fin n₂, u = emb₂ a ∧ w = emb₂ b ∧ G₂.Adj a b) ∨
        ((u = emb₁ r₁ ∨ u = emb₂ r₂) ∧ w = root)⟩
    let cl : Fin n → Clause V := fun w =>
      if h1 : w.val < n₁ then cl₁ ⟨w.val, h1⟩
      else if h2 : w.val < n₁ + n₂ then cl₂ ⟨w.val - n₁, by omega⟩
      else c₁.resolvent c₂ v
    have hcl_emb₁ : ∀ a : Fin n₁, cl (emb₁ a) = cl₁ a := fun a => by simp [cl, emb₁, a.isLt]
    have hcl_emb₂ : ∀ a : Fin n₂, cl (emb₂ a) = cl₂ a := fun a => by
      have h1 : ¬ n₁ + a.val < n₁ := by omega
      have h2 : n₁ + a.val < n₁ + n₂ := by omega
      simp [cl, emb₂, h1, h2]
    have hcl_root : cl root = c₁.resolvent c₂ v := by
      have h1 : ¬ n₁ + n₂ < n₁ := by omega
      simp [cl, root, h1]
    have hemb₁_inj : Function.Injective emb₁ := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [emb₁] at this; exact this)
    have hemb₂_inj : Function.Injective emb₂ := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [emb₂] at this; omega)
    have hdisj12 : ∀ a b, emb₁ a ≠ emb₂ b := fun a b h => by
      have := congrArg Fin.val h; dsimp [emb₁, emb₂] at this; omega
    have hdisj1r : ∀ a, emb₁ a ≠ root := fun a h => by
      have := congrArg Fin.val h; dsimp [emb₁, root] at this; omega
    have hdisj2r : ∀ b, emb₂ b ≠ root := fun b h => by
      have := congrArg Fin.val h; dsimp [emb₂, root] at this; omega
    have hwf : WellFounded G.Adj := by
      have hacc₁ : ∀ a : Fin n₁, Acc G.Adj (emb₁ a) := fun a => by
        induction a using hT₁.wf.induction with
        | _ a ih =>
          refine Acc.intro _ fun u hu => ?_
          rcases hu with ⟨a', b', rfl, hb, hab⟩ | ⟨a', b', _, hb, _⟩ | ⟨_, hb⟩
          · exact ih a' ((hemb₁_inj hb).symm ▸ hab)
          · exact (hdisj12 a b' hb).elim
          · exact (hdisj1r a hb).elim
      have hacc₂ : ∀ a : Fin n₂, Acc G.Adj (emb₂ a) := fun a => by
        induction a using hT₂.wf.induction with
        | _ a ih =>
          refine Acc.intro _ fun u hu => ?_
          rcases hu with ⟨a', b', _, hb, _⟩ | ⟨a', b', rfl, hb, hab⟩ | ⟨_, hb⟩
          · exact (hdisj12 b' a hb.symm).elim
          · exact ih a' ((hemb₂_inj hb).symm ▸ hab)
          · exact (hdisj2r a hb).elim
      refine ⟨fun w => ?_⟩
      by_cases h1 : w.val < n₁
      · exact (show emb₁ ⟨w.val, h1⟩ = w from Fin.ext rfl) ▸ hacc₁ ⟨w.val, h1⟩
      · by_cases h2 : w.val < n₁ + n₂
        · exact (show emb₂ ⟨w.val - n₁, by omega⟩ = w from Fin.ext (by dsimp [emb₂]; omega)) ▸
            hacc₂ ⟨w.val - n₁, by omega⟩
        · have hw : w = root := Fin.ext (by dsimp [root]; omega)
          rw [hw]
          refine Acc.intro _ fun u hu => ?_
          rcases hu with ⟨_, b, _, hb, _⟩ | ⟨_, b, _, hb, _⟩ | ⟨rfl | rfl, _⟩
          · exact (hdisj1r b hb.symm).elim
          · exact (hdisj2r b hb.symm).elim
          · exact hacc₁ r₁
          · exact hacc₂ r₂
    have hin : ∀ w : Fin n, ∃ ps : Finset (Fin n), ps.card ≤ 2 ∧ ∀ u, G.Adj u w → u ∈ ps := by
      intro w
      by_cases h1 : w.val < n₁
      · obtain ⟨ps, hpc, hp⟩ := hT₁.inDeg_le_two ⟨w.val, h1⟩
        refine ⟨ps.image emb₁, Finset.card_image_le.trans hpc, fun u hu => ?_⟩
        rcases hu with ⟨a, b, rfl, hb, hab⟩ | ⟨_, b, _, hb, _⟩ | ⟨_, hb⟩
        · have hbw : b = ⟨w.val, h1⟩ :=
            Fin.ext (by have := congrArg Fin.val hb; dsimp [emb₁] at this ⊢; omega)
          exact Finset.mem_image_of_mem _ (hp a (hbw ▸ hab))
        · have := congrArg Fin.val hb; dsimp [emb₂] at this; omega
        · have := congrArg Fin.val hb; dsimp [root] at this; omega
      · by_cases h2 : w.val < n₁ + n₂
        · obtain ⟨ps, hpc, hp⟩ := hT₂.inDeg_le_two ⟨w.val - n₁, by omega⟩
          refine ⟨ps.image emb₂, Finset.card_image_le.trans hpc, fun u hu => ?_⟩
          rcases hu with ⟨_, b, _, hb, _⟩ | ⟨a, b, rfl, hb, hab⟩ | ⟨_, hb⟩
          · have := congrArg Fin.val hb; dsimp [emb₁] at this; omega
          · have hbw : b = ⟨w.val - n₁, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hb; dsimp [emb₂] at this ⊢; omega)
            exact Finset.mem_image_of_mem _ (hp a (hbw ▸ hab))
          · have := congrArg Fin.val hb; dsimp [root] at this; omega
        · refine ⟨{emb₁ r₁, emb₂ r₂}, Finset.card_le_two, fun u hu => ?_⟩
          rcases hu with ⟨_, b, _, hb, _⟩ | ⟨_, b, _, hb, _⟩ | ⟨rfl | rfl, _⟩
          · have := congrArg Fin.val hb; dsimp [emb₁] at this; omega
          · have := congrArg Fin.val hb; dsimp [emb₂] at this; omega
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hout : ∀ u v₁ v₂, G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂ := by
      intro u v₁ v₂ h₁ h₂
      rcases h₁ with ⟨a₁, b₁, rfl, rfl, hab₁⟩ | ⟨a₁, b₁, rfl, rfl, hab₁⟩ | ⟨rfl | rfl, rfl⟩ <;>
      rcases h₂ with ⟨a₂, b₂, hu, rfl, hab₂⟩ | ⟨a₂, b₂, hu, rfl, hab₂⟩ | ⟨hu | hu, rfl⟩
      · exact congrArg emb₁ (hT₁.outDeg_le_one a₁ b₁ b₂ hab₁ (hemb₁_inj hu ▸ hab₂))
      · exact (hdisj12 a₁ a₂ hu).elim
      · exact (hroot₁ b₁ ((hemb₁_inj hu).symm ▸ hab₁)).elim
      · exact (hdisj12 a₁ r₂ hu).elim
      · exact (hdisj12 a₂ a₁ hu.symm).elim
      · exact congrArg emb₂ (hT₂.outDeg_le_one a₁ b₁ b₂ hab₁ (hemb₂_inj hu ▸ hab₂))
      · exact (hdisj12 r₁ a₁ hu.symm).elim
      · exact (hroot₂ b₁ ((hemb₂_inj hu).symm ▸ hab₁)).elim
      · exact (hroot₁ b₂ (hemb₁_inj hu.symm ▸ hab₂)).elim
      · exact (hdisj12 r₁ a₂ hu).elim
      · rfl
      · rfl
      · exact (hdisj12 a₂ r₂ hu.symm).elim
      · exact (hroot₂ b₂ (hemb₂_inj hu.symm ▸ hab₂)).elim
      · rfl
      · rfl
    have hlift : ∀ {m : ℕ} {H : Digraph (Fin m)} (f : Fin m → Fin n),
        Function.Injective f →
        (∀ u b, G.Adj u (f b) → ∃ a, u = f a ∧ H.Adj a b) →
        ∀ {s : ℕ} {x : Fin m}, BlackPebblable H s x → BlackPebblable G s (f x) := by
      intro m H f hfinj hpred_f s x ⟨ms, C, hC, hxC⟩
      have hm : ∀ {C₁ C₂ : Finset (Fin m)} {ms : List (Move (Fin m))},
          (blackPebbleGame H s).MTr C₁ ms C₂ →
          ∃ ms', (blackPebbleGame G s).MTr (C₁.image f) ms' (C₂.image f) := by
        intro C₁ C₂ ms htr
        induction htr with
        | refl => exact ⟨[], .refl⟩
        | @stepL A mv B ms D hstep _ ih =>
          obtain ⟨ms', hms'⟩ := ih
          have hcard' : (B.image f).card ≤ s := Finset.card_image_le.trans hstep.2
          cases hstep.1 with
          | @place y hy =>
            refine ⟨.place (f y) :: ms', .stepL ⟨?_, hcard'⟩ hms'⟩
            rw [Finset.image_insert]
            refine .place fun u hu => ?_
            obtain ⟨a, rfl, hay⟩ := hpred_f u y hu
            exact Finset.mem_image_of_mem f (hy a hay)
          | @remove y =>
            refine ⟨.remove (f y) :: ms', .stepL ⟨?_, hcard'⟩ hms'⟩
            rw [Finset.image_erase hfinj]
            exact .remove
      obtain ⟨ms', hms'⟩ := hm hC
      rw [Finset.image_empty] at hms'
      exact ⟨ms', C.image f, hms', Finset.mem_image_of_mem f hxC⟩
    have hpeb₁ : BlackPebblable G (blackPebblingPrice G₁ r₁) (emb₁ r₁) :=
      hlift emb₁ hemb₁_inj (fun u b hu => by
        rcases hu with ⟨a, b', rfl, hb, hab⟩ | ⟨_, b', _, hb, _⟩ | ⟨_, hb⟩
        · exact ⟨a, rfl, (hemb₁_inj hb).symm ▸ hab⟩
        · exact (hdisj12 b b' hb).elim
        · exact (hdisj1r b hb).elim)
        (blackPebblable_blackPebblingPrice (blackPebblable_fintypeCard hT₁.wf r₁))
    have hpeb₂ : BlackPebblable G (blackPebblingPrice G₂ r₂) (emb₂ r₂) :=
      hlift emb₂ hemb₂_inj (fun u b hu => by
        rcases hu with ⟨_, b', _, hb, _⟩ | ⟨a, b', rfl, hb, hab⟩ | ⟨_, hb⟩
        · exact (hdisj12 b' b hb.symm).elim
        · exact ⟨a, rfl, (hemb₂_inj hb).symm ▸ hab⟩
        · exact (hdisj2r b hb).elim)
        (blackPebblable_blackPebblingPrice (blackPebblable_fintypeCard hT₂.wf r₂))
    set sr := (CNF.Derivation.resolvent v d₁ d₂ hv₁ hv₂).strahler
    have hsr_def : sr = if d₁.strahler = d₂.strahler then d₁.strahler + 1
        else max d₁.strahler d₂.strahler := rfl
    have hsr_pos : sr ≠ 0 := by rw [hsr_def]; split_ifs <;> omega
    have hbk_root : blackPebblingPrice G root ≤ (if sr = 0 then 1 else sr + 2) := by
      simp only [hsr_pos, ↓reduceIte]
      have hcomp : ∀ {a c : Fin n} {ba bc : ℕ}, (∀ u, G.Adj u root → u = a ∨ u = c) →
          BlackPebblable G ba a → BlackPebblable G bc c →
          ba ≤ sr + 2 → bc + 1 ≤ sr + 2 → BlackPebblable G (sr + 2) root := by
        intro a c ba bc hpr ha hc hba hbc
        obtain ⟨ms₁, h₁⟩ := blackPebblable_iff_exists_mTr_singleton.1 ha
        obtain ⟨ms₂, h₂⟩ := blackPebblable_iff_exists_mTr_singleton.1 hc
        obtain ⟨ms₂', h₂'⟩ := exists_blackPebbleGame_mTr_union h₂ {a}
        rw [Finset.empty_union, Finset.card_singleton] at h₂'
        have hstep_r : (blackPebbleGame G (sr + 2)).Tr ({c} ∪ {a}) (.place root)
            (insert root ({c} ∪ {a})) := by
          refine ⟨.place fun u hu => ?_, ?_⟩
          · rcases hpr u hu with rfl | rfl
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · have hcu : ({c} ∪ {a} : Finset (Fin n)).card ≤ 2 :=
              (Finset.card_union_le _ _).trans (by simp)
            exact (Finset.card_insert_le _ _).trans (by omega)
        exact ⟨ms₁ ++ ms₂' ++ [.place root], insert root ({c} ∪ {a}),
          Cslib.LTS.MTr.stepR _ (Cslib.LTS.MTr.comp _ (blackPebbleGame_mTr_mono hba h₁)
            (blackPebbleGame_mTr_mono hbc h₂')) hstep_r, Finset.mem_insert_self _ _⟩
      have hpr_root : ∀ u, G.Adj u root → u = emb₁ r₁ ∨ u = emb₂ r₂ := fun u hu => by
        rcases hu with ⟨_, b, _, hb, _⟩ | ⟨_, b, _, hb, _⟩ | ⟨h, _⟩
        · exact (hdisj1r b hb.symm).elim
        · exact (hdisj2r b hb.symm).elim
        · exact h
      refine blackPebblingPrice_le ?_
      by_cases hle : d₂.strahler ≤ d₁.strahler
      · exact hcomp hpr_root hpeb₁ hpeb₂ (by split_ifs at hbk₁ hsr_def <;> omega)
          (by split_ifs at hbk₂ hsr_def <;> omega)
      · exact hcomp (fun u hu => (hpr_root u hu).symm) hpeb₂ hpeb₁
          (by split_ifs at hbk₂ hsr_def <;> omega) (by split_ifs at hbk₁ hsr_def <;> omega)
    refine ⟨n, G, cl, root, PLift.up ⟨⟨hwf, hin, hout⟩, hcl_root, ?_, ?_, ?_, hbk_root⟩⟩
    · intro w hw
      by_cases h1 : w.val < n₁
      · have hweq : w = emb₁ ⟨w.val, h1⟩ := Fin.ext rfl
        rw [hweq, hcl_emb₁]
        exact hsrc₁ _ fun a ha => hw (emb₁ a) (hweq ▸ Or.inl ⟨a, _, rfl, rfl, ha⟩)
      · by_cases h2 : w.val < n₁ + n₂
        · have hweq : w = emb₂ ⟨w.val - n₁, by omega⟩ := Fin.ext (by dsimp [emb₂]; omega)
          rw [hweq, hcl_emb₂]
          exact hsrc₂ _ fun a ha => hw (emb₂ a) (hweq ▸ Or.inr (Or.inl ⟨a, _, rfl, rfl, ha⟩))
        · have hweq : w = root := Fin.ext (by dsimp [root]; omega)
          exact (hw (emb₁ r₁) (Or.inr (Or.inr ⟨Or.inl rfl, hweq⟩))).elim
    · intro w ⟨u, hu⟩ σ hσ
      by_cases h1 : w.val < n₁
      · have hweq : w = emb₁ ⟨w.val, h1⟩ := Fin.ext rfl
        rw [hweq, hcl_emb₁]
        have hex₁ : ∃ a, G₁.Adj a ⟨w.val, h1⟩ := by
          rw [hweq] at hu
          rcases hu with ⟨a, b, _, hb, hab⟩ | ⟨_, b, _, hb, _⟩ | ⟨_, hb⟩
          · exact ⟨a, (hemb₁_inj hb).symm ▸ hab⟩
          · exact (hdisj12 _ b hb).elim
          · exact (hdisj1r _ hb).elim
        exact hsnd₁ _ hex₁ σ fun a ha => by
          simpa [hcl_emb₁] using hσ (emb₁ a) (hweq ▸ Or.inl ⟨a, _, rfl, rfl, ha⟩)
      · by_cases h2 : w.val < n₁ + n₂
        · have hweq : w = emb₂ ⟨w.val - n₁, by omega⟩ := Fin.ext (by dsimp [emb₂]; omega)
          rw [hweq, hcl_emb₂]
          have hex₂ : ∃ a, G₂.Adj a ⟨w.val - n₁, by omega⟩ := by
            rw [hweq] at hu
            rcases hu with ⟨_, b, _, hb, _⟩ | ⟨a, b, _, hb, hab⟩ | ⟨_, hb⟩
            · exact (hdisj12 b _ hb.symm).elim
            · exact ⟨a, (hemb₂_inj hb).symm ▸ hab⟩
            · exact (hdisj2r _ hb).elim
          exact hsnd₂ _ hex₂ σ fun a ha => by
            simpa [hcl_emb₂] using hσ (emb₂ a) (hweq ▸ Or.inr (Or.inl ⟨a, _, rfl, rfl, ha⟩))
        · have hweq : w = root := Fin.ext (by dsimp [root]; omega)
          rw [hweq, hcl_root]
          have h1s : c₁.eval σ = true := by
            simpa [hcl_emb₁, hcl₁] using hσ (emb₁ r₁) (hweq ▸ Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))
          have h2s : c₂.eval σ = true := by
            simpa [hcl_emb₂, hcl₂] using hσ (emb₂ r₂) (hweq ▸ Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))
          exact Clause.eval_resolvent v h1s h2s
    · intro w hw
      rcases hw with ⟨a, _, ha, _, _⟩ | ⟨a, _, ha, _, _⟩ | ⟨ha | ha, _⟩
      · exact hdisj1r a ha.symm
      · exact hdisj2r a ha.symm
      · exact hdisj1r r₁ ha.symm
      · exact hdisj2r r₂ ha.symm

/-- **Theorem `thm:TreeCS-leq-min-RMc-RefGraph`**: for any unsatisfiable CNF formula `φ`, the
tree-like Resolution clause space `T-CS(φ)` equals the minimum of `Blue(G_π)` over all DAG
Resolution refutation graphs `π` of `φ`. -/
theorem treeClauseSpace_eq_min_bluePrice_refutationGraph [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) :
    treeClauseSpace φ = sInf {k | ∃ π : RefutationGraph φ, k = bluePrice π.graph π.sink} := by
  have hex_ub : ∃ π : RefutationGraph φ, bluePrice π.graph π.sink ≤ treeClauseSpace φ := by
    by_cases hnil : [] ∈ φ
    · obtain ⟨n, G, cl, root, ⟨hT, hcl, hsrc, hsnd, _, hbk⟩⟩ :=
        derivationToGraphAux (CNF.Derivation.mem hnil)
      refine ⟨⟨n, G, hT.wf, cl, hsrc, hsnd, root, hcl⟩, ?_⟩
      rw [bluePrice_eq_blackPebblingPrice_of_isBinaryInTree hT root]
      unfold treeClauseSpace
      simp only [hnil, ↓reduceIte, CNF.Derivation.strahler_mem] at hbk ⊢
      exact hbk
    · obtain ⟨d₀, -⟩ := CNF.exists_derivation_strahler_le hunsat
      obtain ⟨d, hd⟩ := Nat.sInf_mem (s := {s | ∃ d : φ.Derivation [], s = d.strahler + 2})
        ⟨_, d₀, rfl⟩
      obtain ⟨n, G, cl, root, ⟨hT, hcl, hsrc, hsnd, _, hbk⟩⟩ := derivationToGraphAux d
      refine ⟨⟨n, G, hT.wf, cl, hsrc, hsnd, root, hcl⟩, ?_⟩
      rw [bluePrice_eq_blackPebblingPrice_of_isBinaryInTree hT root]
      unfold treeClauseSpace
      simp only [hnil, ↓reduceIte]
      rw [hd]
      split_ifs at hbk <;> omega
  obtain ⟨π₀, hπ₀⟩ := hex_ub
  apply le_antisymm
  · refine le_csInf ⟨_, π₀, rfl⟩ ?_
    rintro _ ⟨π, rfl⟩
    obtain ⟨h1, hwin⟩ := blueWins_bluePriceFrom_sub_one (Finset.notMem_empty π.sink)
      (exists_blueWins π.wf ∅ π.sink).choose_spec
    have hpd : PDWins φ (bluePrice π.graph π.sink - 1 - 1) (fun _ => none) :=
      pdWins_of_blueWins_refutationGraph π hwin (fun _ => none)
        (fun _ hu => absurd hu (Finset.notMem_empty _))
        (fun r hr => by
          rw [Finset.mem_singleton.1 hr, π.sink_clause]
          exact Clause.falsifiedBy_nil _)
    by_cases hnil : [] ∈ φ
    · unfold treeClauseSpace; simp only [hnil, ↓reduceIte]; exact h1
    · have hge2 : 2 ≤ bluePrice π.graph π.sink := by
        by_contra hlt
        have heq1 : bluePriceFrom π.graph ∅ π.sink = 1 := by
          rw [bluePrice_eq_bluePriceFrom] at hlt; omega
        rw [heq1, Nat.sub_self] at hwin
        cases hwin with
        | win hr hpred =>
          have hrs : _ = π.sink := Finset.mem_singleton.1 hr
          rw [hrs] at hpred
          have hsrc : ∀ u, ¬ π.graph.Adj u π.sink := fun u hu => Finset.notMem_empty u (hpred u hu)
          exact hnil (π.sink_clause ▸ π.source_mem π.sink hsrc)
      exact (treeClauseSpace_le_of_pdWins hpd).trans (by omega)
  · have hle : sInf {k | ∃ π : RefutationGraph φ, k = bluePrice π.graph π.sink} ≤
        bluePrice π₀.graph π₀.sink := Nat.sInf_le ⟨π₀, rfl⟩
    exact hle.trans hπ₀

end RefutationGraphCharacterization

end Papers.arxiv_2608_06443
