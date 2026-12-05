/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.FlameDecomposition
public import Papers.arxiv_2602_01184.Flames
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.Tactic.FinCases
import Papers.arxiv_2602_01184.CountableExtension

/-!
# Main Flame Well-Ordering Theorem and Szeszlér Branching Decomposition

Proves the main transfinite well-ordering theorem of Jankó–Joó (*Well-order a flame*,
`arXiv:2602.01184v1`) for rooted directed multigraphs of arbitrary cardinality
(`exists_wellOrder_isFlameIn`), bridges Szeszlér's finite flame branching decomposition theorem to
`DirectedMultigraph` (`exists_chain_isFlameIn_szeszler`), and supplies concrete finite and infinite
flame witnesses (`fin3Parallel_wellOrder_witness`, `natLadderGraph`, `natLadderGraph_isFlame`,
`natLadderGraph_wellOrder_witness`).

## Main declarations

- **Szeszlér's finite flame branching decomposition on `DirectedMultigraph`**:
  `exists_chain_isFlameIn_szeszler`.
- **Main transfinite flame well-ordering theorem**: `exists_wellOrder_isFlameIn`.
- **Concrete finite and infinite flame witnesses**: `fin3Parallel_wellOrder_witness`,
  `natLadderGraph`, `natLadderGraph_src`, `natLadderGraph_tgt`, `natLadderGraph_isFlame`,
  `natLadderGraph_wellOrder_witness`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 1 &
Section 4):
- Theorem `\label{thm: szesz}` (Section 1, lines 140–146):
  `exists_chain_isFlameIn_szeszler`.
- Theorem `\label{thm: main}` (Section 1, lines 158–163; Section 4, lines 773–793):
  `exists_wellOrder_isFlameIn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk
open scoped Cardinal

/-! ### 1. Szeszlér's Flame Branching Decomposition on `DirectedMultigraph` -/

section SzeszlerBridge

universe u v

private theorem arrowFinset_sdiff {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : DirectedMultigraph V E) (F₁ F₂ : Set E) :
    arrowFinset G (F₁ \ F₂) = arrowFinset G F₁ \ arrowFinset G F₂ := by
  ext a
  simp only [mem_arrowFinset, Finset.mem_sdiff, Set.mem_sdiff]

private theorem arrowFinset_preimage_eq {V : Type u} {E : Type v} [Fintype E]
    (G : DirectedMultigraph V E) (A : Finset (Σ u w, G.ArrowHom u w)) :
    arrowFinset G {e : E | toArrow G e ∈ A} = A := by
  ext ⟨u, w, e, hs, ht⟩
  simp only [mem_arrowFinset, Set.mem_ofPred_eq]
  have hto : toArrow G e = ⟨u, w, ⟨e, hs, ht⟩⟩ := by
    subst hs; subst ht; rfl
  rw [hto]

/-- For every finite loopless `r`-rooted directed multigraph `G = (V, E)` and maximum non-root
local edge-connectivity `m := max_{v ≠ r} λ_G(r, v)`, there exists a monotone chain of edge subsets
`∅ = F 0 ⊆ F 1 ⊆ ⋯ ⊆ F m` such that for each `i : Fin m`, `(V, F (i + 1))` is a flame with local
edge-connectivity `min (λ_G(r, v)) (i + 1)` from `r` to every `v ≠ r`, and `F (i + 1) \ F i` forms
a branching. -/
theorem exists_chain_isFlameIn_szeszler {V : Type u} {E : Type v}
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {r : V} (hG : G.IsLoopless) (hr : G.IsRooted r) :
    let E₀ := arrowFinset G Set.univ
    let m := ((Finset.univ : Finset V).erase r).sup (TauCeti.ArrowSubgraph.localEdgeConn E₀ r)
    ∃ F : Fin (m + 1) → Set E,
      F 0 = ∅ ∧ Monotone F ∧
      (∀ i : Fin m, IsFlameIn G r (F i.succ)) ∧
      (∀ i : Fin m, ∀ v ∈ (Finset.univ : Finset V).erase r,
        TauCeti.ArrowSubgraph.localEdgeConn (arrowFinset G (F i.succ)) r v =
          min (TauCeti.ArrowSubgraph.localEdgeConn E₀ r v) (i.1 + 1)) ∧
      (∀ i : Fin m, TauCeti.IsBranching (arrowFinset G (F i.succ \ F i.castSucc))) := by
  classical
  intro E₀ m
  obtain ⟨A, hA0, hAmono, -, hAflame, -, hAconn, hAbr⟩ :=
    Combinatorics.Network.exists_chain_isFlame_isBranching_sdiff E₀ r
  let F : Fin (m + 1) → Set E := fun i ↦ {e : E | toArrow G e ∈ A i}
  have hFA : ∀ i, arrowFinset G (F i) = A i := fun i ↦ arrowFinset_preimage_eq G (A i)
  refine ⟨F, ?_, fun i j hij e he ↦ hAmono hij he, fun i ↦ ?_, fun i v hv ↦ ?_, fun i ↦ ?_⟩
  · ext e; simp [F, hA0]
  · rw [isFlameIn_iff_arrowSubgraph_isFlame]
    exact ⟨isLoopless_restrict hG _, isRooted_restrict hr _, (hFA i.succ).symm ▸ hAflame i⟩
  · rw [hFA i.succ]; exact hAconn i v hv
  · rw [arrowFinset_sdiff, hFA i.succ, hFA i.castSucc]
    exact hAbr i

end SzeszlerBridge

/-! ### 2. Main Well-Ordering Theorem for Arbitrary Flames -/

section MainWellOrdering

universe u v

private lemma prod_lex_isWellOrder {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (hr : IsWellOrder α r) (hs : IsWellOrder β s) :
    IsWellOrder (α × β) (Prod.Lex r s) := by
  let := hr; let := hs
  refine { toTrichotomous := ⟨fun a b h1 h2 ↦ ?_⟩, wf := WellFounded.prod_lex hr.wf hs.wf }
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  rcases trichotomous_of r a₁ b₁ with ha | rfl | ha
  · exact (h1 (Prod.Lex.left _ _ ha)).elim
  · rcases trichotomous_of s a₂ b₂ with hb | rfl | hb
    · exact (h1 (Prod.Lex.right _ hb)).elim
    · rfl
    · exact (h2 (Prod.Lex.right _ hb)).elim
  · exact (h2 (Prod.Lex.left _ _ ha)).elim

private lemma mk_iUnion_prec_lt_of_uncountable {E : Type v}
    (hinf : ℵ₀ < #E) {prec : E → E → Prop}
    (hwo : IsWellOrder E prec) (hord : (#E).ord = Ordinal.type prec)
    (α : E) (f : ∀ β : E, prec β α → Set E) (hf : ∀ β h, #(f β h) ≤ ℵ₀) :
    #(⋃ β : {b : E | prec b α}, f β.1 β.2) < #E := by
  let := hwo
  by_cases hne : Nonempty {b : E | prec b α}
  · have h1 : #(⋃ β : {b : E | prec b α}, f β.1 β.2) ≤ #{b : E | prec b α} * ℵ₀ := by
      calc #(⋃ β : {b : E | prec b α}, f β.1 β.2)
          ≤ Cardinal.sum (fun β : {b : E | prec b α} ↦ #(f β.1 β.2)) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ #{b : E | prec b α} * ⨆ β : {b : E | prec b α}, #(f β.1 β.2) := by
            have hsum := Cardinal.sum_le_lift_mk_mul_iSup
              (fun β : {b : E | prec b α} ↦ #(f β.1 β.2))
            simpa only [Cardinal.lift_id] using hsum
        _ ≤ #{b : E | prec b α} * ℵ₀ :=
            mul_le_mul_right (ciSup_le fun _ ↦ hf _ _) _
    have hlt_seg : #{b : E | prec b α} < #E := by
      have hcard : #{b : E | prec b α} = (Ordinal.typein prec α).card := by
        rw [Ordinal.card_typein]; rfl
      rw [hcard, ← Cardinal.lt_ord, hord]
      exact Ordinal.typein_lt_type prec α
    exact h1.trans_lt (Cardinal.mul_lt_of_lt hinf.le hlt_seg hinf)
  · have hemp : (⋃ β : {b : E | prec b α}, f β.1 β.2) = ∅ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun β ↦ (hne ⟨β⟩).elim
    rw [hemp, Cardinal.mk_eq_zero]
    exact lt_trans Cardinal.aleph0_pos hinf

private theorem exists_wellOrder_isFlameIn_of_uncountable {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r : V} (hflame : IsFlame G r) (hunc : ¬ Countable E) :
    ∃ lt : E → E → Prop, ∃ _ : IsWellOrder E lt, Ordinal.type lt = (#E).ord ∧
      ∀ F : Set E, (∀ x y, y ∈ F → lt x y → x ∈ F) → IsFlameIn G r F := by
  classical
  have hinf : ℵ₀ < #E := lt_of_not_ge fun hle ↦
    hunc (Cardinal.mk_le_aleph0_iff.mp hle)
  obtain ⟨P, hP⟩ := hflame.exists_isFlamePathSystem
  have hG := hflame.isLoopless
  have hr := hflame.isRooted
  obtain ⟨prec, hwo_prec, hord⟩ := Cardinal.exists_ord_eq E
  let := hwo_prec
  let StepType : E → Type v := fun _ ↦ ℕ → E
  let stepFn : ∀ α : E, (∀ β : E, prec β α → StepType β) → StepType α := fun α prev ↦
    let Fb : Set E := ⋃ β : {b : E | prec b α}, Set.range (prev β.1 β.2)
    if hresp : IsPRespecting G P Fb then
      if hne : Fbᶜ.Nonempty then
        let e : E := hwo_prec.wf.min Fbᶜ hne
        have he : e ∉ Fb := hwo_prec.wf.min_mem Fbᶜ hne
        (exists_nat_chain_isFlameIn_of_isPRespecting hG hr hP hresp he).choose
      else fun _ ↦ α
    else fun _ ↦ α
  let seq : E → ℕ → E := hwo_prec.wf.fix stepFn
  let Fb : E → Set E := fun α ↦ ⋃ β : {b : E | prec b α}, Set.range (seq β.1)
  have hseq_eq : ∀ α, seq α = stepFn α (fun β _ ↦ seq β) :=
    fun α ↦ WellFounded.fix_eq hwo_prec.wf stepFn α
  have hFb_card : ∀ α : E, #(Fb α) < #E := fun α ↦
    mk_iUnion_prec_lt_of_uncountable hinf hwo_prec hord α (fun β _ ↦ Set.range (seq β))
      (fun β _ ↦ by
        have h1 := Cardinal.mk_range_le_lift (f := seq β)
        simpa only [Cardinal.mk_denumerable, Cardinal.lift_aleph0, Cardinal.lift_uzero] using h1)
  have hFb_compl_ne : ∀ α : E, (Fb α)ᶜ.Nonempty := fun α ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hlt := hFb_card α
    rw [hemp, Cardinal.mk_univ] at hlt
    exact lt_irrefl _ hlt
  have hstep_props : ∀ α : E,
      IsPRespecting G P (Fb α) ∧
      (∀ k, seq α k ∉ Fb α) ∧
      (∃ k, seq α k = hwo_prec.wf.min (Fb α)ᶜ (hFb_compl_ne α)) ∧
      (∀ m : ℕ, IsFlameIn G r (Fb α ∪ {seq α k | k ≤ m})) ∧
      IsPRespecting G P (Fb α ∪ Set.range (seq α)) := by
    intro α
    induction α using hwo_prec.wf.induction with
    | h α ih =>
      have hFb_resp : IsPRespecting G P (Fb α) := by
        rintro e he
        obtain ⟨⟨β, hβα⟩, hmem⟩ := Set.mem_iUnion.mp he
        have hβ := (ih β hβα).2.2.2.2 e (Or.inr hmem)
        intro a ha
        rcases hβ ha with haFb | haS
        · obtain ⟨⟨γ, hγβ⟩, hγm⟩ := Set.mem_iUnion.mp haFb
          exact Set.mem_iUnion.mpr ⟨⟨γ, trans hγβ hβα⟩, hγm⟩
        · exact Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, haS⟩
      have hne := hFb_compl_ne α
      have hspec := (exists_nat_chain_isFlameIn_of_isPRespecting hG hr hP hFb_resp
        (hwo_prec.wf.min_mem (Fb α)ᶜ hne)).choose_spec
      have hseq_def : seq α = (exists_nat_chain_isFlameIn_of_isPRespecting hG hr hP hFb_resp
          (hwo_prec.wf.min_mem (Fb α)ᶜ hne)).choose := by
        rw [hseq_eq α]
        dsimp only [stepFn]
        rw [dite_eq_left_of_eq_true (eq_true hFb_resp), dite_eq_left_of_eq_true (eq_true hne)]
      rw [hseq_def]
      exact ⟨hFb_resp, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  have hcover : ∀ x : E, ∃ α : E, x ∈ Set.range (seq α) := by
    intro x
    by_contra hnot
    have hx_not_Fb : ∀ α : E, x ∉ Fb α := fun α hx ↦ by
      obtain ⟨⟨β, _⟩, hmem⟩ := Set.mem_iUnion.mp hx
      exact hnot ⟨β, hmem⟩
    let m : E → E := fun α ↦ hwo_prec.wf.min (Fb α)ᶜ (hFb_compl_ne α)
    have hm_le : ∀ α : E, m α = x ∨ prec (m α) x := fun α ↦ by
      rcases trichotomous_of prec (m α) x with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl heq
      · exact absurd hgt (hwo_prec.wf.not_lt_min (Fb α)ᶜ (hx_not_Fb α))
    have hm_inj : Function.Injective m := fun α β heq ↦ by
      rcases trichotomous_of prec α β with hlt | rfl | hgt
      · obtain ⟨k, hk⟩ := (hstep_props α).2.2.1
        have hm_in_Fb : m α ∈ Fb β :=
          Set.mem_iUnion.mpr ⟨⟨α, hlt⟩, ⟨k, hk⟩⟩
        have hm_in_Fb' : m β ∈ Fb β := heq ▸ hm_in_Fb
        exact absurd hm_in_Fb' (hwo_prec.wf.min_mem (Fb β)ᶜ (hFb_compl_ne β))
      · rfl
      · obtain ⟨k, hk⟩ := (hstep_props β).2.2.1
        have hm_in_Fb : m β ∈ Fb α :=
          Set.mem_iUnion.mpr ⟨⟨β, hgt⟩, ⟨k, hk⟩⟩
        have hm_in_Fb' : m α ∈ Fb α := heq.symm ▸ hm_in_Fb
        exact absurd hm_in_Fb' (hwo_prec.wf.min_mem (Fb α)ᶜ (hFb_compl_ne α))
    have hcard_le : #E ≤ #{y : E | y = x ∨ prec y x} := by
      let g : E → {y : E | y = x ∨ prec y x} := fun α ↦ ⟨m α, hm_le α⟩
      exact @Cardinal.mk_le_of_injective _ _ g fun _ _ h ↦ hm_inj (congrArg Subtype.val h)
    have hcard_seg : #{y : E | prec y x} < #E := by
      have hcard : #{y : E | prec y x} = (Ordinal.typein prec x).card := by
        rw [Ordinal.card_typein]; rfl
      rw [hcard, ← Cardinal.lt_ord, hord]
      exact Ordinal.typein_lt_type prec x
    have hset_eq : {y : E | y = x ∨ prec y x} = insert x {y : E | prec y x} := by
      ext y; simp [Set.mem_insert_iff]
    rw [hset_eq] at hcard_le
    have hlt_ins : #(insert x {y : E | prec y x} : Set E) < #E := by
      calc #(insert x {y : E | prec y x} : Set E)
          ≤ #{y : E | prec y x} + 1 := by
            have := Cardinal.mk_union_le ({x} : Set E) {y : E | prec y x}
            rw [← Set.insert_eq, Cardinal.mk_singleton] at this
            simpa only [add_comm] using this
        _ < #E := Cardinal.add_lt_of_lt hinf.le hcard_seg (lt_trans Cardinal.one_lt_aleph0 hinf)
    exact not_lt_of_ge hcard_le hlt_ins
  have hrange_disj : ∀ {α β : E}, α ≠ β → Disjoint (Set.range (seq α)) (Set.range (seq β)) := by
    intro α β hne
    rw [Set.disjoint_left]
    rintro x ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
    rcases trichotomous_of prec α β with hlt | rfl | hgt
    · exact (hstep_props β).2.1 k₂ (hk₂ ▸ Set.mem_iUnion.mpr ⟨⟨α, hlt⟩, ⟨k₁, rfl⟩⟩)
    · exact hne rfl
    · exact (hstep_props α).2.1 k₁ (Set.mem_iUnion.mpr ⟨⟨β, hgt⟩, ⟨k₂, hk₂⟩⟩)
  let st : E → E := fun x ↦ (hcover x).choose
  have hst_mem : ∀ x, x ∈ Set.range (seq (st x)) := fun x ↦ (hcover x).choose_spec
  have hst_unique : ∀ {x α : E}, x ∈ Set.range (seq α) → st x = α := fun {x α} hx ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hrange_disj hne) (hst_mem x) hx
  let ix : E → ℕ := fun x ↦ Nat.find (hst_mem x)
  have hix_spec : ∀ x, seq (st x) (ix x) = x := fun x ↦ Nat.find_spec (hst_mem x)
  have hix_min : ∀ x {k : ℕ}, k < ix x → seq (st x) k ≠ x := fun x _ hlt ↦
    Nat.find_min (hst_mem x) hlt
  let pos : E → E × ℕ := fun x ↦ (st x, ix x)
  have hpos_inj : Function.Injective pos := fun x y heq ↦ by
    have h1 : st x = st y := congrArg Prod.fst heq
    have h2 : ix x = ix y := congrArg Prod.snd heq
    calc x = seq (st x) (ix x) := (hix_spec x).symm
      _ = seq (st y) (ix y) := by rw [h1, h2]
      _ = y := hix_spec y
  let ltProd : E × ℕ → E × ℕ → Prop := Prod.Lex prec (· < ·)
  have hwo_prod : IsWellOrder (E × ℕ) ltProd := prod_lex_isWellOrder hwo_prec inferInstance
  let lt : E → E → Prop := fun x y ↦ ltProd (pos x) (pos y)
  have hwo : IsWellOrder E lt := RelEmbedding.isWellOrder
    (⟨⟨pos, hpos_inj⟩, Iff.rfl⟩ : RelEmbedding lt ltProd)
  have hinit_flame : ∀ x : E, IsFlameIn G r {y : E | lt y x} := fun x ↦ by
    cases hix : ix x with
    | zero =>
      have hset : {y : E | lt y x} = Fb (st x) := by
        ext y
        simp only [lt, ltProd, pos, Prod.lex_def, Set.mem_ofPred_eq, hix, Nat.not_lt_zero,
          and_false, or_false]
        constructor
        · intro hlt
          exact Set.mem_iUnion.mpr ⟨⟨st y, hlt⟩, hst_mem y⟩
        · intro hyFb
          obtain ⟨⟨β, hβ⟩, hmem⟩ := Set.mem_iUnion.mp hyFb
          rwa [hst_unique hmem]
      rw [hset]
      exact (hstep_props (st x)).1.isFlameIn hG hr hP
    | succ m =>
      have hset : {y : E | lt y x} = Fb (st x) ∪ {seq (st x) k | k ≤ m} := by
        ext y
        simp only [lt, ltProd, pos, Prod.lex_def, Set.mem_ofPred_eq, Set.mem_union, hix]
        constructor
        · rintro (hlt | ⟨hst_eq, hix_lt⟩)
          · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨st y, hlt⟩, hst_mem y⟩)
          · exact Or.inr ⟨ix y, Nat.lt_succ_iff.mp hix_lt, hst_eq ▸ hix_spec y⟩
        · rintro (hyFb | ⟨k, hkm, rfl⟩)
          · obtain ⟨⟨β, hβ⟩, hmem⟩ := Set.mem_iUnion.mp hyFb
            exact Or.inl (hst_unique hmem ▸ hβ)
          · have hst_k : st (seq (st x) k) = st x := hst_unique ⟨k, rfl⟩
            refine Or.inr ⟨hst_k, ?_⟩
            have hle_k : ix (seq (st x) k) ≤ k := by
              by_contra hgt
              exact hix_min (seq (st x) k) (lt_of_not_ge hgt) (by rw [hst_k])
            exact Nat.lt_succ_of_le (hle_k.trans hkm)
      rw [hset]
      exact (hstep_props (st x)).2.2.2.1 m
  have hlt_card : ∀ x : E, #{y : E | lt y x} < #E := fun x ↦ by
    have hsub : {y : E | lt y x} ⊆ Fb (st x) ∪ Set.range (seq (st x)) := fun y hy ↦ by
      rcases Prod.lex_def.mp hy with hlt | ⟨hst_eq, -⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨st y, hlt⟩, hst_mem y⟩)
      · change st y = st x at hst_eq
        exact Or.inr (hst_eq ▸ hst_mem y)
    have hle1 : #{y : E | lt y x} ≤ #(Fb (st x) ∪ Set.range (seq (st x)) : Set E) :=
      Cardinal.mk_le_mk_of_subset hsub
    have hle2 : #(Fb (st x) ∪ Set.range (seq (st x)) : Set E) ≤
        #(Fb (st x)) + #(Set.range (seq (st x))) := Cardinal.mk_union_le _ _
    have hrg : #(Set.range (seq (st x))) ≤ ℵ₀ := by
      have h1 := Cardinal.mk_range_le_lift (f := seq (st x))
      simpa only [Cardinal.mk_denumerable, Cardinal.lift_aleph0, Cardinal.lift_uzero] using h1
    exact (hle1.trans hle2).trans_lt
      (Cardinal.add_lt_of_lt hinf.le (hFb_card (st x)) (hrg.trans_lt hinf))
  refine ⟨lt, hwo, ordinal_type_eq_ord_of_card_lt hwo hlt_card, fun F hF_down ↦ ?_⟩
  by_cases huniv : F = Set.univ
  · subst huniv; rwa [isFlameIn_univ_iff]
  · obtain ⟨x₀, hx₀F⟩ := Set.nonempty_compl.mpr huniv
    let := hwo
    let m := hwo.wf.min Fᶜ ⟨x₀, hx₀F⟩
    have hmF : m ∉ F := hwo.wf.min_mem Fᶜ ⟨x₀, hx₀F⟩
    have hF_eq : F = {y : E | lt y m} := by
      ext y; constructor
      · intro hyF
        by_contra hnot
        rcases trichotomous_of lt y m with hlt | rfl | hgt
        · exact hnot hlt
        · exact hmF hyF
        · exact hmF (hF_down m y hyF hgt)
      · intro hlt
        by_contra hyF
        have hyc : y ∈ Fᶜ := hyF
        exact hwo.wf.not_lt_min Fᶜ hyc hlt
    rw [hF_eq]; exact hinit_flame m

/-- For every (possibly infinite or uncountable) `r`-rooted flame `G = (V, E)`, there exists a
well-order `lt` on `E` of order type `(#E).ord` such that every downward-closed edge subset `F ⊆ E`
yields a flame spanning subdigraph `(V, F)`. -/
theorem exists_wellOrder_isFlameIn {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r : V} (hflame : IsFlame G r) :
    ∃ lt : E → E → Prop, ∃ _ : IsWellOrder E lt, Ordinal.type lt = (#E).ord ∧
      ∀ F : Set E, (∀ x y, y ∈ F → lt x y → x ∈ F) → IsFlameIn G r F := by
  by_cases hcnt : Countable E
  · exact exists_wellOrder_isFlameIn_of_countable G hflame
  · exact exists_wellOrder_isFlameIn_of_uncountable G hflame hcnt

end MainWellOrdering

/-! ### 3. Concrete Finite and Infinite Flame Witnesses -/

section Witnesses

/-- Concrete well-ordering witness on the finite parallel-edge flame `fin3ParallelGraph` rooted at
`0`. -/
theorem fin3Parallel_wellOrder_witness :
    ∃ lt : Fin 4 → Fin 4 → Prop, ∃ _ : IsWellOrder (Fin 4) lt, Ordinal.type lt = (#(Fin 4)).ord ∧
      ∀ F : Set (Fin 4), (∀ x y, y ∈ F → lt x y → x ∈ F) →
        IsFlameIn fin3ParallelGraph (0 : Fin 3) F :=
  exists_wellOrder_isFlameIn fin3ParallelGraph fin3Parallel_flame_witness.1

/-- Infinite non-star `0`-rooted directed multigraph on `ℕ`: for each `n : ℕ`, edge `(n, 0)` runs
`0 → n + 1` and edge `(n, 1)` runs `n + 1 → n + 2`, so every vertex `n + 2` has in-degree `2`
covered by the two edge-disjoint paths `0 → n + 2` and `0 → n + 1 → n + 2`. -/
def natLadderGraph : DirectedMultigraph ℕ (ℕ × Fin 2) where
  src e := if e.2 = 0 then 0 else e.1 + 1
  tgt e := if e.2 = 0 then e.1 + 1 else e.1 + 2

/-- Source vertex formula for `natLadderGraph`. -/
@[simp]
theorem natLadderGraph_src (e : ℕ × Fin 2) :
    natLadderGraph.src e = if e.2 = 0 then 0 else e.1 + 1 := by rfl

/-- Target vertex formula for `natLadderGraph`. -/
@[simp]
theorem natLadderGraph_tgt (e : ℕ × Fin 2) :
    natLadderGraph.tgt e = if e.2 = 0 then e.1 + 1 else e.1 + 2 := by rfl

/-- The infinite non-star multigraph `natLadderGraph` is a flame rooted at `0`. -/
theorem natLadderGraph_isFlame : IsFlame natLadderGraph 0 := by
  rw [isFlame_iff]
  refine ⟨?_, ?_, fun v hv ↦ ?_⟩
  · rw [isLoopless_def]
    rintro ⟨n, i⟩ hloop
    rw [natLadderGraph_src, natLadderGraph_tgt] at hloop
    fin_cases i <;> simp at hloop
  · rw [isRooted_iff]
    rintro ⟨n, i⟩ hroot
    rw [natLadderGraph_tgt] at hroot
    fin_cases i <;> simp at hroot
  · refine ⟨Set.Subset.rfl, ?_⟩
    cases v with
    | zero => exact (hv rfl).elim
    | succ k =>
      cases k with
      | zero =>
        let p0 : ArrowWalk natLadderGraph.ArrowHom 0 1 :=
          (nil 0).cons ⟨(0, 0), rfl, rfl⟩
        refine ⟨{p0}, ?_, ?_, ?_⟩
        · rintro _ rfl
          rw [isPath_def, vertices_cons, vertices_nil]; decide
        · rintro _ rfl _ rfl hne; exact (hne rfl).elim
        · rintro ⟨n, i⟩ ⟨_, het⟩
          fin_cases i
          · simp only [natLadderGraph_tgt, Fin.zero_eta, ↓reduceIte,
              Nat.add_right_cancel_iff] at het
            subst het
            exact Set.mem_iUnion₂.mpr ⟨p0, Set.mem_singleton _, by simp [p0]⟩
          · simp [natLadderGraph_tgt] at het
      | succ m =>
        let pDirect : ArrowWalk natLadderGraph.ArrowHom 0 (m + 2) :=
          (nil 0).cons ⟨(m + 1, 0), rfl, rfl⟩
        let pStep : ArrowWalk natLadderGraph.ArrowHom 0 (m + 2) :=
          ((nil 0).cons ⟨(m, 0), rfl, rfl⟩).cons ⟨(m, 1), rfl, rfl⟩
        have hdisj : Disjoint (edgeSet pDirect) (edgeSet pStep) := by
          rw [Set.disjoint_left]
          intro e he1 he2
          simp only [pDirect, pStep, edgeSet_cons, edgeSet_nil, Set.mem_insert_iff,
            Set.mem_empty_iff_false, or_false] at he1 he2
          rcases he2 with h | h
          · have := congrArg Prod.snd (he1.symm.trans h); simp at this
          · have := congrArg Prod.fst (he1.symm.trans h); omega
        refine ⟨{pDirect, pStep}, ?_, ?_, ?_⟩
        · rintro _ (rfl | rfl)
          · rw [isPath_def, vertices_cons, vertices_nil, List.concat_eq_append,
              List.singleton_append]
            exact List.nodup_cons.mpr ⟨by rw [List.mem_singleton]; omega, List.nodup_singleton _⟩
          · rw [isPath_def, vertices_cons, vertices_cons, vertices_nil, List.concat_eq_append,
              List.concat_eq_append, List.singleton_append, List.cons_append, List.singleton_append,
              natLadderGraph_src]
            dsimp only
            simp only [Fin.isValue, one_ne_zero, ↓reduceIte, List.nodup_cons, List.mem_cons,
              Nat.right_eq_add, Nat.add_eq_zero_iff, and_false, OfNat.ofNat_ne_zero,
              List.not_mem_nil, or_self, not_false_eq_true, Nat.left_eq_add, List.nodup_nil,
              and_self]
        · rintro _ (rfl | rfl) _ (rfl | rfl) hne
          · exact (hne rfl).elim
          · exact hdisj
          · exact hdisj.symm
          · exact (hne rfl).elim
        · rintro ⟨n, i⟩ ⟨_, het⟩
          fin_cases i
          · simp only [natLadderGraph_tgt, Fin.zero_eta, ↓reduceIte] at het
            have hn : n = m + 1 := by omega
            subst hn
            exact Set.mem_iUnion₂.mpr ⟨pDirect, Set.mem_insert _ _, by simp [pDirect]⟩
          · simp only [natLadderGraph_tgt, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at het
            have hn : n = m := by omega
            subst hn
            exact Set.mem_iUnion₂.mpr ⟨pStep, Set.mem_insert_of_mem _ rfl, by simp [pStep]⟩

/-- Concrete well-ordering witness on the infinite non-star flame `natLadderGraph` rooted at `0`.
-/
theorem natLadderGraph_wellOrder_witness :
    ∃ lt : (ℕ × Fin 2) → (ℕ × Fin 2) → Prop, ∃ _ : IsWellOrder (ℕ × Fin 2) lt,
      Ordinal.type lt = (#(ℕ × Fin 2)).ord ∧
      ∀ F : Set (ℕ × Fin 2), (∀ x y, y ∈ F → lt x y → x ∈ F) →
        IsFlameIn natLadderGraph 0 F :=
  exists_wellOrder_isFlameIn natLadderGraph natLadderGraph_isFlame

end Witnesses

end Papers.arxiv_2602_01184
