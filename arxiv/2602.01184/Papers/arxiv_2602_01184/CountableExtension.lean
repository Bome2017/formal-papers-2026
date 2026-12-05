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

public import Papers.arxiv_2602_01184.RespectingFlames

import Papers.arxiv_2602_01184.FiniteFlameExtension

/-!
# Countable Well-Ordering and Countable Respecting Flame Extension

Proves the countable case of the flame well-ordering theorem
(`exists_wellOrder_isFlameIn_of_countable`) and the countable bookkeeping extension of
`P`-respecting flames (`exists_nat_chain_isFlameIn_of_isPRespecting`) by iterating finite
almost-respecting flame extensions (`exists_finite_chain_isFlameIn_of_isAlmostPRespecting`).

## Main declarations

- **Countable flame well-ordering**: `exists_wellOrder_isFlameIn_of_countable`.
- **Countable respecting flame extension**: `exists_nat_chain_isFlameIn_of_isPRespecting`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 4,
lines 708–771):
- Countable special case of `\label{thm: main}` (lines 708–727):
  `exists_wellOrder_isFlameIn_of_countable`.
- Lemma `\label{lem: add countable}` (lines 732–771):
  `exists_nat_chain_isFlameIn_of_isPRespecting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk
open scoped Cardinal

section CountableCaseAndAddCountable

universe u v

private lemma list_take_union_eq_cons {E : Type v} {F : Set E} {n : ℕ} {seq : Fin (n + 1) → E}
    (m : ℕ) (hm : m < n + 1) :
    F ∪ {x : E | x ∈ (List.ofFn seq).take (m + 1)} =
      F ∪ {seq i | i ≤ ⟨m, hm⟩} := by
  ext a
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_iff_getElem]
  constructor
  · rintro (haF | ⟨j, hj, hget⟩)
    · exact Or.inl haF
    · rw [List.length_take, List.length_ofFn] at hj
      have hjn : j < n + 1 := lt_of_lt_of_le hj (min_le_right _ _)
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le hj (min_le_left _ _))
      rw [List.getElem_take, List.getElem_ofFn] at hget
      exact Or.inr ⟨⟨j, hjn⟩, hjm, hget⟩
  · rintro (haF | ⟨j, hj, rfl⟩)
    · exact Or.inl haF
    · refine Or.inr ⟨j.1, ?_, ?_⟩
      · rw [List.length_take, List.length_ofFn]; exact lt_min (Nat.lt_succ_of_le hj) j.2
      · rw [List.getElem_take, List.getElem_ofFn]

private lemma list_ofFn_nodup_of_injective {E : Type v} :
    ∀ {k : ℕ} (f : Fin k → E), Function.Injective f → (List.ofFn f).Nodup := by
  intro k f hf
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
  have hi₁' : i₁ < k := by simpa only [List.length_ofFn] using hi₁
  have hi₂' : i₂ < k := by simpa only [List.length_ofFn] using hi₂
  have hget : f ⟨i₁, hi₁'⟩ = f ⟨i₂, hi₂'⟩ := by
    simpa only [List.getElem_ofFn] using heq
  exact Fin.ext (by simpa using congrArg Fin.val (hf hget))

private lemma list_append_take_prefix_flame {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r : V} {F : Set E}
    {L : List E} (hL_flame : ∀ k ≤ L.length, IsFlameIn G r (F ∪ {x | x ∈ L.take k}))
    {n : ℕ} {seq : Fin (n + 1) → E}
    (hseq_flame : ∀ m : Fin (n + 1),
      IsFlameIn G r ((F ∪ {x | x ∈ L}) ∪ {seq i | i ≤ m})) :
    ∀ k ≤ (L ++ List.ofFn seq).length,
      IsFlameIn G r (F ∪ {x | x ∈ (L ++ List.ofFn seq).take k}) := by
  intro k hk
  by_cases hkL : k ≤ L.length
  · rw [List.take_append_of_le_length hkL]; exact hL_flame k hkL
  · have hlt : L.length < k := lt_of_not_ge hkL
    rw [List.length_append, List.length_ofFn] at hk
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k = L.length + (m + 1) :=
      ⟨k - L.length - 1, by omega⟩
    have hm_lt : m < n + 1 := by omega
    subst hm
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    have hset : F ∪ {x | x ∈ L ++ (List.ofFn seq).take (m + 1)} =
        (F ∪ {x | x ∈ L}) ∪ {seq i | i ≤ ⟨m, hm_lt⟩} := by
      ext a
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      have hmem := Set.ext_iff.mp (list_take_union_eq_cons (F := F ∪ {x | x ∈ L})
        (seq := seq) m hm_lt) a
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hmem
      have hmem' : (a ∈ F ∨ a ∈ L) ∨ a ∈ (List.ofFn seq).take (m + 1) ↔
          (a ∈ F ∨ a ∈ L) ∨ ∃ i ≤ ⟨m, hm_lt⟩, seq i = a := hmem
      exact (or_assoc.symm).trans hmem'
    rw [hset]; exact hseq_flame ⟨m, hm_lt⟩

/-- Every `r`-rooted flame `G = (V, E)` with countable edge type `E` admits a well-order `lt` on
`E` of order type `(#E).ord` whose every downward-closed subset yields a flame spanning subdigraph.
-/
theorem exists_wellOrder_isFlameIn_of_countable {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r : V} (hflame : IsFlame G r) [Countable E] :
    ∃ lt : E → E → Prop, ∃ _ : IsWellOrder E lt, Ordinal.type lt = (#E).ord ∧
      ∀ F : Set E, (∀ x y, y ∈ F → lt x y → x ∈ F) → IsFlameIn G r F := by
  classical
  by_cases hne : Nonempty E
  · obtain ⟨enum, henum⟩ := exists_surjective_nat E
    obtain ⟨P, hP⟩ := hflame.exists_isFlamePathSystem
    have hG := hflame.isLoopless
    have hr := hflame.isRooted
    let Inv : List E → Prop := fun L ↦
      L.Nodup ∧ ∀ k ≤ L.length, IsFlameIn G r {x | x ∈ L.take k}
    have hInv_nil : Inv [] := ⟨List.nodup_nil, fun k _ ↦ by
      rw [List.take_nil, show ({x : E | x ∈ ([] : List E)} : Set E) = ∅ from by ext x; simp]
      exact isFlameIn_empty G r⟩
    let stepAux : ∀ (L : List E), Inv L → E →
        {L' : List E // Inv L' ∧ L <+: L'} := by
      intro L hL e
      by_cases heL : e ∈ L
      · exact ⟨L, hL, List.prefix_refl L⟩
      · have hL_flame : IsFlameIn G r {x | x ∈ L} := by
          have := hL.2 L.length le_rfl
          rwa [List.take_length] at this
        have hL_alm : IsAlmostPRespecting G P {x | x ∈ L} :=
          IsAlmostPRespecting.of_finite P L.finite_toSet
        let hex := exists_finite_chain_isFlameIn_of_isAlmostPRespecting hG hr hP {x | x ∈ L}
          hL_flame hL_alm e heL
        let n : ℕ := hex.choose
        let seq : Fin (n + 1) → E := hex.choose_spec.choose
        have hseq_not : ∀ i, seq i ∉ {x | x ∈ L} := hex.choose_spec.choose_spec.1
        have hseq_inj : Function.Injective seq := hex.choose_spec.choose_spec.2.1
        have hseq_flame : ∀ m : Fin (n + 1), IsFlameIn G r ({x | x ∈ L} ∪ {seq i | i ≤ m}) :=
          hex.choose_spec.choose_spec.2.2.2
        refine ⟨L ++ List.ofFn seq, ⟨?_, ?_⟩, List.prefix_append L _⟩
        · rw [List.nodup_append]
          refine ⟨hL.1, list_ofFn_nodup_of_injective seq hseq_inj, fun a ha₁ b hb₂ hab ↦ ?_⟩
          subst hab
          rw [List.mem_ofFn] at hb₂
          obtain ⟨i, rfl⟩ := hb₂
          exact hseq_not i ha₁
        · intro k hk
          have hfl := list_append_take_prefix_flame (F := ∅) (L := L)
            (fun j hj ↦ by simpa only [Set.empty_union] using hL.2 j hj)
            (fun m ↦ by simpa only [Set.empty_union] using hseq_flame m) k hk
          simpa only [Set.empty_union] using hfl
    have hstepAux_mem : ∀ (L : List E) (hL : Inv L) (e : E), e ∈ (stepAux L hL e).1 := by
      intro L hL e
      dsimp only [stepAux]
      split_ifs with heL
      · exact heL
      · rw [List.mem_append, List.mem_ofFn]
        right
        let hex := exists_finite_chain_isFlameIn_of_isAlmostPRespecting hG hr hP {x | x ∈ L}
          (by have := hL.2 L.length le_rfl; rwa [List.take_length] at this)
          (IsAlmostPRespecting.of_finite P L.finite_toSet) e heL
        exact hex.choose_spec.choose_spec.2.2.1
    let recState : ∀ n : ℕ, {L : List E // Inv L} := fun n ↦
      Nat.rec ⟨[], hInv_nil⟩
        (fun k s ↦ ⟨(stepAux s.1 s.2 (enum k)).1, (stepAux s.1 s.2 (enum k)).2.1⟩) n
    let L : ℕ → List E := fun n ↦ (recState n).1
    have hL_inv : ∀ n, Inv (L n) := fun n ↦ (recState n).2
    have hL_step_pref : ∀ n, L n <+: L (n + 1) :=
      fun n ↦ (stepAux (L n) (hL_inv n) (enum n)).2.2
    have hL_pref : ∀ {m n}, m ≤ n → L m <+: L n := by
      intro m n hmn
      induction hmn with
      | refl => exact List.prefix_refl _
      | @step k _ ih => exact ih.trans (hL_step_pref k)
    have hmem_succ : ∀ n, enum n ∈ L (n + 1) := fun n ↦ hstepAux_mem (L n) (hL_inv n) (enum n)
    have hex_L : ∀ x : E, ∃ n : ℕ, x ∈ L n := fun x ↦ by
      obtain ⟨k, rfl⟩ := henum x
      exact ⟨k + 1, hmem_succ k⟩
    let stage : E → ℕ := fun x ↦ (hex_L x).choose
    have hstage_mem : ∀ x, x ∈ L (stage x) := fun x ↦ (hex_L x).choose_spec
    let idx : E → ℕ := fun x ↦ (L (stage x)).idxOf x
    have hidx_lt : ∀ x, idx x < (L (stage x)).length := fun x ↦
      List.idxOf_lt_length_iff.mpr (hstage_mem x)
    have hidx_get : ∀ x {n} (hlt : idx x < (L n).length), (L n)[idx x] = x := by
      intro x n hlt
      rcases le_total (stage x) n with hle | hle
      · have hp := hL_pref hle
        rw [← hp.getElem (hidx_lt x)]
        exact List.getElem_idxOf (hidx_lt x)
      · have hp := hL_pref hle
        rw [hp.getElem hlt]
        exact List.getElem_idxOf (hidx_lt x)
    have hidx_get_of_mem : ∀ {x y : E} {n}, x ∈ L n → y ∈ L n →
        (idx x < idx y ↔ (L n).idxOf x < (L n).idxOf y) := by
      intro x y n hx hy
      have hx_lt : (L n).idxOf x < (L n).length := List.idxOf_lt_length_iff.mpr hx
      have hy_lt : (L n).idxOf y < (L n).length := List.idxOf_lt_length_iff.mpr hy
      have hx_eq : (L n).idxOf x = idx x := by
        rcases le_total (stage x) n with hle | hle
        · have hidx_n : idx x < (L n).length := lt_of_lt_of_le (hidx_lt x) (hL_pref hle).length_le
          have hget : (L n)[idx x] = x := hidx_get x hidx_n
          have hid := (hL_inv n).1.idxOf_getElem (idx x) hidx_n
          rw [hget] at hid
          exact hid
        · have hidx_sx : (L n).idxOf x < (L (stage x)).length :=
            lt_of_lt_of_le hx_lt (hL_pref hle).length_le
          have hget : (L (stage x))[(L n).idxOf x] = x :=
            ((hL_pref hle).getElem hx_lt).symm.trans (List.getElem_idxOf hx_lt)
          have hid := (hL_inv (stage x)).1.idxOf_getElem ((L n).idxOf x) hidx_sx
          rw [hget] at hid
          exact hid.symm
      have hy_eq : (L n).idxOf y = idx y := by
        rcases le_total (stage y) n with hle | hle
        · have hidx_n : idx y < (L n).length := lt_of_lt_of_le (hidx_lt y) (hL_pref hle).length_le
          have hget : (L n)[idx y] = y := hidx_get y hidx_n
          have hid := (hL_inv n).1.idxOf_getElem (idx y) hidx_n
          rw [hget] at hid
          exact hid
        · have hidx_sy : (L n).idxOf y < (L (stage y)).length :=
            lt_of_lt_of_le hy_lt (hL_pref hle).length_le
          have hget : (L (stage y))[(L n).idxOf y] = y :=
            ((hL_pref hle).getElem hy_lt).symm.trans (List.getElem_idxOf hy_lt)
          have hid := (hL_inv (stage y)).1.idxOf_getElem ((L n).idxOf y) hidx_sy
          rw [hget] at hid
          exact hid.symm
      rw [hx_eq, hy_eq]
    have hidx_inj : Function.Injective idx := fun x y heq ↦ by
      let m := max (stage x) (stage y)
      have h1 : idx x < (L m).length :=
        lt_of_lt_of_le (hidx_lt x) (hL_pref (le_max_left _ _)).length_le
      have h2 : idx y < (L m).length :=
        lt_of_lt_of_le (hidx_lt y) (hL_pref (le_max_right _ _)).length_le
      have g1 : (L m)[idx x] = x := hidx_get x h1
      have g2 : (L m)[idx x]'(heq ▸ h2) = y := by
        have hidx_eq : (L m)[idx x]'(heq ▸ h2) = (L m)[idx y]'h2 := by congr 1
        exact hidx_eq.trans (hidx_get y h2)
      exact g1.symm.trans g2
    let lt : E → E → Prop := fun x y ↦ idx x < idx y
    have hwo : IsWellOrder E lt := RelEmbedding.isWellOrder
      (⟨⟨idx, hidx_inj⟩, Iff.rfl⟩ : RelEmbedding lt ((· < ·) : ℕ → ℕ → Prop))
    have hinit_flame : ∀ x : E, IsFlameIn G r {y : E | lt y x} := fun x ↦ by
      have hset : {y : E | lt y x} = {y : E | y ∈ (L (stage x)).take (idx x)} := by
        ext y
        simp only [lt, Set.mem_ofPred_eq, List.mem_iff_getElem]
        constructor
        · intro hlt
          have hy_lt : idx y < (L (stage x)).length := hlt.trans (hidx_lt x)
          refine ⟨idx y, ?_, ?_⟩
          · rw [List.length_take]; exact lt_min hlt hy_lt
          · rw [List.getElem_take]; exact hidx_get y hy_lt
        · rintro ⟨j, hj, hget⟩
          rw [List.length_take] at hj
          have hj_lt : j < (L (stage x)).length := lt_of_lt_of_le hj (min_le_right _ _)
          have hj_idx : j < idx x := lt_of_lt_of_le hj (min_le_left _ _)
          rw [List.getElem_take] at hget
          have hy_mem : y ∈ L (stage x) := hget ▸ List.getElem_mem hj_lt
          rw [hidx_get_of_mem hy_mem (hstage_mem x)]
          have : (L (stage x)).idxOf y = j := by
            have hid := (hL_inv (stage x)).1.idxOf_getElem j hj_lt
            exact hget ▸ hid
          rw [this]; exact hj_idx
      rw [hset]
      exact (hL_inv (stage x)).2 (idx x) (hidx_lt x).le
    have hlt_card : ∀ x : E, #{y : E | lt y x} < #E := fun x ↦ by
      by_cases hfin : Finite E
      · have := hfin
        have := Fintype.ofFinite E
        have := Fintype.ofFinite {y : E | lt y x}
        have hss : ({y : E | lt y x} : Set E) ⊂ Set.univ :=
          ⟨Set.subset_univ _, fun h ↦ (lt_irrefl (idx x)) (h (Set.mem_univ x))⟩
        have hlt_n := Set.ncard_lt_ncard hss Set.finite_univ
        rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hlt_n
        have hcard1 : ({y : E | lt y x} : Set E).ncard = Fintype.card {y : E | lt y x} :=
          Nat.card_eq_fintype_card
        rw [Cardinal.mk_fintype, Cardinal.mk_fintype, ← hcard1]
        exact Nat.cast_lt.mpr hlt_n
      · have hfin_seg : {y : E | lt y x}.Finite := by
          refine ((L (stage x)).finite_toSet).subset fun y hy ↦ ?_
          have hlt' : idx y < (L (stage x)).length := hy.trans (hidx_lt x)
          exact (hidx_get y hlt') ▸ List.getElem_mem hlt'
        have : Infinite E := not_finite_iff_infinite.mp hfin
        have : Finite {y : E | lt y x} := hfin_seg.to_subtype
        exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans_le (Cardinal.aleph0_le_mk E)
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
  · have : IsEmpty E := not_nonempty_iff.mp hne
    let lt : E → E → Prop := fun _ _ ↦ False
    have hwo : IsWellOrder E lt := RelEmbedding.isWellOrder
      (⟨⟨fun a ↦ (IsEmpty.false a).elim, fun a _ ↦ (IsEmpty.false a).elim⟩,
        fun {a} _ ↦ (IsEmpty.false a).elim⟩ : RelEmbedding lt ((· < ·) : ℕ → ℕ → Prop))
    exact ⟨lt, hwo, ordinal_type_eq_ord_of_card_lt hwo (fun x ↦ (IsEmpty.false x).elim),
      fun F _ ↦ by
        rw [show F = ∅ from Set.eq_empty_of_forall_notMem fun x _ ↦ IsEmpty.false x]
        exact isFlameIn_empty G r⟩

/-- Given a `P`-respecting edge subset `F` of a loopless `r`-rooted directed multigraph `G` with
witnessing flame path system `P` and an edge `e ∉ F`, there exists a sequence `seq : ℕ → E` outside
`F` containing `e` such that `F ∪ {seq k | k ≤ m}` is a flame for every `m : ℕ` and
`F ∪ Set.range seq` is `P`-respecting. -/
theorem exists_nat_chain_isFlameIn_of_isPRespecting {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)}
    (hG : G.IsLoopless) (hr : G.IsRooted r) (hP : IsFlamePathSystem G r P)
    {F : Set E} (hF : IsPRespecting G P F) {e : E} (heF : e ∉ F) :
    ∃ seq : ℕ → E,
      (∀ k, seq k ∉ F) ∧ (∃ k, seq k = e) ∧
      (∀ m : ℕ, IsFlameIn G r (F ∪ {seq k | k ≤ m})) ∧
      IsPRespecting G P (F ∪ Set.range seq) := by
  classical
  let Inv : List E → Prop := fun L ↦
    (∀ x ∈ L, x ∉ F) ∧ L.Nodup ∧ (e ∈ L) ∧
      ∀ k ≤ L.length, IsFlameIn G r (F ∪ {x | x ∈ L.take k})
  obtain ⟨n₀, seq₀, hseq₀_not, hseq₀_inj, ⟨i₀, hi₀⟩, hseq₀_flame⟩ :=
    exists_finite_chain_isFlameIn_of_isAlmostPRespecting hG hr hP F
      (hF.isFlameIn hG hr hP) hF.isAlmostPRespecting e heF
  let L₀ : List E := List.ofFn seq₀
  have hInv₀ : Inv L₀ := by
    refine ⟨fun x hx ↦ ?_, list_ofFn_nodup_of_injective seq₀ hseq₀_inj, ?_, fun k hk ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hseq₀_not i
    · rw [List.mem_ofFn]; exact ⟨i₀, hi₀⟩
    · cases k with
      | zero => simpa using hF.isFlameIn hG hr hP
      | succ m =>
        rw [List.length_ofFn] at hk
        rw [list_take_union_eq_cons m hk]
        exact hseq₀_flame ⟨m, hk⟩
  have hstep : ∀ L : List E, Inv L →
      {L' : List E // Inv L' ∧ L <+: L' ∧
        ((∀ j : Fin L.length, edgeSet (P (L[j])) ⊆ F ∪ {x | x ∈ L}) → L' = L) ∧
        ((∃ j : Fin L.length, ¬ edgeSet (P (L[j])) ⊆ F ∪ {x | x ∈ L}) →
          L.length < L'.length ∧
          ∃ j : Fin L.length,
            (∀ i : Fin L.length, i < j → edgeSet (P (L[i])) ⊆ F ∪ {x | x ∈ L}) ∧
            ∃ g ∈ edgeSet (P (L[j])) \ (F ∪ {x | x ∈ L}), g ∈ L')} := by
    intro L hL
    by_cases hbad : ∃ j : ℕ, ∃ hj : j < L.length, ¬ edgeSet (P (L[j])) ⊆ F ∪ {x | x ∈ L}
    · let j₀ : ℕ := Nat.find hbad
      have hj₀_spec := Nat.find_spec hbad
      have hj₀_lt : j₀ < L.length := hj₀_spec.choose
      have hj₀_not : ¬ edgeSet (P (L[j₀])) ⊆ F ∪ {x | x ∈ L} := hj₀_spec.choose_spec
      have hj₀_min : ∀ i < j₀, ∀ hi : i < L.length, edgeSet (P (L[i])) ⊆ F ∪ {x | x ∈ L} :=
        fun i hi_lt hi ↦ by_contra fun hnot ↦ Nat.find_min hbad hi_lt ⟨hi, hnot⟩
      let g : E := (Set.not_subset.mp hj₀_not).choose
      have hgP : g ∈ edgeSet (P (L[j₀])) := (Set.not_subset.mp hj₀_not).choose_spec.1
      have hg_not : g ∉ F ∪ {x | x ∈ L} := (Set.not_subset.mp hj₀_not).choose_spec.2
      have hFL_flame : IsFlameIn G r (F ∪ {x | x ∈ L}) := by
        have := hL.2.2.2 L.length le_rfl
        rwa [List.take_length] at this
      have hFL_alm : IsAlmostPRespecting G P (F ∪ {x | x ∈ L}) :=
        hF.isAlmostPRespecting.union_finite L.finite_toSet
      let hex_chain := exists_finite_chain_isFlameIn_of_isAlmostPRespecting hG hr hP
        (F ∪ {x | x ∈ L}) hFL_flame hFL_alm g hg_not
      let n : ℕ := hex_chain.choose
      let seq : Fin (n + 1) → E := hex_chain.choose_spec.choose
      have hseq_not : ∀ i, seq i ∉ F ∪ {x | x ∈ L} := hex_chain.choose_spec.choose_spec.1
      have hseq_inj : Function.Injective seq := hex_chain.choose_spec.choose_spec.2.1
      have hi₁_ex : ∃ i, seq i = g := hex_chain.choose_spec.choose_spec.2.2.1
      have hseq_flame : ∀ m : Fin (n + 1),
          IsFlameIn G r ((F ∪ {x | x ∈ L}) ∪ {seq i | i ≤ m}) :=
        hex_chain.choose_spec.choose_spec.2.2.2
      refine ⟨L ++ List.ofFn seq, ⟨?_, ?_, ?_, ?_⟩, List.prefix_append L _, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hxL | hxS
        · exact hL.1 x hxL
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxS
          exact fun hxF ↦ hseq_not i (Or.inl hxF)
      · rw [List.nodup_append]
        refine ⟨hL.2.1, list_ofFn_nodup_of_injective seq hseq_inj, fun a ha b hb hab ↦ ?_⟩
        subst hab
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
        exact hseq_not i (Or.inr ha)
      · exact List.mem_append_left _ hL.2.2.1
      · exact list_append_take_prefix_flame hL.2.2.2 hseq_flame
      · intro j_sub
        exfalso
        exact hj₀_not (j_sub ⟨j₀, hj₀_lt⟩)
      · intro _
        obtain ⟨i₁, hi₁⟩ := hi₁_ex
        refine ⟨?_, ⟨j₀, hj₀_lt⟩, fun i hi ↦ hj₀_min i.1 hi i.2, g, ⟨hgP, hg_not⟩, ?_⟩
        · rw [List.length_append, List.length_ofFn]; omega
        · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i₁, hi₁⟩)
    · refine ⟨L, hL, List.prefix_refl L, fun _ ↦ rfl, fun ⟨j, hj⟩ ↦
        (hbad ⟨j.1, j.2, hj⟩).elim⟩
  let recState : ∀ n : ℕ, {L : List E // Inv L} := fun n ↦
    Nat.rec ⟨L₀, hInv₀⟩ (fun _ s ↦ ⟨(hstep s.1 s.2).1, (hstep s.1 s.2).2.1⟩) n
  let L : ℕ → List E := fun n ↦ (recState n).1
  have hL_inv : ∀ n, Inv (L n) := fun n ↦ (recState n).2
  have hL_step_pref : ∀ n, L n <+: L (n + 1) := fun n ↦ (hstep (L n) (hL_inv n)).2.2.1
  have hL_pref : ∀ {m n}, m ≤ n → L m <+: L n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | @step k _ ih => exact ih.trans (hL_step_pref k)
  have hget_eq : ∀ {l₁ l₂ : List E} (h : l₁ = l₂) {i : ℕ} (hi : i < l₁.length),
      l₁[i] = l₂[i]'(h ▸ hi) := by
    intro l₁ l₂ h i hi; subst h; rfl
  have hL_stable : ∀ {m}, L (m + 1) = L m → ∀ {n}, m ≤ n → L n = L m := by
    intro m hmeq n hmn
    induction hmn with
    | refl => rfl
    | @step k _ ih =>
      have hno : ∀ j : Fin (L k).length, edgeSet (P ((L k)[j])) ⊆ F ∪ {x | x ∈ L k} := by
        intro j
        by_contra hnot
        have hj_m : j.1 < (L m).length := ih ▸ j.2
        have hget : (L k)[j.1] = (L m)[j.1]'hj_m := hget_eq ih j.2
        have hnot_m : ¬ edgeSet (P ((L m)[j.1]'hj_m)) ⊆ F ∪ {x | x ∈ L m} := by
          rw [← hget, ← ih]; exact hnot
        have hlen_lt := ((hstep (L m) (hL_inv m)).2.2.2.2 ⟨⟨j.1, hj_m⟩, hnot_m⟩).1
        change (L m).length < (L (m + 1)).length at hlen_lt
        rw [hmeq] at hlen_lt
        exact lt_irrefl _ hlen_lt
      exact ((hstep (L k) (hL_inv k)).2.2.2.1 hno).trans ih
  have hL_len_gt : ∀ m, L (m + 1) ≠ L m → m + 1 < (L (m + 1)).length := by
    intro m hne
    induction m with
    | zero =>
      have h0 : 0 < (L 0).length := List.length_pos_of_mem (hL_inv 0).2.2.1
      have hbad : ∃ j : Fin (L 0).length, ¬ edgeSet (P ((L 0)[j])) ⊆ F ∪ {x | x ∈ L 0} := by
        by_contra hno
        push Not at hno
        exact hne ((hstep (L 0) (hL_inv 0)).2.2.2.1 hno)
      have hlt := ((hstep (L 0) (hL_inv 0)).2.2.2.2 hbad).1
      change (L 0).length < (L (0 + 1)).length at hlt
      omega
    | succ m ih =>
      have hne_m : L (m + 1) ≠ L m := fun heq ↦ hne ((hL_stable heq (by omega : m ≤ m + 2)).trans
        (hL_stable heq (Nat.le_succ m)).symm)
      have hbad : ∃ j : Fin (L (m + 1)).length,
          ¬ edgeSet (P ((L (m + 1))[j])) ⊆ F ∪ {x | x ∈ L (m + 1)} := by
        by_contra hno
        push Not at hno
        exact hne ((hstep (L (m + 1)) (hL_inv (m + 1))).2.2.2.1 hno)
      have hlt := ((hstep (L (m + 1)) (hL_inv (m + 1))).2.2.2.2 hbad).1
      change (L (m + 1)).length < (L (m + 1 + 1)).length at hlt
      have ihm := ih hne_m
      omega
  have hL_len_stab : ∀ {m}, (L (m + 1)).length ≤ m + 1 → L (m + 1) = L m := fun {m} hle ↦
    by_contra fun hne ↦ absurd (hL_len_gt m hne) (not_lt.mpr hle)
  let seq : ℕ → E := fun m ↦ if h : m < (L (m + 1)).length then (L (m + 1))[m] else e
  have hidx_seq : ∀ {n k} (hk : k < (L n).length), seq k = (L n)[k] := by
    intro n k hk
    by_cases hk1 : k < (L (k + 1)).length
    · have hget_self : seq k = (L (k + 1))[k] := by simp only [seq, hk1, ↓reduceDIte]
      rw [hget_self]
      rcases le_total (k + 1) n with hle | hle
      · exact (hL_pref hle).getElem hk1
      · exact ((hL_pref hle).getElem hk).symm
    · have hstab := hL_len_stab (le_trans (not_lt.mp hk1) (Nat.le_succ k))
      have hkn : k + 1 ≤ n := by_contra fun hlt ↦
        hk1 (lt_of_lt_of_le hk (hL_pref (le_of_not_ge hlt)).length_le)
      have hLn : L n = L k := hL_stable hstab (Nat.le_of_succ_le hkn)
      have hk' : k < (L k).length := hLn ▸ hk
      exact absurd (lt_of_lt_of_le hk' (hL_step_pref k).length_le) hk1
  let F_star : Set E := F ∪ ⋃ n : ℕ, {x : E | x ∈ L n}
  have hrange_eq : F ∪ Set.range seq = F_star := by
    ext x
    simp only [F_star, Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro (hxF | ⟨k, rfl⟩)
      · exact Or.inl hxF
      · refine Or.inr ?_
        by_cases hk : k < (L (k + 1)).length
        · refine ⟨k + 1, ?_⟩
          simp only [seq, hk, ↓reduceDIte]
          exact List.getElem_mem hk
        · refine ⟨0, ?_⟩
          simp only [seq, hk, ↓reduceDIte]
          exact (hL_inv 0).2.2.1
    · rintro (hxF | ⟨n, hxn⟩)
      · exact Or.inl hxF
      · refine Or.inr ⟨(L n).idxOf x, ?_⟩
        have hlt := List.idxOf_lt_length_iff.mpr hxn
        rw [@hidx_seq n _ hlt]
        exact List.getElem_idxOf hlt
  have hF_star_resp : IsPRespecting G P F_star := by
    rintro f (hfF | hfL)
    · exact (hF f hfF).trans Set.subset_union_left
    · obtain ⟨n₀, hfn₀⟩ := Set.mem_iUnion.mp hfL
      let j₀ := (L n₀).idxOf f
      have hj₀ : j₀ < (L n₀).length := List.idxOf_lt_length_iff.mpr hfn₀
      have hget₀ : (L n₀)[j₀] = f := List.getElem_idxOf hj₀
      let BadBase : Set E := ⋃ i : Fin (j₀ + 1), edgeSet (P ((L n₀)[i.1]'(by omega)))
      have hBadBase_fin : BadBase.Finite :=
        Set.finite_iUnion fun i ↦ edgeSet_finite (P ((L n₀)[i.1]'(by omega)))
      have hBad_ind : ∀ k : ℕ, ∀ m : ℕ, n₀ ≤ m →
          (BadBase \ (F ∪ {x | x ∈ L m})).ncard ≤ k → edgeSet (P f) ⊆ F_star := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro m hm hk
          by_cases hsub : edgeSet (P f) ⊆ F ∪ {x | x ∈ L m}
          · exact hsub.trans (Set.union_subset_union_right F
              (Set.subset_iUnion (fun n ↦ {x | x ∈ L n}) m))
          · have hm_lt : j₀ < (L m).length := lt_of_lt_of_le hj₀ (hL_pref hm).length_le
            have hm_get : (L m)[j₀] = f := ((hL_pref hm).getElem hj₀).symm.trans hget₀
            have hnot_j₀ :
                ¬ edgeSet (P ((L m)[(⟨j₀, hm_lt⟩ : Fin (L m).length)])) ⊆ F ∪ {x | x ∈ L m} := by
              change ¬ edgeSet (P ((L m)[j₀])) ⊆ _; rw [hm_get]; exact hsub
            have hbad_ex : ∃ j : Fin (L m).length,
                ¬ edgeSet (P ((L m)[j])) ⊆ F ∪ {x | x ∈ L m} := ⟨⟨j₀, hm_lt⟩, hnot_j₀⟩
            have hstep_m := (hstep (L m) (hL_inv m)).2.2.2.2 hbad_ex
            obtain ⟨-, j, hj_min, g, ⟨hgP, hg_not⟩, hgm⟩ := hstep_m
            have hj_le : j.1 ≤ j₀ := by_contra fun hgt ↦
              hnot_j₀ (hj_min ⟨j₀, hm_lt⟩ (Fin.mk_lt_mk.mpr (Nat.lt_of_not_le hgt)))
            have hg_base : g ∈ BadBase := by
              refine Set.mem_iUnion.mpr ⟨⟨j.1, Nat.lt_succ_of_le hj_le⟩, ?_⟩
              have hj_n₀ : j.1 < (L n₀).length := lt_of_le_of_lt hj_le hj₀
              have hget_j : (L n₀)[j.1] = (L m)[j.1] := (hL_pref hm).getElem hj_n₀
              rw [hget_j]; exact hgP
            have hg_bad : g ∈ BadBase \ (F ∪ {x | x ∈ L m}) := ⟨hg_base, hg_not⟩
            have hBad_sub : BadBase \ (F ∪ {x | x ∈ L (m + 1)}) ⊆
                (BadBase \ (F ∪ {x | x ∈ L m})) \ {g} := by
              rintro a ⟨haB, ha_not⟩
              refine ⟨⟨haB, fun haF ↦ ha_not ?_⟩, fun hag ↦ ha_not (Or.inr (hag ▸ hgm))⟩
              rcases haF with haF | haL
              · exact Or.inl haF
              · exact Or.inr ((hL_step_pref m).mem haL)
            have hfin_m : (BadBase \ (F ∪ {x | x ∈ L m})).Finite := hBadBase_fin.sdiff
            have hlt_card : (BadBase \ (F ∪ {x | x ∈ L (m + 1)})).ncard < k := by
              have h1 := Set.ncard_le_ncard hBad_sub hfin_m.sdiff
              have h2 := Set.ncard_sdiff_add_ncard_of_subset
                (Set.singleton_subset_iff.mpr hg_bad) hfin_m
              rw [Set.ncard_singleton] at h2
              omega
            exact ih _ hlt_card (m + 1) (Nat.le_succ_of_le hm) le_rfl
      exact hBad_ind _ n₀ le_rfl le_rfl
  refine ⟨seq, fun k ↦ ?_, ⟨(L 0).idxOf e, ?_⟩, fun m ↦ ?_, hrange_eq ▸ hF_star_resp⟩
  · dsimp only [seq]
    split_ifs with h
    · exact (hL_inv (k + 1)).1 _ (List.getElem_mem h)
    · exact heF
  · have hlt := List.idxOf_lt_length_iff.mpr (hL_inv 0).2.2.1
    rw [@hidx_seq 0 _ hlt]
    exact List.getElem_idxOf hlt
  · by_cases hm : m < (L (m + 1)).length
    · have hset : F ∪ {seq k | k ≤ m} = F ∪ {x | x ∈ (L (m + 1)).take (m + 1)} := by
        ext a
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_iff_getElem]
        constructor
        · rintro (haF | ⟨k, hkm, rfl⟩)
          · exact Or.inl haF
          · refine Or.inr ⟨k, ?_, ?_⟩
            · rw [List.length_take]; exact lt_min (Nat.lt_succ_of_le hkm) (lt_of_le_of_lt hkm hm)
            · rw [List.getElem_take]
              exact (@hidx_seq (m + 1) k (lt_of_le_of_lt hkm hm)).symm
        · rintro (haF | ⟨k, hk, hget⟩)
          · exact Or.inl haF
          · rw [List.length_take] at hk
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le hk (min_le_left _ _))
            have hkl : k < (L (m + 1)).length := lt_of_lt_of_le hk (min_le_right _ _)
            rw [List.getElem_take] at hget
            exact Or.inr ⟨k, hkm, (@hidx_seq (m + 1) k hkl).trans hget⟩
      rw [hset]
      exact (hL_inv (m + 1)).2.2.2 (m + 1) hm
    · have hlen_le : (L (m + 1)).length ≤ m := not_lt.mp hm
      have hstab := hL_len_stab (hlen_le.trans (Nat.le_succ m))
      have hlen_m : (L m).length ≤ m := hstab ▸ hlen_le
      have hresp_m : IsPRespecting G P (F ∪ {x | x ∈ L m}) := by
        rintro f hf
        rcases hf with hfF | hfL
        · exact (hF f hfF).trans Set.subset_union_left
        · have hf_lt := List.idxOf_lt_length_iff.mpr hfL
          by_contra hnot
          have hnot_f : ¬ edgeSet (P ((L m)[(⟨(L m).idxOf f, hf_lt⟩ : Fin (L m).length)])) ⊆
              F ∪ {x | x ∈ L m} := by
            change ¬ edgeSet (P ((L m)[(L m).idxOf f])) ⊆ _
            rw [List.getElem_idxOf hf_lt]; exact hnot
          have hlt := ((hstep (L m) (hL_inv m)).2.2.2.2 ⟨⟨(L m).idxOf f, hf_lt⟩, hnot_f⟩).1
          change (L m).length < (L (m + 1)).length at hlt
          rw [hstab] at hlt
          exact lt_irrefl _ hlt
      have hset : F ∪ {seq k | k ≤ m} = F ∪ {x | x ∈ L m} := by
        ext a
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (haF | ⟨k, hkm, rfl⟩)
          · exact Or.inl haF
          · refine Or.inr ?_
            by_cases hk : k < (L (k + 1)).length
            · simp only [seq, hk, ↓reduceDIte]
              have hk_mem : (L (k + 1))[k] ∈ L (k + 1) := List.getElem_mem hk
              rw [← hstab]
              exact (hL_pref (Nat.succ_le_succ hkm)).mem hk_mem
            · simp only [seq, hk, ↓reduceDIte]
              exact (hL_pref (Nat.zero_le m)).mem (hL_inv 0).2.2.1
        · rintro (haF | haLm)
          · exact Or.inl haF
          · refine Or.inr ⟨(L m).idxOf a, ?_, ?_⟩
            · have hlt := List.idxOf_lt_length_iff.mpr haLm
              exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt (Nat.le_trans hlen_m (Nat.le_succ m)))
            · have hlt := List.idxOf_lt_length_iff.mpr haLm
              exact (@hidx_seq m _ hlt).trans (List.getElem_idxOf hlt)
      rw [hset]
      exact hresp_m.isFlameIn hG hr hP

end CountableCaseAndAddCountable

end Papers.arxiv_2602_01184
