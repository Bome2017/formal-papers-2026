module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.GreatestSubterms

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Finite Basedness of Single Greatest-Subterm Subvarieties of `varM`

This module proves that for every `r ≥ 1`, the subvariety
`varM ⊓ aiVarietyModels {linearGreatestEq r hr}` is finitely based, and for every `m ≥ 0`, the
subvariety `varM ⊓ aiVarietyModels {singleSquareGreatestEq m}` is finitely based (with the `m = 0`
basis requiring no additional identities beyond `commAiAxioms`, `eqA`, and
`singleSquareGreatestEq 0`), via bounded-length completeness modulo the finite bounded-arity
max-plus identity sets `gammaGreatest d`, all proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.isFinitelyBasedClass_varM_inf_linearGreatestEq`:
  finite basedness of `varM ⊓ [x_0 ⋯ x_{r-1} + z ≈ x_0 ⋯ x_{r-1}]` (`r ≥ 1`).
- `Papers.arxiv_2609_25843.varM_inf_singleSquareGreatestEq_zero_eq`:
  explicit finite equational basis for `varM ⊓ [x_0^2 + z ≈ x_0^2]`.
- `Papers.arxiv_2609_25843.isFinitelyBasedClass_varM_inf_singleSquareGreatestEq`:
  finite basedness of `varM ⊓ [x_0^2 x_1 ⋯ x_m + z ≈ x_0^2 x_1 ⋯ x_m]` (`m ≥ 0`).

## Source correspondence

- Source file: `SY.tex`, Section 9 (, lines
  817–843 and 864–866):
  - Lemma 9.1 (, `\eqref{linear-greatest}`–`\eqref{single-square-greatest}`):
    `isFinitelyBasedClass_varM_inf_linearGreatestEq`,
    `varM_inf_singleSquareGreatestEq_zero_eq`,
    `isFinitelyBasedClass_varM_inf_singleSquareGreatestEq`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Bounded-Length Max-Plus Basis `gammaGreatest` and Completeness -/

section OneGreatestBasis

private noncomputable def commWordFinsetToTerm {α : Type*} [LinearOrder α]
    (U : Finset (CommWord α)) (hU : U.Nonempty) : addIdempSemiring.Term α :=
  AddIdempSemiring.termListSum (U.toList.map CommWord.toTerm)
    (by simp [Finset.toList_eq_nil, hU.ne_empty])

private lemma commWordSupport_termListSum_map_toTerm {α : Type*} [LinearOrder α]
    (l : List (CommWord α)) (hl : l ≠ []) :
    commWordSupport (AddIdempSemiring.termListSum (l.map CommWord.toTerm) (by simp [hl])) =
      l.toFinset := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons w ts ih =>
    cases ts with
    | nil => simp
    | cons w₂ ts' =>
      have hmap : ((w :: w₂ :: ts').map (CommWord.toTerm : CommWord α → _)) =
          w.toTerm :: w₂.toTerm :: ts'.map CommWord.toTerm := rfl
      simp_rw [hmap]
      rw [AddIdempSemiring.termListSum_cons_cons, commWordSupport_addTerm,
        CommWord.commWordSupport_toTerm]
      have ih' : commWordSupport (AddIdempSemiring.termListSum
          (w₂.toTerm :: ts'.map CommWord.toTerm) (List.cons_ne_nil _ _)) =
          (w₂ :: ts').toFinset := ih (List.cons_ne_nil _ _)
      rw [ih', List.toFinset_cons, Finset.singleton_union]; simp

private lemma commWordSupport_commWordFinsetToTerm {α : Type*} [LinearOrder α]
    (U : Finset (CommWord α)) (hU : U.Nonempty) :
    commWordSupport (commWordFinsetToTerm U hU) = U := by
  rw [commWordFinsetToTerm, commWordSupport_termListSum_map_toTerm U.toList
    (by simp [Finset.toList_eq_nil, hU.ne_empty])]; ext x; simp

private lemma realize_commWordFinsetToTerm {α S : Type*} [LinearOrder α] [AddIdempSemiring S]
    [IsCommMul S] [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (U : Finset (CommWord α)) (hU : U.Nonempty) (v : α → S) :
    (commWordFinsetToTerm U hU).realize v =
      AddIdempSemiring.finsetSum U hU (CommWord.eval v) := by
  rw [realize_eq_finsetSum_commWordSupport]
  exact AddIdempSemiring.finsetSum_congr _ _ (commWordSupport_commWordFinsetToTerm U hU)
    fun _ _ ↦ rfl

private lemma count_sum_replicate_gs {d s : ℕ} (c : Fin d → Fin (s + 1)) (j : Fin d) :
    ((Finset.univ : Finset (Fin d)).sum (fun i ↦ Multiset.replicate (c i).1 i)).count j =
      (c j).1 := by simp [Multiset.count_sum', Multiset.count_replicate]

private def wordOfCounts_gs {d s : ℕ} (c : Fin d → Fin (s + 1)) (hc : ∃ j, 0 < (c j).1) :
    CommWord (Fin d) :=
  ⟨(Finset.univ : Finset (Fin d)).sum (fun i ↦ Multiset.replicate (c i).1 i), by
    obtain ⟨j, hj⟩ := hc; intro h0
    have hcj := count_sum_replicate_gs c j; rw [h0] at hcj; change 0 = (c j).1 at hcj; omega⟩

private def shortWordsFinset (d : ℕ) : Finset (CommWord (Fin d)) :=
  let S : Finset (Fin d → Fin (d + 1)) :=
    Finset.univ.filter fun c : Fin d → Fin (d + 1) ↦ ∃ j : Fin d, 0 < (c j).1
  have hS : ∀ c ∈ S, ∃ j : Fin d, 0 < (c j).1 := fun _ hc ↦ (Finset.mem_filter.mp hc).2
  (S.attach.image fun c ↦ wordOfCounts_gs c.1 (hS c.1 c.2)).filter fun w ↦ w.length ≤ d

private lemma mem_shortWordsFinset_iff {d : ℕ} {w : CommWord (Fin d)} :
    w ∈ shortWordsFinset d ↔ w.length ≤ d := by
  refine ⟨fun hw ↦ (Finset.mem_filter.mp hw).2, fun hlen ↦ Finset.mem_filter.mpr ⟨?_, hlen⟩⟩
  let c : Fin d → Fin (d + 1) := fun j ↦ ⟨w.count j, Nat.lt_succ_of_le (by
    have h1 : w.count j ≤ w.multiset.card := Multiset.count_le_card j w.multiset
    exact h1.trans hlen)⟩
  have hc : c ∈ Finset.univ.filter fun c : Fin d → Fin (d + 1) ↦ ∃ j : Fin d, 0 < (c j).1 := by
    rw [Finset.mem_filter]
    obtain ⟨j, hj⟩ := w.content_nonempty
    exact ⟨Finset.mem_univ c, ⟨j, CommWord.mem_content_iff_count_pos.mp hj⟩⟩
  refine Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, CommWord.ext_count fun j ↦ ?_⟩
  rw [CommWord.count_def, wordOfCounts_gs, count_sum_replicate_gs]

private noncomputable def gammaGreatest (d : ℕ) : Finset addIdempSemiring.FinEquation := by
  classical
  let CS : Finset (Finset (CommWord (Fin d))) :=
    (shortWordsFinset d).powerset.filter Finset.Nonempty
  have hCS : ∀ U : CS, U.1.Nonempty := fun U ↦ (Finset.mem_filter.mp U.2).2
  exact ((CS.attach ×ˢ CS.attach).filter fun p : CS × CS ↦
      SatisfiesEquation MaxPlusNat
        (commWordFinsetToTerm p.1.1 (hCS p.1))
        (commWordFinsetToTerm p.2.1 (hCS p.2))).image
    fun p : CS × CS ↦
      ⟨d, commWordFinsetToTerm p.1.1 (hCS p.1), commWordFinsetToTerm p.2.1 (hCS p.2)⟩

private lemma gammaGreatest_sat_maxPlusNat (d : ℕ) :
    ∀ e ∈ gammaGreatest d, SatisfiesEquation MaxPlusNat e.2.1 e.2.2 := fun e he ↦ by
  classical
  dsimp only [gammaGreatest] at he
  rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
  rw [Finset.mem_filter] at hp
  exact hp.2

private lemma mem_gammaGreatest_of_sub {d : ℕ} (U₁ U₂ : Finset (CommWord (Fin d)))
    (hU₁ : U₁.Nonempty) (hU₂ : U₂.Nonempty)
    (hs₁ : U₁ ⊆ shortWordsFinset d) (hs₂ : U₂ ⊆ shortWordsFinset d)
    (hmax : SatisfiesEquation MaxPlusNat (commWordFinsetToTerm U₁ hU₁)
      (commWordFinsetToTerm U₂ hU₂)) :
    (⟨d, commWordFinsetToTerm U₁ hU₁, commWordFinsetToTerm U₂ hU₂⟩ :
      addIdempSemiring.FinEquation) ∈ gammaGreatest d := by
  classical
  dsimp only [gammaGreatest]
  have h1 : U₁ ∈ (shortWordsFinset d).powerset.filter Finset.Nonempty :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs₁, hU₁⟩
  have h2 : U₂ ∈ (shortWordsFinset d).powerset.filter Finset.Nonempty :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs₂, hU₂⟩
  refine Finset.mem_image.mpr ⟨(⟨U₁, h1⟩, ⟨U₂, h2⟩), ?_, rfl⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, hmax⟩

private lemma gammaGreatest_one_trivial :
    ∀ e ∈ gammaGreatest 1, ∀ (B : Bundled.{0} addIdempSemiring.Structure),
      SatisfiesEquation B e.2.1 e.2.2 := by
  classical
  intro e he B
  dsimp only [gammaGreatest] at he
  rcases Finset.mem_image.mp he with ⟨⟨⟨U₁, hU₁⟩, ⟨U₂, hU₂⟩⟩, _, rfl⟩
  have hsub1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1
  have hne1 := (Finset.mem_filter.mp hU₁).2
  have hsub2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1
  have hne2 := (Finset.mem_filter.mp hU₂).2
  have hsubsingleton : ∀ w₁ ∈ shortWordsFinset 1, ∀ w₂ ∈ shortWordsFinset 1, w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂
    have hlen1 : w₁.length = 1 := le_antisymm (mem_shortWordsFinset_iff.mp hw₁) w₁.one_le_length
    have hlen2 : w₂.length = 1 := le_antisymm (mem_shortWordsFinset_iff.mp hw₂) w₂.one_le_length
    obtain ⟨m₁, hm₁⟩ := w₁; obtain ⟨m₂, hm₂⟩ := w₂
    obtain ⟨a₁, rfl⟩ := Multiset.card_eq_one.mp hlen1
    obtain ⟨a₂, rfl⟩ := Multiset.card_eq_one.mp hlen2
    exact CommWord.ext (by simp [Fin.eq_zero a₁, Fin.eq_zero a₂])
  have hEq : U₁ = U₂ := by
    obtain ⟨w₁, hw₁⟩ := hne1; obtain ⟨w₂, hw₂⟩ := hne2
    ext w
    exact ⟨fun hw ↦ (hsubsingleton w (hsub1 hw) w₂ (hsub2 hw₂)) ▸ hw₂,
      fun hw ↦ (hsubsingleton w (hsub2 hw) w₁ (hsub1 hw₁)) ▸ hw₁⟩
  subst hEq
  exact fun _ ↦ rfl

private def restrictWordGs {α : Type*} [DecidableEq α] (Y : Finset α) (w : CommWord α)
    (hY : (w.content ∩ Y).Nonempty) : CommWord α :=
  ⟨w.multiset.filter (· ∈ Y), by
    obtain ⟨a, ha⟩ := hY; rcases Finset.mem_inter.mp ha with ⟨haw, haY⟩
    exact Multiset.ne_zero_iff_exists_mem.mpr
      ⟨a, Multiset.mem_filter.mpr ⟨CommWord.mem_content.mp haw, haY⟩⟩⟩

private lemma restrictWordGs_isFactorOf {α : Type*} [DecidableEq α] (Y : Finset α) (w : CommWord α)
    (hY : (w.content ∩ Y).Nonempty) : (restrictWordGs Y w hY).IsFactorOf w :=
  Multiset.filter_le _ _

private lemma restrictWordGs_content_subset {α : Type*} [DecidableEq α] (Y : Finset α)
    (w : CommWord α) (hY : (w.content ∩ Y).Nonempty) : (restrictWordGs Y w hY).content ⊆ Y :=
  fun _ ha ↦ (Multiset.mem_filter.mp (CommWord.mem_content.mp ha)).2

private lemma restrictWordGs_isLinear {α : Type*} [DecidableEq α] (Y : Finset α) {w : CommWord α}
    (hw : w.IsLinear) (hY : (w.content ∩ Y).Nonempty) : (restrictWordGs Y w hY).IsLinear :=
  Multiset.Nodup.filter _ hw

private lemma restrictWordGs_eval_maxPlusNat {n : ℕ} (Y : Finset (Fin n)) (v : Fin n → MaxPlusNat)
    (w : CommWord (Fin n)) (hwY : (w.content ∩ Y).Nonempty) :
    (restrictWordGs Y w hwY).eval v =
      w.eval (fun j ↦ if j ∈ Y then v j else ⟨0⟩) := by
  apply MaxPlusNat.ext
  rw [MaxPlusNat.val_eval_commWord_fintype, MaxPlusNat.val_eval_commWord_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (w.multiset.filter (· ∈ Y)).count j * (v j).val =
    w.count j * (if j ∈ Y then v j else ⟨0⟩).val
  rw [Multiset.count_filter, ← CommWord.count_def]
  split_ifs with hj <;> simp

private lemma satisfies_absorb_of_gammaGreatest {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (hA : ∀ x y : S, x * y + x = x * y) {d : ℕ} (hd : 1 ≤ d)
    (hG : ∀ e ∈ gammaGreatest d, SatisfiesEquation S e.2.1 e.2.2)
    {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n))
    (hMax : SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm))
    (hqd : q.length ≤ d)
    (hu : ∀ w ∈ commWordSupport u, w.IsLinear ∨ w.length ≤ d) :
    SatisfiesEquation S u (AddIdempSemiring.addTerm u q.toTerm) := by
  classical
  have hsub : q.content ⊆ u.varFinset := content_subset_of_satisfies_maxPlusNat hMax
  let Y : Finset (Fin n) := q.content
  let WY : Finset (CommWord (Fin n)) := (commWordSupport u).filter fun w ↦ (w.content ∩ Y).Nonempty
  have hWY_mem : ∀ w ∈ WY, (w.content ∩ Y).Nonempty := fun _ hw ↦ (Finset.mem_filter.mp hw).2
  have hWY_ne : WY.Nonempty := by
    obtain ⟨x, hxY⟩ := q.content_nonempty
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp ((varFinset_eq_biUnion_content u) ▸ hsub hxY)
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, ⟨x, Finset.mem_inter.mpr ⟨hxw, hxY⟩⟩⟩⟩
  let Vset : Finset (CommWord (Fin n)) :=
    WY.attach.image fun w ↦ restrictWordGs Y w.1 (hWY_mem w.1 w.2)
  have hVne : Vset.Nonempty := hWY_ne.attach.image _
  let vTerm : addIdempSemiring.Term (Fin n) := commWordFinsetToTerm Vset hVne
  have hN_vq : SatisfiesEquation MaxPlusNat vTerm (AddIdempSemiring.addTerm vTerm q.toTerm) := by
    intro v
    let v' : Fin n → MaxPlusNat := fun j ↦ if j ∈ Y then v j else ⟨0⟩
    have hv'_sat := hMax v'
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at hv'_sat
    have hu_eq : u.realize v' = vTerm.realize v := by
      dsimp only [vTerm]
      rw [realize_eq_finsetSum_commWordSupport, realize_commWordFinsetToTerm]
      refine AddIdempSemiring.natLE_antisymm
        ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
        ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w' hw' ↦ ?_)
      · by_cases hwY : (w.content ∩ Y).Nonempty
        · rw [← restrictWordGs_eval_maxPlusNat Y v w hwY]
          exact AddIdempSemiring.natLE_finsetSum hVne (CommWord.eval v)
            (Finset.mem_image.mpr ⟨⟨w, Finset.mem_filter.mpr ⟨hw, hwY⟩⟩,
              Finset.mem_attach _ _, rfl⟩)
        · have hw0 : (w.eval v').val = 0 := by
            rw [MaxPlusNat.val_eval_commWord]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjY : j ∉ Y := fun h ↦ hwY ⟨j, Finset.mem_inter.mpr ⟨hj, h⟩⟩
            simp [v', hjY]
          obtain ⟨w₀, hw₀⟩ := hVne
          rw [MaxPlusNat.natLE_iff, hw0]
          exact Nat.zero_le _
      · rcases Finset.mem_image.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
        rw [restrictWordGs_eval_maxPlusNat Y v w]
        exact AddIdempSemiring.natLE_finsetSum _ _ (Finset.mem_filter.mp hw).1
    have hq_eq : q.eval v' = q.eval v :=
      eval_congr_content fun j hj ↦ by simp only [v', Y, hj, ↓reduceIte]
    rw [hu_eq, hq_eq] at hv'_sat
    rwa [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm]
  have hY_card : Y.card ≤ d := (Multiset.toFinset_card_le q.multiset).trans hqd
  let eY : Fin Y.card ≃ Y := Y.equivFin.symm
  obtain ⟨j₀, _⟩ := q.content_nonempty
  let toFinD : Fin n → Fin d := fun j ↦
    if hj : j ∈ Y then ⟨(eY.symm ⟨j, hj⟩).1, by have := (eY.symm ⟨j, hj⟩).2; omega⟩
    else ⟨0, hd⟩
  let fromFinD : Fin d → Fin n := fun i ↦ if hi : i.1 < Y.card then (eY ⟨i.1, hi⟩).1 else j₀
  have hretr : ∀ j ∈ Y, fromFinD (toFinD j) = j := fun j hj ↦ by
    have hto : toFinD j =
        ⟨(eY.symm ⟨j, hj⟩).1, by have := (eY.symm ⟨j, hj⟩).2; omega⟩ := by
      dsimp only [toFinD]; split_ifs; rfl
    have hlt : (eY.symm ⟨j, hj⟩).1 < Y.card := (eY.symm ⟨j, hj⟩).2
    rw [hto]; dsimp only [fromFinD]; split_ifs
    exact congrArg Subtype.val (eY.apply_symm_apply ⟨j, hj⟩)
  let U₁ : Finset (CommWord (Fin d)) := Vset.image (mapCommWord toFinD)
  let U₂ : Finset (CommWord (Fin d)) := insert (mapCommWord toFinD q) U₁
  have hU₁ : U₁.Nonempty := hVne.image _
  have hU₂ : U₂.Nonempty := Finset.insert_nonempty _ _
  have hlen_V : ∀ w' ∈ Vset, w'.length ≤ d := fun w' hw' ↦ by
    rcases Finset.mem_image.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
    have hw_u : w ∈ commWordSupport u := (Finset.mem_filter.mp hw).1
    rcases hu w hw_u with hlin | hlen
    · rw [length_eq_card_content_of_isLinear (restrictWordGs_isLinear Y hlin _)]
      exact (Finset.card_le_card (restrictWordGs_content_subset Y w _)).trans hY_card
    · exact (restrictWordGs_isFactorOf Y w _).length_le.trans hlen
  have hU₁_short : U₁ ⊆ shortWordsFinset d := fun w' hw' ↦ by
    rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
    exact mem_shortWordsFinset_iff.mpr (by simpa using hlen_V w hw)
  have hU₂_short : U₂ ⊆ shortWordsFinset d := fun w' hw' ↦ by
    rcases Finset.mem_insert.mp hw' with rfl | hw₁
    · exact mem_shortWordsFinset_iff.mpr (by simpa using hqd)
    · exact hU₁_short hw₁
  have hN_U : SatisfiesEquation MaxPlusNat (commWordFinsetToTerm U₁ hU₁)
      (commWordFinsetToTerm U₂ hU₂) := fun vd ↦ by
    have h1 : (commWordFinsetToTerm U₁ hU₁).realize vd = vTerm.realize (vd ∘ toFinD) := by
      dsimp only [vTerm]
      rw [realize_commWordFinsetToTerm, realize_commWordFinsetToTerm]
      refine AddIdempSemiring.natLE_antisymm
        ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w' hw' ↦ ?_)
        ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
      · rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        rw [eval_mapCommWord]
        exact AddIdempSemiring.natLE_finsetSum hVne (CommWord.eval (vd ∘ toFinD)) hw
      · rw [← eval_mapCommWord toFinD w vd]
        exact AddIdempSemiring.natLE_finsetSum hU₁ (CommWord.eval vd) (Finset.mem_image_of_mem _ hw)
    have h2 : (commWordFinsetToTerm U₂ hU₂).realize vd =
        (AddIdempSemiring.addTerm vTerm q.toTerm).realize (vd ∘ toFinD) := by
      rw [realize_commWordFinsetToTerm, AddIdempSemiring.realize_addTerm,
        CommWord.realize_toTerm, ← h1]
      refine AddIdempSemiring.natLE_antisymm
        ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w' hw' ↦ ?_) ?_
      · rcases Finset.mem_insert.mp hw' with rfl | hw₁
        · rw [eval_mapCommWord]; exact AddIdempSemiring.natLE_add_right _ _
        · refine AddIdempSemiring.natLE_trans ?_ (AddIdempSemiring.natLE_add_left _ _)
          rw [realize_commWordFinsetToTerm]
          exact AddIdempSemiring.natLE_finsetSum hU₁ _ hw₁
      · refine AddIdempSemiring.add_natLE_iff.mpr ⟨?_, ?_⟩
        · rw [realize_commWordFinsetToTerm, AddIdempSemiring.finsetSum_natLE_iff]
          intro w' hw'
          exact AddIdempSemiring.natLE_finsetSum hU₂ _ (Finset.mem_insert_of_mem hw')
        · rw [← eval_mapCommWord toFinD q vd]
          exact AddIdempSemiring.natLE_finsetSum hU₂ _ (Finset.mem_insert_self _ _)
    rw [h1, h2]
    exact hN_vq (vd ∘ toFinD)
  have hS_U := hG _ (mem_gammaGreatest_of_sub U₁ U₂ hU₁ hU₂ hU₁_short hU₂_short hN_U)
  intro v
  have hS_v := hS_U (v ∘ fromFinD)
  dsimp only at hS_v
  have hback : ∀ w : CommWord (Fin n), w.content ⊆ Y →
      (mapCommWord toFinD w).eval (v ∘ fromFinD) = w.eval v := fun w hwY ↦ by
    rw [eval_mapCommWord]
    exact eval_congr_content fun j hj ↦ congrArg v (hretr j (hwY hj))
  have hV_sub : ∀ w' ∈ Vset, w'.content ⊆ Y := fun w' hw' ↦ by
    rcases Finset.mem_image.mp hw' with ⟨⟨w, _⟩, _, rfl⟩
    exact restrictWordGs_content_subset Y w _
  have hq_le_V : AddIdempSemiring.natLE (q.eval v) (vTerm.realize v) := by
    dsimp only [vTerm]
    rw [realize_commWordFinsetToTerm, ← hback q Finset.Subset.rfl]
    have hmem : AddIdempSemiring.natLE ((mapCommWord toFinD q).eval (v ∘ fromFinD))
        ((commWordFinsetToTerm U₂ hU₂).realize (v ∘ fromFinD)) := by
      rw [realize_commWordFinsetToTerm]
      exact AddIdempSemiring.natLE_finsetSum hU₂ _ (Finset.mem_insert_self _ _)
    rw [← hS_v, realize_commWordFinsetToTerm] at hmem
    refine AddIdempSemiring.natLE_trans hmem
      ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w' hw' ↦ ?_)
    rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
    rw [hback w (hV_sub w hw)]
    exact AddIdempSemiring.natLE_finsetSum hVne (CommWord.eval v) hw
  have hV_le_u : AddIdempSemiring.natLE (vTerm.realize v) (u.realize v) := by
    dsimp only [vTerm]
    rw [realize_commWordFinsetToTerm, realize_eq_finsetSum_commWordSupport,
      AddIdempSemiring.finsetSum_natLE_iff]
    intro w' hw'
    rcases Finset.mem_image.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
    exact AddIdempSemiring.natLE_trans
      (factor_eval_natLE hA (restrictWordGs_isFactorOf Y w _) v)
      (AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ (Finset.mem_filter.mp hw).1)
  rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
    ← AddIdempSemiring.natLE_iff]
  exact AddIdempSemiring.natLE_trans hq_le_V hV_le_u

private lemma isLinear_and_isFactorOf_of_eval_indicator_le {n : ℕ}
    {w q : CommWord (Fin n)}
    (hle : q.length ≤ (w.eval (fun j ↦ if j ∈ q.content then (⟨1⟩ : MaxPlusNat) else ⟨0⟩)).val)
    (hwlin : w.IsLinear) : q.IsLinear ∧ q.IsFactorOf w := by
  have h1 : ∀ j : Fin n, w.count j ≤ 1 := CommWord.isLinear_iff_count_le_one.mp hwlin
  have hval : (w.eval (fun j ↦ if j ∈ q.content then (⟨1⟩ : MaxPlusNat) else ⟨0⟩)).val =
      (w.content ∩ q.content).card := by
    rw [MaxPlusNat.val_eval_commWord]
    calc
      ∑ x ∈ w.content, w.count x * (if x ∈ q.content then (⟨1⟩ : MaxPlusNat) else ⟨0⟩).val =
          ∑ x ∈ w.content, if x ∈ q.content then 1 else 0 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hpos := CommWord.mem_content_iff_count_pos.mp hx
        have hcx : w.count x = 1 := le_antisymm (h1 x) hpos
        split_ifs <;> simp [hcx]
      _ = (w.content ∩ q.content).card := by
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter]
        simp
  have hcard_le : (w.content ∩ q.content).card ≤ q.content.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hq_card_le : q.content.card ≤ q.length := Multiset.toFinset_card_le q.multiset
  have hcard_eq : (w.content ∩ q.content).card = q.content.card := by omega
  have hq_sub : q.content ⊆ w.content := by
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard_eq.ge
    rw [← heq]; exact Finset.inter_subset_left
  have hq_len_eq : q.content.card = q.length := by omega
  have hqlin : q.IsLinear := by
    have hdedup : q.multiset.dedup = q.multiset :=
      Multiset.eq_of_le_of_card_le q.multiset.dedup_le
        (by change q.length ≤ q.content.card; omega)
    change q.multiset.Nodup
    rw [← hdedup]
    exact Multiset.nodup_dedup q.multiset
  refine ⟨hqlin, CommWord.isFactorOf_iff_forall_count_le.mpr fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (q.count j) with h0 | hpos
  · simp [h0]
  · have hq1 : q.count j ≤ 1 := CommWord.isLinear_iff_count_le_one.mp hqlin j
    have hjw : j ∈ w.content := hq_sub (CommWord.mem_content_iff_count_pos.mpr hpos)
    have hw1 : 1 ≤ w.count j := CommWord.mem_content_iff_count_pos.mp hjw
    omega

private lemma mem_modelsFinEquations_greatestBasis_of_mem_varM
    {eq₀ : addIdempSemiring.FinEquation} {G : Finset addIdempSemiring.FinEquation}
    (hG : ∀ e ∈ G, SatisfiesEquation MaxPlusNat e.2.1 e.2.2)
    {B : Bundled.{0} addIdempSemiring.Structure} (hBM : B ∈ varM)
    (heq₀ : SatisfiesEquation B eq₀.2.1 eq₀.2.2) :
    B ∈ modelsFinEquations.{0, 0, 0}
      ((insert eqA (insert eq₀ (commAiAxioms ∪ G)) : Finset addIdempSemiring.FinEquation) :
        Set addIdempSemiring.FinEquation) := by
  have hBA : B ∈ varA := varM_le_varA hBM
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, sigmaA_def] at hBA
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    modelsFinEquations_anti (Finset.coe_subset.mpr
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))) hBA
  have hA_sat : SatisfiesEquation B eqA.2.1 eqA.2.2 :=
    (mem_modelsFinEquations_iff.mp hBA) eqA (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hM_sat : ∀ e ∈ G, SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦ by
    rw [AiVariety.mem_iff, varM_def, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff] at hBM
    exact hBM e (hG e he)
  rw [mem_modelsFinEquations_iff]
  intro e he
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he
  · exact hA_sat
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact heq₀
    · rcases Finset.mem_union.mp he with hec | heg
      · exact (mem_modelsFinEquations_iff.mp hcomm) _ (Finset.mem_coe.mpr hec)
      · exact hM_sat e heg

private lemma mem_varM_and_sat_of_greatestBasis
    {eq₀ : addIdempSemiring.FinEquation} {G : Finset addIdempSemiring.FinEquation}
    {B : Bundled.{0} addIdempSemiring.Structure}
    (hB : B ∈ modelsFinEquations.{0, 0, 0}
      ((insert eqA (insert eq₀ (commAiAxioms ∪ G)) : Finset addIdempSemiring.FinEquation) :
        Set addIdempSemiring.FinEquation))
    (habs : ∀ (β : Type) [AddIdempSemiring β] [IsCommMul β],
      let _ := AddIdempSemiring.toStructure (S := β)
      let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
      (∀ x y : β, x * y + x = x * y) →
      SatisfiesEquation β eq₀.2.1 eq₀.2.2 →
      (∀ e ∈ G, SatisfiesEquation β e.2.1 e.2.2) →
      ∀ {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
        SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) →
        SatisfiesEquation β u (AddIdempSemiring.addTerm u q.toTerm)) :
    B ∈ varM ∧ SatisfiesEquation B eq₀.2.1 eq₀.2.2 := by
  rw [mem_modelsFinEquations_iff] at hB
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    mem_modelsFinEquations_iff.mpr fun e he ↦ hB e (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_coe.mp he)))))
  have hA_sat := hB eqA (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have heq₀_sat := hB eq₀ (Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hG_sat : ∀ e ∈ G, SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦
    hB e (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ he))))
  refine ⟨?_, heq₀_sat⟩
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi hA_sat heq₀_sat hG_sat ⊢
  subst hstr; let _ := inst1
  let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  let _ := AddIdempSemiring.toStructure (S := β)
  let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
  have hA' : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hA_sat
  rw [AiVariety.mem_iff, varM_def, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
  rintro ⟨n, t₁, t₂⟩ ht
  change SatisfiesEquation β t₁ t₂
  change SatisfiesEquation MaxPlusNat t₁ t₂ at ht
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at ht ⊢
  exact ⟨fun w hw ↦ habs β hA' heq₀_sat hG_sat t₁ w (ht.1 w hw),
    fun w hw ↦ habs β hA' heq₀_sat hG_sat t₂ w (ht.2 w hw)⟩

/-- For every `r ≥ 1`, `varM ⊓ aiVarietyModels {linearGreatestEq r hr}` is finitely based. -/
theorem isFinitelyBasedClass_varM_inf_linearGreatestEq {r : ℕ} (hr : 1 ≤ r) :
    IsFinitelyBasedClass
      ((varM ⊓ aiVarietyModels {linearGreatestEq r hr} : AiVariety) : AiClass) := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have htriv : varM ⊓ aiVarietyModels {linearGreatestEq 1 le_rfl} = trivialAiVariety := by
      apply le_antisymm _ bot_le
      rw [AiVariety.le_iff]
      intro B ⟨hBM, hB1⟩
      rw [← AiVariety.mem_iff, ← trivialAiVariety_def, mem_trivialAiVariety_iff]
      rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, _instc, hstr, _⟩
      have hsat : SatisfiesEquation B (linearGreatestEq 1 le_rfl).2.1
          (linearGreatestEq 1 le_rfl).2.2 :=
        (mem_modelsFinEquations_iff.mp hB1) (linearGreatestEq 1 le_rfl) rfl
      rcases B with ⟨β, str⟩; dsimp only at inst1 _instc hstr hsat ⊢; subst hstr
      let _ := inst1; let _ := _instc
      have hw1 : linearGreatestWord 1 le_rfl = CommWord.of 0 :=
        CommWord.ext_count fun i ↦ by rw [Fin.eq_zero i, count_linearGreatestWord]; simp
      have hall := (satisfiesEquation_greatestWordEq_iff (S := β)
        (linearGreatestWord 1 le_rfl)).mp hsat
      have hconst : ∀ x y : β, x + y = x := fun x y ↦ by
        have h := hall (fun _ ↦ x) y
        rwa [hw1, CommWord.eval_of] at h
      exact ⟨fun x y ↦ (hconst x y).symm.trans ((add_comm x y).trans (hconst y x))⟩
    rw [htriv, coe_trivialAiVariety]
    let eqTriv : addIdempSemiring.FinEquation := ⟨2, .var 0, .var 1⟩
    refine isFinitelyBasedClass_of_finite_basis (Set.finite_singleton eqTriv) ?_
    ext B
    rw [mem_modelsFinEquations_iff, mem_modelsFinEquations_iff]
    exact ⟨fun h _ _ _ ↦ @Subsingleton.elim B (mem_trivialAiVariety_iff.mp (by
        rw [AiVariety.mem_iff, coe_trivialAiVariety, mem_modelsFinEquations_iff]; exact h)) _ _,
      fun h _ _ _ ↦ h eqTriv rfl ![_, _]⟩
  · let d : ℕ := r - 1
    have hd : 1 ≤ d := by omega
    let F : Finset addIdempSemiring.FinEquation :=
      insert eqA (insert (linearGreatestEq r hr) (commAiAxioms ∪ gammaGreatest d))
    refine isFinitelyBasedClass_of_finite_basis F.finite_toSet (le_antisymm ?_ ?_)
    · intro B ⟨hBM, hBr⟩
      exact mem_modelsFinEquations_greatestBasis_of_mem_varM (gammaGreatest_sat_maxPlusNat d) hBM
        ((mem_modelsFinEquations_iff.mp hBr) _ rfl)
    · intro B hB
      have ⟨hBM, hlin_sat⟩ := mem_varM_and_sat_of_greatestBasis hB
        fun β _ _ hA' hlin_sat hG_sat {n} u q hMax ↦ by
          by_cases hbig : ∃ w ∈ commWordSupport u, r ≤ w.length
          · obtain ⟨w, hwu, hwr⟩ := hbig
            have hgw := satisfiesEquation_linearGreatestEq_imp_of_le_length hA' hr hlin_sat hwr
            rw [satisfiesEquation_greatestWordEq_iff] at hgw
            intro v
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
              ← AddIdempSemiring.natLE_iff]
            exact AddIdempSemiring.natLE_trans
              (by rw [AddIdempSemiring.natLE_iff, add_comm]; exact hgw v (q.eval v))
              (by rw [realize_eq_finsetSum_commWordSupport]
                  exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hwu)
          · push Not at hbig
            have hu_d : ∀ w ∈ commWordSupport u, w.length ≤ d := fun w hw ↦ by
              have := hbig w hw; omega
            have hqd : q.length ≤ d := by
              have hv := hMax (fun _ ↦ ⟨1⟩)
              rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at hv
              have hval := congrArg MaxPlusNat.val hv
              rw [MaxPlusNat.val_add] at hval
              have hu_le : (u.realize (fun _ : Fin n ↦ (⟨1⟩ : MaxPlusNat))).val ≤ d := by
                rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum,
                  Finset.sup'_le_iff]
                intro w hw
                rw [MaxPlusNat.val_eval_commWord]
                simpa [CommWord.sum_count_eq_length] using hu_d w hw
              have hq_eq : (q.eval (fun _ : Fin n ↦ (⟨1⟩ : MaxPlusNat))).val = q.length := by
                rw [MaxPlusNat.val_eval_commWord]
                simp [CommWord.sum_count_eq_length]
              omega
            exact satisfies_absorb_of_gammaGreatest hA' hd hG_sat u q hMax hqd
              (fun w hw ↦ Or.inr (hu_d w hw))
      exact ⟨hBM, mem_modelsFinEquations_iff.mpr fun e he ↦
        (Set.mem_singleton_iff.mp he) ▸ hlin_sat⟩

private lemma varM_inf_singleSquareGreatestEq_eq_models (m : ℕ) :
    (varM ⊓ aiVarietyModels {singleSquareGreatestEq m} : AiVariety) =
      aiVarietyModels
        ((insert eqA (insert (singleSquareGreatestEq m)
            (commAiAxioms ∪ if m = 0 then ∅ else gammaGreatest (m + 1))) :
          Finset addIdempSemiring.FinEquation) : Set addIdempSemiring.FinEquation) := by
  classical
  let d : ℕ := m + 1
  have hd : 1 ≤ d := Nat.succ_pos m
  let G : Finset addIdempSemiring.FinEquation := if m = 0 then ∅ else gammaGreatest d
  apply AiVariety.ext
  rw [AiVariety.coe_inf, coe_aiVarietyModels, coe_aiVarietyModels]
  refine le_antisymm ?_ ?_
  · intro B ⟨hBM, hBm⟩
    refine mem_modelsFinEquations_greatestBasis_of_mem_varM ?_ hBM
      ((mem_modelsFinEquations_iff.mp hBm) _ rfl)
    intro e he
    split_ifs at he with hm0
    · exact (Finset.notMem_empty e he).elim
    · exact gammaGreatest_sat_maxPlusNat d e he
  · intro B hB
    have ⟨hBM, hsq_sat⟩ := mem_varM_and_sat_of_greatestBasis hB
      fun β _ _ hA' hsq_sat hG_sat {n} u q hMax ↦ by
        have hG_full : ∀ e ∈ gammaGreatest d, SatisfiesEquation β e.2.1 e.2.2 := fun e he ↦ by
          by_cases hm0 : m = 0
          · subst hm0
            exact gammaGreatest_one_trivial e he (AddIdempSemiring.bundled β)
          · simp only [hm0, ↓reduceIte] at hG_sat
            exact hG_sat e he
        by_cases hbig : ∃ w ∈ commWordSupport u, ¬ w.IsLinear ∧ d + 1 ≤ w.length
        · obtain ⟨w, hwu, hwnl, hwl⟩ := hbig
          have hgw := satisfiesEquation_singleSquareGreatestEq_imp_of_not_isLinear
            hA' hsq_sat hwnl hwl
          rw [satisfiesEquation_greatestWordEq_iff] at hgw
          intro v
          rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
            ← AddIdempSemiring.natLE_iff]
          exact AddIdempSemiring.natLE_trans
            (by rw [AddIdempSemiring.natLE_iff, add_comm]; exact hgw v (q.eval v))
            (by rw [realize_eq_finsetSum_commWordSupport]
                exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hwu)
        · push Not at hbig
          have hu_cond : ∀ w ∈ commWordSupport u, w.IsLinear ∨ w.length ≤ d := fun w hw ↦ by
            by_cases hlin : w.IsLinear
            · exact Or.inl hlin
            · have := hbig w hw hlin; exact Or.inr (by omega)
          by_cases hqd : q.length ≤ d
          · exact satisfies_absorb_of_gammaGreatest hA' hd hG_full u q hMax hqd hu_cond
          · have hq_gt : d < q.length := by omega
            let v : Fin n → MaxPlusNat := fun j ↦ if j ∈ q.content then ⟨1⟩ else ⟨0⟩
            have hq_val : (q.eval v).val = q.length := by
              rw [MaxPlusNat.val_eval_commWord, ← CommWord.sum_count_eq_length]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hvj : (v j).val = 1 := by simp only [v, hj, ↓reduceIte]
              rw [hvj, mul_one]
            have hsat_v := hMax v
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at hsat_v
            have hval := congrArg MaxPlusNat.val hsat_v
            rw [MaxPlusNat.val_add, hq_val] at hval
            have hu_ge : q.length ≤ (u.realize v).val := by omega
            rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum] at hu_ge
            obtain ⟨w, hwu, hweq⟩ := Finset.exists_mem_eq_sup' (commWordSupport_nonempty u)
              (fun w ↦ (w.eval v).val)
            have hw_ge : q.length ≤ (w.eval v).val := hweq ▸ hu_ge
            have hw_lin : w.IsLinear := by
              rcases hu_cond w hwu with hlin | hlen
              · exact hlin
              · exfalso
                have hw_le_len : (w.eval v).val ≤ w.length := by
                  rw [MaxPlusNat.val_eval_commWord, ← CommWord.sum_count_eq_length]
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  have hvj : (v j).val ≤ 1 := by dsimp only [v]; split_ifs <;> decide
                  simpa using Nat.mul_le_mul_left (w.count j) hvj
                omega
            have hfac := (isLinear_and_isFactorOf_of_eval_indicator_le hw_ge hw_lin).2
            intro vβ
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
              ← AddIdempSemiring.natLE_iff]
            exact AddIdempSemiring.natLE_trans (factor_eval_natLE hA' hfac vβ) (by
              rw [realize_eq_finsetSum_commWordSupport]
              exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hwu)
    exact ⟨hBM, mem_modelsFinEquations_iff.mpr fun e he ↦ (Set.mem_singleton_iff.mp he) ▸ hsq_sat⟩

/-- When `m = 0`, `varM ⊓ aiVarietyModels {singleSquareGreatestEq 0}` is defined by `commAiAxioms`,
`eqA`, and `singleSquareGreatestEq 0`. -/
theorem varM_inf_singleSquareGreatestEq_zero_eq :
    varM ⊓ aiVarietyModels {singleSquareGreatestEq 0} =
      aiVarietyModels
        ((insert eqA (insert (singleSquareGreatestEq 0) commAiAxioms) :
          Finset addIdempSemiring.FinEquation) : Set addIdempSemiring.FinEquation) := by
  have h := varM_inf_singleSquareGreatestEq_eq_models 0
  simpa only [↓reduceIte, Finset.union_empty] using h

/-- For every `m : ℕ`, `varM ⊓ aiVarietyModels {singleSquareGreatestEq m}` is finitely based. -/
theorem isFinitelyBasedClass_varM_inf_singleSquareGreatestEq (m : ℕ) :
    IsFinitelyBasedClass
      ((varM ⊓ aiVarietyModels {singleSquareGreatestEq m} : AiVariety) : AiClass) := by
  rw [varM_inf_singleSquareGreatestEq_eq_models m, coe_aiVarietyModels]
  exact isFinitelyBasedClass_modelsFinEquations_of_finite (Finset.finite_toSet _)

end OneGreatestBasis

end Papers.arxiv_2609_25843
