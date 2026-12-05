module

public import PaperLib.Algebra.Semiring.Flat
public import Papers.arxiv_2610_23478.MirrorWord

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Strict Mirror-Word Variety Chains and Local Finiteness of `W_∞`

This module formalizes:

1. `lem:chains` (`varietyW_ssubset_succ` and `varietyV_ssubset_varietyW`): strict inclusions
   `W_n ⊂ W_{n+1}` and `V_n ⊂ W_n` for all `n ≥ 1`.
2. `prop:infinite-local` (`isLocallyFiniteClass_varietyWInf`): local finiteness of `W_∞`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### Word-Evaluation Vanishing Criteria in `A_n` -/

section MirrorWordVanishing

private lemma lift_eq_word_props {n : ℕ} {α : Type*} [DecidableEq α]
    (g : α → MirrorWordFlatSemiring n) (w : FreeSemigroup α)
    {u : FreeSemigroup ℕ} {hu : u ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))}
    (heq : FreeSemigroup.lift g w = FlatWordSemiring.word u hu) :
    (∀ a ∈ w.toList, ∃ ua hua, g a = FlatWordSemiring.word ua hua) ∧
      w.toList.length ≤ u.toList.length ∧
      (∀ (a : α) (ua : FreeSemigroup ℕ)
        (hua : ua ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))),
        g a = FlatWordSemiring.word ua hua → w.toList.count a ≤ u.toList.count ua.head) := by
  induction w using FreeSemigroup.recOnMul generalizing u with
  | ih1 a =>
    rw [FreeSemigroup.lift_of] at heq
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      rw [FreeSemigroup.toList_of, List.mem_singleton] at hb
      subst hb
      exact ⟨u, hu, heq⟩
    · simp only [FreeSemigroup.toList_of, List.length_singleton]
      exact Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr u.toList_ne_nil)
    · intro b ua hua hba
      rw [FreeSemigroup.toList_of]
      by_cases hab : b = a
      · subst hab
        rw [heq, FlatWordSemiring.word_inj] at hba
        subst hba
        rw [List.count_singleton_self]
        exact List.count_pos_iff.mpr (by simp [FreeSemigroup.toList_def])
      · simp [Ne.symm hab]
  | @ih2 a w _ ih =>
    rw [map_mul, FreeSemigroup.lift_of] at heq
    cases ha : g a with
    | zero =>
      rw [ha, FlatWordSemiring.zero_eq, zero_mul] at heq
      cases heq
    | word ua hua =>
      cases hw : FreeSemigroup.lift g w with
      | zero =>
        rw [ha, hw, FlatWordSemiring.zero_eq, mul_zero] at heq
        cases heq
      | word uw huw =>
        rw [ha, hw] at heq
        by_cases huaw : ua * uw ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
        · rw [FlatWordSemiring.mul_word_word_of_mem hua huw huaw, FlatWordSemiring.word_inj] at heq
          subst heq
          obtain ⟨hmem_w, hlen_w, hcnt_w⟩ := ih hw
          refine ⟨?_, ?_, ?_⟩
          · intro b hb
            rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
              List.mem_cons] at hb
            rcases hb with rfl | hbw
            · exact ⟨ua, hua, ha⟩
            · exact hmem_w b hbw
          · rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
              List.length_cons, FreeSemigroup.toList_mul, List.length_append]
            have hua_pos : 1 ≤ ua.toList.length :=
              Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr ua.toList_ne_nil)
            omega
          · intro b ub hub hgb
            rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
              FreeSemigroup.toList_mul, List.count_append]
            have hbw := hcnt_w b ub hub hgb
            by_cases hba : b = a
            · subst hba
              rw [List.count_cons_self]
              rw [ha, FlatWordSemiring.word_inj] at hgb
              subst hgb
              have hhead : 1 ≤ ua.toList.count ua.head :=
                List.count_pos_iff.mpr (by simp [FreeSemigroup.toList_def])
              omega
            · rw [List.count_cons_of_ne (Ne.symm hba)]
              omega
        · rw [FlatWordSemiring.mul_word_word_of_notMem hua huw huaw] at heq
          cases heq

theorem lift_mirrorWordFlat_eq_zero_of_length_gt {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (g : α → MirrorWordFlatSemiring n) (w : FreeSemigroup α)
    (hlen : 2 * n < w.toList.length) :
    FreeSemigroup.lift g w = FlatWordSemiring.zero := by
  classical
  cases hw : FreeSemigroup.lift g w with
  | zero => rfl
  | word u hu =>
    exfalso
    have ⟨_, hwu, _⟩ := lift_eq_word_props g w hw
    rcases hu with ⟨mw, hmw, hsub⟩
    rw [Set.mem_singleton_iff] at hmw
    subst hmw
    rw [FreeSemigroup.isSubword_iff, toList_mirrorWord] at hsub
    have hle := hsub.length_le
    rw [length_mirrorWordList hn] at hle
    omega

theorem lift_mirrorWordFlat_eq_zero_of_three_le_count {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    [DecidableEq α] (g : α → MirrorWordFlatSemiring n) (w : FreeSemigroup α) {a : α}
    (hcnt : 3 ≤ w.toList.count a) :
    FreeSemigroup.lift g w = FlatWordSemiring.zero := by
  cases hw : FreeSemigroup.lift g w with
  | zero => rfl
  | word u hu =>
    exfalso
    have ⟨hmem, _, hcnt_u⟩ := lift_eq_word_props g w hw
    have ha_mem : a ∈ w.toList := List.count_pos_iff.mp (by omega)
    obtain ⟨ua, hua, hga⟩ := hmem a ha_mem
    have huacnt := hcnt_u a ua hua hga
    rcases hu with ⟨mw, hmw, hsub⟩
    rw [Set.mem_singleton_iff] at hmw
    subst hmw
    rw [FreeSemigroup.isSubword_iff, toList_mirrorWord] at hsub
    have hle := List.IsInfix.count_le ua.head hsub
    have h2 := count_mirrorWordList hn ua.head
    omega

end MirrorWordVanishing

/-! ### Proposition `lem:chains`: Strict Chains `W_n ⊂ W_{n+1}` and `V_n ⊂ W_n` -/

section Chains

private lemma list_map_fin_val_finRange (m : ℕ) :
    (List.finRange m).map (fun i : Fin m ↦ i.1) = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private lemma mirrorWordFlat_lift_fin_letters {m : ℕ} (hm : 1 ≤ m)
    (w : FreeSemigroup (Fin m))
    (hw : FreeSemigroup.ofList (w.toList.map Fin.val) (by simp) ∈
      wordSubwords ({mirrorWord m} : Set (FreeSemigroup ℕ))) :
    FreeSemigroup.lift (fun i : Fin m ↦
      FlatWordSemiring.word (FreeSemigroup.of i.1)
        (mirrorWord_letter_mem_wordSubwords hm i.isLt)) w =
      FlatWordSemiring.word (FreeSemigroup.ofList (w.toList.map Fin.val) (by simp)) hw := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    exact FlatWordSemiring.word_inj.mpr (FreeSemigroup.toList_injective (by simp))
  | @ih2 a w _ ih =>
    have hw_sub : FreeSemigroup.ofList (w.toList.map Fin.val) (by simp) ∈
        wordSubwords ({mirrorWord m} : Set (FreeSemigroup ℕ)) := by
      rcases hw with ⟨mw, hmw, hsub⟩
      rw [Set.mem_singleton_iff] at hmw
      subst hmw
      refine ⟨mirrorWord m, Set.mem_singleton _, ?_⟩
      rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, FreeSemigroup.toList_mul,
        FreeSemigroup.toList_of, List.singleton_append, List.map_cons] at hsub
      rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList]
      exact List.IsInfix.trans ⟨[a.1], [], by simp⟩ hsub
    rw [map_mul, FreeSemigroup.lift_of, ih hw_sub]
    have hmul_eq : FreeSemigroup.of a.1 * FreeSemigroup.ofList (w.toList.map Fin.val) (by simp) =
        FreeSemigroup.ofList ((FreeSemigroup.of a * w).toList.map Fin.val) (by simp) :=
      FreeSemigroup.toList_injective (by simp)
    have hmem' : FreeSemigroup.of a.1 *
        FreeSemigroup.ofList (w.toList.map Fin.val) (by simp) ∈
        wordSubwords ({mirrorWord m} : Set (FreeSemigroup ℕ)) := by
      rw [hmul_eq]; exact hw
    rw [FlatWordSemiring.mul_word_word_of_mem _ hw_sub hmem']
    exact FlatWordSemiring.word_inj.mpr hmul_eq

/-- `lem:chains` (part 1): `W_n ⊂ W_{n+1}` for all `n ≥ 1`. -/
theorem varietyW_ssubset_succ {n : ℕ} (hn : 1 ≤ n) : varietyW n ⊂ varietyW (n + 1) := by
  refine ⟨varietyW_subset_of_le hn (Nat.le_succ n), fun hsub ↦ ?_⟩
  let qList : List (Fin (n + 1)) := List.finRange (n + 1) ++ (List.finRange (n + 1)).reverse
  have hq_ne : qList ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [qList] at hlen
  let q : FreeSemigroup (Fin (n + 1)) := FreeSemigroup.ofList qList hq_ne
  let cList : List (Fin (n + 1)) := (List.finRange (n + 1)).flatMap fun i ↦ [i, i, i]
  have hc_ne : cList ≠ [] := by
    intro h
    have h0 : (0 : Fin (n + 1)) ∈ cList := by
      rw [List.mem_flatMap]
      exact ⟨0, List.mem_finRange 0, by simp⟩
    rw [h] at h0
    cases h0
  let c : FreeSemigroup (Fin (n + 1)) := FreeSemigroup.ofList cList hc_ne
  let lhs : addIdempSemiring.Term (Fin (n + 1)) := q.toTerm
  let rhs : addIdempSemiring.Term (Fin (n + 1)) := addTerm q.toTerm c.toTerm
  have hsat_Wn : ∀ A ∈ varietyW n, SatisfiesEquation A lhs rhs := by
    intro A hA
    have hsat_hat : SatisfiesEquation (HatMirrorWordSemiring n) lhs rhs := by
      intro v
      simp only [lhs, rhs, realize_addTerm, FreeSemigroup.realize_toTerm]
      by_cases hzero : ∃ i : Fin (n + 1), v i = ZeroAdjunction.zero
      · obtain ⟨i, hi⟩ := hzero
        have hiq : i ∈ q.toList := by
          rw [FreeSemigroup.toList_ofList]
          exact List.mem_append_left _ (List.mem_finRange i)
        have hic : i ∈ c.toList := by
          rw [FreeSemigroup.toList_ofList, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, by simp⟩
        have hqz := (zeroAdjunction_lift_eq_zero_iff v q).mpr ⟨i, hiq, hi⟩
        have hcz := (zeroAdjunction_lift_eq_zero_iff v c).mpr ⟨i, hic, hi⟩
        rw [hqz, hcz, ZeroAdjunction.zero_add]
      · push Not at hzero
        have hg : ∀ i : Fin (n + 1), ∃ x : MirrorWordFlatSemiring n,
            v i = ZeroAdjunction.of x := fun i ↦ by
          cases h : v i with
          | zero => exact False.elim (hzero i h)
          | of x => exact ⟨x, rfl⟩
        choose g hg_eq using hg
        have hq_val : FreeSemigroup.lift v q =
            ZeroAdjunction.of (FreeSemigroup.lift g q) :=
          zeroAdjunction_lift_eq_of fun i _ ↦ hg_eq i
        have hc_val : FreeSemigroup.lift v c =
            ZeroAdjunction.of (FreeSemigroup.lift g c) :=
          zeroAdjunction_lift_eq_of fun i _ ↦ hg_eq i
        have hq_len : 2 * n < q.toList.length := by
          rw [FreeSemigroup.toList_ofList]
          simp only [qList, List.length_append, List.length_reverse, List.length_finRange]
          omega
        have hc_len : 2 * n < c.toList.length := by
          rw [FreeSemigroup.toList_ofList]
          simp only [cList, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
          omega
        rw [hq_val, hc_val, lift_mirrorWordFlat_eq_zero_of_length_gt hn g q hq_len,
          lift_mirrorWordFlat_eq_zero_of_length_gt hn g c hc_len, ZeroAdjunction.of_add_of,
          add_self]
    exact (mem_variety_iff.mp hA) ⟨n + 1, lhs, rhs⟩ hsat_hat
  have hsat_succ : SatisfiesEquation (HatMirrorWordSemiring (n + 1)) lhs rhs :=
    hsat_Wn (bundled (HatMirrorWordSemiring (n + 1)))
      (hsub (subset_classHSP _ (Set.mem_singleton _)))
  let g : Fin (n + 1) → MirrorWordFlatSemiring (n + 1) := fun i ↦
    FlatWordSemiring.word (FreeSemigroup.of i.1)
      (mirrorWord_letter_mem_wordSubwords (by omega : 1 ≤ n + 1) i.isLt)
  have hv := hsat_succ (ZeroAdjunction.of ∘ g)
  simp only [lhs, rhs, realize_addTerm, FreeSemigroup.realize_toTerm,
    zeroAdjunction_lift_of_comp] at hv
  have hq_list_eq : q.toList.map Fin.val = mirrorWordList (n + 1) := by
    rw [FreeSemigroup.toList_ofList]
    simp only [qList, List.map_append, List.map_reverse, list_map_fin_val_finRange,
      mirrorWordList_eq_of_pos (by omega : 1 ≤ n + 1)]
  have hq_word_eq : FreeSemigroup.ofList (q.toList.map Fin.val) (by simp) = mirrorWord (n + 1) :=
    FreeSemigroup.toList_injective (by simp [hq_list_eq])
  have hq_mem : FreeSemigroup.ofList (q.toList.map Fin.val) (by simp) ∈
      wordSubwords ({mirrorWord (n + 1)} : Set (FreeSemigroup ℕ)) := by
    rw [hq_word_eq]
    exact ⟨mirrorWord (n + 1), Set.mem_singleton _, FreeSemigroup.IsSubword.refl _⟩
  have hq_eq : FreeSemigroup.lift g q =
      FlatWordSemiring.word (mirrorWord (n + 1))
        ⟨mirrorWord (n + 1), Set.mem_singleton _, FreeSemigroup.IsSubword.refl _⟩ :=
    (mirrorWordFlat_lift_fin_letters (by omega : 1 ≤ n + 1) q hq_mem).trans
      (FlatWordSemiring.word_inj.mpr hq_word_eq)
  have hc_cnt : 3 ≤ c.toList.count (0 : Fin (n + 1)) := by
    have h0_mem : (0 : Fin (n + 1)) ∈ List.finRange (n + 1) := List.mem_finRange 0
    obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp h0_mem
    have hc_eq : c.toList = (l₁.flatMap fun i ↦ [i, i, i]) ++
        [0, 0, 0] ++ (l₂.flatMap fun i ↦ [i, i, i]) := by
      rw [FreeSemigroup.toList_ofList]
      simp only [cList, hl, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rw [hc_eq, List.count_append, List.count_append]
    have h3 : ([0, 0, 0] : List (Fin (n + 1))).count 0 = 3 := by simp [List.count_cons_self]
    omega
  have hc_eq : FreeSemigroup.lift g c = FlatWordSemiring.zero :=
    lift_mirrorWordFlat_eq_zero_of_three_le_count (by omega : 1 ≤ n + 1) g c hc_cnt
  let hw_proof : mirrorWord (n + 1) ∈ wordSubwords ({mirrorWord (n + 1)} : Set (FreeSemigroup ℕ)) :=
    ⟨mirrorWord (n + 1), Set.mem_singleton _, FreeSemigroup.IsSubword.refl _⟩
  have hadd : FlatWordSemiring.word (mirrorWord (n + 1)) hw_proof +
      (0 : MirrorWordFlatSemiring (n + 1)) = 0 :=
    FlatWordSemiring.add_eq_of_ne (FlatWordSemiring.word_ne_zero _ hw_proof)
  change FreeSemigroup.lift g q = FlatWordSemiring.word (mirrorWord (n + 1)) hw_proof at hq_eq
  rw [FlatWordSemiring.zero_eq] at hc_eq
  rw [hq_eq, hc_eq, ZeroAdjunction.of_add_of, ZeroAdjunction.of_inj, hadd] at hv
  exact FlatWordSemiring.word_ne_zero _ hw_proof hv

/-- `lem:chains` (part 2): `V_n ⊂ W_n` for all `n ≥ 1`. -/
theorem varietyV_ssubset_varietyW {n : ℕ} (hn : 1 ≤ n) : varietyV n ⊂ varietyW n := by
  refine ⟨varietyV_subset_varietyW n, fun hsub ↦ ?_⟩
  let lhs : addIdempSemiring.Term (Fin 2) := powSuccTerm (.var 0) 2
  let rhs : addIdempSemiring.Term (Fin 2) := powSuccTerm (.var 1) 2
  have hsat_Vn : ∀ A ∈ varietyV n, SatisfiesEquation A lhs rhs := by
    intro A hA
    have hsat_A : SatisfiesEquation (MirrorWordFlatSemiring n) lhs rhs := by
      intro v
      simp only [lhs, rhs, realize_powSuccTerm, Term.realize_var]
      rw [powSucc_two_mirrorWordFlat hn (v 0), powSucc_two_mirrorWordFlat hn (v 1)]
    exact (mem_variety_iff.mp hA) ⟨2, lhs, rhs⟩ hsat_A
  have hsat_Wn : SatisfiesEquation (HatMirrorWordSemiring n) lhs rhs :=
    hsat_Vn (bundled (HatMirrorWordSemiring n)) (hsub (subset_classHSP _ (Set.mem_singleton _)))
  let v : Fin 2 → HatMirrorWordSemiring n
    | ⟨0, _⟩ => ZeroAdjunction.zero
    | ⟨1, _⟩ => ZeroAdjunction.of FlatWordSemiring.zero
  have hv := hsat_Wn v
  simp only [lhs, rhs, realize_powSuccTerm, Term.realize_var] at hv
  change powSucc ZeroAdjunction.zero 2 = powSucc (ZeroAdjunction.of FlatWordSemiring.zero) 2 at hv
  rw [zeroAdjunction_powSucc_zero, zeroAdjunction_powSucc_of] at hv
  exact ZeroAdjunction.zero_ne_of _ hv

end Chains

/-! ### Proposition `prop:infinite-local`: Local Finiteness of `W_∞` -/

section LocalFiniteness

private lemma list_length_eq_sum_count {r : ℕ} (l : List (Fin r)) :
    l.length = ∑ i : Fin r, l.count i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, ih]
    have hsum : (∑ i : Fin r, (a :: t).count i) = (∑ i : Fin r, t.count i) + 1 := by
      have hite : ∀ i : Fin r, (a :: t).count i = t.count i + if i = a then 1 else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia; simp [List.count_cons_self]
        · simp [hia, List.count_cons_of_ne (Ne.symm hia)]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega

private lemma finite_list_length_le {α : Type*} [Finite α] (k : ℕ) :
    {l : List α | l.length ≤ k}.Finite := by
  induction k with
  | zero =>
    have hsub : {l : List α | l.length ≤ 0} ⊆ {[]} := fun l hl ↦ by
      change l.length ≤ 0 at hl
      exact List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact (Set.finite_singleton []).subset hsub
  | succ k ih =>
    have hsub : {l : List α | l.length ≤ k + 1} ⊆
        insert ([] : List α) (Set.image2 (· :: ·) Set.univ {l : List α | l.length ≤ k}) := by
      intro l hl
      cases l with
      | nil => exact Set.mem_insert _ _
      | cons a t =>
        refine Set.mem_insert_of_mem _ ⟨a, Set.mem_univ a, t, ?_, rfl⟩
        change (a :: t).length ≤ k + 1 at hl
        change t.length ≤ k
        rw [List.length_cons] at hl
        omega
    exact ((Set.finite_univ.image2 (· :: ·) ih).insert []).subset hsub

private def cubeWordList {r : ℕ} (D : Finset (Fin r)) : List (Fin r) :=
  ((List.finRange r).filter (· ∈ D)).flatMap fun i ↦ [i, i, i]

private lemma cubeWordList_ne_nil {r : ℕ} {D : Finset (Fin r)} (hD : D.Nonempty) :
    cubeWordList D ≠ [] := by
  obtain ⟨i, hi⟩ := hD
  intro h
  have him : i ∈ cubeWordList D := by
    rw [cubeWordList, List.mem_flatMap]
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩, by simp⟩
  rw [h] at him
  cases him

private def cubeWord {r : ℕ} (D : Finset (Fin r)) (hD : D.Nonempty) :
    FreeSemigroup (Fin r) :=
  FreeSemigroup.ofList (cubeWordList D) (cubeWordList_ne_nil hD)

private lemma vars_cubeWord {r : ℕ} {D : Finset (Fin r)} (hD : D.Nonempty) :
    (cubeWord D hD).vars = D := by
  ext i
  rw [FreeSemigroup.mem_vars, cubeWord, FreeSemigroup.toList_ofList, cubeWordList,
    List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hij⟩
    rw [List.mem_filter] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hij
    rcases hij with rfl | rfl | rfl <;> simpa using hj.2
  · intro hi
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩, by simp⟩

private lemma three_le_count_cubeWord {r : ℕ} {D : Finset (Fin r)} (hD : D.Nonempty)
    {i : Fin r} (hi : i ∈ D) :
    3 ≤ (cubeWord D hD).toList.count i := by
  rw [cubeWord, FreeSemigroup.toList_ofList, cubeWordList]
  have him : i ∈ (List.finRange r).filter (· ∈ D) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp him
  rw [hl, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]
  have h3 : ([i, i, i] : List (Fin r)).count i = 3 := by
    simp [List.count_cons_self]
  omega

private lemma hatMirrorWord_satisfies_reduceWord {r n : ℕ} (hn : 1 ≤ n)
    (w : FreeSemigroup (Fin r)) (hcnt : ¬ ∀ i : Fin r, w.toList.count i ≤ 2) :
    SatisfiesEquation (HatMirrorWordSemiring n) w.toTerm
      (cubeWord w.vars w.vars_nonempty).toTerm := by
  classical
  push Not at hcnt
  obtain ⟨i₀, hi₀⟩ := hcnt
  have hi₀_vars : i₀ ∈ w.vars :=
    FreeSemigroup.mem_vars.mpr (List.count_pos_iff.mp (by omega))
  intro v
  simp only [FreeSemigroup.realize_toTerm]
  by_cases hzero : ∃ i ∈ w.vars, v i = ZeroAdjunction.zero
  · obtain ⟨i, hi_vars, hvi⟩ := hzero
    have hi_c : i ∈ (cubeWord w.vars w.vars_nonempty).toList := by
      rw [← FreeSemigroup.mem_vars, vars_cubeWord]
      exact hi_vars
    rw [(zeroAdjunction_lift_eq_zero_iff v w).mpr ⟨i, FreeSemigroup.mem_vars.mp hi_vars, hvi⟩,
      (zeroAdjunction_lift_eq_zero_iff v _).mpr ⟨i, hi_c, hvi⟩]
  · push Not at hzero
    obtain ⟨s₀⟩ := (⟨FlatWordSemiring.zero⟩ : Nonempty (MirrorWordFlatSemiring n))
    let g : Fin r → MirrorWordFlatSemiring n := fun i ↦
      match v i with
      | .zero => s₀
      | .of x => x
    have hg : ∀ i ∈ w.vars, v i = ZeroAdjunction.of (g i) := fun i hi ↦ by
      cases h : v i with
      | zero => exact False.elim (hzero i hi h)
      | of x => simp [g, h]
    have hw_val : FreeSemigroup.lift v w = ZeroAdjunction.of (FreeSemigroup.lift g w) :=
      zeroAdjunction_lift_eq_of fun i hi ↦ hg i (FreeSemigroup.mem_vars.mpr hi)
    have hc_val : FreeSemigroup.lift v (cubeWord w.vars w.vars_nonempty) =
        ZeroAdjunction.of (FreeSemigroup.lift g (cubeWord w.vars w.vars_nonempty)) :=
      zeroAdjunction_lift_eq_of fun i hi ↦ by
        apply hg
        rw [← vars_cubeWord w.vars_nonempty]
        exact FreeSemigroup.mem_vars.mpr hi
    rw [hw_val, hc_val,
      lift_mirrorWordFlat_eq_zero_of_three_le_count hn g w (a := i₀) (by omega),
      lift_mirrorWordFlat_eq_zero_of_three_le_count hn g _
        (three_le_count_cubeWord w.vars_nonempty hi₀_vars)]

/-- `prop:infinite-local`: The variety `W_∞ = ⋁_{n ≥ 2} W_n` is locally finite. -/
theorem isLocallyFiniteClass_varietyWInf : IsLocallyFiniteClass varietyWInf := by
  classical
  rw [isLocallyFiniteClass_iff]
  intro A hA s hs
  let r := hs.toFinset.card
  let e : Fin r ≃ hs.toFinset := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let f : Fin r → A := fun i ↦ (e i).1
  have hs_eq : s = Set.range f := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ hs.toFinset := hs.mem_toFinset.mpr hx
      exact ⟨e.symm ⟨x, hmem⟩, by simp [f]⟩
    · rintro ⟨i, rfl⟩
      exact hs.mem_toFinset.mp (e i).2
  rw [hs_eq]
  let reduceWord (w : FreeSemigroup (Fin r)) : FreeSemigroup (Fin r) :=
    if ∀ i : Fin r, w.toList.count i ≤ 2 then w else cubeWord w.vars w.vars_nonempty
  let baseSet : Set (FreeSemigroup (Fin r)) :=
    {w | w.toList.length ≤ 2 * r} ∪
      Set.range (fun D : {D : Finset (Fin r) // D.Nonempty} ↦ cubeWord D.1 D.2)
  have hbase_fin : baseSet.Finite := by
    refine Set.Finite.union ?_ (Set.finite_range _)
    exact (finite_list_length_le (2 * r)).preimage FreeSemigroup.toList_injective.injOn
  let pool : Finset (FreeSemigroup (Fin r)) := hbase_fin.toFinset
  have hreduce_mem : ∀ w : FreeSemigroup (Fin r), reduceWord w ∈ pool := by
    intro w
    rw [Set.Finite.mem_toFinset]
    dsimp only [reduceWord]
    split_ifs with hcnt
    · left
      change w.toList.length ≤ 2 * r
      rw [list_length_eq_sum_count w.toList]
      calc ∑ i : Fin r, w.toList.count i
          ≤ ∑ _ : Fin r, 2 := Finset.sum_le_sum fun i _ ↦ hcnt i
        _ = 2 * r := by simp [Nat.mul_comm]
    · right
      exact ⟨⟨w.vars, w.vars_nonempty⟩, rfl⟩
  have hsat_reduce : ∀ w : FreeSemigroup (Fin r), ∀ k : ℕ,
      SatisfiesEquation (HatMirrorWordSemiring (k + 2)) w.toTerm (reduceWord w).toTerm := by
    intro w k
    dsimp only [reduceWord]
    split_ifs with hcnt
    · exact fun _ ↦ rfl
    · exact hatMirrorWord_satisfies_reduceWord (by omega : 1 ≤ k + 2) w hcnt
  let repSet : Finset (Finset (FreeSemigroup (Fin r))) :=
    pool.powerset.filter Finset.Nonempty
  let finValues : Set A :=
    Set.range (fun p : {s' : Finset (FreeSemigroup (Fin r)) // s' ∈ repSet} ↦
      (finsetToTerm p.1 (Finset.mem_filter.mp p.2).2).realize f)
  have hfin_values : finValues.Finite := Set.finite_range _
  refine hfin_values.subset ?_
  intro x hx
  obtain ⟨t, rfl⟩ := (Substructure.mem_closure_range_iff_exists_term_realize f).mp hx
  let s' := t.wordSupport.image reduceWord
  have hs'_ne : s'.Nonempty := t.wordSupport_nonempty.image reduceWord
  have hs'_rep : s' ∈ repSet := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun w hw ↦ ?_, hs'_ne⟩
    rw [Finset.mem_image] at hw
    obtain ⟨u, _, rfl⟩ := hw
    exact hreduce_mem u
  have heq_WInf : ∀ B ∈ varietyWInf,
      SatisfiesEquation B t (finsetToTerm s' hs'_ne) := by
    rw [mem_varietyWInf_iff_forall]
    intro k v
    rw [realize_finsetToTerm]
    rw [realize_eq_finsetSum_wordSupport]
    refine natLE_antisymm ?_ ?_
    · rw [finsetSum_natLE_iff]
      intro w hw
      have hvw := hsat_reduce w k v
      simp only [FreeSemigroup.realize_toTerm] at hvw
      rw [hvw]
      exact natLE_finsetSum hs'_ne (FreeSemigroup.lift v) (Finset.mem_image_of_mem reduceWord hw)
    · rw [finsetSum_natLE_iff]
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      have hvw := hsat_reduce w k v
      simp only [FreeSemigroup.realize_toTerm] at hvw
      rw [← hvw]
      exact natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hw
  have hrealize := heq_WInf A hA f
  exact ⟨⟨s', hs'_rep⟩, hrealize.symm⟩

end LocalFiniteness

end Papers.arxiv_2610_23478
