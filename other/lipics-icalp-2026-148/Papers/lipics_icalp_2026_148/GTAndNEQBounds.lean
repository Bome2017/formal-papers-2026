module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.ThresholdReductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for `GT_n` and `NEQ_{km}^{(k)}` in `LDL` and `Rect-DL` (Sections 4.2–4.3)

This module proves:

* **Theorem 31** (`gt_rectDL_size_lower_bound`): any `Rect-DL` of alternation depth `k` computing
  `GT_n` satisfies `2 ^ n + 1 ≤ 2 * (2 * L.size + 1) ^ k` (size `Ω(2 ^ (n / k))`);
* **Corollary 32** (`gt_boundedLDL_size_lower_bound`, `gt_mem_ldl_one`): any bounded-weight `LDL̂`
  of depth `k` computing `GT_n` needs exponential size, while `GT_n ∈ LDL₁` with size 1;
* **Lemma 34** (`layeredNeq_upper_bound`): `NEQ_{km}^{(k)}` is computable by a single size-`2km`
  all-true-trigger decision list in `LDL̂_{k,0} ∩ LDL_{k,0} ∩ Rect-DL_{k,0}`;
* **Lemma 35** (`layeredNeq_uncovered_cell_ldl`): inductive uncovered-cell invariant for `LDL_{k,1}`
  and `Rect-DL_{k,1}` of size `< 2 ^ m`;
* **Theorems 36 & 37** (`layeredNeq_ldl_size_lower_bound`, `layeredNeq_rectDL_size_lower_bound`,
  `layeredNeq_ldl_lt_depth_lower_bound`, `layeredNeq_rectDL_lt_depth_lower_bound`): any `LDL_{k,1}`,
  `Rect-DL_{k,1}`, or depth-`< k` `LDL`/`Rect-DL` computing `NEQ_{km}^{(k)}` has size at least
  `2 ^ m`;
* **Remark 38** (`not_layeredNeq_separation`): dual separation for `¬ NEQ_{km}^{(k)}`.
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

/-! ### 1. Theorem 31 and Corollary 32 (`GT_n` lower bounds in `Rect-DL` and `LDL̂`) -/

section GTBounds

/-- Pigeonhole on a sorted subset of `Fin N`: removing a pivot set `P` of size at most `t` from
`S : Finset (Fin N)` leaves an open interval `{z ∈ S | lo < z ∧ z < hi}` disjoint from `P`
whose size `m'` satisfies `(t + 1) * (m' + 1) ≥ S.card + 1`. -/
private theorem exists_pivot_free_interval {N : ℕ} (S P : Finset (Fin N)) :
    ∃ S' : Finset (Fin N), S' ⊆ S ∧
      (∀ z ∈ P, ∀ x ∈ S', ∀ y ∈ S', ¬ (x.1 ≤ z.1 ∧ z.1 ≤ y.1)) ∧
      S.card + 1 ≤ (P.card + 1) * (S'.card + 1) := by
  classical
  suffices ∀ (k : ℕ) (S P : Finset (Fin N)), P.card ≤ k →
      ∃ S' : Finset (Fin N), S' ⊆ S ∧
        (∀ z ∈ P, ∀ x ∈ S', ∀ y ∈ S', ¬ (x.1 ≤ z.1 ∧ z.1 ≤ y.1)) ∧
        S.card + 1 ≤ (k + 1) * (S'.card + 1) by
    exact this P.card S P (le_refl _)
  intro k
  induction k with
  | zero =>
    intro S P hP
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
    refine ⟨S, Finset.Subset.refl _, fun z hz => absurd hz (by simp [hP0]), by simp⟩
  | succ k ih =>
    intro S P hP
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · refine ⟨S, Finset.Subset.refl _, fun z hz => absurd hz (Finset.notMem_empty z), ?_⟩
      have : 1 ≤ k + 2 := by omega
      nlinarith
    · let pMin : Fin N := P.min' hPne
      have hpMin_mem : pMin ∈ P := Finset.min'_mem P hPne
      let P' : Finset (Fin N) := P.erase pMin
      have hP'_card : P'.card ≤ k := by
        have hPpos : 1 ≤ P.card := Finset.card_pos.mpr hPne
        have hcard : P'.card = P.card - 1 := Finset.card_erase_of_mem hpMin_mem
        omega
      let Slt : Finset (Fin N) := S.filter fun x => x.1 < pMin.1
      let Sgt : Finset (Fin N) := S.filter fun x => pMin.1 < x.1
      have hdisj : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hsum_card : S.card ≤ Slt.card + Sgt.card + 1 := by
        have hsub : S ⊆ (Slt ∪ Sgt) ∪ {pMin} := by
          intro x hx
          rcases lt_trichotomy x.1 pMin.1 with h | h | h
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩))
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext h))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩))
        calc S.card ≤ ((Slt ∪ Sgt) ∪ {pMin}).card := Finset.card_le_card hsub
          _ ≤ (Slt ∪ Sgt).card + ({pMin} : Finset (Fin N)).card := Finset.card_union_le ..
          _ = Slt.card + Sgt.card + 1 := by
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      by_cases hlt_big : S.card + 1 ≤ (k + 2) * (Slt.card + 1)
      · refine ⟨Slt, Finset.filter_subset _ _, ?_, hlt_big⟩
        intro z hz x _ y hy ⟨_, hzy⟩
        have hz_ge : pMin.1 ≤ z.1 := Finset.min'_le P z hz
        have hy_lt : y.1 < pMin.1 := (Finset.mem_filter.mp hy).2
        omega
      · obtain ⟨S', hS'sub, hS'free, hS'card⟩ := ih Sgt P' hP'_card
        refine ⟨S', hS'sub.trans (Finset.filter_subset _ _), ?_, ?_⟩
        · intro z hz x hx y hy ⟨hxz, hzy⟩
          by_cases hzp : z = pMin
          · subst hzp
            have hx_gt : pMin.1 < x.1 := (Finset.mem_filter.mp (hS'sub hx)).2
            omega
          · exact hS'free z (Finset.mem_erase.mpr ⟨hzp, hz⟩) x hx y hy ⟨hxz, hzy⟩
        · have hlt_small : (k + 2) * (Slt.card + 1) ≤ S.card := by omega
          have h4 : (k + 1) * (S.card + 1) ≤ (k + 2) * (Sgt.card + 1) := by nlinarith
          have h5 : (k + 1) * (S.card + 1) ≤ (k + 1) * ((k + 2) * (S'.card + 1)) := by
            calc (k + 1) * (S.card + 1)
                ≤ (k + 2) * (Sgt.card + 1) := h4
              _ ≤ (k + 2) * ((k + 1) * (S'.card + 1)) := Nat.mul_le_mul_left _ hS'card
              _ = (k + 1) * ((k + 2) * (S'.card + 1)) := by ring
          exact Nat.le_of_mul_le_mul_left h5 (by omega)

/-- **Theorem 31**: Any `Rect-DL` computing `GT_n` satisfies
`2 ^ n + 1 ≤ 2 * (2 * L.size + 1) ^ L.altDepth` (i.e., size `Ω(2 ^ (n / k))`). -/
theorem gt_rectDL_size_lower_bound {n : ℕ}
    (L : DecisionList (BitString n × BitString n))
    (hRect : L.UsesClass IsRect) (hcomp : L.Computes gtFn) :
    2 ^ n + 1 ≤ 2 * (2 * L.size + 1) ^ L.altDepth := by
  classical
  obtain ⟨L', hL'R, hL'tr, hL'comp, hL'sz, hL'depth, _⟩ := normalize_triggers_rect L hRect
  have hcomp' : L'.Computes gtFn := fun p => (hL'comp p).trans (hcomp p)
  let eFin : BitString n ≃ Fin (2 ^ n) := BitString.equivFin n
  have hstep : ∀ (S : Finset (Fin (2 ^ n))) (b : Bool)
      (ls : List (DecisionListEntry (BitString n × BitString n))),
      (∀ e ∈ ls, IsRect e.query ∧ e.trigger = true ∧ e.output = b) →
      (∀ e ∈ ls, ∀ x ∈ S, ∀ y ∈ S, e.query (eFin.symm x, eFin.symm y) = true →
        gtFn (eFin.symm x, eFin.symm y) = b) →
      ∃ S' : Finset (Fin (2 ^ n)), S' ⊆ S ∧
        (∀ e ∈ ls, ∀ x ∈ S', ∀ y ∈ S', e.query (eFin.symm x, eFin.symm y) ≠ e.trigger) ∧
        S.card + 1 ≤ (ls.length + 1) * (S'.card + 1) := by
    intro S b ls hls hmono
    let pickPivot (e : DecisionListEntry (BitString n × BitString n)) : Option (Fin (2 ^ n)) :=
      if h : IsRect e.query then
        let A := h.choose
        let B := h.choose_spec.choose
        let SA := S.filter fun x => eFin.symm x ∈ A
        let SB := S.filter fun y => eFin.symm y ∈ B
        if hne : SA.Nonempty ∧ SB.Nonempty then
          some (if b then SA.min' hne.1 else SA.max' hne.1)
        else none
      else none
    let P : Finset (Fin (2 ^ n)) := (ls.filterMap pickPivot).toFinset
    have hP_card : P.card ≤ ls.length :=
      (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
    obtain ⟨S', hS'sub, hS'free, hS'card⟩ := exists_pivot_free_interval S P
    refine ⟨S', hS'sub, ?_,
      hS'card.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hP_card 1))⟩
    intro e he x hx y hy hfire
    obtain ⟨hR, htr, _⟩ := hls e he
    rw [htr] at hfire
    let A := hR.choose
    let B := hR.choose_spec.choose
    have hAB := hR.choose_spec.choose_spec
    have hxy : eFin.symm x ∈ A ∧ eFin.symm y ∈ B := (hAB (eFin.symm x, eFin.symm y)).mp hfire
    let SA := S.filter fun u => eFin.symm u ∈ A
    let SB := S.filter fun v => eFin.symm v ∈ B
    have hxSA : x ∈ SA := Finset.mem_filter.mpr ⟨hS'sub hx, hxy.1⟩
    have hySB : y ∈ SB := Finset.mem_filter.mpr ⟨hS'sub hy, hxy.2⟩
    have hne : SA.Nonempty ∧ SB.Nonempty := ⟨⟨x, hxSA⟩, ⟨y, hySB⟩⟩
    let p : Fin (2 ^ n) := if b then SA.min' hne.1 else SA.max' hne.1
    have hp_mem : p ∈ P := by
      rw [List.mem_toFinset, List.mem_filterMap]
      refine ⟨e, he, ?_⟩
      dsimp only [pickPivot, p]
      split_ifs <;> rfl
    cases hb : b
    · have hp_eq : p = SA.max' hne.1 := by simp [p, hb]
      have hx_le : x.1 ≤ p.1 := by rw [hp_eq]; exact Finset.le_max' SA x hxSA
      have hp_SA : p ∈ SA := by rw [hp_eq]; exact Finset.max'_mem SA hne.1
      have hp_S : p ∈ S := (Finset.mem_filter.mp hp_SA).1
      have hp_A : eFin.symm p ∈ A := (Finset.mem_filter.mp hp_SA).2
      have hqpy : e.query (eFin.symm p, eFin.symm y) = true :=
        (hAB (eFin.symm p, eFin.symm y)).mpr ⟨hp_A, hxy.2⟩
      have hgt := hmono e he p hp_S y (hS'sub hy) hqpy
      rw [hb] at hgt
      rw [gtFn_eq] at hgt
      simp only [eFin, Equiv.apply_symm_apply, decide_eq_false_iff_not, not_le] at hgt
      exact hS'free p hp_mem x hx y hy ⟨hx_le, le_of_lt hgt⟩
    · have hp_eq : p = SA.min' hne.1 := by simp [p, hb]
      have hp_le : p.1 ≤ x.1 := by rw [hp_eq]; exact Finset.min'_le SA x hxSA
      have hp_SA : p ∈ SA := by rw [hp_eq]; exact Finset.min'_mem SA hne.1
      have hp_S : p ∈ S := (Finset.mem_filter.mp hp_SA).1
      have hp_A : eFin.symm p ∈ A := (Finset.mem_filter.mp hp_SA).2
      have hqpy : e.query (eFin.symm p, eFin.symm y) = true :=
        (hAB (eFin.symm p, eFin.symm y)).mpr ⟨hp_A, hxy.2⟩
      have hgt := hmono e he p hp_S y (hS'sub hy) hqpy
      rw [hb] at hgt
      rw [gtFn_eq] at hgt
      simp only [eFin, Equiv.apply_symm_apply, decide_eq_true_eq] at hgt
      exact hS'free p hp_mem y hy x hx ⟨hgt, hp_le⟩
  let k : ℕ := L'.layers.length
  have hind : ∀ r : ℕ, r ≤ k →
      ∃ S : Finset (Fin (2 ^ n)),
        (∀ j : Fin k, j.1 < r → ∀ e ∈ (L'.layers.get j).2,
          ∀ x ∈ S, ∀ y ∈ S, e.query (eFin.symm x, eFin.symm y) ≠ e.trigger) ∧
        2 ^ n + 1 ≤ (2 * L.size + 1) ^ r * (S.card + 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Finset.univ, fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      simp
    | succ r ih =>
      intro hr
      obtain ⟨S, hprev, hcard⟩ := ih (Nat.le_of_succ_le hr)
      let lay := L'.layers.get ⟨r, hr⟩
      have hlay_mem : lay ∈ L'.layers := List.get_mem _ ⟨r, hr⟩
      have hlay_spec : ∀ e ∈ lay.2, IsRect e.query ∧ e.trigger = true ∧ e.output = lay.1 := by
        intro e he
        exact ⟨L'.layers_mem_usesClass hL'R hlay_mem e he,
          L'.layers_mem_allTriggersTrue hL'tr hlay_mem e he,
          (DecisionList.layers_mem_nonempty hlay_mem).2 e he⟩
      have hlay_mono : ∀ e ∈ lay.2, ∀ x ∈ S, ∀ y ∈ S,
          e.query (eFin.symm x, eFin.symm y) = true → gtFn (eFin.symm x, eFin.symm y) = lay.1 := by
        intro e he x hx y hy hfire
        have heval_eq : L'.trim.eval (eFin.symm x, eFin.symm y) = lay.1 := by
          have hflat : L'.trim.entries = (L'.layers.map Prod.snd).flatten :=
            (DecisionList.groupLayers_flatten L'.trim.entries).symm
          have happ : L'.layers = L'.layers.take r ++ lay :: L'.layers.drop (r + 1) := by
            have h1 := List.take_append_drop r L'.layers
            have h2 : L'.layers.drop r = lay :: L'.layers.drop (r + 1) := by
              rw [List.drop_eq_getElem_cons hr]
              simp [lay, List.get_eq_getElem]
            rw [h2] at h1
            exact h1.symm
          change DecisionList.evalList L'.trim.entries L'.default _ = lay.1
          rw [hflat, happ, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
            DecisionList.evalList_append, DecisionList.evalList_append]
          rw [DecisionList.evalList_eq_default_of_not_firesAny]
          · apply DecisionList.evalList_eq_of_const_output
            · exact (DecisionList.layers_mem_nonempty hlay_mem).2
            · refine ⟨e, he, ?_⟩
              rw [(hlay_spec e he).2.1]
              exact hfire
          · intro e' he'
            simp only [List.mem_flatten, List.mem_map] at he'
            obtain ⟨l, ⟨pair, hpair, rfl⟩, he'⟩ := he'
            obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hpair
            have hlt_r : idx < r := lt_of_lt_of_le (by simpa [k] using hlt) (Nat.min_le_left _ _)
            have hlt_k : idx < k := lt_trans hlt_r hr
            have hget' : L'.layers.get ⟨idx, hlt_k⟩ = pair := by
              simpa [List.get_eq_getElem, List.getElem_take] using hget
            rw [← hget'] at he'
            exact hprev ⟨idx, hlt_k⟩ hlt_r e' he' x hx y hy
        rw [← hcomp' (eFin.symm x, eFin.symm y), ← L'.trim_eval, heval_eq]
      obtain ⟨S', hS'sub, hS'none, hS'card⟩ := hstep S lay.1 lay.2 hlay_spec hlay_mono
      have hlen_le : lay.2.length ≤ 2 * L.size := by
        have h1 : lay.2.length ≤ (L'.layers.map fun p => p.2.length).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨lay, hlay_mem, rfl⟩)
        exact (h1.trans L'.layers_sum_length_le).trans hL'sz
      refine ⟨S', ?_, ?_⟩
      · intro j hj e he x hx y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hprev j hlt e he x (hS'sub hx) y (hS'sub hy)
        · exact hS'none e he x hx y hy
      · calc 2 ^ n + 1
            ≤ (2 * L.size + 1) ^ r * (S.card + 1) := hcard
          _ ≤ (2 * L.size + 1) ^ r * ((lay.2.length + 1) * (S'.card + 1)) :=
              Nat.mul_le_mul_left _ hS'card
          _ ≤ (2 * L.size + 1) ^ r * ((2 * L.size + 1) * (S'.card + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hlen_le 1))
          _ = (2 * L.size + 1) ^ (r + 1) * (S'.card + 1) := by rw [pow_succ]; ring
  obtain ⟨Sf, hnone, hcard⟩ := hind k (le_refl k)
  have hSf_le : Sf.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hgt
    have hconst : ∀ u ∈ Sf, ∀ v ∈ Sf, gtFn (eFin.symm u, eFin.symm v) = L'.default := by
      intro u hu v hv
      rw [← hcomp' (eFin.symm u, eFin.symm v), ← L'.trim_eval]
      change DecisionList.evalList L'.trim.entries L'.default _ = L'.default
      apply DecisionList.evalList_eq_default_of_not_firesAny
      intro e he
      rw [← DecisionList.groupLayers_flatten L'.trim.entries] at he
      simp only [List.mem_flatten, List.mem_map] at he
      obtain ⟨l, ⟨pair, hpair, rfl⟩, he⟩ := he
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hpair
      rw [← hj] at he
      exact hnone j j.2 e he u hu v hv
    have h1 := hconst x hx y hy
    have h2 := hconst y hy x hx
    have heq : gtFn (eFin.symm x, eFin.symm y) = gtFn (eFin.symm y, eFin.symm x) :=
      h1.trans h2.symm
    rw [gtFn_eq, gtFn_eq] at heq
    simp only [eFin, Equiv.apply_symm_apply] at heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have ha : decide (y.1 ≤ x.1) = false := decide_eq_false (by omega)
      have hb : decide (x.1 ≤ y.1) = true := decide_eq_true (by omega)
      rw [ha, hb] at heq; cases heq
    · have ha : decide (y.1 ≤ x.1) = true := decide_eq_true (by omega)
      have hb : decide (x.1 ≤ y.1) = false := decide_eq_false (by omega)
      rw [ha, hb] at heq; cases heq
  have hk_eq : k = L.altDepth := L'.layers_length.trans hL'depth
  rw [hk_eq] at hcard
  calc 2 ^ n + 1
      ≤ (2 * L.size + 1) ^ L.altDepth * (Sf.card + 1) := hcard
    _ ≤ (2 * L.size + 1) ^ L.altDepth * 2 := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (2 * L.size + 1) ^ L.altDepth := mul_comm ..

/-- **Corollary 32 (lower bound)**: Any bounded-weight `LDL` (`IsBoundedLTF₂ W`) computing `GT_n`
satisfies `2 ^ n + 1 ≤ 2 * (2 * ((2 * n * W + 1) * L.size) + 1) ^ L.altDepth`. -/
theorem gt_boundedLDL_size_lower_bound {n W : ℕ}
    (L : DecisionList (BitString n × BitString n))
    (hL : L.UsesClass (IsBoundedLTF₂ W)) (hcomp : L.Computes gtFn) :
    2 ^ n + 1 ≤ 2 * (2 * ((2 * n * W + 1) * L.size) + 1) ^ L.altDepth := by
  obtain ⟨L', hL'R, _, hL'comp, hL'sz, hL'depth⟩ := boundedLDL_subset_rectDL L hL
  have hcomp' : L'.Computes gtFn := fun p => (hL'comp p).trans (hcomp p)
  have hgt := gt_rectDL_size_lower_bound L' hL'R hcomp'
  have hbase : 2 * L'.size + 1 ≤ 2 * ((2 * n * W + 1) * L.size) + 1 := by omega
  have hpow1 := Nat.pow_le_pow_left hbase L'.altDepth
  have hpow2 := Nat.pow_le_pow_right
    (by omega : 1 ≤ 2 * ((2 * n * W + 1) * L.size) + 1) hL'depth
  exact hgt.trans (Nat.mul_le_mul_left 2 (hpow1.trans hpow2))

/-- **Corollary 32 (upper bound remark)**: `GT_n` is an `LTF₂`, hence computable by an
all-true-trigger `LDL₁` of size `1`. -/
theorem gt_mem_ldl_one (n : ℕ) :
    ∃ L : DecisionList (BitString n × BitString n),
      L.UsesClass IsLTF₂ ∧ L.AllTriggersTrue ∧ L.Computes gtFn ∧
      L.size = 1 ∧ L.altDepth = 1 := by
  let L : DecisionList (BitString n × BitString n) := ⟨[⟨gtFn, true, true⟩], false⟩
  have hval : ∀ x : BitString n,
      ((BitString.equivFin n x : ℕ) : ℤ) = ∑ i : Fin n, (2 ^ i.1 : ℤ) * bitInt (x i) := by
    intro x
    have hnat : (BitString.equivFin n x : ℕ) = ∑ i : Fin n, (x i).toNat * 2 ^ i.1 := by
      induction n with
      | zero => simp [BitString.equivFin]
      | succ k ih =>
        rw [BitString.val_equivFin_succ, Fin.sum_univ_castSucc, ih (Fin.init x)]
        simp [Fin.init]
    rw [hnat]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp [bitInt_eq_ite]
  refine ⟨L, ?_, ?_, ?_, rfl, ?_⟩
  · intro e he
    simp only [L, List.mem_singleton] at he
    subst he
    refine ⟨1, fun i => (2 ^ i.1 : ℤ), fun j => -(2 ^ j.1 : ℤ), fun p => ?_⟩
    dsimp only
    rw [gtFn_eq, sgnInt_def]
    simp only [neg_mul, Finset.sum_neg_distrib, ← hval]
    by_cases h : (BitString.equivFin n p.2 : ℕ) ≤ (BitString.equivFin n p.1 : ℕ)
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  · intro e he
    simp only [L, List.mem_singleton] at he; subst he; rfl
  · intro p
    cases h : gtFn p <;> simp [L, DecisionList.eval_eq_evalList, DecisionList.evalList_cons,
      DecisionList.evalList_nil, h]
  · simp [L, DecisionList.altDepth_eq, DecisionList.outputs_eq,
      DecisionList.countAlternations_cons_cons, DecisionList.countAlternations_singleton]

end GTBounds

/-! ### 2. Lemma 34, Lemma 35, Theorems 36 & 37, Remark 38 (`NEQ_{km}^{(k)}`) -/

section LayeredNeqBounds

/-- Flattened form of `layeredNeq k m` on `(Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)`. -/
@[expose] def layeredNeqFlat (k m : ℕ)
    (p : (Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)) : Bool :=
  layeredNeq k m (Function.curry p.1, Function.curry p.2)

private theorem countAlternations_replicate_append'' (b : Bool) (n : ℕ) (l : List Bool) :
    DecisionList.countAlternations (List.replicate (n + 1) b ++ l) =
      DecisionList.countAlternations (b :: l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : DecisionList.countAlternations (b :: (List.replicate (n + 1) b ++ l)) =
        DecisionList.countAlternations (List.replicate (n + 1) b ++ l) := by
      rw [List.replicate_succ, List.cons_append, DecisionList.countAlternations_cons_cons]
      simp
    rw [List.replicate_succ, List.cons_append, h1, ih]

private theorem countAlternations_flatMap_blocks {α : Type*} {β : Type*}
    (is : List α) (f : α → List β) (g : β → Bool) (out : α → Bool) (d : Bool)
    (hpos : ∀ i ∈ is, 0 < (f i).length)
    (hout : ∀ i ∈ is, ∀ e ∈ f i, g e = out i) :
    DecisionList.countAlternations ((is.flatMap f).map g ++ [d]) =
      DecisionList.countAlternations (is.map out ++ [d]) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
      List.cons_append]
    have hmap : (f i).map g = List.replicate (f i).length (out i) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map .., fun b hb => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact hout i List.mem_cons_self e he
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (hpos i List.mem_cons_self))
    rw [hmap, hr, countAlternations_replicate_append'']
    have ih' := ih (fun a ha => hpos a (List.mem_cons_of_mem i ha))
      (fun a ha => hout a (List.mem_cons_of_mem i ha))
    cases h1 : (is.flatMap f).map g ++ [d] with
    | nil => simp at h1
    | cons a as =>
      cases h2 : is.map out ++ [d] with
      | nil => simp at h2
      | cons c cs =>
        have hac : a = c := by
          cases is with
          | nil =>
            simp only [List.flatMap_nil, List.map_nil, List.nil_append] at h1 h2
            rw [h1] at h2
            exact (List.cons.inj h2).1
          | cons i' is' =>
            simp only [List.map_cons, List.cons_append] at h2
            have hc : c = out i' := (List.cons.inj h2).1.symm
            have hne' : f i' ≠ [] :=
              List.ne_nil_of_length_pos (hpos i' (List.mem_cons_of_mem i List.mem_cons_self))
            cases hf : f i' with
            | nil => exact absurd hf hne'
            | cons e0 es0 =>
              simp only [List.flatMap_cons, hf, List.map_append, List.map_cons,
                List.cons_append] at h1
              have ha : a = g e0 := (List.cons.inj h1).1.symm
              rw [ha, hc]
              exact hout i' (List.mem_cons_of_mem i List.mem_cons_self) e0 (by rw [hf]; simp)
        subst hac
        rw [h1, h2] at ih'
        simp only [DecisionList.countAlternations_cons_cons, ih']

/-- **Lemma 34**: `NEQ_{km}^{(k)}` (`layeredNeqFlat k m`) is computable by a single all-true-trigger
decision list of size `2 * k * m` and alternation depth at most `k` (and exact depth `k`, first
output `false` when `k ≥ 1, m ≥ 1`) that simultaneously uses weight-1 `LTF₂`s (`LDL̂_{k,0}`),
general `LTF₂`s (`LDL_{k,0}`), and rectangles (`Rect-DL_{k,0}`). -/
theorem layeredNeq_upper_bound (k m : ℕ) :
    ∃ L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)),
      L.UsesClass (IsBoundedLTF₂ 1) ∧ L.UsesClass IsLTF₂ ∧ L.UsesClass IsRect ∧
      L.AllTriggersTrue ∧ L.Computes (layeredNeqFlat k m) ∧
      L.size = 2 * k * m ∧ L.altDepth ≤ k ∧
      (1 ≤ k → 1 ≤ m → L.altDepth = k ∧ L.firstOutput = false) := by
  let q10 (i : Fin k) (j : Fin m)
      (p : (Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)) : Bool :=
    p.1 (i, j) && !(p.2 (i, j))
  let q01 (i : Fin k) (j : Fin m)
      (p : (Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)) : Bool :=
    !(p.1 (i, j)) && p.2 (i, j)
  let blockEntries (i : Fin k) :
      List (DecisionListEntry ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool))) :=
    let out : Bool := decide ((i.1 + 1) % 2 = 0)
    (List.finRange m).flatMap fun j => [⟨q10 i j, true, out⟩, ⟨q01 i j, true, out⟩]
  let L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)) :=
    ⟨(List.finRange k).flatMap blockEntries, decide (k % 2 = 1)⟩
  have hbdd : L.UsesClass (IsBoundedLTF₂ 1) := by
    intro e he
    simp only [L, List.mem_flatMap] at he
    obtain ⟨i, _, he⟩ := he
    simp only [blockEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨j, _, rfl | rfl⟩ := he
    · refine ⟨0, fun a => if a = (i, j) then 1 else 0, fun a => if a = (i, j) then -1 else 0,
        by simp, fun a => by by_cases h : a = (i, j) <;> simp [h],
        fun a => by by_cases h : a = (i, j) <;> simp [h], fun p => ?_⟩
      have hs1 : ∑ a : Fin k × Fin m, (if a = (i, j) then (1 : ℤ) else 0) * bitInt (p.1 a) =
          bitInt (p.1 (i, j)) := by
        rw [Finset.sum_eq_single (i, j)
          (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have hs2 : ∑ a : Fin k × Fin m, (if a = (i, j) then (-1 : ℤ) else 0) * bitInt (p.2 a) =
          -bitInt (p.2 (i, j)) := by
        rw [Finset.sum_eq_single (i, j)
          (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [zero_add, hs1, hs2, sgnInt_def]
      cases h1 : p.1 (i, j) <;> cases h2 : p.2 (i, j) <;> simp [q10, bitInt_eq_ite, h1, h2]
    · refine ⟨0, fun a => if a = (i, j) then -1 else 0, fun a => if a = (i, j) then 1 else 0,
        by simp, fun a => by by_cases h : a = (i, j) <;> simp [h],
        fun a => by by_cases h : a = (i, j) <;> simp [h], fun p => ?_⟩
      have hs1 : ∑ a : Fin k × Fin m, (if a = (i, j) then (-1 : ℤ) else 0) * bitInt (p.1 a) =
          -bitInt (p.1 (i, j)) := by
        rw [Finset.sum_eq_single (i, j)
          (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have hs2 : ∑ a : Fin k × Fin m, (if a = (i, j) then (1 : ℤ) else 0) * bitInt (p.2 a) =
          bitInt (p.2 (i, j)) := by
        rw [Finset.sum_eq_single (i, j)
          (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [zero_add, hs1, hs2, sgnInt_def]
      cases h1 : p.1 (i, j) <;> cases h2 : p.2 (i, j) <;> simp [q01, bitInt_eq_ite, h1, h2]
  have hltf : L.UsesClass IsLTF₂ := fun e he => by
    obtain ⟨w₀, u, v, _, _, _, h⟩ := hbdd e he
    exact ⟨w₀, u, v, h⟩
  have hrect : L.UsesClass IsRect := by
    intro e he
    simp only [L, List.mem_flatMap] at he
    obtain ⟨i, _, he⟩ := he
    simp only [blockEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨j, _, rfl | rfl⟩ := he
    · refine ⟨{x | x (i, j) = true}, {y | y (i, j) = false}, fun p => ?_⟩
      cases p.1 (i, j) <;> cases p.2 (i, j) <;> simp [q10]
    · refine ⟨{x | x (i, j) = false}, {y | y (i, j) = true}, fun p => ?_⟩
      cases p.1 (i, j) <;> cases p.2 (i, j) <;> simp [q01]
  have hblock_len : ∀ i : Fin k, (blockEntries i).length = 2 * m := by
    intro i
    simp [blockEntries, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
  have hblock_out : ∀ i : Fin k, ∀ e ∈ blockEntries i, e.output = decide ((i.1 + 1) % 2 = 0) := by
    intro i e he
    simp only [blockEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨_, _, rfl | rfl⟩ := he <;> rfl
  refine ⟨L, hbdd, hltf, hrect, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [L, List.mem_flatMap] at he
    obtain ⟨i, _, he⟩ := he
    simp only [blockEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨_, _, rfl | rfl⟩ := he <;> rfl
  · intro p
    have hblock_fires : ∀ i : Fin k,
        (∃ e ∈ blockEntries i, e.query p = e.trigger) ↔
          Function.curry p.1 i ≠ Function.curry p.2 i := by
      intro i
      constructor
      · rintro ⟨e, he, hfe⟩ heq
        simp only [blockEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
        obtain ⟨j, _, rfl | rfl⟩ := he
        · have hj : p.1 (i, j) = p.2 (i, j) := congrFun heq j
          cases p.1 (i, j) <;> simp [q10, hj] at hfe
        · have hj : p.1 (i, j) = p.2 (i, j) := congrFun heq j
          cases p.1 (i, j) <;> simp [q01, hj] at hfe
      · intro hne
        have hex : ∃ j : Fin m, p.1 (i, j) ≠ p.2 (i, j) := by
          by_contra hall; push Not at hall
          exact hne (funext hall)
        obtain ⟨j, hj⟩ := hex
        cases h1 : p.1 (i, j) <;> cases h2 : p.2 (i, j)
        · exact absurd (h1.trans h2.symm) hj
        · refine ⟨⟨q01 i j, true, decide ((i.1 + 1) % 2 = 0)⟩, ?_, by simp [q01, h1, h2]⟩
          simp only [blockEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨j, List.mem_finRange j, Or.inr rfl⟩
        · refine ⟨⟨q10 i j, true, decide ((i.1 + 1) % 2 = 0)⟩, ?_, by simp [q10, h1, h2]⟩
          simp only [blockEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨j, List.mem_finRange j, Or.inl rfl⟩
        · exact absurd (h1.trans h2.symm) hj
    have heval_scan : ∀ (is : List (Fin k)),
        DecisionList.evalList (is.flatMap blockEntries) L.default p =
        match is.find? (fun i => neqFn (Function.curry p.1 i, Function.curry p.2 i)) with
        | none => L.default
        | some i => decide ((i.1 + 1) % 2 = 0) := by
      intro is
      induction is with
      | nil => rfl
      | cons i rest ih =>
        simp only [List.flatMap_cons, DecisionList.evalList_append, List.find?_cons]
        by_cases hne : Function.curry p.1 i ≠ Function.curry p.2 i
        · have hneq : neqFn (Function.curry p.1 i, Function.curry p.2 i) = true := by
            rw [neqFn_eq, eqFn_eq]
            simp [hne]
          rw [hneq]
          exact DecisionList.evalList_eq_of_const_output (hblock_out i) ((hblock_fires i).mpr hne)
        · have heq : Function.curry p.1 i = Function.curry p.2 i := not_not.mp hne
          have hneq : neqFn (Function.curry p.1 i, Function.curry p.2 i) = false := by
            rw [neqFn_eq, eqFn_eq]
            simp [heq]
          rw [hneq, DecisionList.evalList_eq_default_of_not_firesAny]
          · exact ih
          · intro e he hf
            exact hne ((hblock_fires i).mp ⟨e, he, hf⟩)
    change DecisionList.evalList ((List.finRange k).flatMap blockEntries) L.default p = _
    rw [heval_scan (List.finRange k)]
    rfl
  · simp [L, DecisionList.size_eq_length, List.length_flatMap, hblock_len, List.map_const',
      List.sum_replicate, mul_comm, mul_left_comm]
  · by_cases hm0 : m = 0
    · have hnil : L.entries = [] := by
        rw [List.eq_nil_iff_length_eq_zero]
        simp [L, List.length_flatMap, hblock_len, hm0]
      simp [DecisionList.altDepth_eq, DecisionList.outputs_eq, hnil,
        DecisionList.countAlternations_singleton]
    · rw [DecisionList.altDepth_eq, DecisionList.outputs_eq]
      rw [countAlternations_flatMap_blocks (List.finRange k) blockEntries (·.output)
        (fun i => decide ((i.1 + 1) % 2 = 0)) L.default
        (fun i _ => by rw [hblock_len]; omega) (fun i _ => hblock_out i)]
      have hle := DecisionList.countAlternations_le_length_sub_one
        ((List.finRange k).map (fun i => decide ((i.1 + 1) % 2 = 0)) ++ [L.default])
      simpa using hle
  · intro hk hm
    have halt_exact : ∀ (t : ℕ),
        DecisionList.countAlternations
          ((List.range t).map (fun j => decide ((j + 1) % 2 = 0)) ++
            [decide (t % 2 = 1)]) = t := by
      intro t
      have hgen : ∀ (t offset : ℕ),
          DecisionList.countAlternations
            ((List.range t).map (fun j => decide ((offset + j + 1) % 2 = 0)) ++
              [decide ((offset + t) % 2 = 1)]) = t := by
        intro t
        induction t with
        | zero => intro offset; simp [DecisionList.countAlternations_singleton]
        | succ t ih =>
          intro offset
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
          have hcomp : ((fun j => decide ((offset + j + 1) % 2 = 0)) ∘ Nat.succ) =
              fun j => decide (((offset + 1) + j + 1) % 2 = 0) := by
            funext j
            simp only [Function.comp_def, decide_eq_decide]
            omega
          rw [hcomp]
          have hhead : ((List.range t).map (fun j => decide (((offset + 1) + j + 1) % 2 = 0)) ++
              [decide ((offset + (t + 1)) % 2 = 1)]).head? =
              some (decide ((offset + 2) % 2 = 0)) := by
            cases t with
            | zero =>
              simp only [List.range_zero, List.map_nil, List.nil_append, List.head?_cons,
                Option.some.injEq, decide_eq_decide]
              omega
            | succ t' =>
              rw [List.range_succ_eq_map, List.map_cons, List.cons_append, List.head?_cons]
          cases htail : ((List.range t).map (fun j => decide (((offset + 1) + j + 1) % 2 = 0)) ++
              [decide ((offset + (t + 1)) % 2 = 1)]) with
          | nil => simp at htail
          | cons b bs =>
            rw [htail] at hhead
            simp only [List.head?_cons, Option.some.injEq] at hhead
            have hne : decide ((offset + 0 + 1) % 2 = 0) ≠ b := by
              rw [hhead]
              intro heq
              have hiff := eq_iff_iff.mp
                (by simpa [decide_eq_true_eq] using congrArg (· = true) heq)
              omega
            rw [DecisionList.countAlternations_cons_cons]
            split_ifs
            have ih' := ih (offset + 1)
            have hdef : offset + 1 + t = offset + (t + 1) := by omega
            rw [hdef, htail] at ih'
            rw [ih']
            omega
      simpa using hgen t 0
    constructor
    · rw [DecisionList.altDepth_eq, DecisionList.outputs_eq]
      rw [countAlternations_flatMap_blocks (List.finRange k) blockEntries (·.output)
        (fun i => decide ((i.1 + 1) % 2 = 0)) L.default
        (fun i _ => by rw [hblock_len]; omega) (fun i _ => hblock_out i)]
      have hmap_eq : (List.finRange k).map (fun i => decide ((i.1 + 1) % 2 = 0)) =
          (List.range k).map (fun j => decide ((j + 1) % 2 = 0)) := by
        apply List.ext_getElem <;> simp
      rw [hmap_eq]
      exact halt_exact k
    · have hhead_fin : ∀ {n : ℕ} (hn : 0 < n),
          ∃ rest, List.finRange n = ⟨0, hn⟩ :: rest := by
        intro n hn
        cases n with
        | zero => omega
        | succ n' => exact ⟨_, List.finRange_succ⟩
      obtain ⟨rk, hrk⟩ := hhead_fin (by omega : 0 < k)
      obtain ⟨rm, hrm⟩ := hhead_fin (by omega : 0 < m)
      have hent : L.entries =
          ⟨q10 ⟨0, by omega⟩ ⟨0, by omega⟩, true, false⟩ ::
            (⟨q01 ⟨0, by omega⟩ ⟨0, by omega⟩, true, false⟩ ::
              (rm.flatMap (fun j =>
                [⟨q10 ⟨0, by omega⟩ j, true, false⟩, ⟨q01 ⟨0, by omega⟩ j, true, false⟩]) ++
                rk.flatMap blockEntries)) := by
        simp only [L, hrk, List.flatMap_cons, blockEntries, hrm, List.cons_append]
        rfl
      rw [DecisionList.firstOutput_eq_head, hent]

/-- A query `q` with trigger `a` is *cross-free* if firing on `(x, y)` and `(x', y')` forces it to
fire on at least one of `(x, y')` or `(x', y)`. Both `IsLTF₂` and `IsRect` (with arbitrary triggers)
satisfy this property. -/
private def IsCrossFree {X Y : Type*} (q : X × Y → Bool) (a : Bool) : Prop :=
  ∀ x x' y y', q (x, y) = a → q (x', y') = a → q (x, y') = a ∨ q (x', y) = a

private theorem isCrossFree_of_isLTF₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {q : (ι₁ → Bool) × (ι₂ → Bool) → Bool} (hq : IsLTF₂ q) (a : Bool) :
    IsCrossFree q a := by
  have hltf : IsLTF₂ (fun p => decide (q p = a)) := by
    cases a
    · simpa using hq.not
    · simpa using hq
  obtain ⟨w₀, u, v, hqw⟩ := hltf
  intro x x' y y' h1 h2
  have hp1 : 0 < w₀ + (∑ i, u i * bitInt (x i)) + ∑ j, v j * bitInt (y j) := by
    have := hqw (x, y)
    dsimp only at this
    rw [decide_eq_true h1] at this
    exact of_decide_eq_true this.symm
  have hp2 : 0 < w₀ + (∑ i, u i * bitInt (x' i)) + ∑ j, v j * bitInt (y' j) := by
    have := hqw (x', y')
    dsimp only at this
    rw [decide_eq_true h2] at this
    exact of_decide_eq_true this.symm
  by_cases hc : 0 < w₀ + (∑ i, u i * bitInt (x i)) + ∑ j, v j * bitInt (y' j)
  · left
    have := hqw (x, y')
    dsimp only at this
    rw [sgnInt_def, decide_eq_true hc] at this
    exact of_decide_eq_true this
  · right
    have hc2 : 0 < w₀ + (∑ i, u i * bitInt (x' i)) + ∑ j, v j * bitInt (y j) := by linarith
    have := hqw (x', y)
    dsimp only at this
    rw [sgnInt_def, decide_eq_true hc2] at this
    exact of_decide_eq_true this

private theorem isCrossFree_of_isRect {X Y : Type*} {q : X × Y → Bool}
    (hq : IsRect q) (a : Bool) : IsCrossFree q a := by
  obtain ⟨A, B, hAB⟩ := hq
  intro x x' y y' h1 h2
  cases a
  · have h1' : ¬ (x ∈ A ∧ y ∈ B) := by
      intro hmem
      have ht := (hAB (x, y)).mpr hmem
      rw [h1] at ht; cases ht
    by_cases hxA : x ∈ A
    · right
      have hyB : y ∉ B := fun hy => h1' ⟨hxA, hy⟩
      exact Bool.eq_false_iff.mpr fun ht => hyB ((hAB (x', y)).mp ht).2
    · left
      exact Bool.eq_false_iff.mpr fun ht => hxA ((hAB (x, y')).mp ht).1
  · have ⟨hxA, _⟩ := (hAB (x, y)).mp h1
    have ⟨_, hy'B⟩ := (hAB (x', y')).mp h2
    exact Or.inl ((hAB (x, y')).mpr ⟨hxA, hy'B⟩)

/-- **Lemma 35 (general cross-free form)**: If `L` computes `NEQ_{km}^{(k)}` using cross-free
queries with `L.size < 2 ^ m` and `L.firstOutput = true` (when `L.altDepth ≥ 1`), then for every
`r ≤ min k L.altDepth`, there exists a prefix `s : Fin r → BitString m` defining a layer-`r`
diagonal cell `{(x, y) | ∀ j < r, x j = s j ∧ y j = s j}` that is completely uncovered by the
first `r` layers of `L.trim`. -/
private theorem layeredNeq_uncovered_cell_of_crossFree {k m : ℕ}
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hCF : ∀ e ∈ L.entries, IsCrossFree e.query e.trigger)
    (hcomp : L.Computes (layeredNeqFlat k m))
    (hsz : L.size < 2 ^ m) (hfirst : 1 ≤ L.altDepth → L.firstOutput = true) :
    ∀ (r : ℕ) (hr : r ≤ k), r ≤ L.altDepth →
      ∃ s : Fin r → BitString m,
        ∀ (j : Fin L.layers.length), j.1 < r →
          ∀ e ∈ (L.layers.get j).2,
            ∀ (x y : Fin k × Fin m → Bool),
              (∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hr⟩ = s t ∧
                Function.curry y ⟨t.1, lt_of_lt_of_le t.2 hr⟩ = s t) →
              e.query (x, y) ≠ e.trigger := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ _
    exact ⟨Fin.elim0, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hrk hrD
    have hrk' : r ≤ k := Nat.le_of_succ_le hrk
    obtain ⟨s, hs_uncov⟩ := ih hrk' (by omega)
    have hr_lt_len : r < L.layers.length := by rw [L.layers_length]; exact hrD
    let lay := L.layers.get ⟨r, hr_lt_len⟩
    have hlay_mem : lay ∈ L.layers := List.get_mem _ ⟨r, hr_lt_len⟩
    have hlay_out : lay.1 = decide (r % 2 = 0) := by
      have h1 := L.layers_get_fst ⟨r, hr_lt_len⟩
      have hf : L.firstOutput = true := hfirst (by omega)
      rw [hf] at h1
      simpa [lay] using h1
    have hatmost_one : ∀ e ∈ lay.2, ∀ (u₁ u₂ : BitString m),
        (∃ x₁ y₁ : Fin k × Fin m → Bool,
          (∀ t : Fin r, Function.curry x₁ ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t ∧
            Function.curry y₁ ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t) ∧
          Function.curry x₁ ⟨r, hrk⟩ = u₁ ∧ Function.curry y₁ ⟨r, hrk⟩ = u₁ ∧
          e.query (x₁, y₁) = e.trigger) →
        (∃ x₂ y₂ : Fin k × Fin m → Bool,
          (∀ t : Fin r, Function.curry x₂ ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t ∧
            Function.curry y₂ ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t) ∧
          Function.curry x₂ ⟨r, hrk⟩ = u₂ ∧ Function.curry y₂ ⟨r, hrk⟩ = u₂ ∧
          e.query (x₂, y₂) = e.trigger) →
        u₁ = u₂ := by
      intro e he u₁ u₂ ⟨x₁, y₁, hpre1, hx1, hy1, hf1⟩ ⟨x₂, y₂, hpre2, hx2, hy2, hf2⟩
      by_contra hne
      have he_orig : e ∈ L.entries := by
        obtain ⟨suf, hsplit, _⟩ := DecisionList.trimTrailing_split L.default L.entries
        have he_trim : e ∈ L.trim.entries := by
          rw [← DecisionList.groupLayers_flatten L.trim.entries]
          exact List.mem_flatten.mpr ⟨lay.2, List.mem_map.mpr ⟨lay, hlay_mem, rfl⟩, he⟩
        rw [← hsplit]
        exact List.mem_append_left suf he_trim
      have hcross := hCF e he_orig x₁ x₂ y₁ y₂ hf1 hf2
      have heval_fire : ∀ x y : Fin k × Fin m → Bool,
          (∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t ∧
            Function.curry y ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t) →
          e.query (x, y) = e.trigger →
          layeredNeqFlat k m (x, y) = lay.1 := by
        intro x y hpre hfe
        rw [← hcomp (x, y), ← L.trim_eval]
        have hflat : L.trim.entries = (L.layers.map Prod.snd).flatten :=
          (DecisionList.groupLayers_flatten L.trim.entries).symm
        have happ : L.layers = L.layers.take r ++ lay :: L.layers.drop (r + 1) := by
          have h1 := List.take_append_drop r L.layers
          have h2 : L.layers.drop r = lay :: L.layers.drop (r + 1) := by
            rw [List.drop_eq_getElem_cons hr_lt_len]
            simp [lay, List.get_eq_getElem]
          rw [h2] at h1
          exact h1.symm
        change DecisionList.evalList L.trim.entries L.default (x, y) = lay.1
        rw [hflat, happ, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
          DecisionList.evalList_append, DecisionList.evalList_append]
        rw [DecisionList.evalList_eq_default_of_not_firesAny]
        · exact DecisionList.evalList_eq_of_const_output
            (DecisionList.layers_mem_nonempty hlay_mem).2 ⟨e, he, hfe⟩
        · intro e' he'
          simp only [List.mem_flatten, List.mem_map] at he'
          obtain ⟨l, ⟨pair, hpair, rfl⟩, he'⟩ := he'
          obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hpair
          have hlt_r : idx < r :=
            lt_of_lt_of_le (by simpa [L.layers_length] using hlt) (Nat.min_le_left _ _)
          have hlt_len : idx < L.layers.length := lt_trans hlt_r hr_lt_len
          have hget' : L.layers.get ⟨idx, hlt_len⟩ = pair := by
            simpa [List.get_eq_getElem, List.getElem_take] using hget
          rw [← hget'] at he'
          exact hs_uncov ⟨idx, hlt_len⟩ hlt_r e' he' x y hpre
      rcases hcross with h12 | h21
      · have hval1 := heval_fire x₁ y₂ (fun t => ⟨(hpre1 t).1, (hpre2 t).2⟩) h12
        have hval2 : layeredNeqFlat k m (x₁, y₂) = decide ((r + 1) % 2 = 0) :=
          layeredNeq_eq_of_first_diff (i := ⟨r, hrk⟩)
            (fun j hj => ((hpre1 ⟨j.1, hj⟩).1).trans (hpre2 ⟨j.1, hj⟩).2.symm)
            (by change Function.curry x₁ ⟨r, hrk⟩ ≠ Function.curry y₂ ⟨r, hrk⟩
                rw [hx1, hy2]; exact hne)
        rw [hval2, hlay_out] at hval1
        by_cases hp : r % 2 = 0
        · simp [hp, show (r + 1) % 2 ≠ 0 by omega] at hval1
        · simp [hp, show (r + 1) % 2 = 0 by omega] at hval1
      · have hval1 := heval_fire x₂ y₁ (fun t => ⟨(hpre2 t).1, (hpre1 t).2⟩) h21
        have hval2 : layeredNeqFlat k m (x₂, y₁) = decide ((r + 1) % 2 = 0) :=
          layeredNeq_eq_of_first_diff (i := ⟨r, hrk⟩)
            (fun j hj => ((hpre2 ⟨j.1, hj⟩).1).trans (hpre1 ⟨j.1, hj⟩).2.symm)
            (by change Function.curry x₂ ⟨r, hrk⟩ ≠ Function.curry y₁ ⟨r, hrk⟩
                rw [hx2, hy1]; exact Ne.symm hne)
        rw [hval2, hlay_out] at hval1
        by_cases hp : r % 2 = 0
        · simp [hp, show (r + 1) % 2 ≠ 0 by omega] at hval1
        · simp [hp, show (r + 1) % 2 = 0 by omega] at hval1
    let hitOf (e : DecisionListEntry ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool))) :
        Option (BitString m) :=
      if h : ∃ u : BitString m, ∃ x y : Fin k × Fin m → Bool,
          (∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t ∧
            Function.curry y ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t) ∧
          Function.curry x ⟨r, hrk⟩ = u ∧ Function.curry y ⟨r, hrk⟩ = u ∧
          e.query (x, y) = e.trigger
      then some h.choose else none
    let hitSet : Finset (BitString m) := (lay.2.filterMap hitOf).toFinset
    have hhit_lt : hitSet.card < Fintype.card (BitString m) := by
      have h1 : hitSet.card ≤ lay.2.length :=
        (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
      have h2 : lay.2.length ≤ L.size :=
        (List.le_sum_of_mem (List.mem_map.mpr ⟨lay, hlay_mem, rfl⟩)).trans L.layers_sum_length_le
      have h3 : Fintype.card (BitString m) = 2 ^ m := by simp [Fintype.card_bool]
      omega
    have hex_u : ∃ u : BitString m, u ∉ hitSet := by
      by_contra hall
      push Not at hall
      have hge : Fintype.card (BitString m) ≤ hitSet.card := by
        calc Fintype.card (BitString m) = (Finset.univ : Finset (BitString m)).card := rfl
          _ ≤ hitSet.card := Finset.card_le_card fun u _ => hall u
      omega
    obtain ⟨uStar, huStar⟩ := hex_u
    let s' : Fin (r + 1) → BitString m := Fin.snoc s uStar
    refine ⟨s', ?_⟩
    intro j hj e he x y hpre'
    have hpre : ∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t ∧
        Function.curry y ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t := by
      intro t
      have ht := hpre' t.castSucc
      simpa [s', Fin.snoc_castSucc] using ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hreq
    · exact hs_uncov j hlt e he x y hpre
    · have hj_eq : j = ⟨r, hr_lt_len⟩ := Fin.ext hreq
      rw [hj_eq] at he
      intro hfire
      have hxr : Function.curry x ⟨r, hrk⟩ = uStar := by
        have := (hpre' (Fin.last r)).1
        simpa [s', Fin.snoc_last] using this
      have hyr : Function.curry y ⟨r, hrk⟩ = uStar := by
        have := (hpre' (Fin.last r)).2
        simpa [s', Fin.snoc_last] using this
      have hex_hit : ∃ u : BitString m, ∃ x' y' : Fin k × Fin m → Bool,
          (∀ t : Fin r, Function.curry x' ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t ∧
            Function.curry y' ⟨t.1, lt_of_lt_of_le t.2 hrk'⟩ = s t) ∧
          Function.curry x' ⟨r, hrk⟩ = u ∧ Function.curry y' ⟨r, hrk⟩ = u ∧
          e.query (x', y') = e.trigger :=
        ⟨uStar, x, y, hpre, hxr, hyr, hfire⟩
      have hu_eq : hex_hit.choose = uStar :=
        hatmost_one e he hex_hit.choose uStar hex_hit.choose_spec ⟨x, y, hpre, hxr, hyr, hfire⟩
      apply huStar
      rw [List.mem_toFinset, List.mem_filterMap]
      refine ⟨e, he, ?_⟩
      dsimp only [hitOf]
      simp only [hex_hit, ↓reduceDIte, hu_eq]

/-- **Lemma 35**: For any `LDL_{k, 1}` of size `< 2 ^ m` computing `NEQ_{km}^{(k)}`, for every
`r ≤ k` there is a non-monochromatic layer-`r` cell completely uncovered by the first `r` layers
of `L.trim`. -/
theorem layeredNeq_uncovered_cell_ldl {k m : ℕ}
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hLTF : L.UsesClass IsLTF₂) (hcomp : L.Computes (layeredNeqFlat k m))
    (hdepth : L.altDepth = k) (hfirst : 1 ≤ k → L.firstOutput = true)
    (hsz : L.size < 2 ^ m) :
    ∀ (r : ℕ) (hr : r ≤ k),
      ∃ s : Fin r → BitString m,
        ∀ (j : Fin L.layers.length), j.1 < r →
          ∀ e ∈ (L.layers.get j).2,
            ∀ (x y : Fin k × Fin m → Bool),
              (∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hr⟩ = s t ∧
                Function.curry y ⟨t.1, lt_of_lt_of_le t.2 hr⟩ = s t) →
              e.query (x, y) ≠ e.trigger :=
  fun r hr => layeredNeq_uncovered_cell_of_crossFree L
    (fun e he => isCrossFree_of_isLTF₂ (hLTF e he) e.trigger)
    hcomp hsz (fun h1 => hfirst (by omega)) r hr (by omega)

/-- Contradiction from cross-free `size < 2 ^ m` at depth `k` with `firstOutput = true`. -/
private theorem layeredNeq_size_lower_bound_of_crossFree {k m : ℕ} (hk : 1 ≤ k)
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hCF : ∀ e ∈ L.entries, IsCrossFree e.query e.trigger)
    (hcomp : L.Computes (layeredNeqFlat k m))
    (hdepth : L.altDepth = k) (hfirst : L.firstOutput = true) :
    2 ^ m ≤ L.size := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, huncov⟩ := layeredNeq_uncovered_cell_of_crossFree L hCF hcomp hlt
    (fun _ => hfirst) k (le_refl k) (by omega)
  let x : Fin k × Fin m → Bool := Function.uncurry s
  have hnone : ∀ e ∈ L.trim.entries, e.query (x, x) ≠ e.trigger := by
    intro e he
    rw [← DecisionList.groupLayers_flatten L.trim.entries] at he
    simp only [List.mem_flatten, List.mem_map] at he
    obtain ⟨l, ⟨pair, hpair, rfl⟩, he⟩ := he
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hpair
    rw [← hj] at he
    have hj_lt : j.1 < k := by
      have hj' : j.1 < L.layers.length := j.2
      rw [L.layers_length, hdepth] at hj'
      exact hj'
    exact huncov j hj_lt e he x x (fun t => ⟨by ext b; rfl, by ext b; rfl⟩)
  have heval : L.eval (x, x) = L.default := by
    rw [← L.trim_eval]
    exact DecisionList.evalList_eq_default_of_not_firesAny hnone
  have hdef : L.default = decide (k % 2 = 0) := by
    have h1 := L.default_eq_of_altDepth_pos (by omega)
    rw [hdepth, hfirst] at h1
    simpa using h1
  have hneq : layeredNeqFlat k m (x, x) = decide (k % 2 = 1) :=
    layeredNeq_eq_of_all_eq fun _ => rfl
  have hcontra := (hcomp (x, x)).symm.trans (heval.trans hdef)
  rw [hneq] at hcontra
  have hiff := eq_iff_iff.mp (by simpa [decide_eq_true_eq] using congrArg (· = true) hcontra)
  omega

/-- **Theorem 36**: Any `LDL_{k, 1}` (`k ≥ 1`) computing `NEQ_{km}^{(k)}` has size at least
`2 ^ m`. -/
theorem layeredNeq_ldl_size_lower_bound {k m : ℕ} (hk : 1 ≤ k)
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hLTF : L.UsesClass IsLTF₂) (hcomp : L.Computes (layeredNeqFlat k m))
    (hdepth : L.altDepth = k) (hfirst : L.firstOutput = true) :
    2 ^ m ≤ L.size :=
  layeredNeq_size_lower_bound_of_crossFree hk L
    (fun e he => isCrossFree_of_isLTF₂ (hLTF e he) e.trigger) hcomp hdepth hfirst

/-- **Theorem 37**: Any `Rect-DL_{k, 1}` (`k ≥ 1`) computing `NEQ_{km}^{(k)}` has size at least
`2 ^ m`. -/
theorem layeredNeq_rectDL_size_lower_bound {k m : ℕ} (hk : 1 ≤ k)
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hRect : L.UsesClass IsRect) (hcomp : L.Computes (layeredNeqFlat k m))
    (hdepth : L.altDepth = k) (hfirst : L.firstOutput = true) :
    2 ^ m ≤ L.size :=
  layeredNeq_size_lower_bound_of_crossFree hk L
    (fun e he => isCrossFree_of_isRect (hRect e he) e.trigger) hcomp hdepth hfirst

/-- Helper: given an uncovered diagonal prefix of length `r < k`, derive a contradiction with
`L.Computes (layeredNeqFlat k m)` (when `m ≥ 1`). -/
private theorem layeredNeq_lt_depth_contra {k m : ℕ} (hm : 1 ≤ m)
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hCF : ∀ e ∈ L.entries, IsCrossFree e.query e.trigger)
    (hcomp : L.Computes (layeredNeqFlat k m)) (hdepth : L.altDepth < k)
    (hf : L.altDepth = 0 ∨ L.firstOutput = true) :
    2 ^ m ≤ L.size := by
  by_contra hlt
  push Not at hlt
  have hrk : L.altDepth ≤ k := le_of_lt hdepth
  obtain ⟨s, huncov⟩ := layeredNeq_uncovered_cell_of_crossFree L hCF hcomp hlt
    (fun h1 => hf.resolve_left (by omega)) L.altDepth hrk (le_refl _)
  let r : ℕ := L.altDepth
  let x : Fin k × Fin m → Bool := fun p =>
    if h : p.1.1 < r then s ⟨p.1.1, h⟩ p.2 else false
  let y : Fin k × Fin m → Bool := fun p =>
    if h : p.1.1 < r then s ⟨p.1.1, h⟩ p.2
    else if p.1.1 = r then true else false
  have heval_default : ∀ u v : Fin k × Fin m → Bool,
      (∀ t : Fin r, Function.curry u ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t ∧
        Function.curry v ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t) →
      L.eval (u, v) = L.default := by
    intro u v hpre
    rw [← L.trim_eval]
    apply DecisionList.evalList_eq_default_of_not_firesAny
    intro e he
    rw [← DecisionList.groupLayers_flatten L.trim.entries] at he
    simp only [List.mem_flatten, List.mem_map] at he
    obtain ⟨l, ⟨pair, hpair, rfl⟩, he⟩ := he
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hpair
    rw [← hj] at he
    have hj_lt : j.1 < r := by
      have hj' : j.1 < L.layers.length := j.2
      rw [L.layers_length] at hj'
      exact hj'
    exact huncov j hj_lt e he u v hpre
  have hpre_xx : ∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t ∧
      Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t := fun t => by
    constructor <;> funext b <;> simp [x, t.2]
  have hpre_xy : ∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t ∧
      Function.curry y ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t := fun t => by
    constructor <;> funext b <;> simp [x, y, t.2]
  have heval_xx : L.eval (x, x) = L.default := heval_default x x hpre_xx
  have heval_xy : L.eval (x, y) = L.default := heval_default x y hpre_xy
  by_cases hlast : r + 1 = k
  · have hconst : layeredNeqFlat k m (x, x) = layeredNeqFlat k m (x, y) := by
      rw [← hcomp (x, x), ← hcomp (x, y), heval_xx, heval_xy]
    have h1 : layeredNeqFlat k m (x, x) = decide (k % 2 = 1) :=
      layeredNeq_eq_of_all_eq fun _ => rfl
    have h2 : layeredNeqFlat k m (x, y) = decide ((r + 1) % 2 = 0) :=
      layeredNeq_eq_of_first_diff (i := ⟨r, hdepth⟩)
        (fun j hj => by funext b; simp [x, y, hj])
        (fun heq => by have := congrFun heq ⟨0, hm⟩; simp [x, y] at this)
    rw [h1, h2, hlast] at hconst
    have hiff := eq_iff_iff.mp (by simpa [decide_eq_true_eq] using congrArg (· = true) hconst)
    omega
  · have hr1_lt : r + 1 < k := by omega
    let y' : Fin k × Fin m → Bool := fun p =>
      if h : p.1.1 < r then s ⟨p.1.1, h⟩ p.2
      else if p.1.1 = r + 1 then true else false
    have hpre_xy' : ∀ t : Fin r, Function.curry x ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t ∧
        Function.curry y' ⟨t.1, lt_of_lt_of_le t.2 hrk⟩ = s t := fun t => by
      constructor <;> funext b <;> simp [x, y', t.2]
    have heval_xy' : L.eval (x, y') = L.default := heval_default x y' hpre_xy'
    have hconst' : layeredNeqFlat k m (x, y) = layeredNeqFlat k m (x, y') := by
      rw [← hcomp (x, y), ← hcomp (x, y'), heval_xy, heval_xy']
    have h1 : layeredNeqFlat k m (x, y) = decide ((r + 1) % 2 = 0) :=
      layeredNeq_eq_of_first_diff (i := ⟨r, hdepth⟩)
        (fun j hj => by funext b; simp [x, y, hj])
        (fun heq => by have := congrFun heq ⟨0, hm⟩; simp [x, y] at this)
    have h2 : layeredNeqFlat k m (x, y') = decide ((r + 2) % 2 = 0) :=
      layeredNeq_eq_of_first_diff (i := ⟨r + 1, hr1_lt⟩)
        (fun j hj => by
          have hj_lt : j.1 < r + 1 := hj
          funext b
          by_cases hjr : j.1 < r
          · simp [x, y', hjr]
          · simp [x, y', hjr, show j.1 ≠ r + 1 by omega])
        (fun heq => by
          have := congrFun heq ⟨0, hm⟩
          simp [x, y', show ¬ (r + 1 < r) by omega] at this)
    rw [h1, h2] at hconst'
    have hiff := eq_iff_iff.mp (by simpa [decide_eq_true_eq] using congrArg (· = true) hconst')
    omega

/-- Strict depth-`< k` lower bound (general cross-free form). -/
private theorem layeredNeq_lt_depth_lower_bound_of_crossFree {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hCF : ∀ e ∈ L.entries, IsCrossFree e.query e.trigger)
    (hcomp : L.Computes (layeredNeqFlat k m)) (hdepth : L.altDepth < k) :
    2 ^ m ≤ L.size := by
  by_cases hf : L.altDepth = 0 ∨ L.firstOutput = true
  · exact layeredNeq_lt_depth_contra hm L hCF hcomp hdepth hf
  · push Not at hf
    have hD_pos : 1 ≤ L.altDepth := Nat.pos_of_ne_zero hf.1
    have hF_false : L.firstOutput = false := Bool.eq_false_iff.mpr hf.2
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let pad (z : Fin k' × Fin m → Bool) : Fin (k' + 1) × Fin m → Bool :=
      fun p => Fin.cases false (fun i => z (i, p.2)) p.1
    let Lsub : DecisionList ((Fin k' × Fin m → Bool) × (Fin k' × Fin m → Bool)) :=
      (⟨L.entries.map fun e => ⟨fun p => e.query (pad p.1, pad p.2), e.trigger, e.output⟩,
        L.default⟩ : DecisionList _).negateOutputs
    have hLsub_CF : ∀ e ∈ Lsub.entries, IsCrossFree e.query e.trigger := by
      intro e he
      simp only [Lsub, DecisionList.negateOutputs_entries, List.mem_map] at he
      obtain ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩ := he
      intro x x' y y' h1 h2
      exact hCF e₀ he₀ (pad x) (pad x') (pad y) (pad y') h1 h2
    have hLsub_comp : Lsub.Computes (layeredNeqFlat k' m) := by
      intro p
      have hpad_eval :
          (⟨L.entries.map fun e => ⟨fun q => e.query (pad q.1, pad q.2), e.trigger, e.output⟩,
            L.default⟩ : DecisionList _).eval p = L.eval (pad p.1, pad p.2) := by
        simp only [DecisionList.eval_eq_evalList]
        generalize L.entries = es
        generalize L.default = d
        induction es with
        | nil => rfl
        | cons e es ih =>
          simp only [List.map_cons, DecisionList.evalList_cons]
          split_ifs <;> simp [ih]
      rw [DecisionList.negateOutputs_eval, hpad_eval, hcomp (pad p.1, pad p.2)]
      unfold layeredNeqFlat
      rw [layeredNeq_eq, embFn_succ]
      have hfun0 : Function.curry (pad p.1) 0 = Function.curry (pad p.2) 0 := by
        funext j; simp [Function.curry, pad]
      have h0 : neqFn (Function.curry (pad p.1) 0, Function.curry (pad p.2) 0) = false := by
        simp [neqFn_eq, eqFn_eq, hfun0]
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_not]
      congr 1
    have hLsub_sz : Lsub.size = L.size := by
      dsimp only [Lsub]
      rw [DecisionList.negateOutputs_size]
      simp [DecisionList.size_eq_length]
    have hLsub_depth : Lsub.altDepth = L.altDepth := by
      rw [DecisionList.negateOutputs_altDepth]
      simp [DecisionList.altDepth_eq, DecisionList.outputs_eq, List.map_map, Function.comp_def]
    have hLsub_first : Lsub.firstOutput = true := by
      let M : DecisionList ((Fin k' × Fin m → Bool) × (Fin k' × Fin m → Bool)) :=
        ⟨L.entries.map fun e => ⟨fun p => e.query (pad p.1, pad p.2), e.trigger, e.output⟩,
          L.default⟩
      have hM_first : M.firstOutput = L.firstOutput := by
        simp only [M, DecisionList.firstOutput_eq_head]
        cases h : L.entries with
        | nil =>
          have : L.altDepth = 0 := by
            rw [DecisionList.altDepth_eq, DecisionList.outputs_eq, h]
            simp [DecisionList.countAlternations_singleton]
          omega
        | cons e es => simp
      change M.negateOutputs.firstOutput = true
      rw [DecisionList.negateOutputs_firstOutput, hM_first, hF_false]
      rfl
    rw [← hLsub_sz]
    by_cases hEq : Lsub.altDepth = k'
    · exact layeredNeq_size_lower_bound_of_crossFree (by omega) Lsub hLsub_CF hLsub_comp
        hEq hLsub_first
    · exact layeredNeq_lt_depth_contra hm Lsub hLsub_CF hLsub_comp (by omega) (Or.inr hLsub_first)

/-- Strict depth-`< k` hierarchy separation for `LDL`: any `LDL` of alternation depth `< k`
computing `NEQ_{km}^{(k)}` (`k ≥ 1`, `m ≥ 1`) has size at least `2 ^ m`. -/
theorem layeredNeq_ldl_lt_depth_lower_bound {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hLTF : L.UsesClass IsLTF₂) (hcomp : L.Computes (layeredNeqFlat k m))
    (hdepth : L.altDepth < k) :
    2 ^ m ≤ L.size :=
  layeredNeq_lt_depth_lower_bound_of_crossFree hk hm L
    (fun e he => isCrossFree_of_isLTF₂ (hLTF e he) e.trigger) hcomp hdepth

/-- Strict depth-`< k` hierarchy separation for `Rect-DL`: any `Rect-DL` of alternation depth `< k`
computing `NEQ_{km}^{(k)}` (`k ≥ 1`, `m ≥ 1`) has size at least `2 ^ m`. -/
theorem layeredNeq_rectDL_lt_depth_lower_bound {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)))
    (hRect : L.UsesClass IsRect) (hcomp : L.Computes (layeredNeqFlat k m))
    (hdepth : L.altDepth < k) :
    2 ^ m ≤ L.size :=
  layeredNeq_lt_depth_lower_bound_of_crossFree hk hm L
    (fun e he => isCrossFree_of_isRect (hRect e he) e.trigger) hcomp hdepth

/-- **Remark 38**: `¬ NEQ_{km}^{(k)}` is computable in `LDL̂_{k, 1}` and `Rect-DL_{k, 1}` of size
`2 * k * m`, while any `LDL_{k, 0}` or `Rect-DL_{k, 0}` computing it has size at least `2 ^ m`. -/
theorem not_layeredNeq_separation {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (∃ L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)),
      L.UsesClass (IsBoundedLTF₂ 1) ∧ L.UsesClass IsRect ∧ L.AllTriggersTrue ∧
      L.Computes (fun p => !(layeredNeqFlat k m p)) ∧
      L.size = 2 * k * m ∧ L.altDepth = k ∧ L.firstOutput = true) ∧
    (∀ L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)),
      (L.UsesClass IsLTF₂ ∨ L.UsesClass IsRect) →
      L.Computes (fun p => !(layeredNeqFlat k m p)) →
      L.altDepth = k → L.firstOutput = false → 2 ^ m ≤ L.size) := by
  constructor
  · obtain ⟨L, hB, _, hR, hTr, hC, hSz, _, hEx⟩ := layeredNeq_upper_bound k m
    obtain ⟨hD, hF⟩ := hEx hk hm
    refine ⟨L.negateOutputs, L.negateOutputs_usesClass hB, L.negateOutputs_usesClass hR, ?_,
      fun p => by rw [L.negateOutputs_eval, hC p], by rw [L.negateOutputs_size, hSz],
      by rw [L.negateOutputs_altDepth, hD], by rw [L.negateOutputs_firstOutput, hF]; rfl⟩
    · intro e he
      rw [DecisionList.negateOutputs_entries, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact hTr e' he'
  · intro L hClass hcomp hdepth hfirst
    have hCF : ∀ e ∈ L.negateOutputs.entries, IsCrossFree e.query e.trigger := by
      intro e he
      rw [DecisionList.negateOutputs_entries, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      rcases hClass with hLTF | hRect
      · exact isCrossFree_of_isLTF₂ (hLTF e' he') e'.trigger
      · exact isCrossFree_of_isRect (hRect e' he') e'.trigger
    have hcomp' : L.negateOutputs.Computes (layeredNeqFlat k m) := fun p => by
      rw [L.negateOutputs_eval, hcomp p, Bool.not_not]
    have hfirst' : L.negateOutputs.firstOutput = true := by
      rw [L.negateOutputs_firstOutput, hfirst]; rfl
    simpa [L.negateOutputs_size] using
      layeredNeq_size_lower_bound_of_crossFree hk L.negateOutputs hCF hcomp'
        (by rw [L.negateOutputs_altDepth, hdepth]) hfirst'

end LayeredNeqBounds

end Papers.lipics_icalp_2026_148
