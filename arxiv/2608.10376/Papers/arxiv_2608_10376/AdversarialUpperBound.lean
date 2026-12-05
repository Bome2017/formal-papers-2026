module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2608_10376.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_10376.OnlineModel
import Papers.arxiv_2608_10376.PairGapConstruction

/-!
# Adversarial Upper Bound (`arXiv:2608.10376`)

Formalizes the adversarial competitive-ratio upper bound (`thm:interval_rev_ub`,
`arxivmain.tex:430-449`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), showing that no deterministic online revoking algorithm can achieve an
asymptotic competitive ratio strictly greater than `3 / 4` on unit-length simple chains.

## Main declarations

- `interval_rev_ub_witness`: explicit adversarial simple-chain witness `xs` for any
  `A : OnlineRevokingAlg` and `k ≥ 1`, satisfying `3 * k - 1 ≤ xs.length` and
  `((A.select xs).card : ℝ) ≤ (3 / 4 : ℝ) * ((pathGraph xs.length).indepNum : ℝ) + (3 / 4 : ℝ)`.
- `interval_rev_ub`: theorem `thm:interval_rev_ub` ruling out any asymptotic competitive ratio
  `ρ > 3 / 4` for deterministic online revoking algorithms on unit-length simple chains.

## Source correspondence

- `arxivmain.tex:430-449` (`thm:interval_rev_ub`): `interval_rev_ub_witness`, `interval_rev_ub`.
-/

public section

namespace Papers.arxiv_2608_10376

open SimpleGraph

section AdversarialUpperBound

/-! ### Adversarial Upper Bound `3 / 4` (`thm:interval_rev_ub`) -/

private lemma getElem_eq_of_eq {α : Type*} {L : List α} {i : ℕ} (j : ℕ) (hij : i = j)
    (hi : i < L.length) (hj : j < L.length) : L[i]'hi = L[j]'hj := by
  subst hij; rfl

private def gapOwners (m : ℕ) (c : Fin m → Bool) : List (Fin m) :=
  (List.ofFn fun i : Fin m ↦ if c i then [i, i] else [i]).flatten

private lemma gapOwners_zero (c : Fin 0 → Bool) : gapOwners 0 c = [] := by simp [gapOwners]

private lemma gapOwners_succ (m : ℕ) (c : Fin (m + 1) → Bool) :
    gapOwners (m + 1) c =
      (gapOwners m (fun i ↦ c i.castSucc)).map Fin.castSucc ++
        if c (Fin.last m) then [Fin.last m, Fin.last m] else [Fin.last m] := by
  simp only [gapOwners, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton, List.map_flatten, List.map_ofFn]
  congr 1
  congr 2; funext i; by_cases h : c i.castSucc = true <;> simp [h]

private lemma gapOwners_length (m : ℕ) (c : Fin m → Bool) :
    (gapOwners m c).length = (gapSeq m c).length := by
  induction m with
  | zero => simp [gapOwners_zero, gapSeq_zero]
  | succ m ih =>
    rw [gapOwners_succ, gapSeq_succ, List.length_append, List.length_append, List.length_map,
      ih (fun i ↦ c i.castSucc)]
    split_ifs <;> simp

private lemma gapOwners_spec (m : ℕ) (c : Fin m → Bool) (g : ℕ) (hg : g < (gapSeq m c).length) :
    let i := (gapOwners m c)[g]'(by rw [gapOwners_length]; exact hg)
    (c i = false ∧ (gapSeq m c)[g]'hg = gapSingle i.val) ∨
      (c i = true ∧ ((gapSeq m c)[g]'hg = gapLeft i.val ∨
        (gapSeq m c)[g]'hg = gapRight i.val)) := by
  induction m generalizing g with
  | zero => simp [gapSeq_zero] at hg
  | succ m ih =>
    have hlen_succ : (gapSeq (m + 1) c).length = (gapSeq m (fun i ↦ c i.castSucc)).length +
        (if c (Fin.last m) then [gapLeft m, gapRight m] else [gapSingle m]).length := by
      rw [gapSeq_succ, List.length_append]
    have hown_len : (gapOwners m (fun i ↦ c i.castSucc)).length =
        (gapSeq m (fun i ↦ c i.castSucc)).length := gapOwners_length m _
    rcases lt_or_ge g (gapSeq m (fun i ↦ c i.castSucc)).length with hlt | hge
    · have hi : (gapOwners (m + 1) c)[g]'(by rw [gapOwners_length]; exact hg) =
          ((gapOwners m (fun i ↦ c i.castSucc))[g]'(by rw [hown_len]; exact hlt)).castSucc := by
        simp only [gapOwners_succ]
        rw [List.getElem_append_left (by rw [List.length_map, hown_len]; exact hlt)]; simp
      have hseq_eq : (gapSeq (m + 1) c)[g]'hg = (gapSeq m (fun i ↦ c i.castSucc))[g]'hlt := by
        simp only [gapSeq_succ]; exact List.getElem_append_left hlt
      rcases ih (fun i ↦ c i.castSucc) g hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by simpa [hi] using h1, by simpa [hseq_eq, hi] using h2⟩
      · right; exact ⟨by simpa [hi] using h1, by simpa [hseq_eq, hi] using h2⟩
    · cases hcLast : c (Fin.last m)
      · have hg0 : g = (gapSeq m (fun i ↦ c i.castSucc)).length := by
          simp only [hcLast, Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hlen_succ
          omega
        have hi : (gapOwners (m + 1) c)[g]'(by rw [gapOwners_length]; exact hg) = Fin.last m := by
          simp only [gapOwners_succ, hcLast, Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem_append_right (by rw [List.length_map, hown_len]; exact hge)]
          have h0 : g - ((gapOwners m fun i ↦ c i.castSucc).map Fin.castSucc).length = 0 := by
            rw [List.length_map, hown_len]; omega
          exact (getElem_eq_of_eq 0 h0 _ (by simp)).trans rfl
        have hseq_eq : (gapSeq (m + 1) c)[g]'hg = gapSingle m := by
          simp only [gapSeq_succ, hcLast, Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem_append_right hge]
          exact (getElem_eq_of_eq 0 (by omega) _ (by simp)).trans rfl
        left; exact ⟨by rw [hi, hcLast], by rw [hseq_eq, hi]; rfl⟩
      · have hg01 : g - (gapSeq m (fun i ↦ c i.castSucc)).length = 0 ∨
            g - (gapSeq m (fun i ↦ c i.castSucc)).length = 1 := by
          simp only [hcLast, ↓reduceIte, List.length_cons, List.length_nil] at hlen_succ; omega
        have hi : (gapOwners (m + 1) c)[g]'(by rw [gapOwners_length]; exact hg) = Fin.last m := by
          simp only [gapOwners_succ, hcLast, ↓reduceIte]
          rw [List.getElem_append_right (by rw [List.length_map, hown_len]; exact hge)]
          have hlen_m : ((gapOwners m fun i ↦ c i.castSucc).map Fin.castSucc).length =
              (gapSeq m fun i ↦ c i.castSucc).length := by rw [List.length_map, hown_len]
          rcases hg01 with h0 | h1
          · exact (getElem_eq_of_eq 0 (by rw [hlen_m]; exact h0) _ (by simp)).trans rfl
          · exact (getElem_eq_of_eq 1 (by rw [hlen_m]; exact h1) _ (by simp)).trans rfl
        have hseq_eq : (gapSeq (m + 1) c)[g]'hg = gapLeft m ∨
            (gapSeq (m + 1) c)[g]'hg = gapRight m := by
          simp only [gapSeq_succ, hcLast, ↓reduceIte]
          rw [List.getElem_append_right hge]
          rcases hg01 with h0 | h1
          · left; exact (getElem_eq_of_eq 0 h0 _ (by simp)).trans rfl
          · right; exact (getElem_eq_of_eq 1 h1 _ (by simp)).trans rfl
        right; exact ⟨by rw [hi, hcLast], by simpa [hi] using hseq_eq⟩

private def idxPrefI (k : ℕ) (m : Fin k) : Fin (pairPrefix k).length :=
  ⟨2 * m.val, by rw [pairPrefix_length]; omega⟩

private def idxPrefJ (k : ℕ) (m : Fin k) : Fin (pairPrefix k).length :=
  ⟨2 * m.val + 1, by rw [pairPrefix_length]; omega⟩

private lemma adv_select_card_le (A : OnlineRevokingAlg) (k : ℕ) (hk : 1 ≤ k) :
    let S₀ := A.select (pairPrefix k)
    let jI : Fin (k - 1) → Fin (pairPrefix k).length := fun i ↦ idxPrefJ k ⟨i.val, by omega⟩
    let iI : Fin (k - 1) → Fin (pairPrefix k).length := fun i ↦ idxPrefI k ⟨i.val + 1, by omega⟩
    let c : Fin (k - 1) → Bool := fun i ↦ decide ((jI i ∈ S₀) = (iI i ∈ S₀))
    let xs := pairPrefix k ++ gapSuffix k c
    let RR := Finset.univ.filter fun i : Fin (k - 1) ↦ jI i ∉ S₀ ∧ iI i ∉ S₀
    (A.select xs).card ≤ S₀.card + RR.card := by
  intro S₀ jI iI c xs RR
  by_cases hk1 : k = 1
  · subst hk1
    have hxs_eq : xs = pairPrefix 1 := by simp [xs, gapSuffix_eq_gapSeq, gapSeq_zero]
    have hcard_eq : (A.select xs).card = S₀.card :=
      congrArg (fun l ↦ (A.select l).card) hxs_eq
    omega
  let S := A.select xs
  have hxs_len : xs.length = (pairPrefix k).length + (gapSeq (k - 1) c).length := by
    simp [xs, gapSuffix_eq_gapSeq]
  have hpref_le : (pairPrefix k).length ≤ xs.length := by rw [hxs_len]; omega
  let S_pref := Finset.univ.filter fun t₀ : Fin (pairPrefix k).length ↦ t₀.castLE hpref_le ∈ S
  have hS_pref_sub : S_pref ⊆ S₀ := fun t₀ ht₀ ↦
    A.mem_select_of_mem_append (gapSuffix k c) (pairPrefix k) t₀ (Finset.mem_filter.mp ht₀).2
  let S_hi := Finset.univ.filter fun t : Fin xs.length ↦ (pairPrefix k).length ≤ t.val ∧ t ∈ S
  let S_lo := Finset.univ.filter fun t : Fin xs.length ↦ t.val < (pairPrefix k).length ∧ t ∈ S
  have hS_split : (A.select xs).card = S_lo.card + S_hi.card := by
    have hun : S = S_lo ∪ S_hi := by
      ext t
      simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ht ↦ (lt_or_ge t.val _).imp (fun h ↦ ⟨h, ht⟩) (fun h ↦ ⟨h, ht⟩),
        fun h ↦ h.elim And.right And.right⟩
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    change S.card = _; rw [hun, Finset.card_union_of_disjoint hdisj]
  have hS_lo_card : S_lo.card = S_pref.card := by
    refine Finset.card_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2.1⟩)
      (fun t ht ↦ ?_) (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun t₀ ht₀ ↦ ?_)
    · simp only [S_lo, S_pref, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hcast : Fin.castLE hpref_le ⟨t.val, ht.1⟩ = t := Fin.ext rfl
      rw [hcast]; exact ht.2
    · simp only [S_pref, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀
      exact ⟨t₀.castLE hpref_le, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [Fin.val_castLE, ht₀]⟩, Fin.ext rfl⟩
  have hnodup_xs : xs.Nodup := by
    have hxs_eq : xs = chainStream k c 0 := by simp [xs, chainStream_def, tailSuffix_zero]
    rw [hxs_eq]
    exact chainStream_nodup k hk c 0
  let gapIdx : Fin xs.length → Fin (k - 1) := fun t ↦
    if ht : (pairPrefix k).length ≤ t.val then
      (gapOwners (k - 1) c)[t.val - (pairPrefix k).length]'(by
        rw [gapOwners_length]; have := t.isLt; omega)
    else ⟨0, by omega⟩
  have hgap_eq : ∀ (t : Fin xs.length) (ht : (pairPrefix k).length ≤ t.val)
      (hg : t.val - (pairPrefix k).length < (gapSeq (k - 1) c).length),
      gapIdx t = (gapOwners (k - 1) c)[t.val - (pairPrefix k).length]'(by
        rw [gapOwners_length]; exact hg) := fun t ht _ ↦ by
    simp only [gapIdx]; split_ifs; rfl
  have hgap_inj : Set.InjOn gapIdx (S_hi : Set (Fin xs.length)) := by
    intro t₁ ht₁ t₂ ht₂ heq; by_contra hne
    simp only [S_hi, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht₁ ht₂
    have hg1 : t₁.val - (pairPrefix k).length < (gapSeq (k - 1) c).length := by
      have := t₁.isLt; omega
    have hg2 : t₂.val - (pairPrefix k).length < (gapSeq (k - 1) c).length := by
      have := t₂.isLt; omega
    have hi_eq := (hgap_eq t₁ ht₁.1 hg1).symm.trans (heq.trans (hgap_eq t₂ ht₂.1 hg2))
    have hsp₁ := gapOwners_spec (k - 1) c (t₁.val - (pairPrefix k).length) hg1
    have hsp₂ := gapOwners_spec (k - 1) c (t₂.val - (pairPrefix k).length) hg2
    set i := (gapOwners (k - 1) c)[t₁.val - (pairPrefix k).length]'(by
      rw [gapOwners_length]; exact hg1)
    have hxs1 : xs[t₁.val] = (gapSeq (k - 1) c)[t₁.val - (pairPrefix k).length]'hg1 := by
      simp only [xs, gapSuffix_eq_gapSeq]; exact List.getElem_append_right ht₁.1
    have hxs2 : xs[t₂.val] = (gapSeq (k - 1) c)[t₂.val - (pairPrefix k).length]'hg2 := by
      simp only [xs, gapSuffix_eq_gapSeq]; exact List.getElem_append_right ht₂.1
    have hval_xs : xs[t₁.val] ≠ xs[t₂.val] := fun h ↦
      hne (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup_xs) h)))
    rw [← hi_eq] at hsp₂
    rcases hsp₁ with ⟨hc1, hseq1⟩ | ⟨hc1, hseq1⟩
    · rcases hsp₂ with ⟨_, hseq2⟩ | ⟨hc2, _⟩
      · exact hval_xs (by rw [hxs1, hxs2, hseq1, hseq2])
      · rw [hc1] at hc2; simp at hc2
    · rcases hsp₂ with ⟨hc2, _⟩ | ⟨_, hseq2⟩
      · rw [hc1] at hc2; simp at hc2
      · have hov : xs[t₁].Overlaps xs[t₂] := by
          simp only [Fin.getElem_fin]
          rcases hseq1 with h1 | h1 <;> rcases hseq2 with h2 | h2
          · exact False.elim (hval_xs (by rw [hxs1, hxs2, h1, h2]))
          · rw [hxs1, hxs2, h1, h2]; exact gapLeft_overlaps_gapRight i.val
          · rw [hxs1, hxs2, h1, h2]; exact (gapLeft_overlaps_gapRight i.val).symm
          · exact False.elim (hval_xs (by rw [hxs1, hxs2, h1, h2]))
        exact A.valid xs ht₁.2 ht₂.2 hne (by rw [intervalConflictGraph_adj]; exact ⟨hne, hov⟩)
  let I_gap := S_hi.image gapIdx
  have hS_hi_card : S_hi.card = I_gap.card := (Finset.card_image_of_injOn hgap_inj).symm
  let I_RR := I_gap.filter fun i ↦ jI i ∉ S₀ ∧ iI i ∉ S₀
  let I_nonRR := I_gap.filter fun i ↦ ¬ (jI i ∉ S₀ ∧ iI i ∉ S₀)
  have hI_split : I_gap.card = I_RR.card + I_nonRR.card := by
    have hun : I_gap = I_RR ∪ I_nonRR := by
      ext i; simp only [I_RR, I_nonRR, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint I_RR I_nonRR := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I_RR, I_nonRR, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [hun, Finset.card_union_of_disjoint hdisj]
  have hI_RR_le : I_RR.card ≤ RR.card := Finset.card_le_card (fun i hi ↦ by
    simp only [I_RR, RR, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
  let wit : Fin (k - 1) → Fin (pairPrefix k).length :=
    fun i ↦ if jI i ∈ S₀ \ S_pref then jI i else iI i
  have hwit_inj : Function.Injective wit := fun a b hab ↦ by
    dsimp [wit] at hab
    split_ifs at hab <;> have hval := congrArg Fin.val hab <;>
      simp only [jI, iI, idxPrefJ, idxPrefI] at hval <;> exact Fin.ext (by omega)
  have hwit_mem : ∀ i ∈ I_nonRR, wit i ∈ S₀ \ S_pref := by
    intro i hi
    simp only [I_nonRR, I_gap, Finset.mem_filter, Finset.mem_image] at hi
    rcases hi with ⟨⟨t, htS, rfl⟩, hnotRR⟩
    simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at htS
    have hg : t.val - (pairPrefix k).length < (gapSeq (k - 1) c).length := by
      have := t.isLt; omega
    have hsp := gapOwners_spec (k - 1) c (t.val - (pairPrefix k).length) hg
    rw [← hgap_eq t htS.1 hg] at hsp
    set i₀ := gapIdx t
    have hxs_t : xs[t.val] = (gapSeq (k - 1) c)[t.val - (pairPrefix k).length]'hg := by
      simp only [xs, gapSuffix_eq_gapSeq]; exact List.getElem_append_right htS.1
    have killJ : xs[t.val].Overlaps (pairJ i₀.val) → jI i₀ ∉ S_pref := fun hov hmem ↦ by
      have hne : t ≠ (jI i₀).castLE hpref_le := fun h ↦ by
        have := congrArg Fin.val h; simp at this; have := (jI i₀).isLt; omega
      have hxsJ : xs[((jI i₀).castLE hpref_le).val] = pairJ i₀.val := by
        have hlt : (jI i₀).val < (pairPrefix k).length := (jI i₀).isLt
        have hval : ((jI i₀).castLE hpref_le).val = (jI i₀).val := rfl
        rw [getElem_eq_of_eq (jI i₀).val hval _ (by omega)]
        simp only [xs]; rw [List.getElem_append_left hlt]
        exact pairPrefix_getElem_odd k i₀.val (by omega)
      exact A.valid xs htS.2 (Finset.mem_filter.mp hmem).2 hne (by
        rw [intervalConflictGraph_adj]; simp only [Fin.getElem_fin, hxsJ]; exact ⟨hne, hov⟩)
    have killI : xs[t.val].Overlaps (pairI (i₀.val + 1)) → iI i₀ ∉ S_pref := fun hov hmem ↦ by
      have hne : t ≠ (iI i₀).castLE hpref_le := fun h ↦ by
        have := congrArg Fin.val h; simp at this; have := (iI i₀).isLt; omega
      have hxsI : xs[((iI i₀).castLE hpref_le).val] = pairI (i₀.val + 1) := by
        have hlt : (iI i₀).val < (pairPrefix k).length := (iI i₀).isLt
        have hval : ((iI i₀).castLE hpref_le).val = (iI i₀).val := rfl
        rw [getElem_eq_of_eq (iI i₀).val hval _ (by omega)]
        simp only [xs]; rw [List.getElem_append_left hlt]
        exact pairPrefix_getElem_even k (i₀.val + 1) (by omega)
      exact A.valid xs htS.2 (Finset.mem_filter.mp hmem).2 hne (by
        rw [intervalConflictGraph_adj]; simp only [Fin.getElem_fin, hxsI]; exact ⟨hne, hov⟩)
    dsimp [wit]
    rcases hsp with ⟨hc_f, hseq⟩ | ⟨hc_t, hseq⟩
    · have hne_mem : (jI i₀ ∈ S₀) ≠ (iI i₀ ∈ S₀) := fun heq ↦ by simp [c, i₀, heq] at hc_f
      by_cases hj : jI i₀ ∈ S₀
      · have hj_diff : jI i₀ ∈ S₀ \ S_pref := Finset.mem_sdiff.mpr
          ⟨hj, killJ (by rw [hxs_t, hseq]; exact gapSingle_overlaps_pairJ i₀.val)⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj_diff))]; exact hj_diff
      · have hi_in : iI i₀ ∈ S₀ := by
          by_contra hi'; exact hne_mem (eq_iff_iff.mpr (iff_of_false hj hi'))
        have hi_diff : iI i₀ ∈ S₀ \ S_pref := Finset.mem_sdiff.mpr
          ⟨hi_in, killI (by rw [hxs_t, hseq]; exact gapSingle_overlaps_pairI_succ i₀.val)⟩
        split_ifs <;> assumption
    · have h_eq_mem : (jI i₀ ∈ S₀) = (iI i₀ ∈ S₀) := by simpa [c, i₀] using hc_t
      have hj_in : jI i₀ ∈ S₀ := by
        by_contra hj'; exact hnotRR ⟨hj', fun hi' ↦ hj' (h_eq_mem ▸ hi')⟩
      have hi_in : iI i₀ ∈ S₀ := h_eq_mem ▸ hj_in
      rcases hseq with hseq | hseq
      · have hj_diff : jI i₀ ∈ S₀ \ S_pref := Finset.mem_sdiff.mpr
          ⟨hj_in, killJ (by rw [hxs_t, hseq]; exact gapLeft_overlaps_pairJ i₀.val)⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj_diff))]; exact hj_diff
      · have hi_diff : iI i₀ ∈ S₀ \ S_pref := Finset.mem_sdiff.mpr
          ⟨hi_in, killI (by rw [hxs_t, hseq]; exact gapRight_overlaps_pairI_succ i₀.val)⟩
        split_ifs <;> assumption
  have hI_nonRR_le : I_nonRR.card ≤ (S₀ \ S_pref).card :=
    Finset.card_le_card_of_injOn wit hwit_mem (fun a _ b _ hab ↦ hwit_inj hab)
  have hsdiff : S_pref.card + (S₀ \ S_pref).card = S₀.card := by
    rw [Finset.card_sdiff_of_subset hS_pref_sub]
    have := Finset.card_le_card hS_pref_sub; omega
  omega

private lemma adv_pair_gap_algebra (A : OnlineRevokingAlg) (k : ℕ) (hk : 1 ≤ k) :
    let S₀ := A.select (pairPrefix k)
    let jI : Fin (k - 1) → Fin (pairPrefix k).length := fun i ↦ idxPrefJ k ⟨i.val, by omega⟩
    let iI : Fin (k - 1) → Fin (pairPrefix k).length := fun i ↦ idxPrefI k ⟨i.val + 1, by omega⟩
    let c : Fin (k - 1) → Bool := fun i ↦ decide ((jI i ∈ S₀) = (iI i ∈ S₀))
    let RR := Finset.univ.filter fun i : Fin (k - 1) ↦ jI i ∉ S₀ ∧ iI i ∉ S₀
    let AA := Finset.univ.filter fun i : Fin (k - 1) ↦ jI i ∈ S₀ ∧ iI i ∈ S₀
    (S₀.card : ℤ) ≤ k ∧
      (S₀.card : ℤ) ≤ (k : ℤ) + 1 + AA.card - RR.card ∧
      2 * (RR.card : ℤ) ≤ 2 * (k : ℤ) - S₀.card ∧
      (pairPrefix k ++ gapSuffix k c).length = 3 * k - 1 + RR.card + AA.card := by
  intro S₀ jI iI c RR AA
  let a : Fin k → ℤ := fun m ↦ if idxPrefI k m ∈ S₀ then 1 else 0
  let b : Fin k → ℤ := fun m ↦ if idxPrefJ k m ∈ S₀ then 1 else 0
  have hS₀_sum : (S₀.card : ℤ) = ∑ m : Fin k, (a m + b m) := by
    let e : Fin k ⊕ Fin k ≃ Fin (pairPrefix k).length :=
      { toFun := Sum.elim (idxPrefI k) (idxPrefJ k)
        invFun := fun t ↦
          have hlt : t.val < 2 * k :=
            calc t.val < (pairPrefix k).length := t.isLt
              _ = 2 * k := pairPrefix_length k
          if t.val % 2 = 0 then Sum.inl ⟨t.val / 2, by omega⟩
          else Sum.inr ⟨t.val / 2, by omega⟩
        left_inv := fun x ↦ by
          rcases x with m | m <;> dsimp only
          · have h0 : (idxPrefI k m).val % 2 = 0 := by simp [idxPrefI]
            rw [Sum.elim_inl, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0))]
            congr 1; apply Fin.ext; simp [idxPrefI]
          · have h1 : (idxPrefJ k m).val % 2 ≠ 0 := by simp [idxPrefJ]
            rw [Sum.elim_inr, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
            congr 1; apply Fin.ext; simp only [idxPrefJ]; omega
        right_inv := fun t ↦ by
          dsimp only
          split_ifs with h <;> apply Fin.ext <;> simp [idxPrefI, idxPrefJ] <;> omega }
    have hcard :
        (S₀.card : ℤ) = ∑ t : Fin (pairPrefix k).length, if t ∈ S₀ then (1 : ℤ) else 0 := by
      have h1 : S₀.card = ∑ t : Fin (pairPrefix k).length, if t ∈ S₀ then 1 else 0 := by
        rw [← Finset.card_filter]; simp
      exact_mod_cast h1
    simp only [a, b, Finset.sum_add_distrib]
    rw [hcard, ← Equiv.sum_comp e, Fintype.sum_sum_type]; rfl
  have hab_le_one : ∀ m : Fin k, a m + b m ≤ 1 := fun m ↦ by
    by_contra hbad
    have hm1 : idxPrefI k m ∈ S₀ := by
      dsimp [a] at hbad
      by_cases h : idxPrefI k m ∈ S₀
      · exact h
      · simp only [h, ↓reduceIte, zero_add] at hbad
        dsimp [b] at hbad; split_ifs at hbad <;> omega
    have hm2 : idxPrefJ k m ∈ S₀ := by
      dsimp [b] at hbad
      by_cases h : idxPrefJ k m ∈ S₀
      · exact h
      · simp only [h, ↓reduceIte, add_zero] at hbad
        dsimp [a] at hbad; split_ifs at hbad; omega
    have hne : idxPrefI k m ≠ idxPrefJ k m := fun h ↦ by
      have := congrArg Fin.val h; simp [idxPrefI, idxPrefJ] at this
    have h1 : (pairPrefix k)[(idxPrefI k m).val] = pairI m.val :=
      pairPrefix_getElem_even k m.val m.isLt
    have h2 : (pairPrefix k)[(idxPrefJ k m).val] = pairJ m.val :=
      pairPrefix_getElem_odd k m.val m.isLt
    exact A.valid (pairPrefix k) hm1 hm2 hne (by
      rw [intervalConflictGraph_adj, Fin.getElem_fin, Fin.getElem_fin, h1, h2]
      exact ⟨hne, pairI_overlaps_pairJ m.val⟩)
  have hk₁_le : (S₀.card : ℤ) ≤ k := by
    rw [hS₀_sum]
    calc ∑ m : Fin k, (a m + b m) ≤ ∑ _m : Fin k, (1 : ℤ) :=
          Finset.sum_le_sum fun m _ ↦ hab_le_one m
      _ = k := by simp
  have hS₀_gap_le : (S₀.card : ℤ) ≤ (k : ℤ) + 1 + AA.card - RR.card := by
    cases k with
    | zero => omega
    | succ n =>
      rw [hS₀_sum, Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hterm : ∀ i : Fin n, b i.castSucc + a i.succ =
          1 + (if jI i ∈ S₀ ∧ iI i ∈ S₀ then (1 : ℤ) else 0) -
            (if jI i ∉ S₀ ∧ iI i ∉ S₀ then (1 : ℤ) else 0) := fun i ↦ by
        dsimp [a, b, jI, iI]
        have hj' : idxPrefJ (n + 1) ⟨i.val, by omega⟩ = idxPrefJ (n + 1) i.castSucc :=
          Fin.ext rfl
        have hi' : idxPrefI (n + 1) ⟨i.val + 1, by omega⟩ = idxPrefI (n + 1) i.succ :=
          Fin.ext rfl
        by_cases hj : idxPrefJ (n + 1) i.castSucc ∈ S₀ <;>
          by_cases hi : idxPrefI (n + 1) i.succ ∈ S₀ <;>
          simp [hj', hi', hj, hi]
      have hgap_sum : ∑ i : Fin n, (b i.castSucc + a i.succ) =
          (n : ℤ) + (AA.card : ℤ) - (RR.card : ℤ) := by
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hAA : (∑ i : Fin n, if jI i ∈ S₀ ∧ iI i ∈ S₀ then (1 : ℤ) else 0) = AA.card := by
          dsimp [AA]; rw [Finset.card_filter]; simp
        have hRR : (∑ i : Fin n, if jI i ∉ S₀ ∧ iI i ∉ S₀ then (1 : ℤ) else 0) = RR.card := by
          dsimp [RR]; rw [Finset.card_filter]; simp
        rw [hAA, hRR]; simp
      have ha0 : a 0 ≤ 1 := by dsimp [a]; split_ifs <;> omega
      have hbn : b (Fin.last n) ≤ 1 := by dsimp [b]; split_ifs <;> omega
      have hsum_eq : ∑ i : Fin n, a i.succ + ∑ i : Fin n, b i.castSucc =
          ∑ i : Fin n, (b i.castSucc + a i.succ) := by rw [Finset.sum_add_distrib]; ring
      push_cast; linarith
  have hkRR_bound : 2 * (RR.card : ℤ) ≤ 2 * (k : ℤ) - S₀.card := by
    cases k with
    | zero => omega
    | succ n =>
      have hterm : ∀ i : Fin n,
          2 * (if jI i ∉ S₀ ∧ iI i ∉ S₀ then (1 : ℤ) else 0) ≤
            (1 - b i.castSucc) + (1 - a i.succ) := fun i ↦ by
        dsimp [a, b, jI, iI]
        by_cases hj : idxPrefJ (n + 1) i.castSucc ∈ S₀ <;>
          by_cases hi : idxPrefI (n + 1) i.succ ∈ S₀ <;>
          simp [show idxPrefJ (n + 1) ⟨i.val, by omega⟩ = idxPrefJ (n + 1) i.castSucc from
            Fin.ext rfl, show idxPrefI (n + 1) ⟨i.val + 1, by omega⟩ =
            idxPrefI (n + 1) i.succ from Fin.ext rfl, hj, hi]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      have hRR_sum : (∑ i : Fin n, 2 * (if jI i ∉ S₀ ∧ iI i ∉ S₀ then (1 : ℤ) else 0)) =
          2 * (RR.card : ℤ) := by
        rw [← Finset.mul_sum]; dsimp [RR]; rw [Finset.card_filter]; simp
      have ha0 : 0 ≤ 1 - a 0 := by dsimp [a]; split_ifs <;> omega
      have hbn : 0 ≤ 1 - b (Fin.last n) := by dsimp [b]; split_ifs <;> omega
      rw [hRR_sum, Finset.sum_add_distrib] at hsum
      have hsum_b : ∑ i : Fin n, (1 - b i.castSucc) ≤ ∑ m : Fin (n + 1), (1 - b m) := by
        rw [Fin.sum_univ_castSucc]; linarith
      have hsum_a : ∑ i : Fin n, (1 - a i.succ) ≤ ∑ m : Fin (n + 1), (1 - a m) := by
        rw [Fin.sum_univ_succ]; linarith
      have htot : ∑ m : Fin (n + 1), (1 - b m) + ∑ m : Fin (n + 1), (1 - a m) =
          2 * ((n + 1 : ℕ) : ℤ) - S₀.card := by
        rw [hS₀_sum, Finset.sum_add_distrib]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.cast_add, Nat.cast_one]; ring
      linarith
  have hxs_len : (pairPrefix k ++ gapSuffix k c).length = 3 * k - 1 + RR.card + AA.card := by
    have hdisj : Disjoint RR AA := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [RR, AA, Finset.mem_filter] at h1 h2; exact h1.2.1 h2.2.1
    have hun : (Finset.univ.filter fun i : Fin (k - 1) ↦ c i = true) = RR ∪ AA := by
      ext i
      simp only [RR, AA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, c,
        decide_eq_true_eq, eq_iff_iff]
      tauto
    rw [List.length_append, pairPrefix_length, gapSuffix_eq_gapSeq, gapSeq_length, hun,
      Finset.card_union_of_disjoint hdisj]
    omega
  exact ⟨hk₁_le, hS₀_gap_le, hkRR_bound, hxs_len⟩

/-- Explicit adversarial witness for any `A : OnlineRevokingAlg` and `k ≥ 1`:
constructs `xs = pairPrefix k ++ gapSuffix k c` with `IsUnitSimpleChainList xs`,
`3 * k - 1 ≤ xs.length`, `8 * (A.select xs).card ≤ 3 * xs.length + 6`, and
`((A.select xs).card : ℝ) ≤ (3 / 4 : ℝ) * ((pathGraph xs.length).indepNum : ℝ) + (3 / 4 : ℝ)`. -/
theorem interval_rev_ub_witness (A : OnlineRevokingAlg) (k : ℕ) (hk : 1 ≤ k) :
    ∃ xs : List RealInterval, IsUnitSimpleChainList xs ∧
      3 * k - 1 ≤ xs.length ∧
      8 * (A.select xs).card ≤ 3 * xs.length + 6 ∧
      ((A.select xs).card : ℝ) ≤
        (3 / 4 : ℝ) * ((pathGraph xs.length).indepNum : ℝ) + (3 / 4 : ℝ) := by
  let S₀ := A.select (pairPrefix k)
  let jI : Fin (k - 1) → Fin (pairPrefix k).length := fun i ↦ idxPrefJ k ⟨i.val, by omega⟩
  let iI : Fin (k - 1) → Fin (pairPrefix k).length := fun i ↦ idxPrefI k ⟨i.val + 1, by omega⟩
  let c : Fin (k - 1) → Bool := fun i ↦ decide ((jI i ∈ S₀) = (iI i ∈ S₀))
  let xs := pairPrefix k ++ gapSuffix k c
  have hxs_eq : xs = chainStream k c 0 := by simp [xs, chainStream_def, tailSuffix_zero]
  have hchain : IsUnitSimpleChainList xs := hxs_eq ▸ isUnitSimpleChainList_chainStream k hk c 0
  have hcard_le := adv_select_card_le A k hk
  obtain ⟨hk₁_le, hS₀_gap_le, hkRR_bound, hxs_len⟩ := adv_pair_gap_algebra A k hk
  dsimp only at hcard_le hk₁_le hS₀_gap_le hkRR_bound hxs_len
  set RR := Finset.univ.filter fun i : Fin (k - 1) ↦ jI i ∉ S₀ ∧ iI i ∉ S₀
  set AA := Finset.univ.filter fun i : Fin (k - 1) ↦ jI i ∈ S₀ ∧ iI i ∈ S₀
  have hxs_len' : xs.length = 3 * k - 1 + RR.card + AA.card := hxs_len
  have hcard_le' : (A.select xs).card ≤ S₀.card + RR.card := hcard_le
  have h8 : 8 * ((A.select xs).card : ℤ) ≤ 3 * (xs.length : ℤ) + 6 := by
    have hS' : ((A.select xs).card : ℤ) ≤ S₀.card + RR.card := by exact_mod_cast hcard_le'
    have hlen' : (xs.length : ℤ) = 3 * (k : ℤ) - 1 + RR.card + AA.card := by omega
    linarith
  have hnat8 : 8 * (A.select xs).card ≤ 3 * xs.length + 6 := by exact_mod_cast h8
  have hlen_ge : 3 * k - 1 ≤ xs.length := by omega
  have hreal : ((A.select xs).card : ℝ) ≤
      (3 / 4 : ℝ) * ((pathGraph xs.length).indepNum : ℝ) + (3 / 4 : ℝ) := by
    rw [pathGraph_indepNum]
    have : 8 * (A.select xs).card ≤ 6 * ((xs.length + 1) / 2) + 6 := by omega
    have hcast : (8 * (A.select xs).card : ℝ) ≤ 6 * (((xs.length + 1) / 2 : ℕ) : ℝ) + 6 := by
      exact_mod_cast this
    linarith
  exact ⟨xs, hchain, hlen_ge, hnat8, hreal⟩

/-- Theorem `thm:interval_rev_ub` (`arxivmain.tex:430-449`): no deterministic online revoking
algorithm can achieve an asymptotic competitive ratio strictly greater than `3 / 4` in the
adversarial model on unit-length simple chains. -/
theorem interval_rev_ub (A : OnlineRevokingAlg) (ρ : ℝ) (hρ : (3 / 4 : ℝ) < ρ) :
    ¬ (∃ b : ℝ, ∀ xs : List RealInterval, IsUnitSimpleChainList xs →
      ((A.select xs).card : ℝ) ≥ ρ * ((pathGraph xs.length).indepNum : ℝ) - b) := by
  rintro ⟨b, hb⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((b + 3 / 4) / (ρ - 3 / 4))
  let k := max k₀ 1
  obtain ⟨xs, hchain, hlen_ge, _, hreal⟩ := interval_rev_ub_witness A k (le_max_right k₀ 1)
  have hlb := hb xs hchain
  have hopt_ge : (k : ℝ) ≤ ((pathGraph xs.length).indepNum : ℝ) := by
    rw [pathGraph_indepNum]
    have hk_nat : k ≤ (xs.length + 1) / 2 := by omega
    exact_mod_cast hk_nat
  have hgap : b + 3 / 4 < (ρ - 3 / 4) * (k : ℝ) := by
    have h1 : (b + 3 / 4) / (ρ - 3 / 4) < (k : ℝ) :=
      lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_left k₀ 1)
    have h2 : b + 3 / 4 < (k : ℝ) * (ρ - 3 / 4) := (div_lt_iff₀ (by linarith)).mp h1
    linarith
  have hprod : (ρ - 3 / 4) * (k : ℝ) ≤ (ρ - 3 / 4) * ((pathGraph xs.length).indepNum : ℝ) := by
    nlinarith
  linarith

end AdversarialUpperBound

end Papers.arxiv_2608_10376
