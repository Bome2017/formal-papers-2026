module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.FerencziMauduit

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.RauzyFlowMatrix
import Papers.arxiv_2603_07816.SturmianFrequencies
import Papers.arxiv_2603_07816.SturmianRenorm
import Papers.arxiv_2603_07816.Tijdeman

/-!
# Ferenczi–Mauduit Characterization and Frequency Dimension of Quasi-Sturmian Words

This module completes the formalization of the Ferenczi–Mauduit characterization of quasi-Sturmian
words (Chapter 2, Section 2, Theorem `th:quasi_Sturmians`) and the Chapter 2, Section 3 exercise on
their letter frequencies in Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor
Complexity: an introduction to Combinatorics on Words* (`arXiv:2603.07816`), proved directly under
standard Lean axioms.

## Main declarations

* Full characterization (`th:quasi_Sturmians`, L1230–1246):
  `quasi_sturmian_iff_ferenczi_mauduit`, `isUniformlyRecurrent_of_quasi_sturmian`.
* Frequency existence, `ℚ`-span dimension `2`, and rational dependence (Ch. 2 §3 Exercise,
  L1291–1293): `hasLetterFreqs_and_freqIrratDim_two_of_quasiSturmian`,
  `not_areRationallyIndependent_letterFreq_of_quasiSturmian`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`):
* Ch. 2 §2, Theorem `th:quasi_Sturmians` (L1230–1246): `quasi_sturmian_iff_ferenczi_mauduit`,
  `isUniformlyRecurrent_of_quasi_sturmian`.
* Ch. 2 §3, Exercise (L1291–1293): `hasLetterFreqs_and_freqIrratDim_two_of_quasiSturmian`,
  `not_areRationallyIndependent_letterFreq_of_quasiSturmian`.

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Length-1 Rauzy Graph Decomposition -/

section ForwardGraph

private def ChainRel {α : Type*} (R : α → α → Prop) (l : List α) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < l.length), R (l[i]'(by omega)) l[i + 1]

private lemma finset_existsUnique_card_two_of_sum_sub_one {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hge : ∀ x ∈ s, 1 ≤ f x) (hsum : ∑ x ∈ s, (f x - 1) = 1) :
    ∃ x ∈ s, f x = 2 ∧ ∀ y ∈ s, y ≠ x → f y = 1 := by
  classical
  have hex : ∃ x ∈ s, f x - 1 ≠ 0 := by
    by_contra! hall
    rw [Finset.sum_eq_zero hall] at hsum
    exact Nat.zero_ne_one hsum
  obtain ⟨x, hx, hx0⟩ := hex
  have hs := hsum
  rw [← Finset.add_sum_erase s (fun y ↦ f y - 1) hx] at hs
  have hx_le := hge x hx
  have hsum0 : ∑ y ∈ s.erase x, (f y - 1) = 0 := by omega
  have hall0 := Finset.sum_eq_zero_iff.mp hsum0
  refine ⟨x, hx, by omega, fun y hy hne ↦ ?_⟩
  have hy0 := hall0 y (Finset.mem_erase.mpr ⟨hne, hy⟩)
  have hy_le := hge y hy
  omega

private lemma exists_nodup_chain_of_reflTransGen {α : Type*}
    {R : α → α → Prop} {u v : α} (h : Relation.ReflTransGen R u v) :
    ∃ l : List α, ∃ hl : l ≠ [], l.Nodup ∧ l.head hl = u ∧ l.getLast hl = v ∧ ChainRel R l := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[v], List.cons_ne_nil v _, List.nodup_singleton v, rfl, rfl, fun _ hi ↦ by simp at hi⟩
  | @head a c h_ac _ ih =>
    obtain ⟨l, hl, hl_nd, hl_hd, hl_gl, hl_ch⟩ := ih
    by_cases ha : a ∈ l
    · obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp ha
      refine ⟨a :: t, List.cons_ne_nil a t, (List.nodup_append.mp hl_nd).2.1, rfl,
        by rwa [List.getLast_append_right (List.cons_ne_nil a t)] at hl_gl, fun i hi ↦ ?_⟩
      have h1 : (a :: t)[i] = (s ++ a :: t)[s.length + i]'(by simp at hi ⊢; omega) := by
        simp only [List.getElem_append_right (Nat.le_add_right s.length i), Nat.add_sub_cancel_left]
      have h2 : (a :: t)[i + 1] = (s ++ a :: t)[s.length + i + 1]'(by simp at hi ⊢; omega) := by
        simp only [List.getElem_append_right (by omega : s.length ≤ s.length + i + 1)]
        congr 1; omega
      rw [h1, h2]; exact hl_ch (s.length + i) (by simp at hi ⊢; omega)
    · refine ⟨a :: l, List.cons_ne_nil a l, List.nodup_cons.mpr ⟨ha, hl_nd⟩, rfl,
        by simpa only [List.getLast_cons hl] using hl_gl, fun i hi ↦ ?_⟩
      rw [List.head_eq_getElem_zero hl] at hl_hd
      cases i with
      | zero => simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hl_hd] using h_ac
      | succ i => exact hl_ch i (by simp only [List.length_cons] at hi; omega)

private lemma quasiSturmian_graph_partition {d : ℕ} {w : ℕ → Fin d}
    (hw_rec : IsRecurrentOneSided w)
    (hw_comp : ∀ n ≥ 1, oneSidedComplexity w n = n + d - 1) :
    ∃ (cR cL x₀ x₁ : Fin d) (lA lB lC : List (Fin d)) (hpart : QuasiSturmianPartition d lA lB lC),
      (∀ x y : Fin d, [x, y] ∈ oneSidedWordFactors w → x = cR → y = x₀ ∨ y = x₁) ∧
      x₀ ≠ x₁ ∧ (∀ x : Fin d, x ≠ cR → ∀ y₁ y₂ : Fin d,
        [x, y₁] ∈ oneSidedWordFactors w → [x, y₂] ∈ oneSidedWordFactors w → y₁ = y₂) ∧
      (∀ y : Fin d, y ≠ cL → ∀ x₁ x₂ : Fin d,
        [x₁, y] ∈ oneSidedWordFactors w → [x₂, y] ∈ oneSidedWordFactors w → x₁ = x₂) ∧
      lC.head hpart.c_ne_nil = cL ∧ lC.getLast hpart.c_ne_nil = cR ∧
      nextBranch lA lC hpart.c_ne_nil = x₀ ∧ nextBranch lB lC hpart.c_ne_nil = x₁ ∧
      ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lC ∧
      ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lA ∧
      ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lB ∧
      (∀ hA : lA ≠ [], [lA.getLast hA, cL] ∈ oneSidedWordFactors w) ∧
      (∀ hB : lB ≠ [], [lB.getLast hB, cL] ∈ oneSidedWordFactors w) ∧
      [cR, x₀] ∈ oneSidedWordFactors w ∧ [cR, x₁] ∈ oneSidedWordFactors w ∧
      (∃ i : ℕ, w i = cL) := by
  classical
  let GAdj (x y : Fin d) : Prop := [x, y] ∈ oneSidedWordFactors w
  have huniv : usedLetters w = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
    rw [ncard_usedLetters_eq_complexity_one, hw_comp 1 le_rfl, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  have h1ex : ∀ x : Fin d, ∃ i : ℕ, w i = x := fun x ↦
    mem_usedLetters_iff.mp (huniv.symm ▸ Set.mem_univ x)
  have h1fac : ∀ x : Fin d, [x] ∈ oneSidedWordFactors w := fun x ↦
    let ⟨i, hi⟩ := h1ex x; ⟨i, by rw [List.length_singleton, infSlice_one, hi]⟩
  have hL1_fin : (oneSidedLanguageOfLength_finite w 1).toFinset =
      Finset.univ.image (fun x : Fin d ↦ [x]) := by
    ext u; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and,
      mem_oneSidedLanguageOfLength_iff, infSlice_one]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨w i, hi⟩, fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := h1ex x; ⟨i, hi ▸ hx⟩⟩
  have hinj_sing : Function.Injective (fun x : Fin d ↦ [x]) := fun _ _ h ↦ (List.cons.inj h).1
  have hsub21 : oneSidedComplexity w 2 - oneSidedComplexity w 1 = 1 := by
    rw [hw_comp 2 (by omega), hw_comp 1 le_rfl]; omega
  have hR_sum : ∑ x : Fin d, ((rightExtensions w [x]).ncard - 1) = 1 := by
    have h := oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one w 1
    rw [hsub21, hL1_fin, Finset.sum_image (fun _ _ _ _ h' ↦ hinj_sing h')] at h; exact h.symm
  have hL_sum : ∑ y : Fin d, ((leftExtensions w [y]).ncard - 1) = 1 := by
    have h := oneSidedComplexity_sub_eq_sum_leftExtensions_sub_one hw_rec 1
    rw [hsub21, hL1_fin, Finset.sum_image (fun _ _ _ _ h' ↦ hinj_sing h')] at h; exact h.symm
  obtain ⟨cR, -, hcR_card, hcR_other⟩ := finset_existsUnique_card_two_of_sum_sub_one Finset.univ
    (fun x ↦ (rightExtensions w [x]).ncard) (fun x _ ↦ Nat.succ_le_of_lt
      ((Set.ncard_pos (Set.toFinite _)).mpr (rightExtensions_nonempty w (h1fac x)))) hR_sum
  obtain ⟨cL, -, hcL_card, hcL_other⟩ := finset_existsUnique_card_two_of_sum_sub_one Finset.univ
    (fun y ↦ (leftExtensions w [y]).ncard) (fun y _ ↦ Nat.succ_le_of_lt ((Set.ncard_pos
      (Set.toFinite _)).mpr (leftExtensions_nonempty_of_recurrent hw_rec (h1fac y)))) hL_sum
  obtain ⟨x₀, x₁, hx₀₁, hcR_set⟩ := Set.ncard_eq_two.mp hcR_card
  have h_cR_adj₀ : GAdj cR x₀ :=
    mem_rightExtensions_iff.mp (by rw [hcR_set]; exact Set.mem_insert _ _)
  have h_cR_adj₁ : GAdj cR x₁ :=
    mem_rightExtensions_iff.mp (by rw [hcR_set]; exact Set.mem_insert_of_mem _ rfl)
  have hcR_only : ∀ y : Fin d, GAdj cR y → y = x₀ ∨ y = x₁ := fun y hy ↦ by
    have hy' : y ∈ rightExtensions w [cR] := mem_rightExtensions_iff.mpr hy
    rw [hcR_set] at hy'; exact hy'
  have hR_uniq : ∀ x ≠ cR, ∀ y₁ y₂ : Fin d, GAdj x y₁ → GAdj x y₂ → y₁ = y₂ :=
    fun x hx y₁ y₂ h1 h2 ↦
    let ⟨_, hy⟩ := Set.ncard_eq_one.mp (hcR_other x (Finset.mem_univ x) hx)
    have hy₁ : y₁ ∈ rightExtensions w [x] := mem_rightExtensions_iff.mpr h1
    have hy₂ : y₂ ∈ rightExtensions w [x] := mem_rightExtensions_iff.mpr h2
    (by rw [hy, Set.mem_singleton_iff] at hy₁ hy₂; exact hy₁.trans hy₂.symm)
  have hL_uniq : ∀ y ≠ cL, ∀ x₁ x₂ : Fin d, GAdj x₁ y → GAdj x₂ y → x₁ = x₂ :=
    fun y hy x₁ x₂ h1 h2 ↦
    let ⟨_, hx⟩ := Set.ncard_eq_one.mp (hcL_other y (Finset.mem_univ y) hy)
    have hx₁ : x₁ ∈ leftExtensions w [y] := mem_leftExtensions_iff.mpr h1
    have hx₂ : x₂ ∈ leftExtensions w [y] := mem_leftExtensions_iff.mpr h2
    (by rw [hx, Set.mem_singleton_iff] at hx₁ hx₂; exact hx₁.trans hx₂.symm)
  have hreach : ∀ u v : Fin d, Relation.ReflTransGen GAdj u v := by
    have hsc := (forall_isStronglyConnected_rauzyDigraph_iff_isRecurrent w).mpr hw_rec 1
    have hadj_imp : ∀ {u' v' : oneSidedLanguageOfLength w 1},
        (rauzyDigraph w 1).Adj u' v' → ∀ a b : Fin d, u'.1 = [a] → v'.1 = [b] → GAdj a b := by
      intro u' v' hadj a b ha hb
      rcases (rauzyDigraph_adj w 1 u' v').mp hadj with ⟨e, ⟨i, rfl⟩, h1, h2⟩
      rw [infSlice_two] at h1 h2; have h1' := h1.trans ha; have h2' := h2.trans hb
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons.injEq, and_true] at h1' h2'
      exact ⟨i, by rw [List.length_cons, List.length_singleton, infSlice_two, h1', h2']⟩
    have hlft : ∀ (p q : oneSidedLanguageOfLength w 1),
        Relation.ReflTransGen (rauzyDigraph w 1).Adj p q →
        ∀ a b : Fin d, p.1 = [a] → q.1 = [b] → Relation.ReflTransGen GAdj a b := fun p q hpq ↦ by
      induction hpq with
      | refl => intro a b ha hb; rw [(List.cons.inj (ha.symm.trans hb)).1]
      | @tail m q _ hmq ih =>
        intro a b ha hb; obtain ⟨k, hk⟩ := m.2
        have hm1 : m.1 = [w k] := by
          have := length_eq_of_mem_oneSidedLanguageOfLength m.2; rw [← hk, infSlice_one]
        exact (ih a (w k) ha hm1).tail (hadj_imp hmq (w k) b hm1 hb)
    intro u v
    have huL : [u] ∈ oneSidedLanguageOfLength w 1 :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨h1fac u, rfl⟩
    have hvL : [v] ∈ oneSidedLanguageOfLength w 1 :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨h1fac v, rfl⟩
    exact hlft ⟨[u], huL⟩ ⟨[v], hvL⟩ (hsc ⟨[u], huL⟩ ⟨[v], hvL⟩) u v rfl rfl
  obtain ⟨lC, hlC_ne, hlC_nd, hlC_hd, hlC_gl, hlC_ch⟩ :=
    exists_nodup_chain_of_reflTransGen (hreach cL cR)
  have hbuild : ∀ (x : Fin d), GAdj cR x → ∃ l : List (Fin d),
      l.Nodup ∧ cL ∉ l ∧ l.Disjoint lC ∧ ChainRel GAdj l ∧ nextBranch l lC hlC_ne = x ∧
      ((l = [] ∧ x = cL) ∨
        (∃ h : l ≠ [], l[0]'(List.length_pos_iff.mpr h) = x ∧ GAdj (l.getLast h) cL)) := by
    intro x hx_adj
    by_cases hxc : x = cL
    · exact ⟨[], List.nodup_nil, List.not_mem_nil, List.disjoint_nil_left lC,
        fun _ hi ↦ by simp at hi, nextBranch_of_nil hlC_ne rfl ▸ hlC_hd.trans hxc.symm,
        Or.inl ⟨rfl, hxc⟩⟩
    · obtain ⟨p, hp_ne, hp_nd, hp_hd, hp_gl, hp_ch⟩ :=
        exists_nodup_chain_of_reflTransGen (hreach x cL)
      have hp_len2 : 2 ≤ p.length := by
        by_contra hlt; have hp_len : p.length = 1 := by have := List.length_pos_iff.mpr hp_ne; omega
        have hx0 := hp_hd; have hx1 := hp_gl; rw [List.head_eq_getElem_zero hp_ne] at hx0
        simp only [List.getLast_eq_getElem hp_ne, show p.length - 1 = 0 by omega] at hx1
        exact hxc (hx0.symm.trans hx1)
      let l := p.dropLast
      have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by simp [l]; omega)
      have hl_nd : l.Nodup := hp_nd.sublist (List.dropLast_sublist p)
      have hl_cL : cL ∉ l := fun hc ↦ by
        obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hc
        have hip : i < p.length - 1 := by simpa [l] using hi
        have hpi : p[i]'(by omega) = cL := by rwa [← List.getElem_dropLast (by omega)]
        rw [List.getLast_eq_getElem hp_ne] at hp_gl
        have := (hp_nd.getElem_inj_iff).mp (hpi.trans hp_gl.symm); omega
      have hl_ch : ChainRel GAdj l := fun i hi ↦ by
        dsimp only [l] at hi ⊢; simp only [List.getElem_dropLast]
        exact hp_ch i (by rw [List.length_dropLast] at hi; omega)
      have hl_0 : l[0]'(List.length_pos_iff.mpr hl_ne) = x := by
        rw [List.getElem_dropLast (by simp [l] at *; omega),
          ← List.head_eq_getElem_zero hp_ne, hp_hd]
      have hl_last : GAdj (l.getLast hl_ne) cL := by
        rw [List.getLast_eq_getElem hl_ne, List.getElem_dropLast (by simp [l]; omega), ← hp_gl,
          List.getLast_eq_getElem hp_ne]
        simpa [l, show p.length - 1 - 1 + 1 = p.length - 1 by omega] using
          hp_ch (p.length - 1 - 1) (by omega)
      have hl_disj : ∀ i (hi : i < l.length), l[i]'hi ∉ lC := fun i ↦ by
        have hnot : ∀ y : Fin d, y ≠ cL → y ∈ lC →
            (∃ z, GAdj z y ∧ z ∉ lC) → False := fun y hy hmem ⟨z, hz, hz_not⟩ ↦ by
          obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hmem
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · rw [← List.head_eq_getElem_zero hlC_ne, hlC_hd] at hjx; exact hy hjx.symm
          · have hprev : GAdj lC[j - 1] y := by
              simpa only [Nat.sub_add_cancel hj_pos, hjx] using hlC_ch (j - 1) (by omega)
            exact hz_not (hL_uniq y hy _ _ hprev hz ▸ List.getElem_mem (by omega))
        induction i with
        | zero =>
          intro hi hmem; rw [hl_0] at hmem
          exact hnot x hxc hmem ⟨cR, hx_adj, fun _ ↦ by
            obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hmem
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · rw [← List.head_eq_getElem_zero hlC_ne, hlC_hd] at hjx; exact hxc hjx.symm
            · have hp1 := hL_uniq x hxc _ _ (by
                simpa only [Nat.sub_add_cancel hj_pos, hjx] using
                  hlC_ch (j - 1) (by omega)) hx_adj
              rw [← hlC_gl, List.getLast_eq_getElem hlC_ne] at hp1
              have := (hlC_nd.getElem_inj_iff).mp hp1; omega⟩
        | succ i ih =>
          intro hi hmem
          exact hnot _ (fun h ↦ hl_cL (h ▸ List.getElem_mem hi)) hmem
            ⟨_, hl_ch i (by omega), ih (by omega)⟩
      refine ⟨l, hl_nd, hl_cL, fun z hz ↦
        let ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hz; hi_eq ▸ hl_disj i hi, hl_ch, ?_,
        Or.inr ⟨hl_ne, hl_0, hl_last⟩⟩
      rw [nextBranch_of_ne hlC_ne hl_ne, List.head_eq_getElem_zero, hl_0]
  obtain ⟨lA, hlA_nd, hlA_cL, hlA_C, hlA_ch, hlA_nxt, hlA_ep⟩ := hbuild x₀ h_cR_adj₀
  obtain ⟨lB, hlB_nd, hlB_cL, hlB_C, hlB_ch, hlB_nxt, hlB_ep⟩ := hbuild x₁ h_cR_adj₁
  have hAB_disj : lA.Disjoint lB := by
    by_cases hA : lA = []
    · subst hA; exact List.disjoint_nil_left lB
    · by_cases hB : lB = []
      · subst hB; exact List.disjoint_nil_right lA
      · obtain ⟨_, hlA_0, _⟩ := hlA_ep.resolve_left (fun h ↦ hA h.1)
        obtain ⟨_, hlB_0, _⟩ := hlB_ep.resolve_left (fun h ↦ hB h.1)
        have hcR_mem : cR ∈ lC := hlC_gl ▸ List.getLast_mem hlC_ne
        have hdisj : ∀ i (hi : i < lA.length), lA[i]'hi ∉ lB := fun i ↦ by
          induction i with
          | zero =>
            intro hi hmem; rw [hlA_0] at hmem
            obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hmem
            cases j with
            | zero => exact hx₀₁ (hjx.symm.trans hlB_0)
            | succ j =>
              have hadj := hlB_ch j hj; rw [hjx] at hadj
              have hx0c : x₀ ≠ cL := fun h ↦ hlA_cL (h ▸ hlA_0 ▸ List.getElem_mem _)
              exact hlB_C (hL_uniq x₀ hx0c _ _ hadj h_cR_adj₀ ▸ List.getElem_mem (by omega))
                hcR_mem
          | succ i ih =>
            intro hi hmem
            have hne_cL : lA[i + 1]'hi ≠ cL := fun h ↦ hlA_cL (h ▸ List.getElem_mem hi)
            obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hmem
            cases j with
            | zero =>
              rw [hlB_0] at hjx; have hadj := hlA_ch i hi; rw [← hjx] at hadj
              have hx1c : x₁ ≠ cL := fun h ↦ hlB_cL (h ▸ hlB_0 ▸ List.getElem_mem _)
              exact hlA_C (hL_uniq x₁ hx1c _ _ hadj h_cR_adj₁ ▸ List.getElem_mem (by omega))
                hcR_mem
            | succ j =>
              have hadj := hlB_ch j hj; rw [hjx] at hadj
              exact ih (by omega)
                (hL_uniq _ hne_cL _ _ hadj (hlA_ch i hi) ▸ List.getElem_mem (by omega))
        exact fun z hz ↦ let ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hz; hi_eq ▸ hdisj i hi
  have hnodup_all : (lA ++ lB ++ lC).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    exact ⟨⟨hlA_nd, hlB_nd, fun a ha b hb ↦ by rintro rfl; exact hAB_disj ha hb⟩, hlC_nd,
      fun a ha b hb ↦ by rintro rfl; simp only [List.mem_append] at ha
                         exact ha.elim (fun h ↦ hlA_C h hb) (fun h ↦ hlB_C h hb)⟩
  have hmem_all : ∀ z : Fin d, z ∈ lA ++ lB ++ lC := by
    have hcR_mem : cR ∈ lA ++ lB ++ lC :=
      List.mem_append_right _ (hlC_gl ▸ List.getLast_mem hlC_ne)
    have hstep_mem : ∀ u, u ∈ lA ++ lB ++ lC → ∀ y : Fin d, GAdj u y → y ∈ lA ++ lB ++ lC := by
      intro u hu y huy
      by_cases hu_cR : u = cR
      · subst hu_cR; simp only [List.mem_append]
        rcases hcR_only y huy with rfl | rfl
        · rcases hlA_ep with ⟨rfl, rfl⟩ | ⟨hA, h0, -⟩
          · exact Or.inr (hlC_hd ▸ List.head_mem hlC_ne)
          · exact Or.inl (Or.inl (h0 ▸ List.getElem_mem (List.length_pos_iff.mpr hA)))
        · rcases hlB_ep with ⟨rfl, rfl⟩ | ⟨hB, h0, -⟩
          · exact Or.inr (hlC_hd ▸ List.head_mem hlC_ne)
          · exact Or.inl (Or.inr (h0 ▸ List.getElem_mem (List.length_pos_iff.mpr hB)))
      · have hstep_br : ∀ {l : List (Fin d)}, (∀ z ∈ l, z ∈ lA ++ lB ++ lC) → ChainRel GAdj l →
            (∀ h : l ≠ [], GAdj (l.getLast h) cL) → u ∈ l → y ∈ lA ++ lB ++ lC := by
          intro l hlS hch hgl hu_l; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_l
          by_cases hi1 : i + 1 < l.length
          · rw [hR_uniq _ hu_cR _ _ huy (hch i hi1)]; exact hlS _ (List.getElem_mem hi1)
          · have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hu_last : l[i] = l.getLast hl_ne := by
              rw [List.getLast_eq_getElem hl_ne]; congr 1; omega
            rw [hR_uniq _ hu_cR _ _ huy (hu_last ▸ hgl hl_ne)]
            exact List.mem_append_right _ (hlC_hd ▸ List.head_mem hlC_ne)
        simp only [List.mem_append] at hu
        rcases hu with (huA | huB) | huC
        · exact hstep_br (fun z hz ↦ List.mem_append_left _ (List.mem_append_left _ hz)) hlA_ch
            (fun hA ↦ (hlA_ep.resolve_left (fun h ↦ hA h.1)).2.2) huA
        · exact hstep_br (fun z hz ↦ List.mem_append_left _ (List.mem_append_right _ hz)) hlB_ch
            (fun hB ↦ (hlB_ep.resolve_left (fun h ↦ hB h.1)).2.2) huB
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huC
          have hi1 : i + 1 < lC.length := by
            by_contra hge
            exact hu_cR (by rw [← hlC_gl, List.getLast_eq_getElem hlC_ne]; congr 1; omega)
          rw [hR_uniq _ hu_cR _ _ huy (hlC_ch i hi1)]
          exact List.mem_append_right _ (List.getElem_mem hi1)
    exact fun z ↦ (hreach cR z).rec hcR_mem (fun _ hxy ih ↦ hstep_mem _ ih _ hxy)
  have hAB_ne : lA ≠ [] ∨ lB ≠ [] := by
    by_contra hboth; push Not at hboth
    exact hx₀₁ ((hlA_ep.resolve_right (fun ⟨hA, _⟩ ↦ hA hboth.1)).2.trans
      (hlB_ep.resolve_right (fun ⟨hB, _⟩ ↦ hB hboth.2)).2.symm)
  exact ⟨cR, cL, x₀, x₁, lA, lB, lC, quasiSturmianPartition_iff.mpr
      ⟨hnodup_all, hmem_all, hlC_ne, hAB_ne⟩,
    fun x y hxy hx ↦ hcR_only y (hx ▸ hxy), hx₀₁, hR_uniq, hL_uniq, hlC_hd, hlC_gl, hlA_nxt,
    hlB_nxt, hlC_ch, hlA_ch, hlB_ch, fun hA ↦ (hlA_ep.resolve_left (fun h ↦ hA h.1)).2.2,
    fun hB ↦ (hlB_ep.resolve_left (fun h ↦ hB h.1)).2.2, h_cR_adj₀, h_cR_adj₁, h1ex cL⟩

end ForwardGraph

/-! ### 2. Forward Parsing, Backward Prefix Reconstruction, and `th:quasi_Sturmians` -/

section ForwardParsingAndMain

private def consWord {α : Type*} (a : α) (u : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => u n

@[simp] private lemma consWord_zero {α : Type*} (a : α) (u : ℕ → α) : consWord a u 0 = a := rfl

@[simp] private lemma consWord_succ {α : Type*} (a : α) (u : ℕ → α) (n : ℕ) :
    consWord a u (n + 1) = u n := rfl

private lemma shiftWord_one_consWord {α : Type*} (a : α) (u : ℕ → α) :
    shiftWord 1 (consWord a u) = u := by
  funext n; simp

private lemma substInf_shiftWord {α β : Type*} (τ : α → List β) (hτ : ∀ a, τ a ≠ [])
    (d : ℕ) (z : ℕ → α) :
    substInf τ hτ (shiftWord d z) = shiftWord (substPrefixLen τ z d) (substInf τ hτ z) := by
  funext n; rw [shiftWord_apply]
  have hsplit : substList τ (prefixWord z (d + (n + 1))) =
      substList τ (prefixWord z d) ++ substList τ (prefixWord (shiftWord d z) (n + 1)) := by
    rw [prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def, substList_append,
      prefixWord_def (shiftWord d z), infSlice_shiftWord, Nat.zero_add]
  have hlen1 : n < (substList τ (prefixWord (shiftWord d z) (n + 1))).length := by
    have := le_substPrefixLen_of_nonempty hτ (shiftWord d z) (n + 1)
    rw [substPrefixLen_def] at this; omega
  have hlen2 : n + substPrefixLen τ z d < (substList τ (prefixWord z (d + (n + 1)))).length := by
    rw [hsplit, List.length_append, ← substPrefixLen_def]; omega
  rw [substInf_eq_getElem hτ _ hlen1, substInf_eq_getElem hτ _ hlen2]
  simp only [hsplit, List.getElem_append_right (by rw [← substPrefixLen_def]; omega :
    (substList τ (prefixWord z d)).length ≤ n + substPrefixLen τ z d),
    ← substPrefixLen_def, Nat.add_sub_cancel]

private lemma chainRel_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h1 : ChainRel R l₁) (h2 : ChainRel R l₂)
    (hlink : ∀ (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []),
      R (l₁.getLast hl₁) (l₂[0]'(List.length_pos_iff.mpr hl₂))) :
    ChainRel R (l₁ ++ l₂) := fun i hi ↦ by
  rw [List.length_append] at hi
  by_cases hi1 : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
    exact h1 i hi1
  · by_cases hi0 : i < l₁.length
    · have hl₁ : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl₂ : l₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hi_sub : i + 1 - l₁.length = 0 := by omega
      have hi_last : l₁.length - 1 = i := by omega
      rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
      simpa only [hi_sub, List.getLast_eq_getElem hl₁, hi_last] using hlink hl₁ hl₂
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa only [show i + 1 - l₁.length = (i - l₁.length) + 1 by omega] using
        h2 (i - l₁.length) (by omega)

private lemma infSlice_two_mem_factors {α : Type*} (w : ℕ → α) (p : ℕ) :
    [w p, w (p + 1)] ∈ oneSidedWordFactors w :=
  ⟨p, by rw [List.length_cons, List.length_singleton, infSlice_two]⟩

private lemma parse_block_at {d : ℕ} {w : ℕ → Fin d} {cR cL x₀ x₁ : Fin d}
    {lA lB lC : List (Fin d)} (hpart : QuasiSturmianPartition d lA lB lC)
    (hcR_only : ∀ x y : Fin d, [x, y] ∈ oneSidedWordFactors w → x = cR → y = x₀ ∨ y = x₁)
    (hR_uniq : ∀ x : Fin d, x ≠ cR → ∀ y₁ y₂ : Fin d,
      [x, y₁] ∈ oneSidedWordFactors w → [x, y₂] ∈ oneSidedWordFactors w → y₁ = y₂)
    (hlC_hd : lC.head hpart.c_ne_nil = cL) (hlC_gl : lC.getLast hpart.c_ne_nil = cR)
    (hlA_nxt : nextBranch lA lC hpart.c_ne_nil = x₀)
    (hlB_nxt : nextBranch lB lC hpart.c_ne_nil = x₁)
    (hlC_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lC)
    (hlA_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lA)
    (hlB_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lB)
    (hlA_last : ∀ hA : lA ≠ [], [lA.getLast hA, cL] ∈ oneSidedWordFactors w)
    (hlB_last : ∀ hB : lB ≠ [], [lB.getLast hB, cL] ∈ oneSidedWordFactors w)
    {p : ℕ} (hp : w p = cL) :
    let a : Fin 2 := if w (p + lC.length) = x₀ then 0 else 1
    infSlice w p (quasiSturmianSubst lA lB lC a).length = quasiSturmianSubst lA lB lC a ∧
      w (p + (quasiSturmianSubst lA lB lC a).length) = cL := by
  classical
  obtain ⟨-, -, hnC, -, hAC, hBC⟩ := partition_nodup_and_disjoint hpart
  have hC_pos : 0 < lC.length := List.length_pos_iff.mpr hpart.c_ne_nil
  have hC_match : ∀ j (hj : j < lC.length), w (p + j) = lC[j]'hj := fun j ↦ by
    induction j with
    | zero =>
      intro _
      rw [Nat.add_zero, ← List.head_eq_getElem_zero hpart.c_ne_nil, hlC_hd]
      exact hp
    | succ j ih =>
      intro hj
      have hj0 := ih (by omega)
      have hj_ne_cR : lC[j]'(by omega) ≠ cR := fun heq ↦ by
        rw [← hlC_gl, List.getLast_eq_getElem hpart.c_ne_nil] at heq
        have := (hnC.getElem_inj_iff).mp heq; omega
      rw [← hj0] at hj_ne_cR
      have hnext := hR_uniq _ hj_ne_cR _ _ (infSlice_two_mem_factors w (p + j))
        (hj0 ▸ hlC_ch j hj)
      simpa only [Nat.add_assoc] using hnext
  have h_cR : w (p + (lC.length - 1)) = cR := by
    rw [hC_match (lC.length - 1) (by omega), ← List.getLast_eq_getElem hpart.c_ne_nil, hlC_gl]
  have hx_or : w (p + lC.length) = x₀ ∨ w (p + lC.length) = x₁ := by
    refine hcR_only cR (w (p + lC.length)) ?_ rfl
    rw [← h_cR, show p + lC.length = p + (lC.length - 1) + 1 by omega]
    exact infSlice_two_mem_factors w (p + (lC.length - 1))
  have hbranch : ∀ (l : List (Fin d)), l.Disjoint lC → nextBranch l lC hpart.c_ne_nil =
      w (p + lC.length) → ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) l →
      (∀ hl : l ≠ [], [l.getLast hl, cL] ∈ oneSidedWordFactors w) →
      infSlice w p (lC ++ l).length = lC ++ l ∧ w (p + (lC ++ l).length) = cL := by
    intro l hdisj hnxt hch hlast
    by_cases hl : l = []
    · subst hl
      have hx_cL : w (p + lC.length) = cL := by
        rw [← hnxt, nextBranch_of_nil hpart.c_ne_nil rfl, hlC_hd]
      refine ⟨List.ext_getElem (by simp) fun j hj _ ↦ ?_, by simpa using hx_cL⟩
      rw [length_infSlice, List.length_append, List.length_nil, add_zero] at hj
      simpa only [getElem_infSlice, List.append_nil] using hC_match j hj
    · have hl_pos : 0 < l.length := List.length_pos_iff.mpr hl
      have hcR_mem : cR ∈ lC := hlC_gl ▸ List.getLast_mem hpart.c_ne_nil
      have hl_match : ∀ j (hj : j < l.length), w (p + lC.length + j) = l[j]'hj := fun j ↦ by
        induction j with
        | zero =>
          intro _
          rw [Nat.add_zero, ← hnxt, nextBranch_of_ne hpart.c_ne_nil hl, List.head_eq_getElem_zero]
        | succ j ih =>
          intro hj
          have hj0 := ih (by omega)
          have hj_ne_cR : l[j]'(by omega) ≠ cR := fun heq ↦ hdisj (heq ▸ List.getElem_mem _) hcR_mem
          rw [← hj0] at hj_ne_cR
          have hnext := hR_uniq _ hj_ne_cR _ _ (infSlice_two_mem_factors w (p + lC.length + j))
            (hj0 ▸ hch j hj)
          simpa only [Nat.add_assoc] using hnext
      have hlast_eq : w (p + lC.length + (l.length - 1)) = l.getLast hl := by
        rw [hl_match (l.length - 1) (by omega), List.getLast_eq_getElem hl]
      have hlast_ne_cR : l.getLast hl ≠ cR := fun heq ↦ hdisj (heq ▸ List.getLast_mem hl) hcR_mem
      have hcL_end : w (p + (lC ++ l).length) = cL := by
        rw [List.length_append]
        have hstep := hR_uniq _ (hlast_eq ▸ hlast_ne_cR) _ _
          (infSlice_two_mem_factors w (p + lC.length + (l.length - 1))) (hlast_eq ▸ hlast hl)
        simpa only [show p + lC.length + (l.length - 1) + 1 = p + (lC.length + l.length) by omega]
          using hstep
      refine ⟨List.ext_getElem (by simp) fun j hj _ ↦ ?_, hcL_end⟩
      rw [length_infSlice, List.length_append] at hj
      rw [getElem_infSlice]
      rcases lt_or_ge j lC.length with hjC | hjC
      · rw [List.getElem_append_left hjC]; exact hC_match j hjC
      · rw [List.getElem_append_right hjC, show p + j = p + lC.length + (j - lC.length) by omega]
        exact hl_match (j - lC.length) (by omega)
  dsimp only
  split_ifs with hx
  · rw [quasiSturmianSubst_zero]
    exact hbranch lA hAC (hlA_nxt.trans hx.symm) hlA_ch hlA_last
  · rw [quasiSturmianSubst_one]
    exact hbranch lB hBC (hlB_nxt.trans (hx_or.resolve_left hx).symm) hlB_ch hlB_last

private lemma forward_parse_from_cL {d : ℕ} {w : ℕ → Fin d} {cR cL x₀ x₁ : Fin d}
    {lA lB lC : List (Fin d)} (hpart : QuasiSturmianPartition d lA lB lC)
    (hcR_only : ∀ x y : Fin d, [x, y] ∈ oneSidedWordFactors w → x = cR → y = x₀ ∨ y = x₁)
    (hR_uniq : ∀ x : Fin d, x ≠ cR → ∀ y₁ y₂ : Fin d,
      [x, y₁] ∈ oneSidedWordFactors w → [x, y₂] ∈ oneSidedWordFactors w → y₁ = y₂)
    (hlC_hd : lC.head hpart.c_ne_nil = cL) (hlC_gl : lC.getLast hpart.c_ne_nil = cR)
    (hlA_nxt : nextBranch lA lC hpart.c_ne_nil = x₀)
    (hlB_nxt : nextBranch lB lC hpart.c_ne_nil = x₁)
    (hlC_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lC)
    (hlA_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lA)
    (hlB_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lB)
    (hlA_last : ∀ hA : lA ≠ [], [lA.getLast hA, cL] ∈ oneSidedWordFactors w)
    (hlB_last : ∀ hB : lB ≠ [], [lB.getLast hB, cL] ∈ oneSidedWordFactors w)
    {m_w : ℕ} (hm_w : w m_w = cL) :
    ∃ w₀' : ℕ → Fin 2,
      shiftWord m_w w = substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀' := by
  classical
  let σ := quasiSturmianSubst lA lB lC
  let pos : ℕ → ℕ := Nat.rec m_w fun _ p ↦ p + (σ (if w (p + lC.length) = x₀ then 0 else 1)).length
  let w₀' : ℕ → Fin 2 := fun k ↦ if w (pos k + lC.length) = x₀ then 0 else 1
  have hpos_zero : pos 0 = m_w := rfl
  have hpos_succ : ∀ k, pos (k + 1) = pos k + (σ (w₀' k)).length := fun _ ↦ rfl
  have hstep : ∀ k, w (pos k) = cL ∧ infSlice w (pos k) (σ (w₀' k)).length = σ (w₀' k) := by
    intro k
    induction k with
    | zero =>
      exact ⟨hm_w, (parse_block_at hpart hcR_only hR_uniq hlC_hd hlC_gl hlA_nxt hlB_nxt hlC_ch
        hlA_ch hlB_ch hlA_last hlB_last hm_w).1⟩
    | succ k ih =>
      have hk := (parse_block_at hpart hcR_only hR_uniq hlC_hd hlC_gl hlA_nxt hlB_nxt hlC_ch
        hlA_ch hlB_ch hlA_last hlB_last ih.1).2
      rw [← hpos_succ k] at hk
      exact ⟨hk, (parse_block_at hpart hcR_only hR_uniq hlC_hd hlC_gl hlA_nxt hlB_nxt hlC_ch
        hlA_ch hlB_ch hlA_last hlB_last hk).1⟩
  have hpos_eq : ∀ k, pos k = m_w + substPrefixLen σ w₀' k := fun k ↦ by
    induction k with
    | zero => simp [hpos_zero]
    | succ k ih => rw [hpos_succ, ih, substPrefixLen_succ]; omega
  have hpref : ∀ k, infSlice w m_w (substPrefixLen σ w₀' k) = substList σ (prefixWord w₀' k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [substPrefixLen_succ, infSlice_add, ih, prefixWord_succ, substList_append,
        substList_singleton, ← hpos_eq k]
      congr 1; exact (hstep k).2
  refine ⟨w₀', funext fun n ↦ ?_⟩
  have hlen : n < (substList σ (prefixWord w₀' (n + 1))).length := by
    have := le_substPrefixLen_of_nonempty hpart.subst_ne_nil w₀' (n + 1)
    rw [substPrefixLen_def] at this; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) this
  rw [shiftWord_apply, substInf_eq_getElem hpart.subst_ne_nil w₀' hlen]
  have hget := congrArg (·[n]?) (hpref (n + 1))
  rw [List.getElem?_eq_getElem (by rw [length_infSlice, substPrefixLen_def]; exact hlen),
    List.getElem?_eq_getElem hlen, getElem_infSlice, Option.some.injEq] at hget
  simpa only [Nat.add_comm m_w n] using hget

private lemma isSturmian_of_quasiSturmian_forward {d : ℕ} (hd : 3 ≤ d) {w : ℕ → Fin d}
    {lA lB lC : List (Fin d)} (hw_rec : IsRecurrentOneSided w)
    (hw_comp : ∀ n ≥ 1, oneSidedComplexity w n = n + d - 1)
    (hpart : QuasiSturmianPartition d lA lB lC) {m_w : ℕ} {w₀' : ℕ → Fin 2}
    (hw_eq : shiftWord m_w w =
      substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀') :
    IsSturmian w₀' := by
  let σ := quasiSturmianSubst lA lB lC; let hσ := hpart.subst_ne_nil
  let w' := shiftWord m_w w
  have hw'_comp : ∀ n ≥ 1, oneSidedComplexity w' n = n + d - 1 := fun n hn ↦ by
    rw [oneSidedComplexity_shiftWord_eq_of_recurrent hw_rec m_w n]; exact hw_comp n hn
  have hw'_not_ep : ¬ IsEventuallyPeriodicOneSided w₀' := by
    rintro ⟨p, hp, N, hN⟩
    let z := shiftWord N w₀'
    have hz_per : shiftWord p z = z := funext fun i ↦ by
      simp only [z, shiftWord_apply, show i + p + N = (i + N) + p by omega]
      exact hN (i + N) (by omega)
    let P := substPrefixLen σ z p
    have hP_pos : 0 < P := hp.trans_le (le_substPrefixLen_of_nonempty hσ z p)
    have hw'_per : ∀ t ≥ substPrefixLen σ w₀' N, w' (t + P) = w' t := fun t ht ↦ by
      have hshift : shiftWord P (substInf σ hσ z) = substInf σ hσ z := by
        rw [← substInf_shiftWord σ hσ p z, hz_per]
      have hz_eq := congrFun hshift (t - substPrefixLen σ w₀' N)
      have hwz : substInf σ hσ z = shiftWord (substPrefixLen σ w₀' N) w' := by
        dsimp only [w']; rw [hw_eq, substInf_shiftWord]
      rw [hwz, shiftWord_apply, shiftWord_apply, shiftWord_apply] at hz_eq
      simpa only [show t - substPrefixLen σ w₀' N + P + substPrefixLen σ w₀' N = t + P by omega,
        show t - substPrefixLen σ w₀' N + substPrefixLen σ w₀' N = t by omega] using hz_eq
    have hbd := oneSidedComplexity_le_of_eventuallyPeriodic hP_pos hw'_per
      (substPrefixLen σ w₀' N + P + 1)
    have hco := hw'_comp (substPrefixLen σ w₀' N + P + 1) (by omega)
    omega
  have hge := complexity_ge_succ_of_not_eventuallyPeriodic hw'_not_ep
  have hsub_rs : ∀ k : ℕ,
      {v ∈ oneSidedLanguageOfLength w₀' k | IsRightSpecial w₀' v}.Subsingleton :=
    fun k v₁ hv₁ v₂ hv₂ ↦ by
    have hv₁_len : v₁.length = k := length_eq_of_mem_oneSidedLanguageOfLength hv₁.1
    have hv₂_len : v₂.length = k := length_eq_of_mem_oneSidedLanguageOfLength hv₂.1
    have hT₁ := substList_quasi_isRightSpecial hpart hv₁.2
    have hT₂ := substList_quasi_isRightSpecial hpart hv₂.2
    rw [← hw_eq] at hT₁ hT₂
    let T₁ := substList σ v₁ ++ lC; let T₂ := substList σ v₂ ++ lC
    let n := min T₁.length T₂.length
    have hC_pos : 0 < lC.length := List.length_pos_iff.mpr hpart.c_ne_nil
    have hn_pos : 1 ≤ n := by simp only [n, T₁, T₂, List.length_append]; omega
    let u₁ := T₁.drop (T₁.length - n); let u₂ := T₂.drop (T₂.length - n)
    have h_suf_rs : ∀ {T : List (Fin d)}, n ≤ T.length → IsRightSpecial w' T →
        T.drop (T.length - n) ∈ oneSidedLanguageOfLength w' n ∧
          IsRightSpecial w' (T.drop (T.length - n)) := fun {T} hlen hT ↦ by
      rcases isRightSpecial_iff.mp hT with ⟨-, a, b, hab, ha, hb⟩
      have hfac : ∀ {x : Fin d}, x ∈ rightExtensions w' T →
          x ∈ rightExtensions w' (T.drop (T.length - n)) := fun {x} hx ↦
        mem_rightExtensions_iff.mpr (mem_oneSidedWordFactors_of_append_left
          (u := T.take (T.length - n)) (by
            rw [mem_rightExtensions_iff] at hx
            rwa [show T.take (T.length - n) ++ (T.drop (T.length - n) ++ [x]) = T ++ [x] by
              rw [← List.append_assoc, List.take_append_drop]]))
      exact ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨mem_oneSidedWordFactors_of_append_right
        (mem_rightExtensions_iff.mp (hfac ha)), by simp [List.length_drop]; omega⟩,
        isRightSpecial_iff.mpr ⟨mem_oneSidedWordFactors_of_append_right
          (mem_rightExtensions_iff.mp (hfac ha)), a, b, hab, hfac ha, hfac hb⟩⟩
    obtain ⟨hu₁L, hu₁RS⟩ := h_suf_rs (min_le_left _ _) hT₁
    obtain ⟨hu₂L, hu₂RS⟩ := h_suf_rs (min_le_right _ _) hT₂
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      classical
      have hsum := oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one w' n
      rw [hw'_comp (n + 1) (by omega), hw'_comp n hn_pos,
        show n + 1 + d - 1 - (n + d - 1) = 1 by omega] at hsum
      have hfin := oneSidedLanguageOfLength_finite w' n
      have h21 : 2 ≤ (rightExtensions w' u₁).ncard := (isRightSpecial_iff_two_le_ncard.mp hu₁RS).2
      have h22 : 2 ≤ (rightExtensions w' u₂).ncard := (isRightSpecial_iff_two_le_ncard.mp hu₂RS).2
      have hadd := Finset.add_sum_erase hfin.toFinset (fun u ↦ (rightExtensions w' u).ncard - 1)
        (hfin.mem_toFinset.mpr hu₁L)
      have hadd2 := Finset.add_sum_erase (hfin.toFinset.erase u₁)
        (fun u ↦ (rightExtensions w' u).ncard - 1)
        (Finset.mem_erase.mpr ⟨Ne.symm hne, hfin.mem_toFinset.mpr hu₂L⟩)
      dsimp only [u₁, u₂] at hadd hadd2 h21 h22
      rw [← hadd, ← hadd2] at hsum
      omega
    have hT_suf : T₁ <:+ T₂ ∨ T₂ <:+ T₁ := by
      rcases le_total T₁.length T₂.length with hle | hle
      · left; have hn1 : n = T₁.length := min_eq_left hle
        have hu1_eq : u₁ = T₁ := by simp [u₁, hn1]
        rw [← hu1_eq, hu_eq]; exact List.drop_suffix _ _
      · right; have hn2 : n = T₂.length := min_eq_right hle
        have hu2_eq : u₂ = T₂ := by simp [u₂, hn2]
        rw [← hu2_eq, ← hu_eq]; exact List.drop_suffix _ _
    have hsuf_cancel : ∀ {x y : List (Fin 2)}, x.length = k → y.length = k →
        substList σ x ++ lC <:+ substList σ y ++ lC → x = y := fun {x y} hx hy hxy ↦ by
      obtain ⟨t, ht⟩ := hxy
      rw [← List.append_assoc] at ht
      have hxy' : x <:+ y := suffix_of_substList_suffix hpart x y ⟨t, List.append_cancel_right ht⟩
      obtain ⟨r, hr⟩ := hxy'
      have hlen := congrArg List.length hr
      rw [List.length_append, hx, hy] at hlen
      have hrl : r.length = 0 := by omega
      rw [List.eq_nil_of_length_eq_zero hrl, List.nil_append] at hr; exact hr
    rcases hT_suf with h12 | h21
    · exact hsuf_cancel hv₁_len hv₂_len h12
    · exact (hsuf_cancel hv₂_len hv₁_len h21).symm
  rw [isSturmian_iff]; intro k
  induction k with
  | zero => exact oneSidedComplexity_zero w₀'
  | succ k ih =>
    have hdiff := oneSidedComplexity_sub_eq_ncard_rightSpecial_fin2 w₀' k
    have hle1 : {v ∈ oneSidedLanguageOfLength w₀' k | IsRightSpecial w₀' v}.ncard ≤ 1 := by
      by_cases hne : {v ∈ oneSidedLanguageOfLength w₀' k | IsRightSpecial w₀' v}.Nonempty
      · obtain ⟨v, hv⟩ := hne
        rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun y hy ↦ hsub_rs k hy hv⟩,
          Set.ncard_singleton]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le 1
    have hge_s := hge (k + 1)
    omega

private lemma backward_extend_to_origin {d : ℕ} {w : ℕ → Fin d} {cR cL x₀ x₁ : Fin d}
    {lA lB lC : List (Fin d)} (hw_rec : IsRecurrentOneSided w)
    (hpart : QuasiSturmianPartition d lA lB lC)
    (hcR_only : ∀ x y : Fin d, [x, y] ∈ oneSidedWordFactors w → x = cR → y = x₀ ∨ y = x₁)
    (hR_uniq : ∀ x : Fin d, x ≠ cR → ∀ y₁ y₂ : Fin d,
      [x, y₁] ∈ oneSidedWordFactors w → [x, y₂] ∈ oneSidedWordFactors w → y₁ = y₂)
    (hL_uniq : ∀ y : Fin d, y ≠ cL → ∀ x₁ x₂ : Fin d,
      [x₁, y] ∈ oneSidedWordFactors w → [x₂, y] ∈ oneSidedWordFactors w → x₁ = x₂)
    (hlC_hd : lC.head hpart.c_ne_nil = cL) (hlC_gl : lC.getLast hpart.c_ne_nil = cR)
    (hlA_nxt : nextBranch lA lC hpart.c_ne_nil = x₀)
    (hlB_nxt : nextBranch lB lC hpart.c_ne_nil = x₁)
    (hlC_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lC)
    (hlA_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lA)
    (hlB_ch : ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) lB)
    (hcR0 : [cR, x₀] ∈ oneSidedWordFactors w) (hcR1 : [cR, x₁] ∈ oneSidedWordFactors w)
    (hex_cL : ∃ i : ℕ, w i = cL) {w₀' : ℕ → Fin 2} (hw₀' : IsSturmian w₀')
    (hw_eq : shiftWord (by classical exact Nat.find hex_cL) w =
      substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀') :
    ∃ (m : ℕ) (w₀ : ℕ → Fin 2), IsSturmian w₀ ∧
      w = shiftWord m (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) := by
  classical
  let σ : Fin 2 → List (Fin d) := quasiSturmianSubst lA lB lC
  have hσ : ∀ a : Fin 2, σ a ≠ [] := hpart.subst_ne_nil
  have hlen_pos_σ : ∀ a : Fin 2, 0 < (σ a).length := fun a ↦ List.length_pos_iff.mpr (hσ a)
  have hcL_iff : ∀ (u₀ : ℕ → Fin 2) (t : ℕ),
      substInf σ hσ u₀ t = cL ↔ ∃ r, t = substPrefixLen σ u₀ r := fun u₀ t ↦ by
    rw [← hlC_hd]; exact substInf_quasi_eq_cL_iff hpart u₀ t
  let m_w := Nat.find hex_cL
  have hm_w : w m_w = cL := Nat.find_spec hex_cL
  by_cases hm0 : m_w = 0
  · dsimp only [m_w] at hm0; rw [hm0, shiftWord_zero] at hw_eq
    exact ⟨0, w₀', hw₀', by rwa [shiftWord_zero]⟩
  have hm_pos : 0 < m_w := Nat.pos_of_ne_zero hm0
  have hmin : ∀ j < m_w, w j ≠ cL := fun _ hj ↦ Nat.find_min hex_cL hj
  obtain ⟨hnA, hnB, hnC, -, hAC, hBC⟩ := partition_nodup_and_disjoint hpart
  have h_all := (quasiSturmianPartition_iff.mp hpart).2.1
  have hcL_mem : cL ∈ lC := hlC_hd ▸ List.head_mem hpart.c_ne_nil
  have hcR_mem : cR ∈ lC := hlC_gl ▸ List.getLast_mem hpart.c_ne_nil
  have hσ_chain : ∀ a : Fin 2, ChainRel (fun x y ↦ [x, y] ∈ oneSidedWordFactors w) (σ a) := by
    intro a; rcases fin2_eq_or_eq_one_sub 0 a with rfl | rfl
    · dsimp only [σ]; rw [quasiSturmianSubst_zero]
      exact chainRel_append hlC_ch hlA_ch fun hC hA ↦ by
        rw [hlC_gl, ← List.head_eq_getElem_zero hA, ← nextBranch_of_ne hpart.c_ne_nil hA, hlA_nxt]
        exact hcR0
    · rw [show (1 : Fin 2) - 0 = 1 by decide]; dsimp only [σ]; rw [quasiSturmianSubst_one]
      exact chainRel_append hlC_ch hlB_ch fun hC hB ↦ by
        rw [hlC_gl, ← List.head_eq_getElem_zero hB, ← nextBranch_of_ne hpart.c_ne_nil hB, hlB_nxt]
        exact hcR1
  have hσ_head : ∀ a : Fin 2, (σ a)[0]'(hlen_pos_σ a) = cL := fun a ↦ by
    rcases fin2_eq_or_eq_one_sub 0 a with rfl | rfl
    · simp only [σ, quasiSturmianSubst_zero,
        List.getElem_append_left (List.length_pos_iff.mpr hpart.c_ne_nil),
        ← List.head_eq_getElem_zero hpart.c_ne_nil, hlC_hd]
    · simp only [show (1 : Fin 2) - 0 = 1 by decide, σ, quasiSturmianSubst_one,
        List.getElem_append_left (List.length_pos_iff.mpr hpart.c_ne_nil),
        ← List.head_eq_getElem_zero hpart.c_ne_nil, hlC_hd]
  have hex_pred : ∀ u : Fin d, [u, cL] ∈ oneSidedWordFactors w →
      ∃ a₀ : Fin 2, u = (σ a₀).getLast (hσ a₀) := fun u hu ↦ by
    have hu_mem := h_all u; simp only [List.mem_append] at hu_mem
    rcases hu_mem with (huA | huB) | huC
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huA
      have hA : lA ≠ [] := List.ne_nil_of_length_pos (by omega)
      by_cases hi1 : i + 1 < lA.length
      · have hne_cR : lA[i] ≠ cR := fun h ↦ hAC (h ▸ List.getElem_mem hi) hcR_mem
        exact absurd (hR_uniq _ hne_cR _ _ (hlA_ch i hi1) hu ▸ List.getElem_mem hi1)
          (fun h ↦ hAC h hcL_mem)
      · refine ⟨0, ?_⟩
        simp only [σ, quasiSturmianSubst_zero, List.getLast_append_right hA,
          List.getLast_eq_getElem hA]; congr 1; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huB
      have hB : lB ≠ [] := List.ne_nil_of_length_pos (by omega)
      by_cases hi1 : i + 1 < lB.length
      · have hne_cR : lB[i] ≠ cR := fun h ↦ hBC (h ▸ List.getElem_mem hi) hcR_mem
        exact absurd (hR_uniq _ hne_cR _ _ (hlB_ch i hi1) hu ▸ List.getElem_mem hi1)
          (fun h ↦ hBC h hcL_mem)
      · refine ⟨1, ?_⟩
        simp only [σ, quasiSturmianSubst_one, List.getLast_append_right hB,
          List.getLast_eq_getElem hB]; congr 1; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huC
      have hi1 : i + 1 = lC.length := by
        by_contra hne; have hi_lt : i + 1 < lC.length := by omega
        have hne_cR : lC[i] ≠ cR := fun h ↦ by
          rw [← hlC_gl, List.getLast_eq_getElem hpart.c_ne_nil] at h
          have := (hnC.getElem_inj_iff).mp h; omega
        have heq := hR_uniq _ hne_cR _ _ (hlC_ch i hi_lt) hu
        rw [← hlC_hd, List.head_eq_getElem_zero hpart.c_ne_nil] at heq
        have := (hnC.getElem_inj_iff).mp heq; omega
      have hcR_u : lC[i] = cR := by
        rw [← hlC_gl, List.getLast_eq_getElem hpart.c_ne_nil]; congr 1; omega
      rw [hcR_u] at hu ⊢
      rcases hcR_only cR cL hu rfl with h0 | h1
      · have hA : lA = [] := by
          by_contra hAne
          have := nextBranch_of_ne hpart.c_ne_nil hAne ▸ (hlA_nxt.trans h0.symm)
          exact hAC (this ▸ List.head_mem hAne) hcL_mem
        exact ⟨0, by simp [σ, hA, hlC_gl]⟩
      · have hB : lB = [] := by
          by_contra hBne
          have := nextBranch_of_ne hpart.c_ne_nil hBne ▸ (hlB_nxt.trans h1.symm)
          exact hBC (this ▸ List.head_mem hBne) hcL_mem
        exact ⟨1, by simp [σ, hB, hlC_gl]⟩
  obtain ⟨a₀, ha₀⟩ := hex_pred (w (m_w - 1))
    (by simpa [Nat.sub_add_cancel hm_pos, hm_w] using infSlice_two_mem_factors w (m_w - 1))
  have hmatch_back : ∀ (t : ℕ) (ht1 : t < (σ a₀).length), t < m_w →
      w (m_w - 1 - t) = (σ a₀)[(σ a₀).length - 1 - t]'(by omega) := fun t ↦ by
    induction t with
    | zero =>
      intro _ _
      exact ha₀.trans (List.getLast_eq_getElem (hσ a₀))
    | succ t ih =>
      intro ht1 ht2
      have htj := ih (by omega) (by omega)
      let j := m_w - 1 - t
      have hj_pos : 0 < j := by omega
      have hj_ne : w j ≠ cL := hmin j (by omega)
      have hadj1 : [w (j - 1), w j] ∈ oneSidedWordFactors w := by
        simpa only [Nat.sub_add_cancel hj_pos] using infSlice_two_mem_factors w (j - 1)
      have hadj2 : [(σ a₀)[(σ a₀).length - 1 - (t + 1)]'(by omega), w j] ∈
          oneSidedWordFactors w := by
        rw [htj]
        simpa only [show (σ a₀).length - 1 - (t + 1) + 1 = (σ a₀).length - 1 - t by omega] using
          hσ_chain a₀ ((σ a₀).length - 1 - (t + 1)) (by omega)
      exact hL_uniq (w j) hj_ne _ _ hadj1 hadj2
  have hget_eq : ∀ {l : List (Fin d)} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := fun _ _ h ↦ by subst h; rfl
  have hm_lt : m_w < (σ a₀).length := by
    by_contra hge
    have hlen_pos : 0 < (σ a₀).length := hlen_pos_σ a₀
    have hcL_early := (hmatch_back ((σ a₀).length - 1) (by omega) (by omega)).trans
      (hget_eq (by omega) hlen_pos (Nat.sub_self _))
    rw [hσ_head a₀] at hcL_early
    exact hmin (m_w - 1 - ((σ a₀).length - 1)) (by omega) hcL_early
  let m := (σ a₀).length - m_w
  have hm_block : 0 < m := by omega
  let w₀ := consWord a₀ w₀'
  have hshift_eq : w = shiftWord m (substInf σ hσ w₀) := by
    have htail : shiftWord (σ a₀).length (substInf σ hσ w₀) = shiftWord m_w w := by
      have hlen1 : (σ a₀).length = substPrefixLen σ w₀ 1 := by
        rw [substPrefixLen_succ, substPrefixLen_zero, zero_add]; rfl
      rw [hlen1, ← substInf_shiftWord σ hσ 1 w₀, shiftWord_one_consWord, hw_eq]
    funext n
    by_cases hn : n < m_w
    · rw [shiftWord_apply]
      have hnm : n + m < (substList σ (prefixWord w₀ 1)).length := by
        dsimp only [w₀]; rw [prefixWord_one, substList_singleton, consWord_zero]; omega
      rw [substInf_eq_getElem hσ w₀ hnm]
      simp only [w₀, prefixWord_one, substList_singleton, consWord_zero]
      have hb := hmatch_back (m_w - 1 - n) (by omega) (by omega)
      have hw_n : w n = w (m_w - 1 - (m_w - 1 - n)) := congrArg w (by omega)
      have hσ_nm : (σ a₀)[(σ a₀).length - 1 - (m_w - 1 - n)]'(by omega) =
          (σ a₀)[n + m]'(by omega) := hget_eq (by omega) (by omega) (by omega)
      exact hw_n.trans (hb.trans hσ_nm)
    · have hge_n : m_w ≤ n := Nat.le_of_not_lt hn
      have hz := congrFun htail (n - m_w)
      rw [shiftWord_apply, shiftWord_apply] at hz
      rw [shiftWord_apply]
      rw [show n - m_w + (σ a₀).length = n + m by omega,
        show n - m_w + m_w = n by omega] at hz
      exact hz.symm
  refine ⟨m, w₀, ?_, hshift_eq⟩
  have hfac_eq : oneSidedWordFactors w₀ = oneSidedWordFactors w₀' := by
    refine Set.Subset.antisymm (fun u hu ↦ ?_)
      (by rw [← shiftWord_one_consWord a₀ w₀']; exact oneSidedWordFactors_shiftWord_subset 1 w₀)
    obtain ⟨pos, hpos⟩ := hu
    cases pos with
    | zero =>
      cases hlen : u.length with
      | zero => exact ⟨0, by rw [← hpos, hlen, infSlice_zero, List.length_nil, infSlice_zero]⟩
      | succ k =>
        have hw'_eq : shiftWord m_w w = substInf σ hσ w₀' := hw_eq
        let w' := shiftWord m_w w
        have hw'_apply : ∀ n : ℕ, w' n = w (n + m_w) := fun n ↦ shiftWord_apply m_w w n
        let L := m_w + substPrefixLen σ w₀' k + 1
        have hP_fac : prefixWord w L ∈ oneSidedWordFactors w :=
          ⟨0, by rw [length_prefixWord, prefixWord_def]⟩
        obtain ⟨j, hj_ge, hj_eq⟩ := hw_rec (prefixWord w L) hP_fac (m_w + 1)
        let t := j - m_w
        have ht_pos : 1 ≤ t := by omega
        have hw'_match : ∀ i < substPrefixLen σ w₀' k + 1, w' (t + m_w + i) = w' i := fun i hi ↦ by
          have hij : m_w + i < L := by omega
          have hget := congrArg (·[m_w + i]?) hj_eq
          rw [length_prefixWord] at hget
          rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hij),
            List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hij)] at hget
          simp only [getElem_infSlice, getElem_prefixWord, Option.some.injEq] at hget
          rw [hw'_apply, hw'_apply, show t + m_w + i + m_w = j + (m_w + i) by omega,
            hget, Nat.add_comm i m_w]
        have hw_match_pre : ∀ i < m_w, w' (t + i) = w i := fun i hi ↦ by
          have hget := congrArg (·[i]?) hj_eq
          rw [length_prefixWord] at hget
          rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
            List.getElem?_eq_getElem (by rw [length_prefixWord]; omega)] at hget
          simp only [getElem_infSlice, getElem_prefixWord, Option.some.injEq] at hget
          rw [hw'_apply, show t + i + m_w = j + i by omega, hget]
        have hcL_hit : w' (t + m_w) = cL := by
          have := hw'_match 0 (Nat.zero_lt_succ _)
          rw [Nat.add_zero] at this
          rw [this, hw'_apply, Nat.zero_add, hm_w]
        obtain ⟨r, hr⟩ := (hcL_iff w₀' (t + m_w)).mp (hw'_eq ▸ hcL_hit)
        have hr_pos : 1 ≤ r := by
          by_contra hr0; have hr_eq : r = 0 := by omega
          rw [hr_eq, substPrefixLen_zero] at hr; omega
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
        have hs_lt : substPrefixLen σ w₀' s < t := by
          by_contra hge
          have hlt_mw : substPrefixLen σ w₀' s - t < m_w := by
            have := strictMono_substPrefixLen hσ w₀' (show s < s + 1 by omega); omega
          have heq_cL : w' (substPrefixLen σ w₀' s) = cL := by
            dsimp only [w']; rw [hw'_eq]; exact (hcL_iff w₀' _).mpr ⟨s, rfl⟩
          have hbad := hw_match_pre (substPrefixLen σ w₀' s - t) hlt_mw
          rw [show t + (substPrefixLen σ w₀' s - t) = substPrefixLen σ w₀' s by omega, heq_cL]
            at hbad
          exact hmin _ hlt_mw hbad.symm
        have ha_s : w₀' s = a₀ := by
          have h1 : substPrefixLen σ w₀' s ≤ t + m_w - 1 := by omega
          have h2 : t + m_w - 1 < substPrefixLen σ w₀' (s + 1) := by omega
          have hss : substPrefixLen σ w₀' (s + 1) =
              substPrefixLen σ w₀' s + (σ (w₀' s)).length := substPrefixLen_succ σ w₀' s
          have hlen_s : 0 < (σ (w₀' s)).length := hlen_pos_σ (w₀' s)
          have hgl1 := (substInf_eq_block_getElem_of_lt hσ w₀' s (t + m_w - 1) h1 h2).trans
            (hget_eq (j := (σ (w₀' s)).length - 1) (by omega) (by omega) (by omega))
          rw [← hw'_eq, ← List.getLast_eq_getElem (hσ (w₀' s))] at hgl1
          have hgl2 : w' (t + m_w - 1) = (σ a₀).getLast (hσ a₀) := by
            rw [show t + m_w - 1 = t + (m_w - 1) by omega, hw_match_pre (m_w - 1) (by omega), ha₀]
          have hlast_eq := hgl1.symm.trans hgl2
          by_contra hne
          rcases fin2_eq_or_eq_one_sub 0 (w₀' s) with hs0 | hs0 <;>
            rcases fin2_eq_or_eq_one_sub 0 a₀ with ha0 | ha0
          · exact hne (hs0.trans ha0.symm)
          · rw [hs0, ha0, show (1 : Fin 2) - 0 = 1 by decide] at hlast_eq
            exact substList_quasi_getLast_ne hpart hlast_eq
          · rw [hs0, ha0, show (1 : Fin 2) - 0 = 1 by decide] at hlast_eq
            exact substList_quasi_getLast_ne hpart hlast_eq.symm
          · exact hne (hs0.trans ha0.symm)
        have hblk_match : ∀ q ≤ k,
            substPrefixLen σ w₀' (s + 1 + q) =
              substPrefixLen σ w₀' (s + 1) + substPrefixLen σ w₀' q ∧
            (∀ i < q, w₀' (s + 1 + i) = w₀' i) := fun q ↦ by
          induction q with
          | zero => intro _; simp
          | succ q ih =>
            intro hqk
            obtain ⟨ihP, ihw⟩ := ih (by omega)
            let A := substPrefixLen σ w₀' q
            let B := substPrefixLen σ w₀' (q + 1)
            have hB_def : B = A + (σ (w₀' q)).length := substPrefixLen_succ σ w₀' q
            have hAB : A < B := strictMono_substPrefixLen hσ w₀' (show q < q + 1 by omega)
            have hB_le : B ≤ substPrefixLen σ w₀' k := substPrefixLen_mono σ w₀' hqk
            have hcL_B : w' (substPrefixLen σ w₀' (s + 1) + B) = cL := by
              rw [← hr, hw'_match B (by omega)]; dsimp only [w']; rw [hw'_eq]
              exact (hcL_iff w₀' B).mpr ⟨q + 1, rfl⟩
            obtain ⟨r', hr'⟩ := (hcL_iff w₀' (substPrefixLen σ w₀' (s + 1) + B)).mp
              (hw'_eq ▸ hcL_B)
            have hr'_gt : s + 1 + q < r' := (strictMono_substPrefixLen hσ w₀').lt_iff_lt.mp
              (by rw [← hr', ihP]; omega)
            have hB'_le : substPrefixLen σ w₀' (s + 1 + q + 1) ≤
                substPrefixLen σ w₀' (s + 1) + B := by
              have hmono := substPrefixLen_mono σ w₀' (show s + 1 + q + 1 ≤ r' by omega)
              rwa [← hr'] at hmono
            have hB'_eq : substPrefixLen σ w₀' (s + 1 + q + 1) =
                substPrefixLen σ w₀' (s + 1) + B := by
              by_contra hne
              have hlt : substPrefixLen σ w₀' (s + 1 + q + 1) <
                  substPrefixLen σ w₀' (s + 1) + B := by omega
              have hgt : substPrefixLen σ w₀' (s + 1) + A <
                  substPrefixLen σ w₀' (s + 1 + q + 1) := by
                rw [← ihP]
                exact strictMono_substPrefixLen hσ w₀' (show s + 1 + q < s + 1 + q + 1 by omega)
              let t' := substPrefixLen σ w₀' (s + 1 + q + 1) - substPrefixLen σ w₀' (s + 1)
              have ht'_rng : A < t' ∧ t' < B := ⟨by omega, by omega⟩
              have hcL_t' : w' t' = cL := by
                rw [← hw'_match t' (by omega), show t + m_w + t' =
                  substPrefixLen σ w₀' (s + 1 + q + 1) by omega]
                dsimp only [w']; rw [hw'_eq]
                exact (hcL_iff w₀' _).mpr ⟨s + 1 + q + 1, rfl⟩
              obtain ⟨r'', hr''⟩ := (hcL_iff w₀' t').mp (hw'_eq ▸ hcL_t')
              rcases lt_trichotomy r'' q with hltq | rfl | hgtq
              · have := strictMono_substPrefixLen hσ w₀' hltq; omega
              · omega
              · have := substPrefixLen_mono σ w₀' (show q + 1 ≤ r'' by omega); omega
            have hlast_eq : w₀' (s + 1 + q) = w₀' q := by
              have hss_sq : substPrefixLen σ w₀' (s + 1 + q + 1) =
                  substPrefixLen σ w₀' (s + 1 + q) + (σ (w₀' (s + 1 + q))).length :=
                substPrefixLen_succ σ w₀' (s + 1 + q)
              have hlen_blks : (σ (w₀' (s + 1 + q))).length = (σ (w₀' q)).length := by omega
              have hq_pos := hlen_pos_σ (w₀' q)
              have hsq_pos := hlen_pos_σ (w₀' (s + 1 + q))
              have hgl_left := (substInf_eq_block_getElem_of_lt hσ w₀' (s + 1 + q)
                (substPrefixLen σ w₀' (s + 1) + B - 1)
                (by rw [ihP]; omega) (by rw [hB'_eq]; omega)).trans
                (hget_eq (j := (σ (w₀' (s + 1 + q))).length - 1) (by omega) (by omega)
                  (by rw [ihP]; omega))
              have hgl_right := (substInf_eq_block_getElem_of_lt hσ w₀' q (B - 1)
                (by omega) (by omega)).trans
                (hget_eq (j := (σ (w₀' q)).length - 1) (by omega) (by omega) (by omega))
              have hmatch_last := hw'_match (B - 1) (by omega)
              rw [show t + m_w + (B - 1) = substPrefixLen σ w₀' (s + 1) + B - 1 by omega]
                at hmatch_last
              rw [← hw'_eq, ← List.getLast_eq_getElem (hσ (w₀' (s + 1 + q)))] at hgl_left
              rw [← hw'_eq, ← List.getLast_eq_getElem (hσ (w₀' q))] at hgl_right
              have hlast := hgl_left.symm.trans (hmatch_last.trans hgl_right)
              by_contra hne
              rcases fin2_eq_or_eq_one_sub 0 (w₀' (s + 1 + q)) with h1 | h1 <;>
                rcases fin2_eq_or_eq_one_sub 0 (w₀' q) with h2 | h2
              · exact hne (h1.trans h2.symm)
              · rw [h1, h2, show (1 : Fin 2) - 0 = 1 by decide] at hlast
                exact substList_quasi_getLast_ne hpart hlast
              · rw [h1, h2, show (1 : Fin 2) - 0 = 1 by decide] at hlast
                exact substList_quasi_getLast_ne hpart hlast.symm
              · exact hne (h1.trans h2.symm)
            refine ⟨hB'_eq, fun i hi ↦ ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
            · exact ihw i hilt
            · exact hlast_eq
        refine ⟨s, List.ext_getElem (length_infSlice _ _ _) fun i hi _ ↦ ?_⟩
        rw [length_infSlice] at hi
        have hget := congrArg (·[i]?) hpos
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hi),
          List.getElem?_eq_getElem hi] at hget
        simp only [getElem_infSlice, Nat.zero_add, Option.some.injEq] at hget
        rw [getElem_infSlice, ← hget]
        cases i with
        | zero => simp only [w₀, consWord_zero, Nat.add_zero, ha_s]
        | succ i =>
          simp only [w₀, consWord_succ, show s + (i + 1) = s + 1 + i by omega]
          exact (hblk_match k le_rfl).2 i (by omega)
    | succ pos' =>
      refine ⟨pos', List.ext_getElem (length_infSlice _ _ _) fun i hi _ ↦ ?_⟩
      rw [length_infSlice] at hi
      have hget := congrArg (·[i]?) hpos
      rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hi),
        List.getElem?_eq_getElem hi] at hget
      simp only [getElem_infSlice, Option.some.injEq] at hget
      rw [getElem_infSlice, ← hget]
      simp only [show pos' + 1 + i = pos' + i + 1 by omega, w₀, consWord_succ]
  rw [isSturmian_iff]
  intro n
  have hlang : oneSidedLanguageOfLength w₀ n = oneSidedLanguageOfLength w₀' n := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff_factors, hfac_eq]
  rw [oneSidedComplexity_def, hlang, ← oneSidedComplexity_def]
  exact isSturmian_iff.mp hw₀' n

/-- **Theorem `th:quasi_Sturmians`** (Ferenczi and Mauduit, 1997; `Valpo_Lecture.tex`, Ch. 2 §2,
L1230–1246): for `d ≥ 3`, an infinite word `w : ℕ → Fin d` is recurrent with factor complexity
`p_w(n) = n + d - 1` for all `n ≥ 1` if and only if there exist `m : ℕ`, a Sturmian word
`w₀ : ℕ → Fin 2`, and a partition `lA, lB, lC` of `Fin d` (`QuasiSturmianPartition d lA lB lC`)
such that `w = shiftWord m (substInf (quasiSturmianSubst lA lB lC) _ w₀)`. -/
theorem quasi_sturmian_iff_ferenczi_mauduit {d : ℕ} (hd : 3 ≤ d) (w : ℕ → Fin d) :
    (IsRecurrentOneSided w ∧ ∀ n ≥ 1, oneSidedComplexity w n = n + d - 1) ↔
      ∃ (m : ℕ) (w₀ : ℕ → Fin 2) (lA lB lC : List (Fin d))
        (hpart : QuasiSturmianPartition d lA lB lC),
        IsSturmian w₀ ∧
          w = shiftWord m (substInf (quasiSturmianSubst lA lB lC) hpart.subst_ne_nil w₀) := by
  constructor
  · rintro ⟨hw_rec, hw_comp⟩
    obtain ⟨cR, cL, x₀, x₁, lA, lB, lC, hpart, hcR_only, -, hR_uniq, hL_uniq, hlC_hd, hlC_gl,
      hlA_nxt, hlB_nxt, hlC_ch, hlA_ch, hlB_ch, hlA_last, hlB_last, hcR0, hcR1, hex_cL⟩ :=
      quasiSturmian_graph_partition hw_rec hw_comp
    classical
    let m_w := Nat.find hex_cL
    have hm_w : w m_w = cL := Nat.find_spec hex_cL
    obtain ⟨w₀', hw'_eq⟩ := forward_parse_from_cL hpart hcR_only hR_uniq hlC_hd hlC_gl
      hlA_nxt hlB_nxt hlC_ch hlA_ch hlB_ch hlA_last hlB_last hm_w
    have hw₀' : IsSturmian w₀' :=
      isSturmian_of_quasiSturmian_forward hd hw_rec hw_comp hpart hw'_eq
    obtain ⟨m, w₀, hw₀, hshift⟩ := backward_extend_to_origin hw_rec hpart hcR_only hR_uniq hL_uniq
      hlC_hd hlC_gl hlA_nxt hlB_nxt hlC_ch hlA_ch hlB_ch hcR0 hcR1 hex_cL hw₀' hw'_eq
    exact ⟨m, w₀, lA, lB, lC, hpart, hw₀, hshift⟩
  · rintro ⟨m, w₀, lA, lB, lC, hpart, hw₀, rfl⟩
    refine ⟨(isUniformlyRecurrent_of_ferenczi_mauduit hw₀ hpart).isRecurrentOneSided, fun n hn ↦ ?_⟩
    have hrec_base := (isUniformlyRecurrent_substInf (quasiSturmianSubst lA lB lC)
      hpart.subst_ne_nil hw₀.isUniformlyRecurrent).isRecurrentOneSided
    rw [oneSidedComplexity_shiftWord_eq_of_recurrent hrec_base m n]
    exact oneSidedComplexity_quasiSturmian_eq hw₀ hpart n hn

/-- Second conclusion of Theorem `th:quasi_Sturmians` (`Valpo_Lecture.tex`, Ch. 2 §2, L1245):
for `d ≥ 3`, every recurrent word `w : ℕ → Fin d` with complexity `p_w(n) = n + d - 1` for all
`n ≥ 1` is uniformly recurrent. -/
theorem isUniformlyRecurrent_of_quasi_sturmian {d : ℕ} (hd : 3 ≤ d) {w : ℕ → Fin d}
    (hw_rec : IsRecurrentOneSided w)
    (hw_comp : ∀ n ≥ 1, oneSidedComplexity w n = n + d - 1) :
    IsUniformlyRecurrentOneSided w := by
  obtain ⟨m, w₀, lA, lB, lC, hpart, hw₀, rfl⟩ :=
    (quasi_sturmian_iff_ferenczi_mauduit hd w).mp ⟨hw_rec, hw_comp⟩
  exact isUniformlyRecurrent_of_ferenczi_mauduit hw₀ hpart

end ForwardParsingAndMain

/-! ### 3. Letter Frequencies and `ℚ`-Span Dimension 2 (Ch. 2 §3 Exercise, L1291–1293) -/

section QuasiSturmianFrequencies

private lemma length_substList_fin2 {β : Type*} (σ : Fin 2 → List β) (u : List (Fin 2)) :
    (substList σ u).length = u.count 0 * (σ 0).length + u.count 1 * (σ 1).length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [substList_cons, List.length_append, List.count_cons, List.count_cons, ih]
    fin_cases a <;> simp <;> ring

private lemma list_count_classical_eq {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    @List.count α (@instBEqOfDecidableEq α (fun a b ↦ Classical.propDecidable (a = b))) x l =
      l.count x := by
  convert rfl

private lemma hasLetterFreq_substInf_sturmian {d : ℕ} (σ : Fin 2 → List (Fin d))
    (hσ : ∀ a, σ a ≠ []) {w₀ : ℕ → Fin 2} (hw₀ : IsSturmian w₀) (x : Fin d) :
    HasLetterFreq (substInf σ hσ w₀) x
      ((((σ 0).count x : ℝ) * letterFreq w₀ 0 + ((σ 1).count x : ℝ) * letterFreq w₀ 1) /
        (((σ 0).length : ℝ) * letterFreq w₀ 0 + ((σ 1).length : ℝ) * letterFreq w₀ 1)) := by
  let z := substInf σ hσ w₀
  let L₀ := (σ 0).length; let L₁ := (σ 1).length
  let c₀ := (σ 0).count x; let c₁ := (σ 1).count x
  let f₀ := letterFreq w₀ 0; let f₁ := letterFreq w₀ 1
  let L : ℝ := (L₀ : ℝ) * f₀ + (L₁ : ℝ) * f₁
  have hf₀ : Tendsto (fun n : ℕ ↦ (letterCountInPrefix w₀ 0 n : ℝ) / (n : ℝ)) atTop (𝓝 f₀) :=
    hasLetterFreq_iff.mp (hasLetterFreq_letterFreq (hasLetterFreqs_iff.mp hw₀.hasLetterFreqs 0))
  have hf₁ : Tendsto (fun n : ℕ ↦ (letterCountInPrefix w₀ 1 n : ℝ) / (n : ℝ)) atTop (𝓝 f₁) :=
    hasLetterFreq_iff.mp (hasLetterFreq_letterFreq (hasLetterFreqs_iff.mp hw₀.hasLetterFreqs 1))
  have hL₀ : 1 ≤ L₀ := List.length_pos_iff.mpr (hσ 0)
  have hL₁ : 1 ≤ L₁ := List.length_pos_iff.mpr (hσ 1)
  have hf₀_pos : 0 < f₀ := hw₀.letterFreq_pos 0
  have hf₁_pos : 0 < f₁ := hw₀.letterFreq_pos 1
  have hL_pos : 0 < L := by positivity
  let M := max L₀ L₁
  have hM : ∀ a : Fin 2, (σ a).length ≤ M := fun a ↦ by
    fin_cases a <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hP_le : ∀ r, substPrefixLen σ w₀ r ≤ r * M := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [substPrefixLen_succ, Nat.succ_mul]
      have := hM (w₀ r); omega
  let k : ℕ → ℕ := fun n ↦ (exists_substPrefixLen_bracket σ hσ w₀ n).choose
  have hk_spec : ∀ n, substPrefixLen σ w₀ (k n) ≤ n ∧ n < substPrefixLen σ w₀ (k n + 1) :=
    fun n ↦ (exists_substPrefixLen_bracket σ hσ w₀ n).choose_spec
  have hk_top : Tendsto k atTop atTop := tendsto_atTop_atTop.mpr fun K ↦
    ⟨K * M + 1, fun n hn ↦ by
      have h1 := (hk_spec n).2
      have h2 := hP_le (k n + 1)
      have hlt : K * M < (k n + 1) * M := by omega
      have hM_pos : 0 < M := by omega
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega⟩
  have hP_len : ∀ r, substPrefixLen σ w₀ r =
      letterCountInPrefix w₀ 0 r * L₀ + letterCountInPrefix w₀ 1 r * L₁ := fun r ↦ by
    rw [substPrefixLen_def, length_substList_fin2, letterCountInPrefix_def,
      letterCountInPrefix_def, list_count_classical_eq, list_count_classical_eq]
  have hP_lim : Tendsto (fun r : ℕ ↦ (substPrefixLen σ w₀ r : ℝ) / (r : ℝ)) atTop (𝓝 L) := by
    have hsum : Tendsto (fun r : ℕ ↦
        (L₀ : ℝ) * ((letterCountInPrefix w₀ 0 r : ℝ) / (r : ℝ)) +
          (L₁ : ℝ) * ((letterCountInPrefix w₀ 1 r : ℝ) / (r : ℝ))) atTop (𝓝 L) :=
      ((tendsto_const_nhds.mul hf₀).add (tendsto_const_nhds.mul hf₁))
    refine hsum.congr fun r ↦ ?_
    rw [hP_len r, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    ring
  have hn_k_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop (𝓝 L) := by
    have hrem : Tendsto (fun n : ℕ ↦
        ((n - substPrefixLen σ w₀ (k n) : ℕ) : ℝ) / (k n : ℝ)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (by
          have h1 := (hk_spec n).1; have h2 := (hk_spec n).2
          rw [substPrefixLen_succ] at h2
          have h3 := hM (w₀ (k n))
          exact_mod_cast (by omega : n - substPrefixLen σ w₀ (k n) ≤ M))
          (Nat.cast_nonneg _))
        (((tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).comp hk_top))
    have hPk : Tendsto (fun n : ℕ ↦ (substPrefixLen σ w₀ (k n) : ℝ) / (k n : ℝ))
        atTop (𝓝 L) := hP_lim.comp hk_top
    have htot : Tendsto (fun n : ℕ ↦
        (substPrefixLen σ w₀ (k n) : ℝ) / (k n : ℝ) +
          ((n - substPrefixLen σ w₀ (k n) : ℕ) : ℝ) / (k n : ℝ)) atTop (𝓝 L) := by
      simpa only [add_zero] using hPk.add hrem
    refine htot.congr fun n ↦ ?_
    have h1 := (hk_spec n).1
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le h1]
  have hcnt_P : ∀ r, letterCountInPrefix z x (substPrefixLen σ w₀ r) =
      letterCountInPrefix w₀ 0 r * c₀ + letterCountInPrefix w₀ 1 r * c₁ := fun r ↦ by
    rw [letterCountInPrefix_def, prefixWord_substInf,
      @count_substList_fin2 _ (fun a b ↦ Classical.propDecidable (a = b)) σ x _,
      letterCountInPrefix_def, letterCountInPrefix_def,
      list_count_classical_eq, list_count_classical_eq,
      list_count_classical_eq, list_count_classical_eq]
  have hcnt_lim : Tendsto (fun n : ℕ ↦ (letterCountInPrefix z x n : ℝ) / (k n : ℝ))
      atTop (𝓝 ((c₀ : ℝ) * f₀ + (c₁ : ℝ) * f₁)) := by
    have hmain : Tendsto (fun r : ℕ ↦
        (c₀ : ℝ) * ((letterCountInPrefix w₀ 0 r : ℝ) / (r : ℝ)) +
          (c₁ : ℝ) * ((letterCountInPrefix w₀ 1 r : ℝ) / (r : ℝ)))
        atTop (𝓝 ((c₀ : ℝ) * f₀ + (c₁ : ℝ) * f₁)) :=
      (tendsto_const_nhds.mul hf₀).add (tendsto_const_nhds.mul hf₁)
    have hmk : Tendsto (fun n : ℕ ↦
        (c₀ : ℝ) * ((letterCountInPrefix w₀ 0 (k n) : ℝ) / (k n : ℝ)) +
          (c₁ : ℝ) * ((letterCountInPrefix w₀ 1 (k n) : ℝ) / (k n : ℝ)))
        atTop (𝓝 ((c₀ : ℝ) * f₀ + (c₁ : ℝ) * f₁)) := hmain.comp hk_top
    have hmain_k : Tendsto (fun n : ℕ ↦
        (letterCountInPrefix z x (substPrefixLen σ w₀ (k n)) : ℝ) / (k n : ℝ))
        atTop (𝓝 ((c₀ : ℝ) * f₀ + (c₁ : ℝ) * f₁)) :=
      hmk.congr fun n ↦ by
        rw [hcnt_P (k n), Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring
    have hdiff : ∀ n : ℕ,
        letterCountInPrefix z x (substPrefixLen σ w₀ (k n)) ≤ letterCountInPrefix z x n ∧
          letterCountInPrefix z x n - letterCountInPrefix z x (substPrefixLen σ w₀ (k n)) ≤ M :=
      fun n ↦ by
      have h1 := (hk_spec n).1; have h2 := (hk_spec n).2
      rw [substPrefixLen_succ] at h2
      have h3 := hM (w₀ (k n))
      have hsplit : n = substPrefixLen σ w₀ (k n) + (n - substPrefixLen σ w₀ (k n)) := by omega
      have hadd := letterCountInPrefix_add_eq_add_shiftWord (substPrefixLen σ w₀ (k n)) z x
        (n - substPrefixLen σ w₀ (k n))
      rw [← hsplit] at hadd
      have hle := letterCountInPrefix_le (shiftWord (substPrefixLen σ w₀ (k n)) z) x
        (n - substPrefixLen σ w₀ (k n))
      omega
    have hrem : Tendsto (fun n : ℕ ↦
        ((letterCountInPrefix z x n -
          letterCountInPrefix z x (substPrefixLen σ w₀ (k n)) : ℕ) : ℝ) / (k n : ℝ))
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
          (by exact_mod_cast (hdiff n).2) (Nat.cast_nonneg _))
        ((tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).comp hk_top)
    have htot : Tendsto (fun n : ℕ ↦
        (letterCountInPrefix z x (substPrefixLen σ w₀ (k n)) : ℝ) / (k n : ℝ) +
          ((letterCountInPrefix z x n -
            letterCountInPrefix z x (substPrefixLen σ w₀ (k n)) : ℕ) : ℝ) / (k n : ℝ))
        atTop (𝓝 ((c₀ : ℝ) * f₀ + (c₁ : ℝ) * f₁)) := by
      simpa only [add_zero] using hmain_k.add hrem
    refine htot.congr fun n ↦ ?_
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le (hdiff n).1]
  rw [hasLetterFreq_iff]
  refine (hcnt_lim.div hn_k_lim hL_pos.ne').congr' ?_
  filter_upwards [hk_top.eventually_ge_atTop 1] with n hkn
  have hkn0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [z]
  rw [Pi.div_apply, div_div_div_cancel_right₀ hkn0]

/-- **Chapter 2 §3 Exercise (`Valpo_Lecture.tex`, L1291–1293)**: every recurrent `d`-ary word
(`d ≥ 3`) with complexity `p_w(n) = n + d - 1` for all `n ≥ 1` admits asymptotic letter
frequencies, and those frequencies span a `ℚ`-linear subspace of `ℝ` of dimension `2`. -/
theorem hasLetterFreqs_and_freqIrratDim_two_of_quasiSturmian {d : ℕ} (hd : 3 ≤ d)
    {w : ℕ → Fin d} (hw_rec : IsRecurrentOneSided w)
    (hw_comp : ∀ n ≥ 1, oneSidedComplexity w n = n + d - 1) :
    HasLetterFreqs w ∧ freqIrratDim (letterFreq w) = 2 := by
  classical
  obtain ⟨m, w₀, lA, lB, lC, hpart, hw₀, rfl⟩ :=
    (quasi_sturmian_iff_ferenczi_mauduit hd w).mp ⟨hw_rec, hw_comp⟩
  let σ := quasiSturmianSubst lA lB lC
  let z := substInf σ hpart.subst_ne_nil w₀
  have hfreq_z : HasLetterFreqs z := hasLetterFreqs_iff.mpr fun x ↦
    ⟨_, hasLetterFreq_substInf_sturmian σ hpart.subst_ne_nil hw₀ x⟩
  have hfreq_w : HasLetterFreqs (shiftWord m z) := (hasLetterFreqs_shiftWord_iff m z).mpr hfreq_z
  refine ⟨hfreq_w, ?_⟩
  let f₀ := letterFreq w₀ 0; let f₁ := letterFreq w₀ 1
  let L : ℝ := ((σ 0).length : ℝ) * f₀ + ((σ 1).length : ℝ) * f₁
  have hf₀_pos : 0 < f₀ := hw₀.letterFreq_pos 0
  have hf₁_pos : 0 < f₁ := hw₀.letterFreq_pos 1
  have hL_pos : 0 < L := by
    have h0 := List.length_pos_iff.mpr (hpart.subst_ne_nil 0)
    have h1 := List.length_pos_iff.mpr (hpart.subst_ne_nil 1)
    positivity
  have hval : ∀ x : Fin d, letterFreq (shiftWord m z) x =
      (((σ 0).count x : ℝ) * f₀ + ((σ 1).count x : ℝ) * f₁) / L := fun x ↦ by
    rw [letterFreq_shiftWord]
    exact (hasLetterFreq_substInf_sturmian σ hpart.subst_ne_nil hw₀ x).letterFreq_eq
  obtain ⟨hnA, hnB, hnC, hAB, hAC, hBC⟩ := partition_nodup_and_disjoint hpart
  have h_all := (quasiSturmianPartition_iff.mp hpart).2.1
  have h_ab := (quasiSturmianPartition_iff.mp hpart).2.2.2
  have hcount_C : ∀ x ∈ lC, letterFreq (shiftWord m z) x = (f₀ + f₁) / L := fun x hxC ↦ by
    have hxA : x ∉ lA := fun h ↦ hAC h hxC
    have hxB : x ∉ lB := fun h ↦ hBC h hxC
    rw [hval x]; simp [σ, hnC.count, hxC, List.count_eq_zero.mpr hxA, List.count_eq_zero.mpr hxB]
  have hcount_A : ∀ x ∈ lA, letterFreq (shiftWord m z) x = f₀ / L := fun x hxA ↦ by
    have hxC : x ∉ lC := fun h ↦ hAC hxA h
    have hxB : x ∉ lB := fun h ↦ hAB hxA h
    rw [hval x]; simp [σ, hnA.count, hxA, List.count_eq_zero.mpr hxC, List.count_eq_zero.mpr hxB]
  have hcount_B : ∀ x ∈ lB, letterFreq (shiftWord m z) x = f₁ / L := fun x hxB ↦ by
    have hxC : x ∉ lC := fun h ↦ hBC hxB h
    have hxA : x ∉ lA := fun h ↦ hAB h hxB
    rw [hval x]; simp [σ, hnB.count, hxB, List.count_eq_zero.mpr hxC, List.count_eq_zero.mpr hxA]
  let g : Fin 2 → ℝ := fun i ↦ (if i = 0 then f₀ else f₁) / L
  have hspan_eq : Submodule.span ℚ (Set.range (letterFreq (shiftWord m z))) =
      Submodule.span ℚ (Set.range g) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; rw [SetLike.mem_coe]
      have hg0 : g 0 ∈ Submodule.span ℚ (Set.range g) := Submodule.subset_span ⟨0, rfl⟩
      have hg1 : g 1 ∈ Submodule.span ℚ (Set.range g) := Submodule.subset_span ⟨1, rfl⟩
      have hx := h_all x; simp only [List.mem_append] at hx
      rcases hx with (hxA | hxB) | hxC
      · rw [hcount_A x hxA]; simpa [g] using hg0
      · rw [hcount_B x hxB]; simpa [g] using hg1
      · rw [hcount_C x hxC, add_div]
        exact Submodule.add_mem _ (by simpa [g] using hg0) (by simpa [g] using hg1)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe]
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil lC hpart.c_ne_nil
      have hC_mem : (f₀ + f₁) / L ∈ Submodule.span ℚ (Set.range (letterFreq (shiftWord m z))) := by
        rw [← hcount_C c hc]; exact Submodule.subset_span ⟨c, rfl⟩
      have hf₀_mem : f₀ / L ∈ Submodule.span ℚ (Set.range (letterFreq (shiftWord m z))) := by
        rcases h_ab with hA | hB
        · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil lA hA
          rw [← hcount_A a ha]; exact Submodule.subset_span ⟨a, rfl⟩
        · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil lB hB
          have hB_mem : f₁ / L ∈ Submodule.span ℚ (Set.range (letterFreq (shiftWord m z))) := by
            rw [← hcount_B b hb]; exact Submodule.subset_span ⟨b, rfl⟩
          rw [show f₀ / L = (f₀ + f₁) / L - f₁ / L by ring]
          exact Submodule.sub_mem _ hC_mem hB_mem
      have hf₁_mem : f₁ / L ∈ Submodule.span ℚ (Set.range (letterFreq (shiftWord m z))) := by
        rw [show f₁ / L = (f₀ + f₁) / L - f₀ / L by ring]
        exact Submodule.sub_mem _ hC_mem hf₀_mem
      fin_cases i
      · simpa [g] using hf₀_mem
      · simpa [g] using hf₁_mem
  have hli : LinearIndependent ℚ g := by
    rw [Fintype.linearIndependent_iff]; intro coef hsum
    have hsum0 : ∑ i : Fin 2, coef i • letterFreq w₀ i = 0 := by
      have hdiv : ∑ i : Fin 2, coef i • g i = (∑ i : Fin 2, coef i • letterFreq w₀ i) / L := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [g, ↓reduceIte, Fin.reduceEq, Rat.smul_def, f₀, f₁]
        ring
      rw [hdiv, div_eq_zero_iff] at hsum
      exact hsum.resolve_right hL_pos.ne'
    exact (Fintype.linearIndependent_iff.mp
      (areRationallyIndependent_iff.mp hw₀.rationallyIndependent_letterFreq)) coef hsum0
  rw [freqIrratDim_def, hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Chapter 2 §3, Fact 4 (`Valpo_Lecture.tex`, L1285–1288)**: no recurrent `d`-ary word (`d ≥ 3`)
with complexity `p_w(n) = n + d - 1` for all `n ≥ 1` has rationally independent letter
frequencies. -/
theorem not_areRationallyIndependent_letterFreq_of_quasiSturmian {d : ℕ} (hd : 3 ≤ d)
    {w : ℕ → Fin d} (hw_rec : IsRecurrentOneSided w)
    (hw_comp : ∀ n ≥ 1, oneSidedComplexity w n = n + d - 1) :
    ¬ AreRationallyIndependent (letterFreq w) := by
  intro hind
  have hdim2 := (hasLetterFreqs_and_freqIrratDim_two_of_quasiSturmian hd hw_rec hw_comp).2
  have hdimd := freqIrratDim_eq_card_of_rationallyIndependent hind
  rw [Fintype.card_fin] at hdimd
  omega

end QuasiSturmianFrequencies

end Papers.arxiv_2603_07816
