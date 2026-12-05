module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.LocalForcing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Bad-Edge Codegree Bound and Potential Function Estimate

This module formalizes Claims 4.15 and 4.16 and the potential-function double counting from
Section 4.3 of Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`) under standard Lean axioms:

1. **Pairwise bad-edge codegree bound**: `pair_bad_codegree_lt`, proving
   `d_{\mathcal{B}}(\{x, y\}) < \varepsilon_2 n^2` for all distinct vertices `x, y`.
2. **Potential function `badPotential`**: `badPotential`, `badPotential_def`, `badPotential_nonneg`,
   `badPotential_comm`, and the global double-counting upper bound
   `sum_badPotential_le` (`\sum_{E \in \mathcal{B}} \Phi(E) \le 10 |\mathcal{M}|`).
3. **Triple-wise potential lower bound**:
   `sum_badPotential_gt_of_triple`, proving
   `\sum_{E \in \mathcal{B}(T)} \Phi(E) > 10 |\mathcal{B}(T)|`
   whenever `\mathcal{B}(T) \ne \emptyset`.

## Main declarations

- `Papers.arxiv_2606_22828.pair_bad_codegree_lt`
- `Papers.arxiv_2606_22828.badPotential`,
  `Papers.arxiv_2606_22828.badPotential_def`,
  `Papers.arxiv_2606_22828.badPotential_nonneg`,
  `Papers.arxiv_2606_22828.badPotential_comm`
- `Papers.arxiv_2606_22828.sum_badPotential_le`
- `Papers.arxiv_2606_22828.sum_badPotential_gt_of_triple`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{clm:pair-bad}`: `pair_bad_codegree_lt`.
- Potential definition and upper bound (L1463–1478): `badPotential`, `sum_badPotential_le`.
- `\label{clm:B-of-T-all}`: `sum_badPotential_gt_of_triple`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Counting helpers for triple stars, maximal matchings, and selected pairs -/

private lemma sum_setCodegree_insert_le_three_mul {V : Type*} [DecidableEq V]
    {ℳ : Finset (Finset V)} (hℳ : ∀ E ∈ ℳ, #E = 4) {v : V}
    {L : Finset (Finset V)} (hL : ∀ P ∈ L, #P = 2 ∧ v ∉ P) :
    ∑ P ∈ L, setCodegree ℳ (insert v P) ≤ 3 * setCodegree ℳ {v} := by
  have hterm : ∀ P ∈ L,
      setCodegree ℳ (insert v P) =
        ∑ E ∈ ℳ.filter (v ∈ ·), if P ⊆ E.erase v then 1 else 0 := fun P hP ↦ by
    have hvP : v ∉ P := (hL P hP).2
    rw [setCodegree_def, card_filter]
    have h1 : (∑ E ∈ ℳ, if insert v P ⊆ E then 1 else 0) =
        ∑ E ∈ ℳ, if v ∈ E then (if P ⊆ E.erase v then 1 else 0) else 0 := by
      refine sum_congr rfl fun E _ ↦ ?_
      by_cases hvE : v ∈ E <;> by_cases hsub : P ⊆ E.erase v
      · simp [insert_subset_iff, hvE, hsub, hsub.trans (erase_subset _ _)]
      · have hnot : ¬ P ⊆ E := fun hPE ↦ hsub (subset_erase.mpr ⟨hPE, hvP⟩)
        simp [insert_subset_iff, hvE, hsub, hnot]
      · simp [insert_subset_iff, hvE]
      · simp [insert_subset_iff, hvE]
    rw [h1, ← sum_filter]
  rw [sum_congr rfl hterm, sum_comm, setCodegree_singleton, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun E hE ↦ ?_
  have hvE : v ∈ E := (mem_filter.mp hE).2
  have hE4 : #E = 4 := hℳ E (mem_filter.mp hE).1
  have hE3 : #(E.erase v) = 3 := by rw [card_erase_of_mem hvE, hE4]
  have hle : (∑ P ∈ L, if P ⊆ E.erase v then 1 else 0) ≤
      #((E.erase v).powersetCard 2) := by
    rw [← card_filter]
    exact card_le_card fun P hP ↦ mem_powersetCard.mpr
      ⟨(mem_filter.mp hP).2, (hL P (mem_filter.mp hP).1).1⟩
  rwa [card_powersetCard, hE3, show Nat.choose 3 2 = 3 by decide] at hle

private lemma exists_maximal_matching_bound {V : Type*} [Fintype V]
    {L : Finset (Finset V)} (hL : ∀ P ∈ L, #P = 2) :
    ∃ M ⊆ L, (M : Set (Finset V)).Pairwise Disjoint ∧ #L ≤ 2 * #M * Fintype.card V := by
  classical
  let C : Finset (Finset (Finset V)) :=
    L.powerset.filter fun M : Finset (Finset V) ↦ (M : Set (Finset V)).Pairwise Disjoint
  have hC : ∅ ∈ C := by simp [C]
  obtain ⟨M, hMC, hmax⟩ := exists_max_image C Finset.card ⟨∅, hC⟩
  rcases mem_filter.mp hMC with ⟨hML_pow, hMdisj⟩
  have hML : M ⊆ L := mem_powerset.mp hML_pow
  have hmeet : ∀ P ∈ L, ∃ u ∈ M.biUnion id, u ∈ P := fun P hPL ↦ by
    by_contra hnone; push Not at hnone
    have hdisj_all : ∀ Q ∈ M, Disjoint P Q := fun Q hQM ↦
      disjoint_left.mpr fun u huP huQ ↦ hnone u (mem_biUnion.mpr ⟨Q, hQM, huQ⟩) huP
    have hPM : P ∉ M := fun hPM ↦ by
      rcases card_pos.mp (by rw [hL P hPL]; omega) with ⟨u, huP⟩
      exact disjoint_left.mp (hdisj_all P hPM) huP huP
    have hC_ins : insert P M ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hPL hML), ?_⟩
      rw [coe_insert]
      exact hMdisj.insert fun Q hQM _ ↦ ⟨hdisj_all Q hQM, (hdisj_all Q hQM).symm⟩
    have hlt := hmax (insert P M) hC_ins
    rw [card_insert_of_notMem hPM] at hlt
    omega
  let U := M.biUnion id
  have hU_le : #U ≤ 2 * #M := by
    calc #U ≤ ∑ Q ∈ M, #Q := card_biUnion_le
      _ = ∑ _Q ∈ M, 2 := sum_congr rfl fun Q hQ ↦ hL Q (hML hQ)
      _ = 2 * #M := by rw [sum_const, smul_eq_mul, mul_comm]
  have hL_sub : L ⊆ (U ×ˢ (univ : Finset V)).image fun p : V × V ↦ {p.1, p.2} := by
    intro P hPL
    rcases hmeet P hPL with ⟨u, huU, huP⟩
    have hP2 := hL P hPL
    have her_pos : 0 < #(P.erase u) := by rw [card_erase_of_mem huP, hP2]; omega
    rcases card_pos.mp her_pos with ⟨w, hw_er⟩
    obtain ⟨hwu, hwP⟩ := mem_erase.mp hw_er
    have hsub : {u, w} ⊆ P := insert_subset huP (singleton_subset_iff.mpr hwP)
    have heq : {u, w} = P := eq_of_subset_of_card_le hsub (by rw [card_pair hwu.symm, hP2])
    exact mem_image.mpr ⟨(u, w), mem_product.mpr ⟨huU, mem_univ w⟩, heq⟩
  refine ⟨M, hML, hMdisj, ?_⟩
  calc #L ≤ #((U ×ˢ (univ : Finset V)).image fun p : V × V ↦ {p.1, p.2}) := card_le_card hL_sub
    _ ≤ #(U ×ˢ (univ : Finset V)) := card_image_le
    _ = #U * Fintype.card V := by rw [card_product, card_univ]
    _ ≤ (2 * #M) * Fintype.card V := Nat.mul_le_mul_right _ hU_le

private lemma matching_selected_pairs_bound {V : Type*} [DecidableEq V]
    {ℳ : Finset (Finset V)} (hℳ : ∀ E ∈ ℳ, #E = 4) {a b : V}
    {M : Finset (Finset V)} (hM : (M : Set (Finset V)).Pairwise Disjoint)
    (hM_disj : ∀ P ∈ M, Disjoint P {a, b}) (q : Finset V → Finset V)
    (hq : ∀ P ∈ M, ∃ x ∈ ({a, b} : Finset V), ∃ v ∈ P, q P = {x, v}) :
    ∑ P ∈ M, setCodegree ℳ (q P) ≤ 3 * (setCodegree ℳ {a} + setCodegree ℳ {b}) := by
  have hswap : ∑ P ∈ M, setCodegree ℳ (q P) =
      ∑ E ∈ ℳ, ∑ P ∈ M, if q P ⊆ E then 1 else 0 := by
    simp_rw [setCodegree_def, card_filter]
    exact sum_comm
  rw [hswap]
  have hE_bound : ∀ E ∈ ℳ,
      (∑ P ∈ M, if q P ⊆ E then 1 else 0) ≤ if a ∈ E ∨ b ∈ E then 3 else 0 := by
    intro E hE
    rw [← card_filter]
    split_ifs with habE
    · have hex : ∀ P ∈ M.filter (q · ⊆ E), ∃ v ∈ P, q P ⊆ E ∧ v ∈ E \ {a, b} := by
        intro P hP
        obtain ⟨hPM, hqE⟩ := mem_filter.mp hP
        obtain ⟨x, _, v, hvP, hqP⟩ := hq P hPM
        have hvq : v ∈ q P := by rw [hqP]; simp
        exact ⟨v, hvP, hqE, mem_sdiff.mpr ⟨hqE hvq, disjoint_left.mp (hM_disj P hPM) hvP⟩⟩
      choose v_of hv_P _ hv_diff using fun P (hP : P ∈ M.filter (q · ⊆ E)) ↦ hex P hP
      have hcard_inj : #(M.filter (q · ⊆ E)) ≤ #(E \ {a, b}) := by
        refine card_le_card_of_injOn (fun P ↦ if hP : P ∈ M.filter (q · ⊆ E) then v_of P hP else a)
          (fun P hP ↦ by
            have hP' : P ∈ M.filter (q · ⊆ E) := mem_coe.mp hP
            simp only [hP', ↓reduceDIte]
            exact hv_diff P hP')
          (fun P₁ hP₁ P₂ hP₂ hEq ↦ by
            have hP₁' : P₁ ∈ M.filter (q · ⊆ E) := mem_coe.mp hP₁
            have hP₂' : P₂ ∈ M.filter (q · ⊆ E) := mem_coe.mp hP₂
            simp only [hP₁', hP₂', ↓reduceDIte] at hEq
            by_contra hne
            have hdisj := hM (mem_filter.mp hP₁').1 (mem_filter.mp hP₂').1 hne
            exact disjoint_left.mp hdisj (hv_P P₁ hP₁') (hEq ▸ hv_P P₂ hP₂'))
      have h_inter_pos : 1 ≤ #(E ∩ {a, b}) := card_pos.mpr (by
        rcases habE with haE | hbE
        · exact ⟨a, mem_inter.mpr ⟨haE, by simp⟩⟩
        · exact ⟨b, mem_inter.mpr ⟨hbE, by simp⟩⟩)
      have hsplit := card_sdiff_add_card_inter E {a, b}
      have hE4 := hℳ E hE
      omega
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro P hPM hqE
      obtain ⟨x, hx, _, _, hqP⟩ := hq P hPM
      have hxE : x ∈ E := hqE (by rw [hqP]; simp)
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact habE (by tauto)
  calc ∑ E ∈ ℳ, ∑ P ∈ M, (if q P ⊆ E then 1 else 0)
      ≤ ∑ E ∈ ℳ, (if a ∈ E ∨ b ∈ E then 3 else 0) := sum_le_sum hE_bound
    _ = 3 * #(ℳ.filter fun E ↦ a ∈ E ∨ b ∈ E) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ 3 * (#(ℳ.filter (a ∈ ·)) + #(ℳ.filter (b ∈ ·))) := by
        refine Nat.mul_le_mul_left 3 ?_
        have hsub : ℳ.filter (fun E ↦ a ∈ E ∨ b ∈ E) ⊆ ℳ.filter (a ∈ ·) ∪ ℳ.filter (b ∈ ·) := by
          intro E hE; simp only [mem_filter, mem_union] at hE ⊢; tauto
        exact (card_le_card hsub).trans (card_union_le _ _)
    _ = 3 * (setCodegree ℳ {a} + setCodegree ℳ {b}) := by
        rw [setCodegree_singleton, setCodegree_singleton]

/-! ### 2. Pairwise bad-edge codegree bound (Claim 4.15) -/

private lemma card_pair_of_mem_powersetCard {V : Type*} [DecidableEq V] {P : Finset V}
    (hP : #P = 2) : ∃ c d : V, c ≠ d ∧ P = {c, d} := by
  rcases card_eq_two.mp hP with ⟨c, d, hne, rfl⟩
  exact ⟨c, d, hne, rfl⟩

private lemma pair_bad_same_half_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₂ ε₃ : ℝ}
    (hc₀ : 0 < c₀) (_hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hconst_lf : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    (hconst_pair : 48 * ε₃ < c₀ * ε₂)
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {a b : V} (hab : (a ∈ V₁ ∧ b ∈ V₁) ∨ (a ∈ V₂ ∧ b ∈ V₂))
    (L : Finset (Finset V))
    (hL_card : ∀ P ∈ L, #P = 2)
    (hL_disj : ∀ P ∈ L, Disjoint P {a, b})
    (hL_parts : ∀ P ∈ L, ∀ c d : V, P = {c, d} → (c ∈ V₁ ∧ d ∈ V₁) ∨ (c ∈ V₂ ∧ d ∈ V₂))
    (hL_bad : ∀ P ∈ L, P ∪ {a, b} ∈ badEdges H V₁ V₂)
    (hL_size : ε₂ * (Fintype.card V : ℝ) ^ 2 ≤ 2 * (#L : ℝ)) :
    False := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ℳ := missingEdges H V₁ V₂
  have hℳ : ∀ E ∈ ℳ, #E = 4 := fun _ ↦ card_eq_four_of_mem_missingEdges
  let L_blue := L.filter fun P ↦ c₀ * (n : ℝ) ≤ (setCodegree ℳ (insert b P) : ℝ)
  let L_red := L \ L_blue
  by_cases hblue : (#L : ℝ) / 2 ≤ (#L_blue : ℝ)
  · have hsum_ge : (#L_blue : ℝ) * (c₀ * (n : ℝ)) ≤
        ∑ P ∈ L_blue, (setCodegree ℳ (insert b P) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun P hP ↦ (mem_filter.mp hP).2
    have hsum_nat := sum_setCodegree_insert_le_three_mul hℳ (v := b) (L := L_blue) fun P hP ↦ by
      have hPL : P ∈ L := (mem_filter.mp hP).1
      exact ⟨hL_card P hPL, disjoint_right.mp (hL_disj P hPL) (by simp)⟩
    have hsum_le : ∑ P ∈ L_blue, (setCodegree ℳ (insert b P) : ℝ) ≤ 3 * ε₃ * (n : ℝ) ^ 3 := by
      have h1 : ∑ P ∈ L_blue, (setCodegree ℳ (insert b P) : ℝ) ≤ 3 * (setCodegree ℳ {b} : ℝ) := by
        exact_mod_cast hsum_nat
      have h2 := hmiss b
      nlinarith
    have hlow : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ (#L_blue : ℝ) * (c₀ * (n : ℝ)) := by
      have hL4 : ε₂ * (n : ℝ) ^ 2 / 4 ≤ (#L_blue : ℝ) := by linarith
      calc (c₀ * ε₂ / 4) * (n : ℝ) ^ 3
          = (ε₂ * (n : ℝ) ^ 2 / 4) * (c₀ * (n : ℝ)) := by ring
        _ ≤ (#L_blue : ℝ) * (c₀ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hL4 (by positivity)
    have hcmp : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ 3 * ε₃ * (n : ℝ) ^ 3 :=
      hlow.trans (hsum_ge.trans hsum_le)
    have hpow3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
    have hc_le : c₀ * ε₂ ≤ 12 * ε₃ := by
      nlinarith [le_of_mul_le_mul_right (by linarith : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤
        (3 * ε₃) * (n : ℝ) ^ 3) hpow3]
    linarith
  · have hblue_lt : (#L_blue : ℝ) < (#L : ℝ) / 2 := lt_of_not_ge hblue
    have hsplit : #L_blue + #L_red = #L := by
      have h1 := card_sdiff_add_card_eq_card (s := L_blue) (t := L) (filter_subset _ _)
      rwa [add_comm] at h1
    have hsplitR : (#L_blue : ℝ) + (#L_red : ℝ) = (#L : ℝ) := by exact_mod_cast hsplit
    have hred_ge : ε₂ * (n : ℝ) ^ 2 / 4 ≤ (#L_red : ℝ) := by linarith
    obtain ⟨M_red, hM_sub, hM_disj, hM_bound⟩ := exists_maximal_matching_bound (L := L_red)
      fun P hP ↦ hL_card P (mem_sdiff.mp hP).1
    have hM_boundR : (#L_red : ℝ) ≤ 2 * (#M_red : ℝ) * (n : ℝ) := by exact_mod_cast hM_bound
    have hM_ge : ε₂ * (n : ℝ) / 8 ≤ (#M_red : ℝ) := by
      have h1 : (ε₂ * (n : ℝ) / 8) * (n : ℝ) ≤ (#M_red : ℝ) * (n : ℝ) := by linarith
      exact le_of_mul_le_mul_right h1 hn_pos
    have hselect : ∀ P ∈ M_red, ∃ qP : Finset V,
        (∃ x ∈ ({a, b} : Finset V), ∃ v ∈ P, qP = {x, v}) ∧
        c₀ * (n : ℝ) ^ 2 ≤ (setCodegree ℳ qP : ℝ) := by
      intro P hPM
      have hPR : P ∈ L_red := hM_sub hPM
      have hPL : P ∈ L := (mem_sdiff.mp hPR).1
      have hPnb : P ∉ L_blue := (mem_sdiff.mp hPR).2
      obtain ⟨c, d, _, hPcd⟩ := card_pair_of_mem_powersetCard (hL_card P hPL)
      have hcd := hL_parts P hPL c d hPcd
      have hbadP : {a, c, b, d} ∈ badEdges H V₁ V₂ := by
        have hEq : ({a, c, b, d} : Finset V) = P ∪ {a, b} := by
          rw [hPcd]; ext z; simp only [mem_insert, mem_singleton, mem_union]; tauto
        exact hEq ▸ hL_bad P hPL
      have hlt_bcd : (setCodegree ℳ {b, c, d} : ℝ) < c₀ * (n : ℝ) := by
        have hEq : ({b, c, d} : Finset V) = insert b P := by
          rw [hPcd]
        rw [hEq]
        by_contra hge; push Not at hge
        exact hPnb (mem_filter.mpr ⟨hPL, hge⟩)
      rcases local_forcing_same hk hc₀ hε₃ hconst_lf hn hfree hdisj hunion hV₁ hV₂ hmiss
          hab hcd hbadP with h1 | h2 | h3 | h4
      · exact absurd h1 (not_le_of_gt hlt_bcd)
      · exact ⟨{a, c}, ⟨a, by simp, c, by rw [hPcd]; simp, rfl⟩, h2⟩
      · exact ⟨{a, d}, ⟨a, by simp, d, by rw [hPcd]; simp, rfl⟩, h3⟩
      · exact ⟨{b, d}, ⟨b, by simp, d, by rw [hPcd]; simp, rfl⟩, h4⟩
    choose q hq_mem hq_deg using fun P (hP : P ∈ M_red) ↦ hselect P hP
    let q' : Finset V → Finset V := fun P ↦ if hP : P ∈ M_red then q P hP else ∅
    have hsum_ge : (#M_red : ℝ) * (c₀ * (n : ℝ) ^ 2) ≤
        ∑ P ∈ M_red, (setCodegree ℳ (q' P) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun P hP ↦ ?_
      simp only [q', hP, ↓reduceDIte]; exact hq_deg P hP
    have hsum_nat := matching_selected_pairs_bound hℳ hM_disj
      (fun P hP ↦ hL_disj P (mem_sdiff.mp (hM_sub hP)).1) q' fun P hP ↦ by
        simp only [q', hP, ↓reduceDIte]; exact hq_mem P hP
    have hsum_le : ∑ P ∈ M_red, (setCodegree ℳ (q' P) : ℝ) ≤ 6 * ε₃ * (n : ℝ) ^ 3 := by
      have h1 : ∑ P ∈ M_red, (setCodegree ℳ (q' P) : ℝ) ≤
          3 * ((setCodegree ℳ {a} : ℝ) + (setCodegree ℳ {b} : ℝ)) := by exact_mod_cast hsum_nat
      have ha := hmiss a; have hb := hmiss b; linarith only [h1, ha, hb]
    have hlow : (c₀ * ε₂ / 8) * (n : ℝ) ^ 3 ≤ (#M_red : ℝ) * (c₀ * (n : ℝ) ^ 2) := by
      calc (c₀ * ε₂ / 8) * (n : ℝ) ^ 3
          = (ε₂ * (n : ℝ) / 8) * (c₀ * (n : ℝ) ^ 2) := by ring
        _ ≤ (#M_red : ℝ) * (c₀ * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hM_ge (by positivity)
    have hpow3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
    have hle3 : (c₀ * ε₂ / 8) * (n : ℝ) ^ 3 ≤ (6 * ε₃) * (n : ℝ) ^ 3 := by
      linarith only [hlow, hsum_ge, hsum_le]
    have hdiv3 := le_of_mul_le_mul_right hle3 hpow3
    linarith only [hdiv3, hconst_pair]

private lemma pair_bad_codegree_lt_same_aux {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₂ ε₃ : ℝ}
    (hc₀ : 0 < c₀) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hconst_lf : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    (hconst_pair : 48 * ε₃ < c₀ * ε₂)
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {a b : V} (hab_ne : a ≠ b) (ha : a ∈ V₁) (hb : b ∈ V₁)
    (hge : ε₂ * (Fintype.card V : ℝ) ^ 2 ≤ (setCodegree (badEdges H V₁ V₂) {a, b} : ℝ)) :
    False := by
  let L₁₁ := ((V₁ \ {a, b}).powersetCard 2).filter fun P ↦ P ∪ {a, b} ∈ badEdges H V₁ V₂
  let L₂₂ := (V₂.powersetCard 2).filter fun P ↦ P ∪ {a, b} ∈ badEdges H V₁ V₂
  have hcodeg_le : setCodegree (badEdges H V₁ V₂) {a, b} ≤ #L₁₁ + #L₂₂ := by
    rw [setCodegree_def]
    refine (card_le_card_of_injOn (fun E ↦ E \ {a, b}) (fun E hE ↦ ?_)
      (fun E₁ hE₁ E₂ hE₂ hEq ↦ ?_)).trans (card_union_le L₁₁ L₂₂)
    · obtain ⟨hEbad, habE⟩ := mem_filter.mp (mem_coe.mp hE)
      have hE4 := card_eq_four_of_mem_badEdges hEbad
      have hnot_odd : ¬ Odd #(E ∩ V₁) := fun hodd ↦
        (mem_badEdges_iff.mp hEbad).2
          (mem_oddBipartite_edges_iff.mpr ⟨hunion ▸ subset_univ E, hE4, hodd⟩)
      have hsub_V₁ : {a, b} ⊆ E ∩ V₁ :=
        subset_inter habE (insert_subset ha (singleton_subset_iff.mpr hb))
      have hge2 : 2 ≤ #(E ∩ V₁) := (card_pair hab_ne).symm.trans_le (card_le_card hsub_V₁)
      have hle4 : #(E ∩ V₁) ≤ 4 := hE4 ▸ card_le_card inter_subset_left
      have heven : #(E ∩ V₁) = 2 ∨ #(E ∩ V₁) = 4 := by rw [Nat.odd_iff] at hnot_odd; omega
      have hP2 : #(E \ {a, b}) = 2 := by
        rw [card_sdiff_of_subset habE, hE4, card_pair hab_ne]
      have hP_union : (E \ {a, b}) ∪ {a, b} = E := sdiff_union_of_subset habE
      rcases heven with hc2 | hc4
      · have hEV₁ : E ∩ V₁ = {a, b} :=
          (eq_of_subset_of_card_le hsub_V₁ (by rw [hc2, card_pair hab_ne])).symm
        have hP_V₂ : E \ {a, b} ⊆ V₂ := fun x hx ↦ by
          obtain ⟨hxE, hxab⟩ := mem_sdiff.mp hx
          have hxV₁ : x ∉ V₁ := fun hx1 ↦ hxab (hEV₁ ▸ mem_inter.mpr ⟨hxE, hx1⟩)
          exact (mem_union.mp (hunion ▸ mem_univ x)).resolve_left hxV₁
        exact mem_coe.mpr (mem_union_right _ (mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨hP_V₂, hP2⟩, hP_union.symm ▸ hEbad⟩))
      · have hEV₁_eq : E ∩ V₁ = E :=
          eq_of_subset_of_card_le inter_subset_left (by rw [hc4, hE4])
        have hE_V₁ : E ⊆ V₁ := hEV₁_eq ▸ inter_subset_right
        exact mem_coe.mpr (mem_union_left _ (mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff hE_V₁ Subset.rfl, hP2⟩, hP_union.symm ▸ hEbad⟩))
    · have h1 := (mem_filter.mp (mem_coe.mp hE₁)).2
      have h2 := (mem_filter.mp (mem_coe.mp hE₂)).2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2]
      exact congrArg (· ∪ {a, b}) hEq
  have hcodeg_R : (#L₁₁ : ℝ) + (#L₂₂ : ℝ) ≥ ε₂ * (Fintype.card V : ℝ) ^ 2 := by
    exact hge.trans (by exact_mod_cast hcodeg_le)
  rcases le_total #L₂₂ #L₁₁ with hle | hle
  · have hleR : (#L₂₂ : ℝ) ≤ (#L₁₁ : ℝ) := by exact_mod_cast hle
    refine pair_bad_same_half_absurd hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree hdisj hunion
      hV₁ hV₂ hmiss (Or.inl ⟨ha, hb⟩) L₁₁
      (fun P hP ↦ (mem_powersetCard.mp (mem_filter.mp hP).1).2)
      (fun P hP ↦ disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp (mem_filter.mp hP).1).1)
      (fun P hP c d hPcd ↦ by
        have hsub : P ⊆ V₁ \ {a, b} := (mem_powersetCard.mp (mem_filter.mp hP).1).1
        rw [hPcd] at hsub
        exact Or.inl ⟨(mem_sdiff.mp (hsub (by simp))).1, (mem_sdiff.mp (hsub (by simp))).1⟩)
      (fun P hP ↦ (mem_filter.mp hP).2) (by linarith only [hcodeg_R, hleR])
  · have hleR : (#L₁₁ : ℝ) ≤ (#L₂₂ : ℝ) := by exact_mod_cast hle
    refine pair_bad_same_half_absurd hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree hdisj hunion
      hV₁ hV₂ hmiss (Or.inl ⟨ha, hb⟩) L₂₂
      (fun P hP ↦ (mem_powersetCard.mp (mem_filter.mp hP).1).2)
      (fun P hP ↦ (disjoint_right.mpr fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact disjoint_left.mp hdisj ha
        · exact disjoint_left.mp hdisj hb).mono_left (mem_powersetCard.mp (mem_filter.mp hP).1).1)
      (fun P hP c d hPcd ↦ by
        have hsub : P ⊆ V₂ := (mem_powersetCard.mp (mem_filter.mp hP).1).1
        rw [hPcd] at hsub
        exact Or.inr ⟨hsub (by simp), hsub (by simp)⟩)
      (fun P hP ↦ (mem_filter.mp hP).2) (by linarith only [hcodeg_R, hleR])

private lemma pair_bad_codegree_lt_cross_aux {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₂ ε₃ : ℝ}
    (hc₀ : 0 < c₀) (_hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hconst_lf : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    (hconst_pair : 48 * ε₃ < c₀ * ε₂)
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {a b : V} (ha : a ∈ V₁) (hb : b ∈ V₂)
    (hge : ε₂ * (Fintype.card V : ℝ) ^ 2 ≤ (setCodegree (badEdges H V₁ V₂) {a, b} : ℝ)) :
    False := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hab_ne : a ≠ b := fun h ↦ disjoint_left.mp hdisj ha (h ▸ hb)
  let L₁₂ := (((V₁.erase a) ×ˢ (V₂.erase b)).image fun p : V × V ↦ {p.1, p.2}).filter
    fun P ↦ P ∪ {a, b} ∈ badEdges H V₁ V₂
  have hL₁₂_decomp : ∀ P ∈ L₁₂, ∃ c ∈ V₁.erase a, ∃ d ∈ V₂.erase b, P = {c, d} := fun P hP ↦ by
    obtain ⟨c, d⟩ := mem_image.mp (mem_filter.mp hP).1
    rcases c with ⟨c₀', d₀'⟩
    have hmem := mem_product.mp d.1
    exact ⟨c₀', hmem.1, d₀', hmem.2, d.2.symm⟩
  have hL₁₂_card : ∀ P ∈ L₁₂, #P = 2 := fun P hP ↦ by
    obtain ⟨c, hc, d, hd, rfl⟩ := hL₁₂_decomp P hP
    exact card_pair fun h ↦ disjoint_left.mp hdisj (mem_erase.mp hc).2 (h ▸ (mem_erase.mp hd).2)
  have hL₁₂_disj : ∀ P ∈ L₁₂, Disjoint P {a, b} := fun P hP ↦ by
    obtain ⟨c, hc, d, hd, rfl⟩ := hL₁₂_decomp P hP
    rw [disjoint_left]; intro x hx habx
    simp only [mem_insert, mem_singleton] at hx habx
    rcases hx with rfl | rfl <;> rcases habx with rfl | rfl
    · exact (mem_erase.mp hc).1 rfl
    · exact disjoint_left.mp hdisj (mem_erase.mp hc).2 hb
    · exact disjoint_left.mp hdisj ha (mem_erase.mp hd).2
    · exact (mem_erase.mp hd).1 rfl
  have hcodeg_le : setCodegree (badEdges H V₁ V₂) {a, b} ≤ #L₁₂ := by
    rw [setCodegree_def]
    refine card_le_card_of_injOn (fun E ↦ E \ {a, b}) (fun E hE ↦ ?_)
      (fun E₁ hE₁ E₂ hE₂ hEq ↦ ?_)
    · obtain ⟨hEbad, habE⟩ := mem_filter.mp (mem_coe.mp hE)
      have hE4 := card_eq_four_of_mem_badEdges hEbad
      have hnot_odd : ¬ Odd #(E ∩ V₁) := fun hodd ↦
        (mem_badEdges_iff.mp hEbad).2
          (mem_oddBipartite_edges_iff.mpr ⟨hunion ▸ subset_univ E, hE4, hodd⟩)
      have hsum : #(E ∩ V₁) + #(E ∩ V₂) = 4 := by
        rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hunion, inter_univ, hE4]
      have ha1 : 1 ≤ #(E ∩ V₁) := card_pos.mpr ⟨a, mem_inter.mpr ⟨habE (by simp), ha⟩⟩
      have hb2 : 1 ≤ #(E ∩ V₂) := card_pos.mpr ⟨b, mem_inter.mpr ⟨habE (by simp), hb⟩⟩
      have hc2 : #(E ∩ V₁) = 2 ∧ #(E ∩ V₂) = 2 := by rw [Nat.odd_iff] at hnot_odd; omega
      have hc_pos : 0 < #((E ∩ V₁).erase a) := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨habE (by simp), ha⟩), hc2.1]; omega
      have hd_pos : 0 < #((E ∩ V₂).erase b) := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨habE (by simp), hb⟩), hc2.2]; omega
      rcases card_pos.mp hc_pos with ⟨c, hc⟩
      rcases card_pos.mp hd_pos with ⟨d, hd⟩
      rcases mem_erase.mp hc with ⟨hca, hc_inter⟩
      rcases mem_inter.mp hc_inter with ⟨hcE, hc1⟩
      rcases mem_erase.mp hd with ⟨hdb, hd_inter⟩
      rcases mem_inter.mp hd_inter with ⟨hdE, hd2⟩
      have hcd_ne : c ≠ d := fun h ↦ disjoint_left.mp hdisj hc1 (h ▸ hd2)
      have hcb_ne : c ≠ b := fun h ↦ disjoint_left.mp hdisj hc1 (h ▸ hb)
      have hda_ne : d ≠ a := fun h ↦ disjoint_left.mp hdisj (h ▸ ha) hd2
      have hsub : {c, d} ⊆ E \ {a, b} := insert_subset
        (mem_sdiff.mpr ⟨hcE, by simp [hca, hcb_ne]⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hdE, by simp [hda_ne, hdb]⟩))
      have hP2 : #(E \ {a, b}) = 2 := by rw [card_sdiff_of_subset habE, hE4, card_pair hab_ne]
      have hEq_cd : ({c, d} : Finset V) = E \ {a, b} :=
        eq_of_subset_of_card_le hsub (by rw [card_pair hcd_ne, hP2])
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨(c, d),
        mem_product.mpr ⟨mem_erase.mpr ⟨hca, hc1⟩, mem_erase.mpr ⟨hdb, hd2⟩⟩, hEq_cd⟩, ?_⟩)
      rwa [sdiff_union_of_subset habE]
    · have h1 := (mem_filter.mp (mem_coe.mp hE₁)).2
      have h2 := (mem_filter.mp (mem_coe.mp hE₂)).2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2]
      exact congrArg (· ∪ {a, b}) hEq
  have hL₁₂_ge : ε₂ * (n : ℝ) ^ 2 ≤ (#L₁₂ : ℝ) := hge.trans (by exact_mod_cast hcodeg_le)
  let ℳ := missingEdges H V₁ V₂
  have hℳ : ∀ E ∈ ℳ, #E = 4 := fun _ ↦ card_eq_four_of_mem_missingEdges
  let L_I := L₁₂.filter fun P ↦ c₀ * (n : ℝ) ≤ (setCodegree ℳ (insert b P) : ℝ)
  let L_II := L₁₂.filter fun P ↦ c₀ * (n : ℝ) ≤ (setCodegree ℳ (insert a P) : ℝ)
  let L_R := L₁₂ \ (L_I ∪ L_II)
  by_cases hI : (#L₁₂ : ℝ) / 4 ≤ (#L_I : ℝ)
  · have hsum_ge : (#L_I : ℝ) * (c₀ * (n : ℝ)) ≤ ∑ P ∈ L_I, (setCodegree ℳ (insert b P) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun P hP ↦ (mem_filter.mp hP).2
    have hsum_nat := sum_setCodegree_insert_le_three_mul hℳ (v := b) (L := L_I) fun P hP ↦ by
      have hPL := (mem_filter.mp hP).1
      exact ⟨hL₁₂_card P hPL, disjoint_right.mp (hL₁₂_disj P hPL) (by simp)⟩
    have hsum_le : ∑ P ∈ L_I, (setCodegree ℳ (insert b P) : ℝ) ≤ 3 * ε₃ * (n : ℝ) ^ 3 := by
      have h1 : ∑ P ∈ L_I, (setCodegree ℳ (insert b P) : ℝ) ≤ 3 * (setCodegree ℳ {b} : ℝ) := by
        exact_mod_cast hsum_nat
      have hb_le := hmiss b
      nlinarith only [h1, hb_le]
    have hlow : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ (#L_I : ℝ) * (c₀ * (n : ℝ)) := by
      have hI_ge : ε₂ * (n : ℝ) ^ 2 / 4 ≤ (#L_I : ℝ) := by linarith only [hI, hL₁₂_ge]
      calc (c₀ * ε₂ / 4) * (n : ℝ) ^ 3
          = (ε₂ * (n : ℝ) ^ 2 / 4) * (c₀ * (n : ℝ)) := by ring
        _ ≤ (#L_I : ℝ) * (c₀ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hI_ge (by positivity)
    have hpow3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
    have hle3 : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ (3 * ε₃) * (n : ℝ) ^ 3 := by
      linarith only [hlow, hsum_ge, hsum_le]
    have hdiv3 := le_of_mul_le_mul_right hle3 hpow3
    linarith only [hdiv3, hconst_pair, hε₃]
  · by_cases hII : (#L₁₂ : ℝ) / 4 ≤ (#L_II : ℝ)
    · have hsum_ge : (#L_II : ℝ) * (c₀ * (n : ℝ)) ≤
          ∑ P ∈ L_II, (setCodegree ℳ (insert a P) : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun P hP ↦ (mem_filter.mp hP).2
      have hsum_nat := sum_setCodegree_insert_le_three_mul hℳ (v := a) (L := L_II) fun P hP ↦ by
        have hPL := (mem_filter.mp hP).1
        exact ⟨hL₁₂_card P hPL, disjoint_right.mp (hL₁₂_disj P hPL) (by simp)⟩
      have hsum_le : ∑ P ∈ L_II, (setCodegree ℳ (insert a P) : ℝ) ≤ 3 * ε₃ * (n : ℝ) ^ 3 := by
        have h1 : ∑ P ∈ L_II, (setCodegree ℳ (insert a P) : ℝ) ≤ 3 * (setCodegree ℳ {a} : ℝ) := by
          exact_mod_cast hsum_nat
        have ha_le := hmiss a
        nlinarith only [h1, ha_le]
      have hlow : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ (#L_II : ℝ) * (c₀ * (n : ℝ)) := by
        have hII_ge : ε₂ * (n : ℝ) ^ 2 / 4 ≤ (#L_II : ℝ) := by linarith only [hII, hL₁₂_ge]
        calc (c₀ * ε₂ / 4) * (n : ℝ) ^ 3
            = (ε₂ * (n : ℝ) ^ 2 / 4) * (c₀ * (n : ℝ)) := by ring
          _ ≤ (#L_II : ℝ) * (c₀ * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hII_ge (by positivity)
      have hpow3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      have hle3 : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ (3 * ε₃) * (n : ℝ) ^ 3 := by
        linarith only [hlow, hsum_ge, hsum_le]
      have hdiv3 := le_of_mul_le_mul_right hle3 hpow3
      linarith only [hdiv3, hconst_pair, hε₃]
    · have hI_lt : (#L_I : ℝ) < (#L₁₂ : ℝ) / 4 := lt_of_not_ge hI
      have hII_lt : (#L_II : ℝ) < (#L₁₂ : ℝ) / 4 := lt_of_not_ge hII
      have hsplit : #(L_I ∪ L_II) + #L_R = #L₁₂ := by
        have h1 := card_sdiff_add_card_eq_card (s := L_I ∪ L_II) (t := L₁₂)
          (union_subset (filter_subset _ _) (filter_subset _ _))
        rwa [add_comm] at h1
      have hR_ge : ε₂ * (n : ℝ) ^ 2 / 2 ≤ (#L_R : ℝ) := by
        have h1 : (#(L_I ∪ L_II) : ℝ) ≤ (#L_I : ℝ) + (#L_II : ℝ) := by
          exact_mod_cast card_union_le L_I L_II
        have h2 : (#(L_I ∪ L_II) : ℝ) + (#L_R : ℝ) = (#L₁₂ : ℝ) := by exact_mod_cast hsplit
        linarith only [h1, h2, hI_lt, hII_lt, hL₁₂_ge]
      obtain ⟨M_R, hM_sub, hM_disj, hM_bound⟩ := exists_maximal_matching_bound (L := L_R)
        fun P hP ↦ hL₁₂_card P (mem_sdiff.mp hP).1
      have hM_boundR : (#L_R : ℝ) ≤ 2 * (#M_R : ℝ) * (n : ℝ) := by exact_mod_cast hM_bound
      have hM_ge : ε₂ * (n : ℝ) / 4 ≤ (#M_R : ℝ) := by
        have h1 : (ε₂ * (n : ℝ) / 4) * (n : ℝ) ≤ (#M_R : ℝ) * (n : ℝ) := by
          linarith only [hR_ge, hM_boundR]
        exact le_of_mul_le_mul_right h1 hn_pos
      have hselect : ∀ P ∈ M_R, ∃ qP : Finset V,
          (∃ x ∈ ({a, b} : Finset V), ∃ v ∈ P, qP = {x, v}) ∧
          c₀ * (n : ℝ) ^ 2 ≤ (setCodegree ℳ qP : ℝ) := by
        intro P hPM
        have hPR := hM_sub hPM
        have hPL := (mem_sdiff.mp hPR).1
        have hP_not := (mem_sdiff.mp hPR).2
        obtain ⟨c, hc, d, hd, hPcd⟩ := hL₁₂_decomp P hPL
        have hbadP : {a, c, d, b} ∈ badEdges H V₁ V₂ := by
          have hEq : ({a, c, d, b} : Finset V) = P ∪ {a, b} := by
            rw [hPcd]; ext z; simp only [mem_insert, mem_singleton, mem_union]; tauto
          exact hEq ▸ (mem_filter.mp hPL).2
        have hcdb : (setCodegree ℳ {c, d, b} : ℝ) < c₀ * (n : ℝ) := by
          have hEq : ({c, d, b} : Finset V) = insert b P := by
            rw [hPcd]; ext z; simp only [mem_insert, mem_singleton]; tauto
          rw [hEq]; by_contra hge; push Not at hge
          exact hP_not (mem_union_left _ (mem_filter.mpr ⟨hPL, hge⟩))
        have hacd : (setCodegree ℳ {a, c, d} : ℝ) < c₀ * (n : ℝ) := by
          have hEq : ({a, c, d} : Finset V) = insert a P := by rw [hPcd]
          rw [hEq]; by_contra hge; push Not at hge
          exact hP_not (mem_union_right _ (mem_filter.mpr ⟨hPL, hge⟩))
        rcases local_forcing_cross hk hc₀ hε₃ hconst_lf hn hfree hdisj hunion hV₁ hV₂ hmiss
            (Or.inl ⟨ha, (mem_erase.mp hc).2, hb, (mem_erase.mp hd).2⟩) hbadP with
            h1 | h2 | h3 | h4
        · exact absurd h1 (not_le_of_gt hcdb)
        · exact absurd h2 (not_le_of_gt hacd)
        · exact ⟨{a, c}, ⟨a, by simp, c, by rw [hPcd]; simp, rfl⟩, h3⟩
        · exact ⟨{b, d}, ⟨b, by simp, d, by rw [hPcd]; simp, rfl⟩, h4⟩
      choose q hq_mem hq_deg using fun P (hP : P ∈ M_R) ↦ hselect P hP
      let q' : Finset V → Finset V := fun P ↦ if hP : P ∈ M_R then q P hP else ∅
      have hsum_ge : (#M_R : ℝ) * (c₀ * (n : ℝ) ^ 2) ≤
          ∑ P ∈ M_R, (setCodegree ℳ (q' P) : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun P hP ↦ ?_
        simp only [q', hP, ↓reduceDIte]; exact hq_deg P hP
      have hsum_nat := matching_selected_pairs_bound hℳ hM_disj
        (fun P hP ↦ hL₁₂_disj P (mem_sdiff.mp (hM_sub hP)).1) q' fun P hP ↦ by
          simp only [q', hP, ↓reduceDIte]; exact hq_mem P hP
      have hsum_le : ∑ P ∈ M_R, (setCodegree ℳ (q' P) : ℝ) ≤ 6 * ε₃ * (n : ℝ) ^ 3 := by
        have h1 : ∑ P ∈ M_R, (setCodegree ℳ (q' P) : ℝ) ≤
            3 * ((setCodegree ℳ {a} : ℝ) + (setCodegree ℳ {b} : ℝ)) := by exact_mod_cast hsum_nat
        have ha_le := hmiss a; have hb_le := hmiss b
        linarith only [h1, ha_le, hb_le]
      have hlow : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ (#M_R : ℝ) * (c₀ * (n : ℝ) ^ 2) := by
        calc (c₀ * ε₂ / 4) * (n : ℝ) ^ 3
            = (ε₂ * (n : ℝ) / 4) * (c₀ * (n : ℝ) ^ 2) := by ring
          _ ≤ (#M_R : ℝ) * (c₀ * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hM_ge (by positivity)
      have hpow3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      have hle3 : (c₀ * ε₂ / 4) * (n : ℝ) ^ 3 ≤ (6 * ε₃) * (n : ℝ) ^ 3 := by
        linarith only [hlow, hsum_ge, hsum_le]
      have hdiv3 := le_of_mul_le_mul_right hle3 hpow3
      linarith only [hdiv3, hconst_pair, hε₃]

/-- **Claim 4.15**: for every pair of distinct vertices `x ≠ y`, the
bad-edge codegree `d_{\mathcal{B}}(\{x, y\})` is strictly smaller than `ε₂ * n^2`. -/
theorem pair_bad_codegree_lt {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₂ ε₃ : ℝ}
    (hc₀ : 0 < c₀) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hconst_lf : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    (hconst_pair : 48 * ε₃ < c₀ * ε₂)
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {x y : V} (hxy : x ≠ y) :
    (setCodegree (badEdges H V₁ V₂) {x, y} : ℝ) < ε₂ * (Fintype.card V : ℝ) ^ 2 := by
  by_contra hge; push Not at hge
  rcases mem_union.mp (hunion ▸ mem_univ x) with hx1 | hx2 <;>
    rcases mem_union.mp (hunion ▸ mem_univ y) with hy1 | hy2
  · exact pair_bad_codegree_lt_same_aux hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree hdisj
      hunion hV₁ hV₂ hmiss hxy hx1 hy1 hge
  · exact pair_bad_codegree_lt_cross_aux hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree hdisj
      hunion hV₁ hV₂ hmiss hx1 hy2 hge
  · rw [pair_comm x y] at hge
    exact pair_bad_codegree_lt_cross_aux hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree hdisj
      hunion hV₁ hV₂ hmiss hy1 hx2 hge
  · rw [badEdges_comm H hdisj] at hge
    rw [missingEdges_comm H hdisj] at hmiss
    exact pair_bad_codegree_lt_same_aux hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree hdisj.symm
      (union_comm V₁ V₂ ▸ hunion) hV₂ hV₁ hmiss hxy hx2 hy2 hge

/-! ### 3. Potential function `\Phi(E)` and triple-wise lower bound (Claim 4.16) -/

/-- The potential function `\Phi(E)` of a `4`-subset `E` relative to `(H, V₁, V₂)`:
`\sum_{e \in \binom{E}{2}} d_{\mathcal{M}}(e) / d_{\mathcal{B}}(e) +
 \sum_{f \in \binom{E}{3}} d_{\mathcal{M}}(f) / d_{\mathcal{B}}(f)`. -/
noncomputable def badPotential {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V)
    (V₁ V₂ : Finset V) (E : Finset V) : ℝ :=
  (∑ e ∈ E.powersetCard 2,
    (setCodegree (missingEdges H V₁ V₂) e : ℝ) / (setCodegree (badEdges H V₁ V₂) e : ℝ)) +
  (∑ f ∈ E.powersetCard 3,
    (setCodegree (missingEdges H V₁ V₂) f : ℝ) / (setCodegree (badEdges H V₁ V₂) f : ℝ))

/-- Definitional unfolding of `badPotential H V₁ V₂ E`. -/
lemma badPotential_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V)
    (V₁ V₂ : Finset V) (E : Finset V) :
    badPotential H V₁ V₂ E =
      (∑ e ∈ E.powersetCard 2,
        (setCodegree (missingEdges H V₁ V₂) e : ℝ) / (setCodegree (badEdges H V₁ V₂) e : ℝ)) +
      (∑ f ∈ E.powersetCard 3,
        (setCodegree (missingEdges H V₁ V₂) f : ℝ) / (setCodegree (badEdges H V₁ V₂) f : ℝ)) := by
  rfl

/-- Nonnegativity of `badPotential`. -/
lemma badPotential_nonneg {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V)
    (V₁ V₂ : Finset V) (E : Finset V) : 0 ≤ badPotential H V₁ V₂ E := by
  rw [badPotential_def]
  exact add_nonneg (sum_nonneg fun _ _ ↦ by positivity) (sum_nonneg fun _ _ ↦ by positivity)

/-- Swapping disjoint parts `V₁` and `V₂` leaves `badPotential H V₁ V₂ E` unchanged. -/
lemma badPotential_comm {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (E : Finset V) :
    badPotential H V₁ V₂ E = badPotential H V₂ V₁ E := by
  rw [badPotential_def, badPotential_def, missingEdges_comm H hdisj, badEdges_comm H hdisj]

private lemma sum_powersetCard_div_codegree_le {V : Type*} [Fintype V] [DecidableEq V]
    (ℬ ℳ : Finset (Finset V)) (r : ℕ) :
    (∑ E ∈ ℬ, ∑ s ∈ E.powersetCard r, (setCodegree ℳ s : ℝ) / (setCodegree ℬ s : ℝ)) ≤
      ∑ s ∈ (univ : Finset V).powersetCard r, (setCodegree ℳ s : ℝ) := by
  have hrew : ∀ E ∈ ℬ, (∑ s ∈ E.powersetCard r,
        (setCodegree ℳ s : ℝ) / (setCodegree ℬ s : ℝ)) =
      ∑ s ∈ (univ : Finset V).powersetCard r,
        if s ⊆ E then (setCodegree ℳ s : ℝ) / (setCodegree ℬ s : ℝ) else 0 := fun E _ ↦ by
    rw [← sum_filter]
    refine sum_congr (by ext s; simp [mem_powersetCard, mem_filter, and_comm]) fun _ _ ↦ rfl
  rw [sum_congr rfl hrew, sum_comm]
  refine sum_le_sum fun s _ ↦ ?_
  rw [← sum_filter, sum_const, ← setCodegree_def, nsmul_eq_mul]
  by_cases h0 : setCodegree ℬ s = 0
  · simp only [h0, Nat.cast_zero, zero_mul, Nat.cast_nonneg]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]

private lemma sum_powersetCard_setCodegree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (ℳ : Finset (Finset V)) (hℳ : ∀ E ∈ ℳ, #E = 4) (r : ℕ) :
    (∑ s ∈ (univ : Finset V).powersetCard r, (setCodegree ℳ s : ℝ)) =
      (Nat.choose 4 r : ℝ) * (#ℳ : ℝ) := by
  have hnat : ∑ s ∈ (univ : Finset V).powersetCard r, setCodegree ℳ s =
      Nat.choose 4 r * #ℳ := by
    simp_rw [setCodegree_def, card_filter]
    rw [sum_comm]
    calc ∑ E ∈ ℳ, ∑ s ∈ (univ : Finset V).powersetCard r, (if s ⊆ E then 1 else 0)
        = ∑ E ∈ ℳ, #(E.powersetCard r) := sum_congr rfl fun E _ ↦ by
          rw [← card_filter]
          congr 1; ext s; simp [mem_powersetCard, mem_filter, and_comm]
      _ = ∑ E ∈ ℳ, Nat.choose 4 r := sum_congr rfl fun E hE ↦ by
          rw [card_powersetCard, hℳ E hE]
      _ = Nat.choose 4 r * #ℳ := by rw [sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast hnat

/-- Global double-counting upper bound on the potential sum:
`\sum_{E \in \mathcal{B}} \Phi(E) \le 10 |\mathcal{M}|`. -/
theorem sum_badPotential_le {V : Type*} [Finite V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    (∑ E ∈ badEdges H V₁ V₂, badPotential H V₁ V₂ E) ≤ 10 * (#(missingEdges H V₁ V₂) : ℝ) := by
  cases nonempty_fintype V
  let ℬ := badEdges H V₁ V₂
  let ℳ := missingEdges H V₁ V₂
  have hℳ : ∀ E ∈ ℳ, #E = 4 := fun _ ↦ card_eq_four_of_mem_missingEdges
  simp_rw [badPotential_def]
  rw [sum_add_distrib]
  have h2 := (sum_powersetCard_div_codegree_le ℬ ℳ 2).trans_eq
    (sum_powersetCard_setCodegree_eq ℳ hℳ 2)
  have h3 := (sum_powersetCard_div_codegree_le ℬ ℳ 3).trans_eq
    (sum_powersetCard_setCodegree_eq ℳ hℳ 3)
  have hc2 : (Nat.choose 4 2 : ℝ) = 6 := by
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  have hc3 : (Nat.choose 4 3 : ℝ) = 4 := by
    rw [show Nat.choose 4 3 = 4 by decide]; norm_num
  rw [hc2] at h2
  rw [hc3] at h3
  linarith

private lemma badPotential_ge_triple {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ E f : Finset V}
    (hf : f ∈ E.powersetCard 3) :
    (setCodegree (missingEdges H V₁ V₂) f : ℝ) / (setCodegree (badEdges H V₁ V₂) f : ℝ) ≤
      badPotential H V₁ V₂ E := by
  rw [badPotential_def]
  have h1 : (setCodegree (missingEdges H V₁ V₂) f : ℝ) / (setCodegree (badEdges H V₁ V₂) f : ℝ) ≤
      ∑ g ∈ E.powersetCard 3,
        (setCodegree (missingEdges H V₁ V₂) g : ℝ) / (setCodegree (badEdges H V₁ V₂) g : ℝ) :=
    single_le_sum (f := fun g ↦ (setCodegree (missingEdges H V₁ V₂) g : ℝ) /
        (setCodegree (badEdges H V₁ V₂) g : ℝ))
      (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hf
  have h2 : 0 ≤ ∑ e ∈ E.powersetCard 2,
      (setCodegree (missingEdges H V₁ V₂) e : ℝ) / (setCodegree (badEdges H V₁ V₂) e : ℝ) :=
    sum_nonneg fun _ _ ↦ by positivity
  linarith

private lemma badPotential_ge_pair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ E e : Finset V}
    (he : e ∈ E.powersetCard 2) :
    (setCodegree (missingEdges H V₁ V₂) e : ℝ) / (setCodegree (badEdges H V₁ V₂) e : ℝ) ≤
      badPotential H V₁ V₂ E := by
  rw [badPotential_def]
  have h1 : (setCodegree (missingEdges H V₁ V₂) e : ℝ) / (setCodegree (badEdges H V₁ V₂) e : ℝ) ≤
      ∑ e' ∈ E.powersetCard 2,
        (setCodegree (missingEdges H V₁ V₂) e' : ℝ) / (setCodegree (badEdges H V₁ V₂) e' : ℝ) :=
    single_le_sum (f := fun e' ↦ (setCodegree (missingEdges H V₁ V₂) e' : ℝ) /
        (setCodegree (badEdges H V₁ V₂) e' : ℝ))
      (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) he
  have h2 : 0 ≤ ∑ f ∈ E.powersetCard 3,
      (setCodegree (missingEdges H V₁ V₂) f : ℝ) / (setCodegree (badEdges H V₁ V₂) f : ℝ) :=
    sum_nonneg fun _ _ ↦ by positivity
  linarith

private lemma badPotential_ge_of_pair_codegree {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₁ ε₂ ε₃ : ℝ}
    (hc₀ : 0 < c₀) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hconst_lf : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    (hconst_pair : 48 * ε₃ < c₀ * ε₂)
    (hconst_pot2 : 2 * ε₂ ≤ ε₁ ^ 3)
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {E : Finset V} (hEB : E ∈ badEdges H V₁ V₂) {x y : V} (hxy : x ≠ y)
    (hxE : x ∈ E) (hyE : y ∈ E)
    (hℳ_xy : c₀ * (Fintype.card V : ℝ) ^ 2 ≤
      (setCodegree (missingEdges H V₁ V₂) {x, y} : ℝ)) :
    c₀ / ε₁ < badPotential H V₁ V₂ E := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsub : {x, y} ⊆ E := insert_subset hxE (singleton_subset_iff.mpr hyE)
  have hmem2 : {x, y} ∈ E.powersetCard 2 := mem_powersetCard.mpr ⟨hsub, card_pair hxy⟩
  have hpos_B : (0 : ℝ) < (setCodegree (badEdges H V₁ V₂) {x, y} : ℝ) := by
    rw [setCodegree_def]
    exact_mod_cast card_pos.mpr ⟨E, mem_filter.mpr ⟨hEB, hsub⟩⟩
  have hlt_B := pair_bad_codegree_lt hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree hdisj hunion
    hV₁ hV₂ hmiss hxy
  have hε₂_lt_ε₁ : ε₂ < ε₁ := by
    have h1 : ε₁ ^ 3 ≤ ε₁ := by
      calc ε₁ ^ 3 = ε₁ * ε₁ ^ 2 := by ring
        _ ≤ ε₁ * 1 := by nlinarith [sq_nonneg ε₁]
        _ = ε₁ := by ring
    linarith
  have hlt1 : c₀ / ε₁ < c₀ / ε₂ :=
    div_lt_div_of_pos_left hc₀ hε₂ hε₂_lt_ε₁
  have hlt2 : c₀ / ε₂ <
      (setCodegree (missingEdges H V₁ V₂) {x, y} : ℝ) /
        (setCodegree (badEdges H V₁ V₂) {x, y} : ℝ) := by
    have heq : c₀ / ε₂ = (c₀ * (n : ℝ) ^ 2) / (ε₂ * (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne']
    rw [heq]
    calc (c₀ * (n : ℝ) ^ 2) / (ε₂ * (n : ℝ) ^ 2)
        < (c₀ * (n : ℝ) ^ 2) / (setCodegree (badEdges H V₁ V₂) {x, y} : ℝ) :=
          div_lt_div_of_pos_left (by positivity) hpos_B hlt_B
      _ ≤ (setCodegree (missingEdges H V₁ V₂) {x, y} : ℝ) /
            (setCodegree (badEdges H V₁ V₂) {x, y} : ℝ) :=
          div_le_div_of_nonneg_right hℳ_xy hpos_B.le
  exact hlt1.trans (hlt2.trans_le (badPotential_ge_pair hmem2))

private lemma triple_decomp_same_part {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ T : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ) (hT3 : #T = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧
      ((a ∈ V₁ ∧ b ∈ V₁) ∨ (a ∈ V₂ ∧ b ∈ V₂)) := by
  have hsum : #(T ∩ V₁) + #(T ∩ V₂) = 3 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, hunion, inter_univ, hT3]
  have hpick : ∀ X : Finset V, 2 ≤ #(T ∩ X) →
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧ a ∈ X ∧ b ∈ X := fun X hX2 ↦ by
    obtain ⟨S, hS_sub, hS2⟩ := exists_subset_card_eq hX2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS2
    have hrem : #(T \ {a, b}) = 1 := by
      have haT : a ∈ T := (mem_inter.mp (hS_sub (by simp))).1
      have hbT : b ∈ T := (mem_inter.mp (hS_sub (by simp))).1
      rw [card_sdiff_of_subset (insert_subset haT (singleton_subset_iff.mpr hbT)),
        hT3, card_pair hab]
    rcases card_eq_one.mp hrem with ⟨c, hTc⟩
    have hc_mem : c ∈ T \ {a, b} := hTc ▸ mem_singleton_self c
    have hca : c ≠ a := by simp only [mem_sdiff, mem_insert, mem_singleton] at hc_mem; tauto
    have hcb : c ≠ b := by simp only [mem_sdiff, mem_insert, mem_singleton] at hc_mem; tauto
    have hT_eq : T = {a, b, c} := by
      have haT : a ∈ T := (mem_inter.mp (hS_sub (by simp))).1
      have hbT : b ∈ T := (mem_inter.mp (hS_sub (by simp))).1
      have hcT : c ∈ T := (mem_sdiff.mp hc_mem).1
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hxT
        by_cases hxab : x ∈ ({a, b} : Finset V)
        · simp only [mem_insert, mem_singleton] at hxab; tauto
        · have hx_sdiff : x ∈ T \ {a, b} := mem_sdiff.mpr ⟨hxT, hxab⟩
          rw [hTc, mem_singleton] at hx_sdiff; tauto
      · rintro (rfl | rfl | rfl) <;> assumption
    exact ⟨a, b, c, hab, hca.symm, hcb.symm, hT_eq,
      (mem_inter.mp (hS_sub (by simp))).2, (mem_inter.mp (hS_sub (by simp))).2⟩
  rcases (by omega : 2 ≤ #(T ∩ V₁) ∨ 2 ≤ #(T ∩ V₂)) with h1 | h2
  · obtain ⟨a, b, c, hab, hac, hbc, hT_eq, ha1, hb1⟩ := hpick V₁ h1
    exact ⟨a, b, c, hab, hac, hbc, hT_eq, Or.inl ⟨ha1, hb1⟩⟩
  · obtain ⟨a, b, c, hab, hac, hbc, hT_eq, ha2, hb2⟩ := hpick V₂ h2
    exact ⟨a, b, c, hab, hac, hbc, hT_eq, Or.inr ⟨ha2, hb2⟩⟩

private lemma cd_same_part_of_bad_edge {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ E : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hEB : E ∈ badEdges H V₁ V₂) {a b c d : V}
    (hab : (a ∈ V₁ ∧ b ∈ V₁) ∨ (a ∈ V₂ ∧ b ∈ V₂))
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c) (hd_not : d ∉ ({a, b, c} : Finset V))
    (hE_eq : E = {a, b, c, d}) :
    (c ∈ V₁ ∧ d ∈ V₁) ∨ (c ∈ V₂ ∧ d ∈ V₂) := by
  have hE4 : #E = 4 := card_eq_four_of_mem_badEdges hEB
  have hnot_odd : ¬ Odd #(E ∩ V₁) := fun hodd ↦
    (mem_badEdges_iff.mp hEB).2
      (mem_oddBipartite_edges_iff.mpr ⟨hunion ▸ subset_univ E, hE4, hodd⟩)
  have hda_ne : d ≠ a := fun h ↦ hd_not (by simp [h])
  have hdb_ne : d ≠ b := fun h ↦ hd_not (by simp [h])
  rcases mem_union.mp (hunion ▸ mem_univ c) with hc1 | hc2 <;>
    rcases mem_union.mp (hunion ▸ mem_univ d) with hd1 | hd2
  · exact Or.inl ⟨hc1, hd1⟩
  · exfalso
    rcases hab with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
    · have hEV₁ : E ∩ V₁ = {a, b, c} := by
        rw [hE_eq]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx1⟩ <;>
            [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl);
             exact absurd hx1 (disjoint_right.mp hdisj hd2)]
        · rintro (rfl | rfl | rfl) <;> simp [*]
      rw [hEV₁, card_insert_of_notMem (by simp [hab_ne, hac_ne]), card_pair hbc_ne] at hnot_odd
      exact hnot_odd (by decide)
    · have hEV₁ : E ∩ V₁ = {c} := by
        rw [hE_eq]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx1⟩ <;>
            [exact absurd hx1 (disjoint_right.mp hdisj ha2);
             exact absurd hx1 (disjoint_right.mp hdisj hb2); exact rfl;
             exact absurd hx1 (disjoint_right.mp hdisj hd2)]
        · rintro rfl; simp [hc1]
      rw [hEV₁, card_singleton] at hnot_odd
      exact hnot_odd odd_one
  · exfalso
    rcases hab with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
    · have hEV₁ : E ∩ V₁ = {a, b, d} := by
        rw [hE_eq]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx1⟩ <;>
            [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
             exact absurd hx1 (disjoint_right.mp hdisj hc2); exact Or.inr (Or.inr rfl)]
        · rintro (rfl | rfl | rfl) <;> simp [*]
      rw [hEV₁, card_insert_of_notMem (by simp [hab_ne, hda_ne.symm]), card_pair hdb_ne.symm]
        at hnot_odd
      exact hnot_odd (by decide)
    · have hEV₁ : E ∩ V₁ = {d} := by
        rw [hE_eq]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx1⟩ <;>
            [exact absurd hx1 (disjoint_right.mp hdisj ha2);
             exact absurd hx1 (disjoint_right.mp hdisj hb2);
             exact absurd hx1 (disjoint_right.mp hdisj hc2); exact rfl]
        · rintro rfl; simp [hd1]
      rw [hEV₁, card_singleton] at hnot_odd
      exact hnot_odd odd_one
  · exact Or.inr ⟨hc2, hd2⟩

/-- **Claim 4.16**: for every `3`-element subset `T` with
`((badEdges H V₁ V₂).filter (T ⊆ ·)).Nonempty`, we have
`10 * #((badEdges H V₁ V₂).filter (T ⊆ ·)) <`
`∑ E ∈ (badEdges H V₁ V₂).filter (T ⊆ ·), badPotential H V₁ V₂ E`. -/
theorem sum_badPotential_gt_of_triple {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {c₀ ε₁ ε₂ ε₃ : ℝ}
    (hc₀ : 0 < c₀) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hconst_lf : 10 * c₀ + (12 + 24 * ((4 * k + 2 : ℕ) : ℝ)) * ε₃ < (1 / 4 : ℝ) ^ (4 * k - 2))
    (hconst_pair : 48 * ε₃ < c₀ * ε₂)
    (hconst_pot1 : 10 < (c₀ / ε₁) * (1 - ε₁))
    (hconst_pot2 : 2 * ε₂ ≤ ε₁ ^ 3)
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V}
    (hn : 12 * (4 * k + 2) + 12 ≤ Fintype.card V)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    (hV₁ : (Fintype.card V : ℝ) / 3 ≤ (#V₁ : ℝ))
    (hV₂ : (Fintype.card V : ℝ) / 3 ≤ (#V₂ : ℝ))
    (hmiss : ∀ v : V, (setCodegree (missingEdges H V₁ V₂) {v} : ℝ) ≤
      ε₃ * (Fintype.card V : ℝ) ^ 3)
    {T : Finset V} (hT3 : #T = 3)
    (hT_ne : ((badEdges H V₁ V₂).filter (T ⊆ ·)).Nonempty) :
    10 * (#((badEdges H V₁ V₂).filter (T ⊆ ·)) : ℝ) <
      ∑ E ∈ (badEdges H V₁ V₂).filter (T ⊆ ·), badPotential H V₁ V₂ E := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ℬ := badEdges H V₁ V₂
  let ℳ := missingEdges H V₁ V₂
  let ℬT := ℬ.filter (T ⊆ ·)
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hT_eq, hab⟩ :=
    triple_decomp_same_part hdisj hunion hT3
  have hE_elem : ∀ E ∈ ℬT, ∃ d : V, d ∉ T ∧ E = insert d T ∧
      ((c ∈ V₁ ∧ d ∈ V₁) ∨ (c ∈ V₂ ∧ d ∈ V₂)) := fun E hE ↦ by
    obtain ⟨hEB, hTE⟩ := mem_filter.mp hE
    have hE4 := card_eq_four_of_mem_badEdges hEB
    have hrem : #(E \ T) = 1 := by rw [card_sdiff_of_subset hTE, hE4, hT3]
    rcases card_eq_one.mp hrem with ⟨d, hEd⟩
    have hd_mem : d ∈ E \ T := hEd ▸ mem_singleton_self d
    obtain ⟨hdE, hdT⟩ := mem_sdiff.mp hd_mem
    have hE_ins : E = insert d T := by
      have hsub : insert d T ⊆ E := insert_subset hdE hTE
      exact (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hdT, hT3, hE4])).symm
    have hE_abcd : E = {a, b, c, d} := by
      rw [hE_ins, hT_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto
    have hcd := cd_same_part_of_bad_edge hdisj hunion hEB hab hab_ne hac_ne hbc_ne
      (hT_eq ▸ hdT) hE_abcd
    exact ⟨d, hdT, hE_ins, hcd⟩
  have hc₀ε₁_gt10 : 10 < c₀ / ε₁ := by
    have h1 : (c₀ / ε₁) * (1 - ε₁) ≤ c₀ / ε₁ := by
      nlinarith [div_nonneg hc₀.le hε₁.le]
    linarith
  by_cases hsmall : (#ℬT : ℝ) < ε₁ * (n : ℝ)
  · have hterm_gt : ∀ E ∈ ℬT, 10 < badPotential H V₁ V₂ E := fun E hE ↦ by
      have hEB := (mem_filter.mp hE).1
      obtain ⟨d, hdT, hE_ins, hcd⟩ := hE_elem E hE
      have hda_ne : d ≠ a := fun h ↦ hdT (by rw [hT_eq, h]; simp)
      have hdb_ne : d ≠ b := fun h ↦ hdT (by rw [hT_eq, h]; simp)
      have hdc_ne : d ≠ c := fun h ↦ hdT (by rw [hT_eq, h]; simp)
      have hbad : {d, a, c, b} ∈ badEdges H V₁ V₂ := by
        have hEq : ({d, a, c, b} : Finset V) = E := by
          rw [hE_ins, hT_eq]; ext z; simp only [mem_insert, mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
            by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
        exact hEq ▸ hEB
      rcases local_forcing_same hk hc₀ hε₃ hconst_lf hn hfree hdisj hunion hV₁ hV₂ hmiss
          (hcd.imp And.symm And.symm) hab hbad with h1 | h2 | h3 | h4
      · have hEqT : ({c, a, b} : Finset V) = T := by
          rw [hT_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto
        rw [hEqT] at h1
        have hmem3 : T ∈ E.powersetCard 3 := mem_powersetCard.mpr ⟨(mem_filter.mp hE).2, hT3⟩
        have hpos_BT : (0 : ℝ) < (setCodegree ℬ T : ℝ) := by
          rw [setCodegree_def]
          exact_mod_cast card_pos.mpr ⟨E, hE⟩
        have hle_BT : (setCodegree ℬ T : ℝ) < ε₁ * (n : ℝ) := by
          rw [setCodegree_def]; exact hsmall
        have hdiv_gt : c₀ / ε₁ < (setCodegree ℳ T : ℝ) / (setCodegree ℬ T : ℝ) := by
          have heq : c₀ / ε₁ = (c₀ * (n : ℝ)) / (ε₁ * (n : ℝ)) := by field_simp [hn_pos.ne']
          rw [heq]
          calc (c₀ * (n : ℝ)) / (ε₁ * (n : ℝ))
              < (c₀ * (n : ℝ)) / (setCodegree ℬ T : ℝ) :=
                div_lt_div_of_pos_left (by positivity) hpos_BT hle_BT
            _ ≤ (setCodegree ℳ T : ℝ) / (setCodegree ℬ T : ℝ) :=
                div_le_div_of_nonneg_right h1 hpos_BT.le
        exact hc₀ε₁_gt10.trans (hdiv_gt.trans_le (badPotential_ge_triple hmem3))
      · exact hc₀ε₁_gt10.trans (badPotential_ge_of_pair_codegree hk hc₀ hε₁ hε₁_lt hε₂ hε₃
          hconst_lf hconst_pair hconst_pot2 hn hfree hdisj hunion hV₁ hV₂ hmiss hEB hda_ne
          (by rw [hE_ins]; simp) (by rw [hE_ins, hT_eq]; simp) h2)
      · exact hc₀ε₁_gt10.trans (badPotential_ge_of_pair_codegree hk hc₀ hε₁ hε₁_lt hε₂ hε₃
          hconst_lf hconst_pair hconst_pot2 hn hfree hdisj hunion hV₁ hV₂ hmiss hEB hdb_ne
          (by rw [hE_ins]; simp) (by rw [hE_ins, hT_eq]; simp) h3)
      · exact hc₀ε₁_gt10.trans (badPotential_ge_of_pair_codegree hk hc₀ hε₁ hε₁_lt hε₂ hε₃
          hconst_lf hconst_pair hconst_pot2 hn hfree hdisj hunion hV₁ hV₂ hmiss hEB hbc_ne.symm
          (by rw [hE_ins, hT_eq]; simp) (by rw [hE_ins, hT_eq]; simp) h4)
    have hsum := sum_lt_sum_of_nonempty hT_ne hterm_gt
    rwa [sum_const, nsmul_eq_mul, mul_comm] at hsum
  · have hlarge : ε₁ * (n : ℝ) ≤ (#ℬT : ℝ) := le_of_not_gt hsmall
    let d_of : Finset V → V := fun E ↦
      if hE : E ∈ ℬT then Classical.choose (hE_elem E hE) else a
    have hd_spec : ∀ E (hE : E ∈ ℬT), d_of E ∉ T ∧ E = insert (d_of E) T ∧
        ((c ∈ V₁ ∧ d_of E ∈ V₁) ∨ (c ∈ V₂ ∧ d_of E ∈ V₂)) := fun E hE ↦ by
      simp only [d_of, hE, ↓reduceDIte]; exact Classical.choose_spec (hE_elem E hE)
    let ℬ_L := ℬT.filter fun E ↦ (setCodegree ℬ {a, b, d_of E} : ℝ) ≤ ε₁ * (n : ℝ)
    let ℬ_H := ℬT \ ℬ_L
    have hH_le : (#ℬ_H : ℝ) ≤ ε₁ * (#ℬT : ℝ) := by
      by_cases hHe : ℬ_H = ∅
      · rw [hHe, card_empty, Nat.cast_zero]; positivity
      · have hH_ne : ℬ_H.Nonempty := nonempty_iff_ne_empty.mpr hHe
        have hd_inj : Set.InjOn d_of ℬ_H := fun E₁ hE₁ E₂ hE₂ hEq ↦ by
          have h1 := (hd_spec E₁ (mem_sdiff.mp (mem_coe.mp hE₁)).1).2.1
          have h2 := (hd_spec E₂ (mem_sdiff.mp (mem_coe.mp hE₂)).1).2.1
          rw [h1, h2, hEq]
        have hd_diff_ab : ∀ E ∈ ℬ_H, d_of E ∉ ({a, b} : Finset V) := fun E hE hdab ↦
          (hd_spec E (mem_sdiff.mp hE).1).1 (by
            rw [hT_eq]; simp only [mem_insert, mem_singleton] at hdab ⊢; tauto)
        have hsum_deg_gt : (#ℬ_H : ℝ) * (ε₁ * (n : ℝ)) <
            ∑ E ∈ ℬ_H, (setCodegree ℬ {a, b, d_of E} : ℝ) := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_lt_sum_of_nonempty hH_ne fun E hE ↦ ?_
          exact lt_of_not_ge fun hle ↦
            (mem_sdiff.mp hE).2 (mem_filter.mpr ⟨(mem_sdiff.mp hE).1, hle⟩)
        have hsum_deg_nat : ∑ E ∈ ℬ_H, setCodegree ℬ {a, b, d_of E} ≤ 2 * setCodegree ℬ {a, b} := by
          have hrew : ∀ E ∈ ℬ_H, setCodegree ℬ {a, b, d_of E} =
              ∑ F ∈ ℬ.filter ({a, b} ⊆ ·), if d_of E ∈ F \ {a, b} then 1 else 0 := fun E hE ↦ by
            rw [setCodegree_def, card_filter, ← sum_filter]
            have hFsub : ∑ F ∈ ℬ.filter ({a, b} ⊆ ·), (if d_of E ∈ F \ {a, b} then 1 else 0) =
                ∑ F ∈ ℬ.filter (fun F ↦ {a, b} ⊆ F ∧ d_of E ∈ F \ {a, b}), 1 := by
              rw [← sum_filter, filter_filter]
            rw [hFsub]
            refine sum_congr (by
              ext F
              simp only [mem_filter, insert_subset_iff, singleton_subset_iff, mem_sdiff]
              have hdab := hd_diff_ab E hE
              constructor
              · rintro ⟨hFB, haF, hbF, hdF⟩
                exact ⟨hFB, ⟨haF, hbF⟩, hdF, hdab⟩
              · rintro ⟨hFB, habF, hdF, _⟩
                exact ⟨hFB, habF.1, habF.2, hdF⟩) fun _ _ ↦ rfl
          rw [sum_congr rfl hrew, sum_comm, setCodegree_def, mul_comm, ← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun F hF ↦ ?_
          obtain ⟨hFB, habF⟩ := mem_filter.mp hF
          have hF4 := card_eq_four_of_mem_badEdges hFB
          have hF_sdiff : #(F \ {a, b}) = 2 := by
            rw [card_sdiff_of_subset habF, hF4, card_pair hab_ne]
          rw [← card_filter, ← hF_sdiff]
          exact card_le_card_of_injOn d_of (fun E hE ↦ (mem_filter.mp (mem_coe.mp hE)).2)
            (hd_inj.mono fun E hE ↦ (mem_filter.mp (mem_coe.mp hE)).1)
        have hsum_deg_le : ∑ E ∈ ℬ_H, (setCodegree ℬ {a, b, d_of E} : ℝ) ≤
            2 * (setCodegree ℬ {a, b} : ℝ) := by exact_mod_cast hsum_deg_nat
        have hpair_lt := pair_bad_codegree_lt hk hc₀ hε₂ hε₃ hconst_lf hconst_pair hn hfree
          hdisj hunion hV₁ hV₂ hmiss hab_ne
        have hchain : (#ℬ_H : ℝ) * (ε₁ * (n : ℝ)) < (ε₁ * (#ℬT : ℝ)) * (ε₁ * (n : ℝ)) := by
          calc (#ℬ_H : ℝ) * (ε₁ * (n : ℝ))
              < 2 * (setCodegree ℬ {a, b} : ℝ) := hsum_deg_gt.trans_le hsum_deg_le
            _ < 2 * (ε₂ * (n : ℝ) ^ 2) := by linarith
            _ ≤ ε₁ ^ 3 * (n : ℝ) ^ 2 := by nlinarith
            _ = (ε₁ * (ε₁ * (n : ℝ))) * (ε₁ * (n : ℝ)) := by ring
            _ ≤ (ε₁ * (#ℬT : ℝ)) * (ε₁ * (n : ℝ)) := by
                gcongr
        exact (lt_of_mul_lt_mul_right hchain (by positivity)).le
    have hsplit : #ℬ_L + #ℬ_H = #ℬT := by
      have h1 := card_sdiff_add_card_eq_card (s := ℬ_L) (t := ℬT) (filter_subset _ _)
      rwa [add_comm] at h1
    have hL_ge : (1 - ε₁) * (#ℬT : ℝ) ≤ (#ℬ_L : ℝ) := by
      have h1 : (#ℬ_L : ℝ) + (#ℬ_H : ℝ) = (#ℬT : ℝ) := by exact_mod_cast hsplit
      linarith
    have hlight : ∀ E ∈ ℬ_L, c₀ / ε₁ ≤ badPotential H V₁ V₂ E := fun E hEL ↦ by
      have hET := (mem_filter.mp hEL).1
      have hEB := (mem_filter.mp hET).1
      have hdeg_le : (setCodegree ℬ {a, b, d_of E} : ℝ) ≤ ε₁ * (n : ℝ) := (mem_filter.mp hEL).2
      obtain ⟨hdT, hE_ins, hcd⟩ := hd_spec E hET
      have hda_ne : d_of E ≠ a := fun h ↦ hdT (by rw [hT_eq, h]; simp)
      have hdb_ne : d_of E ≠ b := fun h ↦ hdT (by rw [hT_eq, h]; simp)
      have hdc_ne : d_of E ≠ c := fun h ↦ hdT (by rw [hT_eq, h]; simp)
      have hbad : {c, a, d_of E, b} ∈ badEdges H V₁ V₂ := by
        have hEq : ({c, a, d_of E, b} : Finset V) = E := by
          conv_rhs => rw [hE_ins, hT_eq]
          ext z; simp only [mem_insert, mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
            by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
        exact Eq.mp (congrArg (· ∈ badEdges H V₁ V₂) hEq.symm) hEB
      rcases local_forcing_same hk hc₀ hε₃ hconst_lf hn hfree hdisj hunion hV₁ hV₂ hmiss
          hcd hab hbad with h1 | h2 | h3 | h4
      · have hEqf : ({d_of E, a, b} : Finset V) = {a, b, d_of E} := by
          ext z; simp only [mem_insert, mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
        rw [hEqf] at h1
        have hsub : {a, b, d_of E} ⊆ E := by
          conv_rhs => rw [hE_ins, hT_eq]
          intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl <;> simp
        have hmem3 : {a, b, d_of E} ∈ E.powersetCard 3 :=
          mem_powersetCard.mpr ⟨hsub, by
            rw [card_insert_of_notMem (by simp [hab_ne, hda_ne.symm]), card_pair hdb_ne.symm]⟩
        have hpos_B : (0 : ℝ) < (setCodegree ℬ {a, b, d_of E} : ℝ) := by
          rw [setCodegree_def]
          exact_mod_cast card_pos.mpr ⟨E, mem_filter.mpr ⟨hEB, hsub⟩⟩
        have hle_div : c₀ / ε₁ ≤
            (setCodegree ℳ {a, b, d_of E} : ℝ) / (setCodegree ℬ {a, b, d_of E} : ℝ) := by
          have heq : c₀ / ε₁ = (c₀ * (n : ℝ)) / (ε₁ * (n : ℝ)) := by field_simp [hn_pos.ne']
          rw [heq]
          calc (c₀ * (n : ℝ)) / (ε₁ * (n : ℝ))
              ≤ (c₀ * (n : ℝ)) / (setCodegree ℬ {a, b, d_of E} : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hpos_B hdeg_le
            _ ≤ (setCodegree ℳ {a, b, d_of E} : ℝ) / (setCodegree ℬ {a, b, d_of E} : ℝ) :=
                div_le_div_of_nonneg_right h1 hpos_B.le
        exact hle_div.trans (badPotential_ge_triple hmem3)
      · exact (badPotential_ge_of_pair_codegree hk hc₀ hε₁ hε₁_lt hε₂ hε₃ hconst_lf hconst_pair
          hconst_pot2 hn hfree hdisj hunion hV₁ hV₂ hmiss hEB hac_ne.symm
          (by rw [hE_ins, hT_eq]; simp) (by rw [hE_ins, hT_eq]; simp) h2).le
      · exact (badPotential_ge_of_pair_codegree hk hc₀ hε₁ hε₁_lt hε₂ hε₃ hconst_lf hconst_pair
          hconst_pot2 hn hfree hdisj hunion hV₁ hV₂ hmiss hEB hbc_ne.symm
          (by rw [hE_ins, hT_eq]; simp) (by rw [hE_ins, hT_eq]; simp) h3).le
      · exact (badPotential_ge_of_pair_codegree hk hc₀ hε₁ hε₁_lt hε₂ hε₃ hconst_lf hconst_pair
          hconst_pot2 hn hfree hdisj hunion hV₁ hV₂ hmiss hEB hdb_ne
          (Eq.mp (congrArg (d_of E ∈ ·) hE_ins.symm) (mem_insert_self (d_of E) T))
          (by rw [hE_ins, hT_eq]; simp) h4).le
    have hsum_L_ge : (#ℬ_L : ℝ) * (c₀ / ε₁) ≤ ∑ E ∈ ℬ_L, badPotential H V₁ V₂ E := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hlight
    have hsum_L_le : ∑ E ∈ ℬ_L, badPotential H V₁ V₂ E ≤ ∑ E ∈ ℬT, badPotential H V₁ V₂ E :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ badPotential_nonneg _ _ _ _
    have hT_pos : (0 : ℝ) < (#ℬT : ℝ) := by exact_mod_cast hT_ne.card_pos
    calc 10 * (#ℬT : ℝ) < ((c₀ / ε₁) * (1 - ε₁)) * (#ℬT : ℝ) :=
          mul_lt_mul_of_pos_right hconst_pot1 hT_pos
      _ = ((1 - ε₁) * (#ℬT : ℝ)) * (c₀ / ε₁) := by ring
      _ ≤ (#ℬ_L : ℝ) * (c₀ / ε₁) := mul_le_mul_of_nonneg_right hL_ge (by positivity)
      _ ≤ ∑ E ∈ ℬT, badPotential H V₁ V₂ E := hsum_L_ge.trans hsum_L_le

end Papers.arxiv_2606_22828
