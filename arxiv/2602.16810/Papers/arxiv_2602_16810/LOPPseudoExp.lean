module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16810.LOPPairs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# `Σ₂`-Pseudo-Expectation for the Linear Ordering Principle (`thm:PE`)

This module formalizes Section 4.1.2, Section 4.1.3, and Theorem 4.1 (`Main.tex:864-1028`) of
`arXiv:2602.16810`:
* **Lemma 4.9 (`lem:JuntaNormalization1`, `Main.tex:871-905`)**: reducing `𝔼̃[W 𝒥] < 0` to a
  normalized DNF `N` and a single canonical term `t = ⟦T⟧_π` with `1 ∈ T` and `π(1) = 1`.
* **Lemma 4.10 (`lem:JuntaNormalization2`, `Main.tex:911-937`)**: merging `N` and `t` into a
  single normalized DNF `N'` of support size at most `ℓ + h - 1 ≤ ℓ + h` with
  `𝔼̃[N t] = 𝔼̃[N' + 1 - t]`.
* **Observation (`triple-count`, `Main.tex:987-1003`)**: lower bound on hitting triples in a
  partially symmetric `{0, 1}`-array.
* **Theorem 4.11 (`thm:PEwJunta`, `Main.tex:941-1016`)**: `𝔼̃[N t] ≥ 0` whenever `ℓ + h ≤ n / 100`
  (and sharply whenever `ℓ + h - 1 ≤ n / 100`).
* **Theorem 4.1 (`thm:PE`, `Main.tex:576-579, 1020-1025`)**: `lopPE n` is a degree-`n / 300`
  uniform `Σ₂`-pseudo-expectation for `LOP_n` (for every `n ≥ 2`).
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.Logic.PL MvPolynomial

/-! ### Junta Normalization (`lem:JuntaNormalization1`, `lem:JuntaNormalization2`) -/

/-- **Lemma 4.9 (`lem:JuntaNormalization1`, `Main.tex:871-905`)**: Let `W` be a weakening of `M_0`
and `𝒥` be a conical junta (with `2 * deg(W) + 1 ≤ n`). If `𝔼̃[W 𝒥] < 0`, there exist a normalized
DNF `N` of `W` (of support size `2 * deg(W) + 1`) and a canonical term `t = ⟦T⟧_π` such that:
1. `N` is a normalized form of `W` (accepting the exact same total orders as `W`),
2. `0 ∈ t.supp`, `t.list.head? = some 0`, and `t.list.length ≤ 2 * deg(𝒥) + 1`,
3. `deg(N) + deg(t) ≤ 2 * deg(W) + 2 * deg(𝒥)`,
4. `𝔼̃[N t] < 0`. -/
theorem lem_JuntaNormalization1 {n : ℕ} (hn : 0 < n)
    (W : DNF (Fin n × Fin n))
    (hW : IsWeakening ((LOPInstance n hn).axiomDNF (.minEl ⟨0, hn⟩)) W)
    (J : ConicalJunta (Fin n × Fin n))
    (hdW : 2 * termsDeg W + 1 ≤ n)
    (hneg : lopPE n (dnfToMvPoly W * juntaToMvPoly J) < 0) :
    ∃ (N : List (NormTerm n)) (t : NormTerm n),
      IsNormalizedDNF n hn (2 * termsDeg W + 1) N ∧
      (∀ σ : Equiv.Perm (Fin n),
        (normDNFToDNF N).eval (orderToAssign σ) = W.eval (orderToAssign σ)) ∧
      IsOrderWeakeningM0 hn N ∧
      (⟨0, hn⟩ : Fin n) ∈ t.supp ∧
      t.list.head? = some ⟨0, hn⟩ ∧
      t.list.length ≤ 2 * termsDeg J + 1 ∧
      termsDeg (normDNFToDNF N) + t.toTerm.length ≤ 2 * termsDeg W + 2 * termsDeg J ∧
      lopPE n (dnfToMvPoly (normDNFToDNF N) * termToMvPoly t.toTerm) < 0 := by
  classical
  -- Step 1: Pick a single term `t* ∈ J` with `𝔼̃[W t*] < 0`.
  have hex_term : ∃ tstar ∈ J, lopPE n (dnfToMvPoly W * termToMvPoly tstar) < 0 := by
    by_contra hall
    push Not at hall
    have hnonneg : ∀ K : ConicalJunta (Fin n × Fin n),
        (∀ s ∈ K, 0 ≤ lopPE n (dnfToMvPoly W * termToMvPoly s)) →
        0 ≤ lopPE n (dnfToMvPoly W * juntaToMvPoly K) := by
      intro K hK
      induction K with
      | nil => simp
      | cons s L ih =>
        rw [juntaToMvPoly_cons, mul_add, map_add]
        have h1 := hK s List.mem_cons_self
        have h2 := ih (fun u hu => hK u (List.mem_cons_of_mem _ hu))
        linarith
    linarith [hnonneg J hall]
  obtain ⟨tstar, htstarJ, htstar_neg⟩ := hex_term
  -- Step 2: Refine `t*` to canonical terms on `T = insert 0 (termElemSupp t*)`.
  let T : Finset (Fin n) := insert ⟨0, hn⟩ (termElemSupp tstar)
  have h0T : (⟨0, hn⟩ : Fin n) ∈ T := Finset.mem_insert_self _ _
  have hT_card : T.card ≤ 2 * termsDeg J + 1 := by
    have h1 := Finset.card_insert_le (⟨0, hn⟩ : Fin n) (termElemSupp tstar)
    have h2 := card_termElemSupp_le tstar
    have h3 := length_le_termsDeg htstarJ
    change (insert ⟨0, hn⟩ (termElemSupp tstar)).card ≤ 2 * termsDeg J + 1
    omega
  let Terms : Finset (NormTerm n) :=
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      tstar.eval (orderToAssign σ) = true).image fun σ => restrictOrder σ T
  have hpoint_tstar : ∀ σ : Equiv.Perm (Fin n),
      bitVal ℝ (tstar.eval (orderToAssign σ)) =
        ∑ u ∈ Terms, bitVal ℝ (u.toTerm.eval (orderToAssign σ)) := by
    intro σ
    have hmem_iff : ∀ u ∈ Terms, (u.accepts σ ↔ u = restrictOrder σ T) := by
      intro u hu
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hu
      exact (restrictOrder τ T).accepts_iff_eq_restrictOrder σ (restrictOrder_supp τ T)
    have hterm_eq : ∀ u ∈ Terms,
        bitVal ℝ (u.toTerm.eval (orderToAssign σ)) = if u = restrictOrder σ T then 1 else 0 := by
      intro u hu
      by_cases heq : u = restrictOrder σ T
      · have hacc : u.accepts σ := (hmem_iff u hu).mpr heq
        have ht := (u.eval_toTerm_orderToAssign_iff σ).mpr hacc
        rw [ht]
        simp [heq, bitVal]
      · have hno : ¬ u.accepts σ := fun h => heq ((hmem_iff u hu).mp h)
        have ht : u.toTerm.eval (orderToAssign σ) = false := by
          cases h : u.toTerm.eval (orderToAssign σ)
          · rfl
          · exact (hno ((u.eval_toTerm_orderToAssign_iff σ).mp h)).elim
        rw [ht]
        simp [heq, bitVal]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq']
    have hin : restrictOrder σ T ∈ Terms ↔ tstar.eval (orderToAssign σ) = true := by
      simp only [Terms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, hτ, hrest⟩
        rwa [eval_term_eq_of_restrictOrder_eq (Finset.subset_insert _ _) hrest.symm]
      · intro hσ
        exact ⟨σ, hσ, rfl⟩
    by_cases hσ : tstar.eval (orderToAssign σ) = true
    · simp [hσ, hin.mpr hσ, bitVal]
    · have hσf : tstar.eval (orderToAssign σ) = false := by
        cases h : tstar.eval (orderToAssign σ)
        · rfl
        · exact (hσ h).elim
      have hnotin : restrictOrder σ T ∉ Terms := fun h => hσ (hin.mp h)
      simp [hσf, hnotin, bitVal]
  have hpe_split : lopPE n (dnfToMvPoly W * termToMvPoly tstar) =
      ∑ u ∈ Terms, lopPE n (dnfToMvPoly W * termToMvPoly u.toTerm) := by
    simp only [lopPE_apply, map_mul, eval_termToMvPoly, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hpoint_tstar σ, Finset.mul_sum]
  have hex_u : ∃ t ∈ Terms, lopPE n (dnfToMvPoly W * termToMvPoly t.toTerm) < 0 := by
    by_contra hall
    push Not at hall
    have hsum : 0 ≤ ∑ u ∈ Terms, lopPE n (dnfToMvPoly W * termToMvPoly u.toTerm) :=
      Finset.sum_nonneg hall
    linarith [hpe_split]
  obtain ⟨t, htTerms, ht_neg⟩ := hex_u
  obtain ⟨σt, -, rfl⟩ := Finset.mem_image.mp htTerms
  set t := restrictOrder σt T
  have h0t : (⟨0, hn⟩ : Fin n) ∈ t.supp := by rw [restrictOrder_supp]; exact h0T
  have ht_len : t.list.length ≤ 2 * termsDeg J + 1 := by rw [restrictOrder_length]; exact hT_card
  -- Step 3: Show `t.list.head? = some 0` (otherwise `W` accepts every order accepted by `t`).
  have hhead0 : t.list.head? = some ⟨0, hn⟩ := by
    by_contra hne
    have hnonneg : 0 ≤ lopPE n (dnfToMvPoly W * termToMvPoly t.toTerm) := by
      simp only [lopPE_apply, map_mul, eval_termToMvPoly]
      refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
      by_cases hacc : t.accepts σ
      · have hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩ := fun h0 =>
          hne ((lem_accept hn t h0t).1 σ h0 hacc)
        have hM := (eval_axiomDNF_minEl_orderToAssign_iff hn σ ⟨0, hn⟩).mpr hσ0
        have hWσ : 0 ≤ MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly W) :=
          (eval_dnfToMvPoly_nonneg_iff W (orderToAssign σ)).mpr (hW _ hM)
        have ht1 : 0 ≤ bitVal ℝ (t.toTerm.eval (orderToAssign σ)) := by
          cases t.toTerm.eval (orderToAssign σ) <;> simp [bitVal]
        exact mul_nonneg hWσ ht1
      · have htf : t.toTerm.eval (orderToAssign σ) = false := by
          cases h : t.toTerm.eval (orderToAssign σ)
          · rfl
          · exact (hacc ((t.eval_toTerm_orderToAssign_iff σ).mp h)).elim
        simp [htf, bitVal]
    linarith
  -- Step 4: Normalize `W` via `lem_normalization`.
  obtain ⟨N, hNnorm, hNcnt, hNeval, _⟩ := lem_normalization hn W hdW
  have hN_weak : IsOrderWeakeningM0 hn N := isOrderWeakeningM0_of_isWeakening hn hW hNeval
  have hN_deg : termsDeg (normDNFToDNF N) ≤ 2 * termsDeg W := by
    rw [termsDeg_le_iff]
    intro u hu
    rw [normDNFToDNF_eq] at hu
    obtain ⟨s, hsN, rfl⟩ := List.mem_map.mp hu
    rw [NormTerm.toTerm_length, (hNnorm s hsN).2]
    omega
  have ht_deg : t.toTerm.length ≤ 2 * termsDeg J := by
    rw [NormTerm.toTerm_length]
    omega
  have hpe_eq : lopPE n (dnfToMvPoly (normDNFToDNF N) * termToMvPoly t.toTerm) =
      lopPE n (dnfToMvPoly W * termToMvPoly t.toTerm) := by
    simp only [lopPE_apply, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [eval_normDNF_eq_count, eval_dnf_eq_countP, hNcnt σ]
  exact ⟨N, t, hNnorm, hNeval, hN_weak, h0t, hhead0, ht_len, by omega, hpe_eq.symm ▸ ht_neg⟩

/-- **Lemma 4.10 (`lem:JuntaNormalization2`, `Main.tex:911-937`)**: Let `t = ⟦T⟧_{π*}` have support
size `ℓ` with `0 ∈ T` and `π*(0) = 0`, and let `N` be a normalized DNF of support size `h` (with
`ℓ + h - 1 ≤ n`). Then there exists a normalized DNF `N'` of support size `k' = ℓ + h - 1 ≤ ℓ + h`
such that every term of `N'` contains `t.supp`, `N'` preserves exact term-acceptance counts on
orders consistent with `t` (and rejects all others), and
`𝔼̃[N t] = 𝔼̃[N' + 1 - t]`. -/
theorem lem_JuntaNormalization2 {n : ℕ} (hn : 0 < n)
    (t : NormTerm n) (h0t : (⟨0, hn⟩ : Fin n) ∈ t.supp)
    (h : ℕ) (N : List (NormTerm n)) (hN : IsNormalizedDNF n hn h N)
    (hbound : t.list.length + h - 1 ≤ n) :
    ∃ N' : List (NormTerm n),
      IsNormalizedDNF n hn (t.list.length + h - 1) N' ∧
      (∀ u ∈ N', t.supp ⊆ u.supp ∧ ∀ σ, u.accepts σ → t.accepts σ) ∧
      (∀ σ : Equiv.Perm (Fin n),
        normAccCount N' σ = if t.accepts σ then normAccCount N σ else 0) ∧
      (∀ σ : Equiv.Perm (Fin n),
        (normDNFToDNF N').eval (orderToAssign σ) =
          ((normDNFToDNF N).eval (orderToAssign σ) && t.toTerm.eval (orderToAssign σ))) ∧
      lopPE n (dnfToMvPoly (normDNFToDNF N) * termToMvPoly t.toTerm) =
        lopPE n (dnfToMvPoly (normDNFToDNF N') + 1 - termToMvPoly t.toTerm) := by
  classical
  set k' := t.list.length + h - 1
  have hsingle : ∀ s : NormTerm n,
      ((⟨0, hn⟩ : Fin n) ∈ s.supp ∧ s.list.length = h) →
      ∃ L : List (NormTerm n),
        IsNormalizedDNF n hn k' L ∧
        (∀ u ∈ L, t.supp ⊆ u.supp ∧ ∀ σ, u.accepts σ → t.accepts σ) ∧
        ∀ σ : Equiv.Perm (Fin n),
          normAccCount L σ = if s.accepts σ ∧ t.accepts σ then 1 else 0 := by
    intro s ⟨h0s, hslen⟩
    let U₀ : Finset (Fin n) := s.supp ∪ t.supp
    have h0inter : (⟨0, hn⟩ : Fin n) ∈ s.supp ∩ t.supp := Finset.mem_inter.mpr ⟨h0s, h0t⟩
    have hU₀_le : U₀.card ≤ k' := by
      have h1 := Finset.card_union_add_card_inter s.supp t.supp
      have h2 : 1 ≤ (s.supp ∩ t.supp).card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0inter⟩
      rw [NormTerm.card_supp, NormTerm.card_supp, hslen] at h1
      change (s.supp ∪ t.supp).card ≤ k'
      omega
    have hrem : k' - U₀.card ≤ (Finset.univ \ U₀).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨pad, hpad_sub, hpad_card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint U₀ pad :=
      Finset.disjoint_left.mpr fun a ha hap => (Finset.mem_sdiff.mp (hpad_sub hap)).2 ha
    let U : Finset (Fin n) := U₀ ∪ pad
    have hU_card : U.card = k' := by
      rw [Finset.card_union_of_disjoint hdisj, hpad_card]
      omega
    have hsU : s.supp ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
    have htU : t.supp ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
    have h0U : (⟨0, hn⟩ : Fin n) ∈ U := htU h0t
    -- Acceptance of `s` (or `t`) depends only on `restrictOrder σ U`.
    have hacc_of_rest : ∀ (r : NormTerm n) (hrU : r.supp ⊆ U) {σ₁ σ₂ : Equiv.Perm (Fin n)},
        restrictOrder σ₁ U = restrictOrder σ₂ U → (r.accepts σ₁ ↔ r.accepts σ₂) := by
      intro r hrU σ₁ σ₂ hrest
      have hsub_rest : restrictOrder σ₁ r.supp = restrictOrder σ₂ r.supp := by
        have hfilt : ∀ σ : Equiv.Perm (Fin n),
            (restrictOrder σ r.supp).list =
              (restrictOrder σ U).list.filter fun x => decide (x ∈ r.supp) := fun σ => by
          rw [restrictOrder_list, restrictOrder_list, List.filter_filter]
          refine List.filter_congr fun x _ => ?_
          by_cases hx : x ∈ r.supp
          · simp [hx, hrU hx]
          · simp [hx]
        exact NormTerm.ext (by rw [hfilt σ₁, hfilt σ₂, hrest])
      rw [r.accepts_iff_eq_restrictOrder σ₁ rfl, r.accepts_iff_eq_restrictOrder σ₂ rfl, hsub_rest]
    let Terms : Finset (NormTerm n) :=
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => s.accepts σ ∧ t.accepts σ).image
        fun σ => restrictOrder σ U
    refine ⟨Terms.toList, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hu)
      exact ⟨by rwa [restrictOrder_supp], by rw [restrictOrder_length, hU_card]⟩
    · intro u hu
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hu)
      have hτt : t.accepts τ := (Finset.mem_filter.mp hτ).2.2
      refine ⟨by rwa [restrictOrder_supp], fun σ hacc => ?_⟩
      have hrest : restrictOrder τ U = restrictOrder σ U :=
        (NormTerm.accepts_iff_eq_restrictOrder _ σ (restrictOrder_supp τ U)).mp hacc
      exact (hacc_of_rest t htU hrest).mp hτt
    · intro σ
      have hnd := Finset.nodup_toList Terms
      rw [normAccCount_eq]
      have hfilt : Terms.toList.filter (fun u => decide (u.accepts σ)) =
          Terms.toList.filter (fun u => decide (u = restrictOrder σ U)) := by
        refine List.filter_congr fun u hu => ?_
        obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hu)
        rw [decide_eq_decide]
        exact NormTerm.accepts_iff_eq_restrictOrder _ σ (restrictOrder_supp τ U)
      rw [List.countP_eq_length_filter, hfilt, ← List.countP_eq_length_filter]
      have hcnt : ∀ (L : List (NormTerm n)), L.Nodup →
          L.countP (fun u => decide (u = restrictOrder σ U)) =
            if restrictOrder σ U ∈ L then 1 else 0 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a L ih =>
          intro hL
          rw [List.nodup_cons] at hL
          rw [List.countP_cons, ih hL.2]
          by_cases ha : a = restrictOrder σ U
          · subst ha; simp [hL.1]
          · simp [ha, Ne.symm ha]
      rw [hcnt Terms.toList hnd]
      simp only [Finset.mem_toList]
      congr 1
      apply propext
      simp only [Terms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, ⟨hτs, hτt⟩, hrest⟩
        exact ⟨(hacc_of_rest s hsU hrest).mp hτs, (hacc_of_rest t htU hrest).mp hτt⟩
      · intro hσ
        exact ⟨σ, hσ, rfl⟩
  have hex : ∀ s : NormTerm n,
      ∃ L : List (NormTerm n),
        (((⟨0, hn⟩ : Fin n) ∈ s.supp ∧ s.list.length = h) →
          IsNormalizedDNF n hn k' L ∧
          (∀ u ∈ L, t.supp ⊆ u.supp ∧ ∀ σ, u.accepts σ → t.accepts σ) ∧
          ∀ σ : Equiv.Perm (Fin n),
            normAccCount L σ = if s.accepts σ ∧ t.accepts σ then 1 else 0) := by
    intro s
    by_cases hs : (⟨0, hn⟩ : Fin n) ∈ s.supp ∧ s.list.length = h
    · obtain ⟨L, h1, h2, h3⟩ := hsingle s hs
      exact ⟨L, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h => (hs h).elim⟩
  choose f hf using hex
  let N' : List (NormTerm n) := N.flatMap f
  have hN'_norm : IsNormalizedDNF n hn k' N' := by
    intro u hu
    obtain ⟨s, hsN, hus⟩ := List.mem_flatMap.mp hu
    exact (hf s (hN s hsN)).1 u hus
  have hN'_supp : ∀ u ∈ N', t.supp ⊆ u.supp ∧ ∀ σ, u.accepts σ → t.accepts σ := by
    intro u hu
    obtain ⟨s, hsN, hus⟩ := List.mem_flatMap.mp hu
    exact (hf s (hN s hsN)).2.1 u hus
  have hN'_cnt : ∀ σ : Equiv.Perm (Fin n),
      normAccCount N' σ = if t.accepts σ then normAccCount N σ else 0 := by
    intro σ
    have haux : ∀ L : List (NormTerm n), (∀ s ∈ L, (⟨0, hn⟩ : Fin n) ∈ s.supp ∧ s.list.length = h) →
        normAccCount (L.flatMap f) σ = if t.accepts σ then normAccCount L σ else 0 := by
      intro L hL
      induction L with
      | nil => simp [normAccCount_eq]
      | cons s L ih =>
        simp only [List.flatMap_cons, normAccCount_eq, List.countP_append, List.countP_cons] at ih ⊢
        rw [ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
        have h1 := (hf s (hL s List.mem_cons_self)).2.2 σ
        rw [normAccCount_eq] at h1
        rw [h1]
        by_cases ht : t.accepts σ <;> by_cases hs : s.accepts σ <;> simp [ht, hs, add_comm]
    exact haux N hN
  have hN'_eval : ∀ σ : Equiv.Perm (Fin n),
      (normDNFToDNF N').eval (orderToAssign σ) =
        ((normDNFToDNF N).eval (orderToAssign σ) && t.toTerm.eval (orderToAssign σ)) := by
    intro σ
    have hpos : ∀ L : List (NormTerm n),
        (normDNFToDNF L).eval (orderToAssign σ) = true ↔ 0 < normAccCount L σ := by
      intro L
      rw [DNF.eval_eq_true_iff, normAccCount_eq, List.countP_pos_iff]
      simp only [normDNFToDNF_eq, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hux⟩
        exact ⟨u, hu, (u.eval_toTerm_orderToAssign_iff σ).mp hux⟩
      · rintro ⟨u, hu, hacc⟩
        exact ⟨u.toTerm, ⟨u, hu, rfl⟩, (u.eval_toTerm_orderToAssign_iff σ).mpr hacc⟩
    rw [Bool.eq_iff_iff, Bool.and_eq_true, hpos N', hpos N, t.eval_toTerm_orderToAssign_iff σ,
      hN'_cnt σ]
    by_cases ht : t.accepts σ <;> simp [ht]
  have hpe_eq : lopPE n (dnfToMvPoly (normDNFToDNF N) * termToMvPoly t.toTerm) =
      lopPE n (dnfToMvPoly (normDNFToDNF N') + 1 - termToMvPoly t.toTerm) := by
    rw [lopPE_apply, lopPE_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [map_mul, map_sub, map_add, map_one, eval_termToMvPoly]
    rw [eval_normDNF_eq_count, eval_normDNF_eq_count, hN'_cnt σ]
    by_cases ht : t.accepts σ
    · have htt := (t.eval_toTerm_orderToAssign_iff σ).mpr ht
      simp [ht, htt, bitVal]
    · have htf : t.toTerm.eval (orderToAssign σ) = false := by
        cases h : t.toTerm.eval (orderToAssign σ)
        · rfl
        · exact (ht ((t.eval_toTerm_orderToAssign_iff σ).mp h)).elim
      simp [ht, htf, bitVal]
  exact ⟨N', hN'_norm, hN'_supp, hN'_cnt, hN'_eval, hpe_eq⟩

/-! ### Hitting Triples Observation (`triple-count`) and General Theorem (`thm:PEwJunta`) -/

/-- **Observation (`triple-count`, `Main.tex:987-1003`)**: Any `{0, 1}`-array `H : α³ → Bool`
whose `1`-entries have pairwise distinct coordinates and satisfy `H i j k = H i k j` has
`q ≤ 4 * |α|.choose 3 + 2 * |HitTriples|`, i.e., at least `(q - 4 * |α|.choose 3) / 2` unordered
hitting triples `{i, j, k}` where all 6 permutations have value `1`. -/
theorem obs_tripleCount {α : Type*} [Fintype α] [DecidableEq α]
    (H : α → α → α → Bool)
    (hdistinct : ∀ i j k, H i j k = true → i ≠ j ∧ j ≠ k ∧ i ≠ k)
    (hsym : ∀ i j k, H i j k = H i k j) :
    (Finset.univ.filter fun p : α × α × α => H p.1 p.2.1 p.2.2 = true).card ≤
      4 * (Fintype.card α).choose 3 +
        2 * ((Finset.univ : Finset α).powersetCard 3 |>.filter fun e : Finset α =>
          ∀ a ∈ e, ∀ b ∈ e, ∀ c ∈ e, a ≠ b → b ≠ c → a ≠ c → H a b c = true).card := by
  classical
  let E : Finset (Finset α) := (Finset.univ : Finset α).powersetCard 3
  let P : Finset (α × α × α) := Finset.univ.filter fun p => H p.1 p.2.1 p.2.2 = true
  let Hit : Finset (Finset α) :=
    E.filter fun e => ∀ a ∈ e, ∀ b ∈ e, ∀ c ∈ e, a ≠ b → b ≠ c → a ≠ c → H a b c = true
  have hmaps : ∀ p ∈ P, ({p.1, p.2.1, p.2.2} : Finset α) ∈ E := by
    intro p hp
    obtain ⟨h12, h23, h13⟩ := hdistinct p.1 p.2.1 p.2.2 (Finset.mem_filter.mp hp).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : α × α × α => ({p.1, p.2.1, p.2.2} : Finset α)) hmaps]
  have hfiber_le : ∀ e ∈ E,
      (P.filter fun p => ({p.1, p.2.1, p.2.2} : Finset α) = e).card ≤
        4 + if e ∈ Hit then 2 else 0 := by
    intro e he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
      Finset.card_eq_three.mp (Finset.mem_powersetCard.mp he).2
    let All6 : Finset (α × α × α) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hsub : P.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset α) = {a, b, c}) ⊆ All6 := by
      intro p hp
      have hHp : H p.1 p.2.1 p.2.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      obtain ⟨h12, h23, h13⟩ := hdistinct p.1 p.2.1 p.2.2 hHp
      have hpe := (Finset.mem_filter.mp hp).2
      have hm1 : p.1 ∈ ({a, b, c} : Finset α) := hpe ▸ Finset.mem_insert_self _ _
      have hm2 : p.2.1 ∈ ({a, b, c} : Finset α) :=
        hpe ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hm3 : p.2.2 ∈ ({a, b, c} : Finset α) :=
        hpe ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
      simp only [All6, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
        rcases hm3 with h3 | h3 | h3
      all_goals first
        | exact (h12 (h1.trans h2.symm)).elim
        | exact (h23 (h2.trans h3.symm)).elim
        | exact (h13 (h1.trans h3.symm)).elim
        | simp [h1, h2, h3]
    by_cases hhit : ({a, b, c} : Finset α) ∈ Hit
    · simp only [hhit, ↓reduceIte]
      refine (Finset.card_le_card hsub).trans ?_
      have h6 : All6.card ≤ 6 := by
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        exact Finset.card_le_two
      exact h6
    · simp only [hhit, ↓reduceIte, Nat.add_zero]
      -- Since `{a, b, c} ∉ Hit`, at least one of the 3 symmetric pairs has `H = false`.
      have hnot_all : ¬ (H a b c = true ∧ H b a c = true ∧ H c a b = true) := by
        rintro ⟨h1, h2, h3⟩
        apply hhit
        refine Finset.mem_filter.mpr ⟨he, fun x hx y hy z hz hxy hyz hxz => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl
        all_goals first
          | exact (hxy rfl).elim
          | exact (hyz rfl).elim
          | exact (hxz rfl).elim
          | exact h1
          | exact (hsym _ _ _).trans h1
          | exact h2
          | exact (hsym _ _ _).trans h2
          | exact h3
          | exact (hsym _ _ _).trans h3
      -- Helper: any 4-element finset has card ≤ 4.
      have hcard4 : ∀ (u₁ u₂ u₃ u₄ : α × α × α), ({u₁, u₂, u₃, u₄} : Finset (α × α × α)).card ≤ 4 :=
        fun u₁ u₂ u₃ u₄ =>
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
      by_cases h1 : H a b c = true
      · by_cases h2 : H b a c = true
        · have h3 : H c a b ≠ true := fun h => hnot_all ⟨h1, h2, h⟩
          have h3' : H c b a ≠ true := fun h => h3 ((hsym c a b).trans h)
          have hsub4 : P.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset α) = {a, b, c}) ⊆
              {(a, b, c), (a, c, b), (b, a, c), (b, c, a)} := by
            intro p hp
            have hHp : H p.1 p.2.1 p.2.2 = true :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp6 := hsub hp
            simp only [All6, Finset.mem_insert, Finset.mem_singleton] at hp6 ⊢
            rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact (h3 hHp).elim
            · exact (h3' hHp).elim
          exact (Finset.card_le_card hsub4).trans (hcard4 _ _ _ _)
        · have h2' : H b c a ≠ true := fun h => h2 ((hsym b a c).trans h)
          have hsub4 : P.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset α) = {a, b, c}) ⊆
              {(a, b, c), (a, c, b), (c, a, b), (c, b, a)} := by
            intro p hp
            have hHp : H p.1 p.2.1 p.2.2 = true :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp6 := hsub hp
            simp only [All6, Finset.mem_insert, Finset.mem_singleton] at hp6 ⊢
            rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact (h2 hHp).elim
            · exact (h2' hHp).elim
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          exact (Finset.card_le_card hsub4).trans (hcard4 _ _ _ _)
      · have h1' : H a c b ≠ true := fun h => h1 ((hsym a b c).trans h)
        have hsub4 : P.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset α) = {a, b, c}) ⊆
            {(b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
          intro p hp
          have hHp : H p.1 p.2.1 p.2.2 = true :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hp6 := hsub hp
          simp only [All6, Finset.mem_insert, Finset.mem_singleton] at hp6 ⊢
          rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (h1 hHp).elim
          · exact (h1' hHp).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        exact (Finset.card_le_card hsub4).trans (hcard4 _ _ _ _)
  calc ∑ e ∈ E, (P.filter fun p => ({p.1, p.2.1, p.2.2} : Finset α) = e).card
      ≤ ∑ e ∈ E, (4 + if e ∈ Hit then 2 else 0) := Finset.sum_le_sum hfiber_le
    _ = 4 * E.card + 2 * (E.filter (· ∈ Hit)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm E.card 4]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = 4 * (Fintype.card α).choose 3 + 2 * Hit.card := by
        have hE : E.card = (Fintype.card α).choose 3 := by simp [E, Finset.card_powersetCard]
        have hH : E.filter (· ∈ Hit) = Hit := by ext e; simp only [Finset.mem_filter, Hit]; tauto
        rw [hE, hH]

/-- Sharp form of **Theorem 4.11 (`thm:PEwJunta`, `Main.tex:941-1016`)**: if `t` has support size
`ℓ` with `0 ∈ t.supp`, `N` is a normalized DNF of support size `h` weakening `M_0` on total
orders, and `ℓ + h - 1 ≤ n / 100` (with `n ≥ 2`), then `𝔼̃[N t] ≥ 0`. -/
theorem thm_PEwJunta_sharp {n : ℕ} (hn2 : 2 ≤ n)
    (t : NormTerm n) (h0t : (⟨0, by omega⟩ : Fin n) ∈ t.supp)
    (h : ℕ) (N : List (NormTerm n)) (hN : IsNormalizedDNF n (by omega) h N)
    (hW : IsOrderWeakeningM0 (by omega) N)
    (hbound : t.list.length + h - 1 ≤ n / 100) :
    0 ≤ lopPE n (dnfToMvPoly (normDNFToDNF N) * termToMvPoly t.toTerm) := by
  classical
  have hn : 0 < n := by omega
  -- `N` must be nonempty because `n ≥ 2` and `N` weakens `M_0`, so `1 ≤ h` and `1 ≤ ℓ`.
  have hN_ne : N ≠ [] := by
    intro hNil
    let τ := Equiv.swap (⟨0, hn⟩ : Fin n) ⟨1, hn2⟩
    have hNτ := hW τ (by simp [τ, Fin.ext_iff])
    rw [hNil, normDNFToDNF_eq, List.map_nil] at hNτ
    exact Bool.false_ne_true hNτ
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil N hN_ne
  have hh_pos : 1 ≤ h := by
    have hcard_pos : 0 < s₀.supp.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, (hN s₀ hs₀).1⟩
    rw [NormTerm.card_supp, (hN s₀ hs₀).2] at hcard_pos
    omega
  set ℓ := t.list.length
  have hℓ_pos : 1 ≤ ℓ := by
    have hcard_pos : 0 < t.supp.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0t⟩
    rw [NormTerm.card_supp] at hcard_pos
    exact hcard_pos
  set k' := ℓ + h - 1
  have hk'_pos : 1 ≤ k' := by omega
  have hn100 : 100 ≤ n := by omega
  have hbound_n : k' ≤ n := by omega
  -- Apply Lemma 4.10 (`lem_JuntaNormalization2`).
  obtain ⟨N', hN'_norm, hN'_supp, hN'_cnt, _, hpe_eq⟩ :=
    lem_JuntaNormalization2 hn t h0t h N hN hbound_n
  rw [hpe_eq]
  -- Define `R` (consistent with `t`, rejected by `N'`) and `Multi3` (consistent with `t`, accepted
  -- by ≥ 3 terms of `N'`).
  let R : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => t.accepts σ ∧ normAccCount N' σ = 0
  let Multi3 : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => t.accepts σ ∧ 3 ≤ normAccCount N' σ
  -- Show `(2 * Multi3.card - R.card) / n! ≤ lopPE n (N' + 1 - t)`, so it suffices to show
  -- `R.card ≤ 2 * Multi3.card`.
  suffices hgoal : R.card ≤ 2 * Multi3.card by
    rw [lopPE_apply]
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    have hpoint : ∀ σ : Equiv.Perm (Fin n),
        (if σ ∈ Multi3 then (2 : ℝ) else 0) - (if σ ∈ R then (1 : ℝ) else 0) ≤
          MvPolynomial.eval (bitPoint (orderToAssign σ))
            (dnfToMvPoly (normDNFToDNF N') + 1 - termToMvPoly t.toTerm) := by
      intro σ
      simp only [map_sub, map_add, map_one, eval_termToMvPoly]
      rw [eval_normDNF_eq_count]
      by_cases ht : t.accepts σ
      · have htt := (t.eval_toTerm_orderToAssign_iff σ).mpr ht
        have hbt : bitVal ℝ (t.toTerm.eval (orderToAssign σ)) = 1 := by simp [htt, bitVal]
        rw [hbt]
        by_cases h3 : 3 ≤ normAccCount N' σ
        · have hM : σ ∈ Multi3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, h3⟩
          have hnotR : σ ∉ R := fun h => by
            have := (Finset.mem_filter.mp h).2.2; omega
          have h3R : (3 : ℝ) ≤ (normAccCount N' σ : ℝ) := by exact_mod_cast h3
          simp [hM, hnotR]; linarith
        · by_cases h0 : normAccCount N' σ = 0
          · have hR : σ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, h0⟩
            have hnotM : σ ∉ Multi3 := fun h => h3 (Finset.mem_filter.mp h).2.2
            simp [hR, hnotM, h0]
          · have hnotR : σ ∉ R := fun h => h0 (Finset.mem_filter.mp h).2.2
            have hnotM : σ ∉ Multi3 := fun h => h3 (Finset.mem_filter.mp h).2.2
            simp [hnotR, hnotM]
            omega
      · have htf : t.toTerm.eval (orderToAssign σ) = false := by
          cases h : t.toTerm.eval (orderToAssign σ)
          · rfl
          · exact (ht ((t.eval_toTerm_orderToAssign_iff σ).mp h)).elim
        have hnotR : σ ∉ R := fun h => ht (Finset.mem_filter.mp h).2.1
        have hnotM : σ ∉ Multi3 := fun h => ht (Finset.mem_filter.mp h).2.1
        simp [hnotR, hnotM, htf, bitVal, hN'_cnt σ, ht]
    have hsum_le := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hpoint σ
    rw [Finset.sum_sub_distrib] at hsum_le
    have hMsum : (∑ σ : Equiv.Perm (Fin n), if σ ∈ Multi3 then (2 : ℝ) else 0) =
        2 * (Multi3.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hRsum : (∑ σ : Equiv.Perm (Fin n), if σ ∈ R then (1 : ℝ) else 0) = (R.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hMsum, hRsum] at hsum_le
    have hgoalR : (R.card : ℝ) ≤ 2 * (Multi3.card : ℝ) := by exact_mod_cast hgoal
    linarith
  rcases R.eq_empty_or_nonempty with hRe | _
  · rw [hRe, Finset.card_empty]; exact Nat.zero_le _
  -- Every `σ ∈ R` starts with `0`.
  have hR_starts0 : ∀ σ ∈ R, σ ⟨0, hn⟩ = ⟨0, hn⟩ := by
    intro σ hσ
    obtain ⟨htσ, h0'⟩ := (Finset.mem_filter.mp hσ).2
    have h0N : normAccCount N σ = 0 := by
      have := hN'_cnt σ
      simp only [htσ, ↓reduceIte] at this
      omega
    by_contra hne
    have hNσ := hW σ hne
    rw [normDNFToDNF_eq, DNF.eval_eq_true_iff] at hNσ
    obtain ⟨u, hu, hux⟩ := hNσ
    obtain ⟨s, hsN, rfl⟩ := List.mem_map.mp hu
    have hacc : s.accepts σ := (s.eval_toTerm_orderToAssign_iff σ).mp hux
    have hpos : 0 < normAccCount N σ := by
      rw [normAccCount_eq]
      exact List.countP_pos_iff.mpr ⟨s, hsN, decide_eq_true hacc⟩
    omega
  -- Work on `U := { x : Fin n // x ∉ t.supp }` (size `n - ℓ`).
  let U := { x : Fin n // x ∉ t.supp }
  have hcardU : Fintype.card U = n - ℓ := by
    have h1 : Fintype.card U = (Finset.univ \ t.supp).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      NormTerm.card_supp]
  have hU_ne0 : ∀ a : U, a.1 ≠ ⟨0, hn⟩ := fun a h => a.2 (h ▸ h0t)
  -- For every `σ ∈ R` and `a : U`, there exists `u ∈ N'` that is `σ`-good for `a.1`.
  have hex_good : ∀ σ ∈ R, ∀ a : U, ∃ u ∈ N', IsGoodFor hn σ a.1 (hU_ne0 a) u := by
    intro σ hσ a
    obtain ⟨htσ, h0'⟩ := (Finset.mem_filter.mp hσ).2
    have hσ0 := hR_starts0 σ hσ
    let π := prependOrder [a.1, ⟨0, hn⟩] (by simp [hU_ne0 a]) σ
    have hπ0 : π ⟨0, hn⟩ = a.1 := prependOrder_apply_lt _ _ σ ⟨0, hn⟩ (by simp)
    have hπ1 : π ⟨1, hn2⟩ = ⟨0, hn⟩ := prependOrder_apply_lt _ _ σ ⟨1, hn2⟩ (by simp)
    -- `t` still accepts `π` because `a.1 ∉ t.supp` and `σ 0 = 0`.
    have htπ : t.accepts π := by
      have hrest : restrictOrder π t.supp = restrictOrder σ t.supp := by
        rw [← prependOrder_singleton_zero hn σ hσ0]
        refine restrictOrder_prependOrder_insert_unused [a.1, ⟨0, hn⟩] [⟨0, hn⟩]
          (by simp [hU_ne0 a]) (by simp) σ t.supp (by simp [List.filter_cons, a.2]) fun x hx => ?_
        have hxa : x ≠ a.1 := fun h => a.2 (h ▸ hx)
        simp [hxa]
      rw [t.accepts_iff_eq_restrictOrder π rfl, hrest, ← t.accepts_iff_eq_restrictOrder σ rfl]
      exact htσ
    -- `N` accepts `π` since `π 0 = a.1 ≠ 0`, so `N'` accepts `π`.
    have hNπ := hW π (by rw [hπ0]; exact hU_ne0 a)
    have hNpos : 0 < normAccCount N π := by
      rw [normDNFToDNF_eq, DNF.eval_eq_true_iff] at hNπ
      obtain ⟨_, hu, hux⟩ := hNπ
      obtain ⟨s, hsN, rfl⟩ := List.mem_map.mp hu
      rw [normAccCount_eq]
      exact List.countP_pos_iff.mpr
        ⟨s, hsN, decide_eq_true ((s.eval_toTerm_orderToAssign_iff π).mp hux)⟩
    have hN'pos : 0 < normAccCount N' π := by
      rw [hN'_cnt π]; simp only [htπ, ↓reduceIte]; exact hNpos
    rw [normAccCount_eq] at hN'pos
    obtain ⟨u, huN', huacc⟩ := List.countP_pos_iff.mp hN'pos
    rw [decide_eq_true_eq] at huacc
    rcases (lem_accept hn u (hN'_norm u huN').1).2 hn2 π a.1 hπ0 hπ1 huacc with
      ⟨_, ha_not⟩ | htake
    · -- Contradiction: `u` would accept `σ`, contradicting `σ ∈ R`.
      have hrest : restrictOrder π u.supp = restrictOrder σ u.supp := by
        rw [← prependOrder_singleton_zero hn σ hσ0]
        refine restrictOrder_prependOrder_insert_unused [a.1, ⟨0, hn⟩] [⟨0, hn⟩]
          (by simp [hU_ne0 a]) (by simp) σ u.supp
          (by simp [List.filter_cons, ha_not]) fun x hx => ?_
        have hxa : x ≠ a.1 := fun h => ha_not (h ▸ hx)
        simp [hxa]
      have huσ : u.accepts σ := by
        rw [u.accepts_iff_eq_restrictOrder σ rfl, ← hrest,
          ← u.accepts_iff_eq_restrictOrder π rfl]
        exact huacc
      have hpos : 0 < normAccCount N' σ := by
        rw [normAccCount_eq]
        exact List.countP_pos_iff.mpr ⟨u, huN', decide_eq_true huσ⟩
      omega
    · exact ⟨u, huN', htake, huacc⟩
  -- Define the hitting-triple array `H σ : U → U → U → Bool`.
  let H (σ : Equiv.Perm (Fin n)) (a b c : U) : Bool :=
    decide (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∃ u ∈ N', IsGoodFor hn σ a.1 (hU_ne0 a) u ∧ b.1 ∉ u.supp ∧ c.1 ∉ u.supp)
  -- For each `σ ∈ R`, collect the orders `prependOrder [a.1, b.1, c.1, 0] _ σ` generated by
  -- ordered hitting triples `(a, b, c)`.
  let P3 (σ : Equiv.Perm (Fin n)) : Finset (U × U × U) :=
    Finset.univ.filter fun p =>
      H σ p.1 p.2.1 p.2.2 = true ∧ H σ p.2.1 p.1 p.2.2 = true ∧ H σ p.2.2 p.1 p.2.1 = true
  let mkOrder (σ : Equiv.Perm (Fin n)) (p : U × U × U) : Equiv.Perm (Fin n) :=
    if h : p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 then
      prependOrder [p.1.1, p.2.1.1, p.2.2.1, ⟨0, hn⟩]
        (by
          have h12 : p.1.1 ≠ p.2.1.1 := Subtype.ext_iff.not.mp h.1
          have h23 : p.2.1.1 ≠ p.2.2.1 := Subtype.ext_iff.not.mp h.2.1
          have h13 : p.1.1 ≠ p.2.2.1 := Subtype.ext_iff.not.mp h.2.2
          simp [h12, h23, h13, hU_ne0 p.1, hU_ne0 p.2.1, hU_ne0 p.2.2]) σ
    else σ
  let Gen3 (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    (P3 σ).image (mkOrder σ)
  -- Every `ω ∈ Gen3 σ` lies in `Multi3` (consistent with `t` and accepted by ≥ 3 terms of `N'`).
  have hGen3_sub : ∀ σ ∈ R, Gen3 σ ⊆ Multi3 := by
    intro σ hσ ω hω
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := Finset.mem_image.mp hω
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
    simp only [H, decide_eq_true_eq] at h1 h2 h3
    obtain ⟨hab, hbc, hac, u₁, hu₁N, hg₁, hb₁, hc₁⟩ := h1
    obtain ⟨_, _, _, u₂, hu₂N, hg₂, ha₂, hc₂⟩ := h2
    obtain ⟨_, _, _, u₃, hu₃N, hg₃, ha₃, hb₃⟩ := h3
    have hdist : a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨hab, hbc, hac⟩
    have hab' : a.1 ≠ b.1 := Subtype.ext_iff.not.mp hab
    have hbc' : b.1 ≠ c.1 := Subtype.ext_iff.not.mp hbc
    have hac' : a.1 ≠ c.1 := Subtype.ext_iff.not.mp hac
    have hnd4 : ([a.1, b.1, c.1, ⟨0, hn⟩] : List (Fin n)).Nodup := by
      simp [hab', hbc', hac', hU_ne0 a, hU_ne0 b, hU_ne0 c]
    have hmk : mkOrder σ (a, b, c) = prependOrder [a.1, b.1, c.1, ⟨0, hn⟩] hnd4 σ := by
      dsimp only [mkOrder]
      split_ifs
      rfl
    rw [hmk]
    let ω' := prependOrder [a.1, b.1, c.1, ⟨0, hn⟩] hnd4 σ
    -- `t` accepts `ω'` because `a, b, c ∉ t.supp`.
    have htω' : t.accepts ω' := by
      have hrest : restrictOrder ω' t.supp = restrictOrder σ t.supp := by
        rw [← prependOrder_singleton_zero hn σ (hR_starts0 σ hσ)]
        refine restrictOrder_prependOrder_insert_unused _ _ hnd4 (by simp) σ t.supp
          (by simp [List.filter_cons, a.2, b.2, c.2]) fun x hx => ?_
        have hxa : x ≠ a.1 := fun h => a.2 (h ▸ hx)
        have hxb : x ≠ b.1 := fun h => b.2 (h ▸ hx)
        have hxc : x ≠ c.1 := fun h => c.2 (h ▸ hx)
        simp [hxa, hxb, hxc]
      rw [t.accepts_iff_eq_restrictOrder ω' rfl, hrest, ← t.accepts_iff_eq_restrictOrder σ rfl]
      exact (Finset.mem_filter.mp hσ).2.1
    -- All three terms `u₁, u₂, u₃` accept `ω'` and are pairwise distinct.
    have hacc₁ : u₁.accepts ω' := by
      have hrest : restrictOrder ω' u₁.supp =
          restrictOrder (prependOrder [a.1, ⟨0, hn⟩] (by simp [hU_ne0 a]) σ) u₁.supp := by
        refine restrictOrder_prependOrder_insert_unused _ _ hnd4 _ σ u₁.supp
          (by simp [List.filter_cons, hb₁, hc₁]) fun x hx => ?_
        have hxb : x ≠ b.1 := fun h => hb₁ (h ▸ hx)
        have hxc : x ≠ c.1 := fun h => hc₁ (h ▸ hx)
        simp [hxb, hxc]
      rw [u₁.accepts_iff_eq_restrictOrder ω' rfl, hrest, ← u₁.accepts_iff_eq_restrictOrder _ rfl]
      exact hg₁.2
    have hacc₂ : u₂.accepts ω' := by
      have hrest : restrictOrder ω' u₂.supp =
          restrictOrder (prependOrder [b.1, ⟨0, hn⟩] (by simp [hU_ne0 b]) σ) u₂.supp := by
        refine restrictOrder_prependOrder_insert_unused _ _ hnd4 _ σ u₂.supp
          (by simp [List.filter_cons, ha₂, hc₂]) fun x hx => ?_
        have hxa : x ≠ a.1 := fun h => ha₂ (h ▸ hx)
        have hxc : x ≠ c.1 := fun h => hc₂ (h ▸ hx)
        simp [hxa, hxc]
      rw [u₂.accepts_iff_eq_restrictOrder ω' rfl, hrest, ← u₂.accepts_iff_eq_restrictOrder _ rfl]
      exact hg₂.2
    have hacc₃ : u₃.accepts ω' := by
      have hrest : restrictOrder ω' u₃.supp =
          restrictOrder (prependOrder [c.1, ⟨0, hn⟩] (by simp [hU_ne0 c]) σ) u₃.supp := by
        refine restrictOrder_prependOrder_insert_unused _ _ hnd4 _ σ u₃.supp
          (by simp [List.filter_cons, ha₃, hb₃]) fun x hx => ?_
        have hxa : x ≠ a.1 := fun h => ha₃ (h ▸ hx)
        have hxb : x ≠ b.1 := fun h => hb₃ (h ▸ hx)
        simp [hxa, hxb]
      rw [u₃.accepts_iff_eq_restrictOrder ω' rfl, hrest, ← u₃.accepts_iff_eq_restrictOrder _ rfl]
      exact hg₃.2
    have hne12 : u₁ ≠ u₂ := fun h => by
      subst h; have h12 := hg₁.1.symm.trans hg₂.1
      simp only [List.cons.injEq] at h12; exact hab' h12.1
    have hne23 : u₂ ≠ u₃ := fun h => by
      subst h; have h23 := hg₂.1.symm.trans hg₃.1
      simp only [List.cons.injEq] at h23; exact hbc' h23.1
    have hne13 : u₁ ≠ u₃ := fun h => by
      subst h; have h13 := hg₁.1.symm.trans hg₃.1
      simp only [List.cons.injEq] at h13; exact hac' h13.1
    have h3acc : 3 ≤ normAccCount N' ω' := by
      have hsub3 : ({u₁, u₂, u₃} : Finset (NormTerm n)) ⊆
          (N'.filter fun u => decide (u.accepts ω')).toFinset := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rcases hu with rfl | rfl | rfl
        · exact ⟨hu₁N, hacc₁⟩
        · exact ⟨hu₂N, hacc₂⟩
        · exact ⟨hu₃N, hacc₃⟩
      have hcard3 : ({u₁, u₂, u₃} : Finset (NormTerm n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
      have hle1 : 3 ≤ (N'.filter fun u => decide (u.accepts ω')).toFinset.card :=
        hcard3 ▸ Finset.card_le_card hsub3
      have hle2 : (N'.filter fun u => decide (u.accepts ω')).toFinset.card ≤
          normAccCount N' ω' := by
        rw [normAccCount_eq, List.countP_eq_length_filter]
        exact List.toFinset_card_le _
      exact hle1.trans hle2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htω', h3acc⟩
  -- Lower bound `|Gen3 σ| ≥ 3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3)`.
  have hGen3_card : ∀ σ ∈ R,
      3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3) ≤ (Gen3 σ).card := by
    intro σ hσ
    have hn3 : 2 < n := by omega
    have hinj : Set.InjOn (mkOrder σ) (P3 σ) := by
      intro p hp q hq heq
      have hp1 : p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 := by
        have := (Finset.mem_filter.mp hp).2.1
        simp only [H, decide_eq_true_eq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
      have hq1 : q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 := by
        have := (Finset.mem_filter.mp hq).2.1
        simp only [H, decide_eq_true_eq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
      dsimp only [mkOrder] at heq
      split_ifs at heq
      have h0 : p.1.1 = q.1.1 := by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨0, hn⟩) heq
        simpa [prependOrder_apply_lt] using this
      have h1 : p.2.1.1 = q.2.1.1 := by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨1, hn2⟩) heq
        simpa [prependOrder_apply_lt] using this
      have h2 : p.2.2.1 = q.2.2.1 := by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨2, hn3⟩) heq
        simpa [prependOrder_apply_lt] using this
      exact Prod.ext (Subtype.ext h0) (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    rw [Finset.card_image_of_injOn hinj]
    let Hit3 : Finset (Finset U) :=
      (Finset.univ : Finset U).powersetCard 3 |>.filter fun e =>
        ∀ a ∈ e, ∀ b ∈ e, ∀ c ∈ e, a ≠ b → b ≠ c → a ≠ c → H σ a b c = true
    have hP3_eq : (P3 σ).card = 6 * Hit3.card := by
      have hmaps : ∀ p ∈ P3 σ, ({p.1, p.2.1, p.2.2} : Finset U) ∈ Hit3 := by
        intro p hp
        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
        have h1' := h1; simp only [H, decide_eq_true_eq] at h1'
        obtain ⟨h12, h23, h13, _⟩ := h1'
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]⟩,
          fun x hx y hy z hz hxy hyz hxz => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        have hsym : ∀ u v w : U, H σ u v w = H σ u w v := fun u v w => by
          simp only [H, decide_eq_decide]
          constructor
          · rintro ⟨a1, a2, a3, t', ht', hg', hv, hw⟩
            exact ⟨a3, Ne.symm a2, a1, t', ht', hg', hw, hv⟩
          · rintro ⟨a1, a2, a3, t', ht', hg', hw, hv⟩
            exact ⟨a3, Ne.symm a2, a1, t', ht', hg', hv, hw⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl
        all_goals first
          | exact (hxy rfl).elim
          | exact (hyz rfl).elim
          | exact (hxz rfl).elim
          | exact h1
          | exact (hsym _ _ _).trans h1
          | exact h2
          | exact (hsym _ _ _).trans h2
          | exact h3
          | exact (hsym _ _ _).trans h3
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun p : U × U × U => ({p.1, p.2.1, p.2.2} : Finset U)) hmaps]
      have hfib : ∀ e ∈ Hit3,
          ((P3 σ).filter fun p => ({p.1, p.2.1, p.2.2} : Finset U) = e).card = 6 := by
        intro e he
        obtain ⟨heE, heH⟩ := Finset.mem_filter.mp he
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
          Finset.card_eq_three.mp (Finset.mem_powersetCard.mp heE).2
        let f6 : Fin 6 → U × U × U
          | 0 => (a, b, c)
          | 1 => (a, c, b)
          | 2 => (b, a, c)
          | 3 => (b, c, a)
          | 4 => (c, a, b)
          | 5 => (c, b, a)
        have hba : b ≠ a := Ne.symm hab
        have hca : c ≠ a := Ne.symm hac
        have hcb : c ≠ b := Ne.symm hbc
        have hset3 : ∀ x y z : U, x ∈ ({a, b, c} : Finset U) → y ∈ ({a, b, c} : Finset U) →
            z ∈ ({a, b, c} : Finset U) → x ≠ y → y ≠ z → x ≠ z →
            ({x, y, z} : Finset U) = {a, b, c} := by
          intro x y z hx hy hz hxy hyz hxz
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
              Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
        have hcard6 : ((P3 σ).filter fun p => ({p.1, p.2.1, p.2.2} : Finset U) = {a, b, c}).card =
            (Finset.univ : Finset (Fin 6)).card := by
          symm
          refine Finset.card_bij (fun k _ => f6 k) ?_ ?_ ?_
          · intro k _
            have ha_m : a ∈ ({a, b, c} : Finset U) := by simp
            have hb_m : b ∈ ({a, b, c} : Finset U) := by simp
            have hc_m : c ∈ ({a, b, c} : Finset U) := by simp
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · fin_cases k <;> dsimp only [f6]
              · exact ⟨heH a ha_m b hb_m c hc_m hab hbc hac,
                  heH b hb_m a ha_m c hc_m hba hac hbc,
                  heH c hc_m a ha_m b hb_m hca hab hcb⟩
              · exact ⟨heH a ha_m c hc_m b hb_m hac hcb hab,
                  heH c hc_m a ha_m b hb_m hca hab hcb,
                  heH b hb_m a ha_m c hc_m hba hac hbc⟩
              · exact ⟨heH b hb_m a ha_m c hc_m hba hac hbc,
                  heH a ha_m b hb_m c hc_m hab hbc hac,
                  heH c hc_m b hb_m a ha_m hcb hba hca⟩
              · exact ⟨heH b hb_m c hc_m a ha_m hbc hca hba,
                  heH c hc_m b hb_m a ha_m hcb hba hca,
                  heH a ha_m b hb_m c hc_m hab hbc hac⟩
              · exact ⟨heH c hc_m a ha_m b hb_m hca hab hcb,
                  heH a ha_m c hc_m b hb_m hac hcb hab,
                  heH b hb_m c hc_m a ha_m hbc hca hba⟩
              · exact ⟨heH c hc_m b hb_m a ha_m hcb hba hca,
                  heH b hb_m c hc_m a ha_m hbc hca hba,
                  heH a ha_m c hc_m b hb_m hac hcb hab⟩
            · fin_cases k <;> dsimp only [f6] <;> apply hset3 <;>
                simp [hab, hac, hbc, hba, hca, hcb]
          · intro k₁ _ k₂ _ heq
            fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [f6] at heq
            all_goals first
              | rfl
              | exact (hab (congrArg Prod.fst heq)).elim
              | exact (hac (congrArg Prod.fst heq)).elim
              | exact (hba (congrArg Prod.fst heq)).elim
              | exact (hbc (congrArg Prod.fst heq)).elim
              | exact (hca (congrArg Prod.fst heq)).elim
              | exact (hcb (congrArg Prod.fst heq)).elim
              | exact (hab (congrArg (fun p => p.2.1) heq)).elim
              | exact (hac (congrArg (fun p => p.2.1) heq)).elim
              | exact (hba (congrArg (fun p => p.2.1) heq)).elim
              | exact (hbc (congrArg (fun p => p.2.1) heq)).elim
              | exact (hca (congrArg (fun p => p.2.1) heq)).elim
              | exact (hcb (congrArg (fun p => p.2.1) heq)).elim
          · intro p hp
            rcases p with ⟨x, y, z⟩
            obtain ⟨hpP, hpe⟩ := Finset.mem_filter.mp hp
            have h1' := (Finset.mem_filter.mp hpP).2.1
            simp only [H, decide_eq_true_eq] at h1'
            obtain ⟨h12, h23, h13, _⟩ := h1'
            have hm1 : x ∈ ({a, b, c} : Finset U) := hpe ▸ Finset.mem_insert_self _ _
            have hm2 : y ∈ ({a, b, c} : Finset U) :=
              hpe ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hm3 : z ∈ ({a, b, c} : Finset U) :=
              hpe ▸ Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
            rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;>
              rcases hm3 with rfl | rfl | rfl
            all_goals first
              | exact (h12 rfl).elim
              | exact (h23 rfl).elim
              | exact (h13 rfl).elim
              | exact ⟨0, Finset.mem_univ _, rfl⟩
              | exact ⟨1, Finset.mem_univ _, rfl⟩
              | exact ⟨2, Finset.mem_univ _, rfl⟩
              | exact ⟨3, Finset.mem_univ _, rfl⟩
              | exact ⟨4, Finset.mem_univ _, rfl⟩
              | exact ⟨5, Finset.mem_univ _, rfl⟩
        simpa using hcard6
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hP3_eq]
    -- Count `1`-entries of `H σ`: at least `(n - ℓ) * (n - k') * (n - k' - 1)`.
    have hq_ge : (n - ℓ) * (n - k') * (n - k' - 1) ≤
        (Finset.univ.filter fun p : U × U × U => H σ p.1 p.2.1 p.2.2 = true).card := by
      have hsplit : (Finset.univ.filter fun p : U × U × U => H σ p.1 p.2.1 p.2.2 = true).card =
          ∑ a : U, (Finset.univ.filter fun bc : U × U => H σ a bc.1 bc.2 = true).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
      rw [hsplit]
      have hrow : ∀ a : U, (n - k') * (n - k' - 1) ≤
          (Finset.univ.filter fun bc : U × U => H σ a bc.1 bc.2 = true).card := by
        intro a
        obtain ⟨u, huN', hg⟩ := hex_good σ hσ a
        have ht_sub_u : t.supp ⊆ u.supp := (hN'_supp u huN').1
        have ha_u : a.1 ∈ u.supp := by
          have h1 : a.1 ∈ u.list.take 2 := by rw [hg.1]; exact List.mem_cons_self
          exact (NormTerm.mem_supp_iff u a.1).mpr (List.mem_of_mem_take h1)
        let OutU : Finset (Fin n) := Finset.univ \ u.supp
        have hOutU_card : OutU.card = n - k' := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            NormTerm.card_supp, (hN'_norm u huN').2]
        let DistPairs : Finset (Fin n × Fin n) :=
          (OutU ×ˢ OutU).filter fun p => p.1 ≠ p.2
        have hDP_card : DistPairs.card = (n - k') * (n - k' - 1) := by
          have h1 : DistPairs.card = ∑ x ∈ OutU, (OutU.erase x).card := by
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
          rw [h1]
          have hconst : ∀ x ∈ OutU, (OutU.erase x).card = n - k' - 1 := fun x hx => by
            rw [Finset.card_erase_of_mem hx, hOutU_card]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hOutU_card, smul_eq_mul]
        rw [← hDP_card]
        refine Finset.card_le_card_of_injOn
          (fun p : Fin n × Fin n =>
            if h : p.1 ∉ t.supp ∧ p.2 ∉ t.supp then (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else (a, a))
          (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_)
        · obtain ⟨hmem, hpne⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
          have hp1_not : p.1 ∉ u.supp := (Finset.mem_sdiff.mp hp1).2
          have hp2_not : p.2 ∉ u.supp := (Finset.mem_sdiff.mp hp2).2
          have hp1_t : p.1 ∉ t.supp := fun h => hp1_not (ht_sub_u h)
          have hp2_t : p.2 ∉ t.supp := fun h => hp2_not (ht_sub_u h)
          have hpt : p.1 ∉ t.supp ∧ p.2 ∉ t.supp := ⟨hp1_t, hp2_t⟩
          dsimp only
          split_ifs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [H, decide_eq_true_eq]
          refine ⟨fun h => hp1_not ((show a.1 = p.1 from Subtype.ext_iff.mp h) ▸ ha_u),
            fun h => hpne (Subtype.ext_iff.mp h),
            fun h => hp2_not ((show a.1 = p.2 from Subtype.ext_iff.mp h) ▸ ha_u),
            u, huN', hg, hp1_not, hp2_not⟩
        · have hp1 : p₁.1 ∉ t.supp ∧ p₁.2 ∉ t.supp := by
            obtain ⟨hm, _⟩ := Finset.mem_filter.mp h₁
            obtain ⟨a1, a2⟩ := Finset.mem_product.mp hm
            exact ⟨fun h => (Finset.mem_sdiff.mp a1).2 (ht_sub_u h),
              fun h => (Finset.mem_sdiff.mp a2).2 (ht_sub_u h)⟩
          have hp2 : p₂.1 ∉ t.supp ∧ p₂.2 ∉ t.supp := by
            obtain ⟨hm, _⟩ := Finset.mem_filter.mp h₂
            obtain ⟨a1, a2⟩ := Finset.mem_product.mp hm
            exact ⟨fun h => (Finset.mem_sdiff.mp a1).2 (ht_sub_u h),
              fun h => (Finset.mem_sdiff.mp a2).2 (ht_sub_u h)⟩
          dsimp only at heq
          split_ifs at heq
          exact Prod.ext (congrArg (fun q => q.1.1) heq) (congrArg (fun q => q.2.1) heq)
      calc (n - ℓ) * (n - k') * (n - k' - 1)
          = ∑ _a : U, ((n - k') * (n - k' - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcardU, smul_eq_mul, mul_assoc]
        _ ≤ ∑ a : U, (Finset.univ.filter fun bc : U × U => H σ a bc.1 bc.2 = true).card :=
            Finset.sum_le_sum fun a _ => hrow a
    have htriple : (Finset.univ.filter fun p : U × U × U => H σ p.1 p.2.1 p.2.2 = true).card ≤
        4 * (n - ℓ).choose 3 + 2 * Hit3.card := by
      have h0 := obs_tripleCount (H σ)
        (fun i j k h => by simp only [H, decide_eq_true_eq] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun i j k => by
          simp only [H, decide_eq_decide]
          constructor
          · rintro ⟨a1, a2, a3, u, hu, hg, hj, hk⟩
            exact ⟨a3, Ne.symm a2, a1, u, hu, hg, hk, hj⟩
          · rintro ⟨a1, a2, a3, u, hu, hg, hk, hj⟩
            exact ⟨a3, Ne.symm a2, a1, u, hu, hg, hj, hk⟩)
      rwa [hcardU] at h0
    omega
  -- Upper bound the fiber size for each `ω ∈ Multi3`: at most `(n - 1) * (n - 2) * (n - 3)`.
  have hfiber_le : ∀ ω ∈ Multi3,
      (R.filter fun σ => ω ∈ Gen3 σ).card ≤ (n - 1) * (n - 2) * (n - 3) := by
    intro ω _
    let Fib := R.filter fun σ => ω ∈ Gen3 σ
    change Fib.card ≤ (n - 1) * (n - 2) * (n - 3)
    rcases Fib.eq_empty_or_nonempty with hfe | ⟨σ₀, hσ₀⟩
    · rw [hfe, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨⟨a₀, b₀, c₀⟩, hp₀, hω_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hσ₀).2
    have hdist₀ : a₀ ≠ b₀ ∧ b₀ ≠ c₀ ∧ a₀ ≠ c₀ := by
      have := (Finset.mem_filter.mp hp₀).2.1
      simp only [H, decide_eq_true_eq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
    have hn3 : 2 < n := by omega
    have hn4 : 3 < n := by omega
    have ha₀b₀ : a₀.1 ≠ b₀.1 := Subtype.ext_iff.not.mp hdist₀.1
    have hb₀c₀ : b₀.1 ≠ c₀.1 := Subtype.ext_iff.not.mp hdist₀.2.1
    have ha₀c₀ : a₀.1 ≠ c₀.1 := Subtype.ext_iff.not.mp hdist₀.2.2
    have hnd4₀ : ([a₀.1, b₀.1, c₀.1, ⟨0, hn⟩] : List (Fin n)).Nodup := by
      simp [ha₀b₀, hb₀c₀, ha₀c₀, hU_ne0 a₀, hU_ne0 b₀, hU_ne0 c₀]
    have hmk₀ : prependOrder [a₀.1, b₀.1, c₀.1, ⟨0, hn⟩] hnd4₀ σ₀ = ω := by
      dsimp only [mkOrder] at hω_eq
      split_ifs at hω_eq
      exact hω_eq
    have hω0 : ω ⟨0, hn⟩ = a₀.1 := by
      rw [← hmk₀]; exact prependOrder_apply_lt _ _ _ ⟨0, hn⟩ (by simp)
    have hω1 : ω ⟨1, hn2⟩ = b₀.1 := by
      rw [← hmk₀]; exact prependOrder_apply_lt _ _ _ ⟨1, hn2⟩ (by simp)
    have hω2 : ω ⟨2, hn3⟩ = c₀.1 := by
      rw [← hmk₀]; exact prependOrder_apply_lt _ _ _ ⟨2, hn3⟩ (by simp)
    -- Target set: distinct triples in `(Fin n \ {0})³`, size `(n - 1) * (n - 2) * (n - 3)`.
    let NonZero : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩
    have hNZ_card : NonZero.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    let Triples : Finset (Fin n × Fin n × Fin n) :=
      (NonZero ×ˢ (NonZero ×ˢ NonZero)).filter fun p => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2
    have hTriples_card : Triples.card = (n - 1) * (n - 2) * (n - 3) := by
      have h1 : Triples.card =
          ∑ x ∈ NonZero, ∑ y ∈ NonZero.erase x, ((NonZero.erase x).erase y).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_product, ← Finset.sum_filter_ne_zero]
        have hsub : (NonZero.filter fun y =>
            (∑ z ∈ NonZero, if x ≠ y ∧ y ≠ z ∧ x ≠ z then 1 else 0) ≠ 0) ⊆ NonZero.erase x := by
          intro y hy
          have hne := (Finset.mem_filter.mp hy).2
          refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hy).1⟩
          rintro rfl; apply hne; simp
        rw [Finset.sum_subset hsub (fun y hyNZ hyn => by
          have h0 : ¬ (∑ z ∈ NonZero, if x ≠ y ∧ y ≠ z ∧ x ≠ z then 1 else 0) ≠ 0 :=
            fun hne => hyn (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hyNZ, hne⟩)
          simpa using not_not.mp h0)]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        rw [← Finset.card_filter]
        congr 1; ext z
        simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]
        tauto
      rw [h1]
      have hinner : ∀ x ∈ NonZero,
          ∑ y ∈ NonZero.erase x, ((NonZero.erase x).erase y).card = (n - 2) * (n - 3) := by
        intro x hx
        have hconst : ∀ y ∈ NonZero.erase x, ((NonZero.erase x).erase y).card = n - 3 :=
          fun y hy => by
            rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hNZ_card]
            omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hx, hNZ_card,
          smul_eq_mul]
        congr 1
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hNZ_card, smul_eq_mul, mul_assoc]
    rw [← hTriples_card]
    have hpre_eq : ∀ σ ∈ Fib, prependOrder [a₀.1, b₀.1, c₀.1, ⟨0, hn⟩] hnd4₀ σ = ω := by
      intro σ hσ
      obtain ⟨⟨a, b, c⟩, hp, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hσ).2
      have hdist : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
        have := (Finset.mem_filter.mp hp).2.1
        simp only [H, decide_eq_true_eq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
      dsimp only [mkOrder] at hEq
      split_ifs at hEq
      have ha : a = a₀ := Subtype.ext (by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨0, hn⟩) hEq
        rwa [prependOrder_apply_lt _ _ _ ⟨0, hn⟩ (by simp), hω0] at this)
      have hb : b = b₀ := Subtype.ext (by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨1, hn2⟩) hEq
        rwa [prependOrder_apply_lt _ _ _ ⟨1, hn2⟩ (by simp), hω1] at this)
      have hc : c = c₀ := Subtype.ext (by
        have := congrArg (fun π : Equiv.Perm (Fin n) => π ⟨2, hn3⟩) hEq
        rwa [prependOrder_apply_lt _ _ _ ⟨2, hn3⟩ (by simp), hω2] at this)
      subst ha; subst hb; subst hc
      exact hEq
    refine Finset.card_le_card_of_injOn
      (fun σ : Equiv.Perm (Fin n) => (σ.symm a₀.1, σ.symm b₀.1, σ.symm c₀.1))
      (fun σ hσ => ?_) (fun σ₁ h₁ σ₂ h₂ heq => ?_)
    · have hσ0 := hR_starts0 σ (Finset.mem_filter.mp hσ).1
      have hnz : ∀ x : U, σ.symm x.1 ∈ NonZero := fun x =>
        Finset.mem_erase.mpr ⟨fun h0 => hU_ne0 x (by
          have := congrArg σ h0; rwa [Equiv.apply_symm_apply, hσ0] at this), Finset.mem_univ _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hnz a₀, Finset.mem_product.mpr ⟨hnz b₀, hnz c₀⟩⟩,
        fun h => ha₀b₀ (σ.symm.injective h),
        fun h => hb₀c₀ (σ.symm.injective h),
        fun h => ha₀c₀ (σ.symm.injective h)⟩
    · have h0_eq : σ₁.symm ⟨0, hn⟩ = σ₂.symm ⟨0, hn⟩ := by
        have h10 : σ₁.symm ⟨0, hn⟩ = ⟨0, hn⟩ := by
          calc σ₁.symm ⟨0, hn⟩ = σ₁.symm (σ₁ ⟨0, hn⟩) := by
                rw [hR_starts0 σ₁ (Finset.mem_filter.mp h₁).1]
            _ = ⟨0, hn⟩ := Equiv.symm_apply_apply σ₁ _
        have h20 : σ₂.symm ⟨0, hn⟩ = ⟨0, hn⟩ := by
          calc σ₂.symm ⟨0, hn⟩ = σ₂.symm (σ₂ ⟨0, hn⟩) := by
                rw [hR_starts0 σ₂ (Finset.mem_filter.mp h₂).1]
            _ = ⟨0, hn⟩ := Equiv.symm_apply_apply σ₂ _
        exact h10.trans h20.symm
      refine eq_of_prependOrder_eq [a₀.1, b₀.1, c₀.1, ⟨0, hn⟩] hnd4₀ ?_
        ((hpre_eq σ₁ h₁).trans (hpre_eq σ₂ h₂).symm)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact congrArg Prod.fst heq
      · exact congrArg (fun p => p.2.1) heq
      · exact congrArg (fun p => p.2.2) heq
      · exact h0_eq
  -- Double count pairs `(σ, ω)` with `σ ∈ R` and `ω ∈ Gen3 σ`.
  have hdouble : ∑ σ ∈ R, (Gen3 σ).card = ∑ ω ∈ Multi3, (R.filter fun σ => ω ∈ Gen3 σ).card := by
    have hlhs : ∑ σ ∈ R, (Gen3 σ).card =
        ∑ σ ∈ R, ∑ ω ∈ Multi3, if ω ∈ Gen3 σ then 1 else 0 := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext ω; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hGen3_sub σ hσ h, h⟩, fun h => h.2⟩
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_boole, Nat.cast_id]
  have hlower : R.card * (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3)) ≤
      ∑ σ ∈ R, (Gen3 σ).card := by
    calc R.card * (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3))
        = ∑ _σ ∈ R, (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ σ ∈ R, (Gen3 σ).card := Finset.sum_le_sum hGen3_card
  have hupper : ∑ ω ∈ Multi3, (R.filter fun σ => ω ∈ Gen3 σ).card ≤
      Multi3.card * ((n - 1) * (n - 2) * (n - 3)) := by
    calc ∑ ω ∈ Multi3, (R.filter fun σ => ω ∈ Gen3 σ).card
        ≤ ∑ _ω ∈ Multi3, ((n - 1) * (n - 2) * (n - 3)) := Finset.sum_le_sum hfiber_le
      _ = Multi3.card * ((n - 1) * (n - 2) * (n - 3)) := by rw [Finset.sum_const, smul_eq_mul]
  have hineq : R.card * (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3)) ≤
      Multi3.card * ((n - 1) * (n - 2) * (n - 3)) :=
    hlower.trans (hdouble.le.trans hupper)
  -- Final arithmetic: `(n - 1) * (n - 2) * (n - 3)` is bounded by
  -- `2 * 3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3)`.
  have hch3 : 6 * (n - ℓ).choose 3 = (n - ℓ) * (n - ℓ - 1) * (n - ℓ - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n - ℓ) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
      Nat.factorial] at h
    rw [← h]
    ring
  have hch3_le : 24 * (n - ℓ).choose 3 ≤ 4 * ((n - 1) * (n - 2) * (n - 3)) := by
    have h1 : 24 * (n - ℓ).choose 3 = 4 * ((n - ℓ) * (n - ℓ - 1) * (n - ℓ - 2)) := by omega
    rw [h1]
    have ha : n - ℓ ≤ n - 1 := by omega
    have hb : n - ℓ - 1 ≤ n - 2 := by omega
    have hc : n - ℓ - 2 ≤ n - 3 := by omega
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
  have h6_ge : 5 * ((n - 1) * (n - 2) * (n - 3)) ≤ 6 * ((n - ℓ) * (n - k') * (n - k' - 1)) := by
    -- Since `k' ≤ n / 100` and `n ≥ 100`, `100 * (n - ℓ) ≥ 99 * (n - 1)`,
    -- `100 * (n - k') ≥ 99 * (n - 2)`, `100 * (n - k' - 1) ≥ 98 * (n - 3)`,
    -- and `6 * 99 * 99 * 98 = 5762988 ≥ 5000000 = 5 * 100^3`.
    have h1 : 99 * (n - 1) ≤ 100 * (n - ℓ) := by omega
    have h2 : 99 * (n - 2) ≤ 100 * (n - k') := by omega
    have h3 : 98 * (n - 3) ≤ 100 * (n - k' - 1) := by omega
    have hprod : (99 * (n - 1)) * (99 * (n - 2)) * (98 * (n - 3)) ≤
        (100 * (n - ℓ)) * (100 * (n - k')) * (100 * (n - k' - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    nlinarith
  have hmain_factor : (n - 1) * (n - 2) * (n - 3) ≤
      2 * (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3)) := by
    have hsub : 4 * (n - ℓ).choose 3 ≤ (n - ℓ) * (n - k') * (n - k' - 1) := by omega
    have hmul_sub : 2 * (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3)) =
        6 * ((n - ℓ) * (n - k') * (n - k' - 1)) - 24 * (n - ℓ).choose 3 := by omega
    omega
  have hpos_den : 0 < (n - 1) * (n - 2) * (n - 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hmul : R.card * ((n - 1) * (n - 2) * (n - 3)) ≤
      2 * Multi3.card * ((n - 1) * (n - 2) * (n - 3)) := by
    calc R.card * ((n - 1) * (n - 2) * (n - 3))
        ≤ R.card * (2 * (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3))) :=
          Nat.mul_le_mul_left _ hmain_factor
      _ = 2 * (R.card * (3 * ((n - ℓ) * (n - k') * (n - k' - 1) - 4 * (n - ℓ).choose 3))) := by
          ring
      _ ≤ 2 * (Multi3.card * ((n - 1) * (n - 2) * (n - 3))) := Nat.mul_le_mul_left 2 hineq
      _ = 2 * Multi3.card * ((n - 1) * (n - 2) * (n - 3)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos_den

/-- **Theorem 4.11 (`thm:PEwJunta`, `Main.tex:941-944`)**: Let `t = ⟦T*⟧_{π*}` be a term of
support size `ℓ` with `0 ∈ T*`, and let `N` be a normalized DNF of support size `h` that weakens
`M_0` on total orders (for `n ≥ 2`). If `ℓ + h ≤ n / 100`, then `𝔼̃[N t] ≥ 0`. -/
theorem thm_PEwJunta {n : ℕ} (hn2 : 2 ≤ n)
    (t : NormTerm n) (h0t : (⟨0, by omega⟩ : Fin n) ∈ t.supp)
    (h : ℕ) (N : List (NormTerm n)) (hN : IsNormalizedDNF n (by omega) h N)
    (hW : IsOrderWeakeningM0 (by omega) N)
    (hbound : t.list.length + h ≤ n / 100) :
    0 ≤ lopPE n (dnfToMvPoly (normDNFToDNF N) * termToMvPoly t.toTerm) :=
  thm_PEwJunta_sharp hn2 t h0t h N hN hW (by omega)

/-! ### Symmetry of `M_i` and Theorem 4.1 (`thm:PE`) -/

/-- Relabel variables `(a, b) ↦ (τ a, τ b)` inside a literal, term, or DNF. -/
private def mapTermPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) (t : Term (Fin n × Fin n)) :
    Term (Fin n × Fin n) :=
  t.map fun l => ((τ l.1.1, τ l.1.2), l.2)

private def mapDNFPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) (D : DNF (Fin n × Fin n)) :
    DNF (Fin n × Fin n) :=
  D.map (mapTermPerm τ)

private theorem eval_mapTermPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) (t : Term (Fin n × Fin n))
    (x : Fin n × Fin n → Bool) :
    (mapTermPerm τ t).eval x = t.eval (fun p => x (τ p.1, τ p.2)) := by
  induction t with
  | nil => rfl
  | cons l t ih =>
    simp only [mapTermPerm, List.map_cons, Term.eval_cons, Literal.eval]
    exact congrArg (_ && ·) ih

private theorem eval_mapDNFPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) (D : DNF (Fin n × Fin n))
    (x : Fin n × Fin n → Bool) :
    (mapDNFPerm τ D).eval x = D.eval (fun p => x (τ p.1, τ p.2)) := by
  induction D with
  | nil => rfl
  | cons t D ih =>
    simp only [mapDNFPerm, List.map_cons, DNF.eval_cons, eval_mapTermPerm]
    exact congrArg (_ || ·) ih

private theorem termsDeg_mapDNFPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) (D : DNF (Fin n × Fin n)) :
    termsDeg (mapDNFPerm τ D) = termsDeg D := by
  apply le_antisymm
  · rw [termsDeg_le_iff]
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    simp only [mapTermPerm, List.length_map]
    exact length_le_termsDeg ht
  · rw [termsDeg_le_iff]
    intro t ht
    have hmem : mapTermPerm τ t ∈ mapDNFPerm τ D := List.mem_map_of_mem ht
    have hle := length_le_termsDeg hmem
    simpa [mapTermPerm] using hle

/-- Condition 3 for `M_0`: for every weakening `W` of `M_0` and conical junta `𝒥` with
`deg(W) + deg(s) ≤ n / 300` for all `s ∈ 𝒥` (and `n ≥ 2`), `𝔼̃[W 𝒥] ≥ 0`. -/
private theorem lopPE_M0_weakening_nonneg {n : ℕ} (hn2 : 2 ≤ n)
    (W : DNF (Fin n × Fin n))
    (hW : IsWeakening ((LOPInstance n (by omega)).axiomDNF (.minEl ⟨0, by omega⟩)) W)
    (J : ConicalJunta (Fin n × Fin n))
    (hdeg : ∀ s ∈ J, termsDeg W + s.length ≤ n / 300) :
    0 ≤ lopPE n (dnfToMvPoly W * juntaToMvPoly J) := by
  have hn : 0 < n := by omega
  rcases J with _ | ⟨s₀, J'⟩
  · simp
  have hWJ_le : termsDeg W + termsDeg (s₀ :: J') ≤ n / 300 := by
    have hJdeg : termsDeg (s₀ :: J') ≤ n / 300 - termsDeg W := by
      rw [termsDeg_le_iff]
      intro s hs
      have := hdeg s hs
      omega
    have hWle : termsDeg W ≤ n / 300 := by
      have := hdeg s₀ List.mem_cons_self
      omega
    omega
  -- Handle `n < 300` (degree 0) directly: `W` has only empty terms and is nonempty.
  by_cases hn300 : n < 300
  · have hdiv0 : n / 300 = 0 := Nat.div_eq_of_lt hn300
    have hW0 : termsDeg W = 0 := by omega
    have hW_ne : W ≠ [] := by
      intro hNil
      let τ := Equiv.swap (⟨0, hn⟩ : Fin n) ⟨1, hn2⟩
      have hM := (eval_axiomDNF_minEl_orderToAssign_iff hn τ ⟨0, hn⟩).mpr (by simp [τ, Fin.ext_iff])
      have hWτ := hW _ hM
      rw [hNil] at hWτ
      exact Bool.false_ne_true hWτ
    obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil W hW_ne
    have hw₀_nil : w₀ = [] := List.eq_nil_of_length_eq_zero (by
      have := length_le_termsDeg hw₀; omega)
    have hW_all : ∀ σ : Equiv.Perm (Fin n), W.eval (orderToAssign σ) = true := fun σ =>
      (DNF.eval_eq_true_iff _ _).mpr ⟨w₀, hw₀, by simp [hw₀_nil]⟩
    simp only [lopPE_apply, map_mul]
    refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
    have h1 : 0 ≤ MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly W) :=
      (eval_dnfToMvPoly_nonneg_iff W (orderToAssign σ)).mpr (hW_all σ)
    have h2 : 0 ≤ MvPolynomial.eval (bitPoint (orderToAssign σ)) (juntaToMvPoly (s₀ :: J')) := by
      rw [eval_juntaToMvPoly]
      clear hW hW_all h1
      induction (s₀ :: J') with
      | nil => simp
      | cons t L ih =>
        simp only [List.map_cons, List.sum_cons]
        have : 0 ≤ bitVal ℝ (t.eval (orderToAssign σ)) := by
          cases t.eval (orderToAssign σ) <;> simp [bitVal]
        linarith
    exact mul_nonneg h1 h2
  -- General case `300 ≤ n`: apply Lemma 4.9 (`lem_JuntaNormalization1`) and `thm_PEwJunta_sharp`.
  push Not at hn300
  by_contra hlt
  push Not at hlt
  have hdW : 2 * termsDeg W + 1 ≤ n := by omega
  obtain ⟨N, t, hNnorm, _, hNweak, h0t, _, ht_len, _, hNt_neg⟩ :=
    lem_JuntaNormalization1 hn W hW (s₀ :: J') hdW hlt
  have hbound : t.list.length + (2 * termsDeg W + 1) - 1 ≤ n / 100 := by omega
  linarith [thm_PEwJunta_sharp hn2 t h0t (2 * termsDeg W + 1) N hNnorm hNweak hbound]

/-- Condition 3 for arbitrary `M_i` (`i : Fin n`), obtained from `M_0` by permuting `Fin n` with
`Equiv.swap i 0` (`Main.tex:638-640`). -/
private theorem lopPE_Mi_weakening_nonneg {n : ℕ} (hn2 : 2 ≤ n) (i : Fin n)
    (W : DNF (Fin n × Fin n))
    (hW : IsWeakening ((LOPInstance n (by omega)).axiomDNF (.minEl i)) W)
    (J : ConicalJunta (Fin n × Fin n))
    (hdeg : ∀ s ∈ J, termsDeg W + s.length ≤ n / 300) :
    0 ≤ lopPE n (dnfToMvPoly W * juntaToMvPoly J) := by
  have hn : 0 < n := by omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap i ⟨0, hn⟩
  let W' : DNF (Fin n × Fin n) := mapDNFPerm τ W
  let J' : ConicalJunta (Fin n × Fin n) := mapDNFPerm τ J
  have hW' : IsWeakening ((LOPInstance n hn).axiomDNF (.minEl ⟨0, hn⟩)) W' := by
    intro x hx
    let x' : Fin n × Fin n → Bool := x
    change W'.eval x' = true
    rw [eval_mapDNFPerm]
    refine hW (fun p => x' (τ p.1, τ p.2)) ?_
    let o0 : (LOPInstance n hn).Out := .minEl ⟨0, hn⟩
    let oi : (LOPInstance n hn).Out := .minEl i
    let x1 : (LOPInstance n hn).Var → Bool := x
    let x2 : (LOPInstance n hn).Var → Bool := fun p => x (τ p.1, τ p.2)
    change ((LOPInstance n hn).axiomDNF o0).eval x1 = true at hx
    change ((LOPInstance n hn).axiomDNF oi).eval x2 = true
    rw [Sigma2SearchInstance.eval_axiomDNF_eq_true_iff] at hx ⊢
    obtain ⟨j, hj⟩ := hx
    let j' : Fin n := j
    refine ⟨τ j', ?_⟩
    have hj' : (if j' = ⟨0, hn⟩ then true else !x' (j', ⟨0, hn⟩)) = false :=
      (eval_lopInstance_verifier_minEl hn ⟨0, hn⟩ j' x').symm.trans hj
    refine (eval_lopInstance_verifier_minEl hn i (τ j') (fun p => x' (τ p.1, τ p.2))).trans ?_
    by_cases hj0 : j' = ⟨0, hn⟩
    · simp only [hj0, ↓reduceIte] at hj'
      exact (Bool.false_ne_true hj'.symm).elim
    · simp only [hj0, ↓reduceIte] at hj'
      have hne : τ j' ≠ i := fun heq => hj0 (by
        have h1 := congrArg τ heq
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1)
      have hτi : τ i = ⟨0, hn⟩ := Equiv.swap_apply_left i ⟨0, hn⟩
      have hτj : τ (τ j') = j' := Equiv.swap_apply_self i ⟨0, hn⟩ j'
      simpa [hne, hτi, hτj] using hj'
  have hdeg' : ∀ s ∈ J', termsDeg W' + s.length ≤ n / 300 := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    rw [termsDeg_mapDNFPerm]
    simpa [mapTermPerm] using hdeg r hr
  have hpe_eq : lopPE n (dnfToMvPoly W * juntaToMvPoly J) =
      lopPE n (dnfToMvPoly W' * juntaToMvPoly J') := by
    rw [lopPE_apply, lopPE_apply]
    congr 1
    -- Reindex the sum over `σ : Equiv.Perm (Fin n)` by `σ ↦ τ * σ`.
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    have hassign : (fun p : Fin n × Fin n => orderToAssign (τ * σ) (τ p.1, τ p.2)) =
        orderToAssign σ := by
      funext p
      exact orderToAssign_mul_left τ σ p
    have hW_ev : MvPolynomial.eval (bitPoint (orderToAssign (τ * σ))) (dnfToMvPoly W') =
        MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly W) := by
      rw [eval_dnfToMvPoly, eval_dnfToMvPoly]
      congr 1
      simp only [W', mapDNFPerm, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, eval_mapTermPerm, hassign]
    have hJ_ev : MvPolynomial.eval (bitPoint (orderToAssign (τ * σ))) (juntaToMvPoly J') =
        MvPolynomial.eval (bitPoint (orderToAssign σ)) (juntaToMvPoly J) := by
      rw [eval_juntaToMvPoly, eval_juntaToMvPoly]
      simp only [J', mapDNFPerm, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, eval_mapTermPerm, hassign]
    change MvPolynomial.eval (bitPoint (orderToAssign σ)) (dnfToMvPoly W * juntaToMvPoly J) =
      MvPolynomial.eval (bitPoint (orderToAssign (τ * σ))) (dnfToMvPoly W' * juntaToMvPoly J')
    rw [map_mul, map_mul, hW_ev, hJ_ev]
  rw [hpe_eq]
  exact lopPE_M0_weakening_nonneg hn2 W' hW' J' hdeg'

/-- **Theorem 4.1 (`thm:PE`, `Main.tex:576-579, 1020-1025`)**: For every `n ≥ 2`, `lopPE n` is a
degree-`n / 300` uniform `Σ₂`-pseudo-expectation for `LOP_n`. -/
noncomputable def thm_PE_uniform {n : ℕ} (hn2 : 2 ≤ n) :
    UniformSigma2PseudoExpectation (LOPInstance n (by omega)).toFormula (n / 300) where
  toLinearMap := lopPE n
  vanishes_bool := lopPE_vanishes_bool n
  map_one := lopPE_one n
  map_junta_nonneg J _ := lopPE_junta_nonneg n J
  map_weakening_mul_nonneg D hD W hW J hdeg := by
    rw [Sigma2SearchInstance.mem_toFormula_iff] at hD
    obtain ⟨o, rfl⟩ := hD
    cases o with
    | minEl i => exact lopPE_Mi_weakening_nonneg hn2 i W hW J hdeg
    | irrefl i =>
      exact lopPE_non_min_weakening_nonneg (by omega) (.irrefl i) (fun _ h => by cases h) W hW J
    | asym i j hij =>
      exact lopPE_non_min_weakening_nonneg (by omega) (.asym i j hij) (fun _ h => by cases h) W hW J
    | trans i j k h1 h2 h3 =>
      exact lopPE_non_min_weakening_nonneg (by omega) (.trans i j k h1 h2 h3)
        (fun _ h => by cases h) W hW J
    | tot i j hij =>
      exact lopPE_non_min_weakening_nonneg (by omega) (.tot i j hij) (fun _ h => by cases h) W hW J

/-- **Theorem 4.1 (`thm:PE`, `Main.tex:576-579`)**: There exists a degree-`n / 300`
`Σ₂`-pseudo-expectation for `LOP_n` (for every `n ≥ 2`). -/
theorem thm_PE {n : ℕ} (hn2 : 2 ≤ n) :
    Nonempty (Sigma2PseudoExpectation (LOPInstance n (by omega)).toFormula (n / 300)) :=
  ⟨(thm_PE_uniform hn2).toSigma2⟩

/-- Corollary: `LOP_n` has no degree-`n / 300` `Σ₂-uSA` refutation (for every `n ≥ 2`). -/
theorem lop_not_hasDegreeSigma2USA {n : ℕ} (hn2 : 2 ≤ n) :
    ¬ HasDegreeSigma2USA (LOPInstance n (by omega)).toFormula (n / 300) :=
  (lem_PESigma2 (LOPInstance n (by omega)).toFormula (n / 300)).mp (thm_PE hn2)

end Papers.arxiv_2602_16810
