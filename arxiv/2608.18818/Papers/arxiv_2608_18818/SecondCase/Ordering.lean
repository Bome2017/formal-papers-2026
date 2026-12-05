module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.SecondCase.Sunflowers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Chow--Rimanić Greedy Kernel Ordering

This module proves the Chow--Rimanić greedy kernel ordering (`exists_chow_rimanic_ordering`) from
`Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex` under standard Lean
axioms: given a $k = 2$ covering family whose maximum codimension-four sunflower has cardinality
$r \le q$, there exists a bijection ordering the kernels and a change-point index
$m_{\mathrm{change}}$ satisfying the initial-phase bound, pre-change intersection distinctness,
first-$r$ intersection sunflower decomposition, and post-change intersection lower bound.

## Main declarations

* `Papers.arxiv_2608_18818.exists_chow_rimanic_ordering`: greedy kernel ordering and change-point
  index for $k = 2$ covering families with $r \le q$.

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

* Section 6.2:
  `exists_chow_rimanic_ordering`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

/-! ### The Chow--Rimanić greedy kernel ordering -/

section ChowRimanicOrdering

private noncomputable def greedyStageOne {F : Type*} [Field F] [Fintype F] (D : ℕ) :
    ℕ → List (Submodule F (Polynomial.degreeLT F (D + 2))) →
      Finset (Submodule F (Polynomial.degreeLT F (D + 2))) →
      List (Submodule F (Polynomial.degreeLT F (D + 2))) ×
        Finset (Submodule F (Polynomial.degreeLT F (D + 2)))
  | 0, chosen, rem => (chosen, rem)
  | n + 1, chosen, rem => by
      classical
      let good := rem.filter fun K ↦ ∀ K' ∈ chosen, Module.finrank F ↥(K' ⊓ K) = D - 2
      exact if h : good.Nonempty then
        let K := Classical.choose h
        greedyStageOne D n (chosen ++ [K]) (rem.erase K)
      else
        (chosen, rem)

private lemma greedyStageOne_spec {F : Type*} [Field F] [Fintype F] (D : ℕ) :
    ∀ (n : ℕ) (chosen : List (Submodule F (Polynomial.degreeLT F (D + 2))))
      (rem : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))),
      rem.card = n →
      chosen.Nodup →
      (∀ K ∈ chosen, K ∈ rem → False) →
      (∀ i j (hi : i < chosen.length) (hj : j < chosen.length), i < j →
        Module.finrank F ↥(chosen[i] ⊓ chosen[j]) = D - 2) →
      chosen <+: (greedyStageOne D n chosen rem).1 ∧
      (greedyStageOne D n chosen rem).1.Nodup ∧
      (∀ K ∈ (greedyStageOne D n chosen rem).1,
        K ∈ (greedyStageOne D n chosen rem).2 → False) ∧
      (∀ K, K ∈ (greedyStageOne D n chosen rem).1 ∨
        K ∈ (greedyStageOne D n chosen rem).2 ↔ K ∈ chosen ∨ K ∈ rem) ∧
      (greedyStageOne D n chosen rem).1.length +
        (greedyStageOne D n chosen rem).2.card = chosen.length + rem.card ∧
      (∀ i j (hi : i < (greedyStageOne D n chosen rem).1.length)
        (hj : j < (greedyStageOne D n chosen rem).1.length), i < j →
        Module.finrank F ↥((greedyStageOne D n chosen rem).1[i] ⊓
          (greedyStageOne D n chosen rem).1[j]) = D - 2) ∧
      (∀ K ∈ (greedyStageOne D n chosen rem).2,
        ∃ K' ∈ (greedyStageOne D n chosen rem).1,
          Module.finrank F ↥(K' ⊓ K) ≠ D - 2) := by
  intro n
  induction n with
  | zero =>
    intro chosen rem hcard hnodup hdisj hpair
    have hrem : rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hrem
    change chosen <+: chosen ∧ chosen.Nodup ∧ (∀ K ∈ chosen, K ∈ (∅ : Finset _) → False) ∧
      (∀ K, K ∈ chosen ∨ K ∈ (∅ : Finset _) ↔ K ∈ chosen ∨ K ∈ (∅ : Finset _)) ∧
      chosen.length + (∅ : Finset _).card = chosen.length + (∅ : Finset _).card ∧
      (∀ i j (hi : i < chosen.length) (hj : j < chosen.length), i < j →
        Module.finrank F ↥(chosen[i] ⊓ chosen[j]) = D - 2) ∧
      (∀ K ∈ (∅ : Finset _), ∃ K' ∈ chosen, Module.finrank F ↥(K' ⊓ K) ≠ D - 2)
    refine ⟨List.prefix_refl _, hnodup, hdisj, fun _ ↦ Iff.rfl, rfl, hpair, ?_⟩
    intro K hK; exact False.elim (Finset.notMem_empty K hK)
  | succ n ih =>
    intro chosen rem hcard hnodup hdisj hpair
    classical
    let good := rem.filter fun K ↦ ∀ K' ∈ chosen, Module.finrank F ↥(K' ⊓ K) = D - 2
    by_cases hgood : good.Nonempty
    · have hrec : greedyStageOne D (n + 1) chosen rem =
          greedyStageOne D n (chosen ++ [Classical.choose hgood])
            (rem.erase (Classical.choose hgood)) := by
        change (if h : _ then _ else _) = _
        exact dite_eq_left hgood
      set K := Classical.choose hgood
      have hK_good : K ∈ good := Classical.choose_spec hgood
      have hK_rem : K ∈ rem := (Finset.mem_filter.mp hK_good).1
      have hK_orth : ∀ K' ∈ chosen, Module.finrank F ↥(K' ⊓ K) = D - 2 :=
        (Finset.mem_filter.mp hK_good).2
      have hK_not_ch : K ∉ chosen := fun hc ↦ hdisj K hc hK_rem
      have hcard' : (rem.erase K).card = n := by rw [Finset.card_erase_of_mem hK_rem, hcard]; omega
      have hnodup' : (chosen ++ [K]).Nodup := by
        rw [List.nodup_append]; exact ⟨hnodup, List.nodup_singleton K, fun a ha b hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; exact fun heq ↦ hK_not_ch (heq ▸ ha)⟩
      have hdisj' : ∀ L ∈ chosen ++ [K], L ∈ rem.erase K → False := by
        intro L hL hLr
        rcases List.mem_append.mp hL with hLc | hL1
        · exact hdisj L hLc (Finset.mem_of_mem_erase hLr)
        · rw [List.mem_singleton] at hL1; subst hL1; exact (Finset.mem_erase.mp hLr).1 rfl
      have hpair' : ∀ i j (hi : i < (chosen ++ [K]).length) (hj : j < (chosen ++ [K]).length),
          i < j → Module.finrank F ↥((chosen ++ [K])[i] ⊓ (chosen ++ [K])[j]) = D - 2 := by
        intro i j hi hj hij
        rw [List.length_append, List.length_singleton] at hi hj
        have hi_lt : i < chosen.length := by omega
        rw [List.getElem_append_left hi_lt]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
        · rw [List.getElem_append_left hj_lt]; exact hpair i j hi_lt hj_lt hij
        · subst hj_eq; rw [List.getElem_append_right (le_refl chosen.length)]
          have hK0 : [K][chosen.length - chosen.length]'(by simp) = K := by simp
          rw [hK0]
          exact hK_orth chosen[i] (List.getElem_mem hi_lt)
      obtain ⟨hpfx, hnd, hd, hmem, hlen, hp, hfail⟩ :=
        ih (chosen ++ [K]) (rem.erase K) hcard' hnodup' hdisj' hpair'
      rw [hrec]
      refine ⟨(List.prefix_append chosen [K]).trans hpfx, hnd, hd, fun L ↦ ?_, ?_, hp, hfail⟩
      · rw [hmem L]
        simp only [List.mem_append, List.mem_singleton, Finset.mem_erase, ne_eq]
        constructor
        · rintro ((hLc | rfl) | ⟨_, hLr⟩)
          · exact Or.inl hLc
          · exact Or.inr hK_rem
          · exact Or.inr hLr
        · rintro (hLc | hLr)
          · exact Or.inl (Or.inl hLc)
          · by_cases heq : L = K
            · subst heq; exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨heq, hLr⟩
      · rw [hlen, List.length_append, List.length_singleton, Finset.card_erase_of_mem hK_rem]
        omega
    · have hrec : greedyStageOne D (n + 1) chosen rem = (chosen, rem) := by
        change (if h : _ then _ else _) = _
        exact dite_eq_right hgood
      rw [hrec]
      refine ⟨List.prefix_refl _, hnodup, hdisj, fun _ ↦ Iff.rfl, rfl, hpair, fun K hK ↦ ?_⟩
      by_contra hnone; push Not at hnone
      exact hgood ⟨K, Finset.mem_filter.mpr ⟨hK, hnone⟩⟩

private lemma exists_distinct_subspaces_finrank_inf_ne_of_sunflower {F : Type*} [Field F]
    [Fintype F] {D : ℕ} {cF : Finset F[X]}
    {T : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))}
    (hT_sub : T ⊆ kernelSet F D cF)
    {C : Submodule F (Polynomial.degreeLT F (D + 2))}
    (hC_card : (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hC_pair : ∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ → K₁ ⊓ K₂ = C)
    (hT_card : T.card = maxCodimFourSunflower F D cF)
    {K : Submodule F (Polynomial.degreeLT F (D + 2))} (hK_mem : K ∈ kernelSet F D cF)
    (hK_not : K ∉ T) :
    ∃ K' ∈ T, K' ⊓ K ≠ C := by
  by_contra hnone
  push Not at hnone
  have hsun' : IsCodimFourSunflower F D (insert K T) := by
    rw [isCodimFourSunflower_iff]
    refine ⟨C, hC_card, fun K₁ h₁ K₂ h₂ hne ↦ ?_⟩
    rcases Finset.mem_insert.mp h₁ with rfl | h₁T <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂T
    · exact absurd rfl hne
    · rw [inf_comm]; exact hnone K₂ h₂T
    · exact hnone K₁ h₁T
    · exact hC_pair K₁ h₁T K₂ h₂T hne
  have hle := card_le_maxCodimFourSunflower (Finset.insert_subset hK_mem hT_sub) hsun'
  rw [Finset.card_insert_of_notMem hK_not, hT_card] at hle
  omega

private lemma codimTwo_inf_eq_or_le_sub_three {F : Type*} [Field F] [Fintype F] {D : ℕ}
    (hD : 3 ≤ D)
    {V₁ V₂ : Submodule F (Polynomial.degreeLT F (D + 2))}
    (hd₁ : Module.finrank F V₁ = D - 2) (hd₂ : Module.finrank F V₂ = D - 2) (hne : V₁ ≠ V₂) :
    (Nat.card ↥(V₁ ⊓ V₂) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3) := by
  have hlt : V₁ ⊓ V₂ < V₁ := lt_of_le_of_ne inf_le_left fun heq ↦ hne (by
    have hle : V₁ ≤ V₂ := heq ▸ inf_le_right
    exact Submodule.eq_of_le_of_finrank_eq hle (hd₁.trans hd₂.symm))
  have hfin_lt : Module.finrank F ↥(V₁ ⊓ V₂) < D - 2 :=
    hd₁ ▸ Submodule.finrank_lt_finrank_of_lt hlt
  rw [natCard_submodule_real]
  exact zpow_le_zpow_right₀ (one_lt_card_field_real F).le (by omega)

private lemma inf_eq_of_codimTwo_sunflower_intersection {F : Type*} [Field F]
    {D : ℕ} {L₁ L₂ K C : Submodule F (Polynomial.degreeLT F (D + 2))}
    (h₁ : Module.finrank F ↥(L₁ ⊓ K) = D - 2)
    (hL₁₂ : L₁ ⊓ L₂ = C) (hC_dim : Module.finrank F C = D - 2)
    (hCK : ¬ C ≤ K) :
    L₁ ⊓ K ≠ L₂ ⊓ K := by
  intro heq
  apply hCK
  have hle1 : L₁ ⊓ K ≤ L₁ ⊓ L₂ := le_inf inf_le_left (heq ▸ inf_le_left)
  have heq1 : L₁ ⊓ K = C := Submodule.eq_of_le_of_finrank_eq (hL₁₂ ▸ hle1) (h₁.trans hC_dim.symm)
  rw [← heq1]
  exact inf_le_right

/-- Given a $k = 2$ covering family $\mathcal{F}$ of nonzero polynomials of degree at most $D$
whose maximum codimension-four sunflower size $r$ satisfies $r \le q$, there exist a bijection
$e : \mathrm{Fin}\,|\mathcal{F}| \simeq \mathcal{F}$ ordering the kernels $K_m = K_{e(m)}$ and a
change-point index $m_{\mathrm{change}}$ with $r \le m_{\mathrm{change}} \le |\mathcal{F}|$ and
$1 + r(r - 1) \le |\mathcal{F}|$ such that clauses (i)–(iv) hold. -/
theorem exists_chow_rimanic_ordering {F : Type*} [Field F] [Fintype F] {D : ℕ} {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ))
    (hr_le : maxCodimFourSunflower F D cF ≤ Fintype.card F) :
    ∃ (e : Fin cF.card ≃ cF) (mChange : ℕ),
      let r := maxCodimFourSunflower F D cF
      let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
        fun m ↦ circulantKernel F D 2 (e m).1
      1 ≤ r ∧ r ≤ mChange ∧ mChange ≤ cF.card ∧ 1 + r * (r - 1) ≤ cF.card ∧
      (∑ m : Fin (1 + r * (r - 1)),
        (((K ⟨m.1, by
            have hr_sq : r * (r - 1) ≤ Fintype.card F * (Fintype.card F - 1) :=
              Nat.mul_le_mul hr_le (Nat.sub_le_sub_right hr_le 1)
            have hq2 : 2 ≤ Fintype.card F := two_le_card_field F
            have hqq : 1 + Fintype.card F * (Fintype.card F - 1) ≤ Fintype.card F ^ 2 + 1 := by
              zify [show 1 ≤ Fintype.card F by omega]; nlinarith
            have hcF_gt : Fintype.card F ^ 2 < cF.card :=
              card_gt_pow_of_covering F (D := D) (by decide) hne hdeg hlt
            have hm_lt := m.2
            omega⟩ : Set (Polynomial.degreeLT F (D + 2))) \
          ⋃ (i : Fin cF.card) (_ : i.1 < m.1),
            (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) ≤
        initialCoveringBound (Fintype.card F) D r) ∧
      (∀ (m : Fin cF.card), r ≤ m.1 → m.1 < mChange →
        let V : Fin m.1 → Submodule F (Polynomial.degreeLT F (D + 2)) :=
          fun i ↦ K ⟨i.1, i.2.trans m.2⟩ ⊓ K m
        (∀ t : ℕ, (t - 1) * (r - 1) < m.1 →
          t ≤ (by classical exact (Finset.univ.image V).card)) ∧
        (∀ i : Fin m.1, (Nat.card (V i) : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2)) ∧
        (∀ i j : Fin m.1, V i ≠ V j →
          (Nat.card ↥(V i ⊓ V j) : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3))) ∧
      (∀ (m : Fin cF.card), r ≤ m.1 → m.1 < mChange →
        let V : Fin m.1 → Submodule F (Polynomial.degreeLT F (D + 2)) :=
          fun i ↦ K ⟨i.1, i.2.trans m.2⟩ ⊓ K m
        ∃ (idx : Fin r → Fin m.1) (L : Submodule F (Polynomial.degreeLT F (D + 2))),
          Function.Injective (fun a ↦ V (idx a)) ∧
          IsSubspaceSunflower (fun a ↦ V (idx a)) L ∧
          (Nat.card L : ℝ) ≤ (Fintype.card F : ℝ) ^ ((D : ℤ) - 3)) ∧
      (∀ (m : Fin cF.card), mChange ≤ m.1 →
        (Fintype.card F : ℝ) ^ (D - 1) ≤
          (((K m : Set (Polynomial.degreeLT F (D + 2))) ∩
            ⋃ (i : Fin cF.card) (_ : i.1 < m.1),
              (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)) := by
  classical
  obtain ⟨hD3, hr1⟩ := three_le_of_covering_of_maxCodimFourSunflower_le hne hdeg hlt hr_le
  set r : ℕ := maxCodimFourSunflower F D cF
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := two_le_card_field F
  have hq_pos_r : (0 : ℝ) < q := card_field_pos_real F
  have hcF_gt : q ^ 2 < cF.card := card_gt_pow_of_covering F (D := D) (by decide) hne hdeg hlt
  have hinit_le : 1 + r * (r - 1) ≤ cF.card := by
    have hr_sq : r * (r - 1) ≤ q * (q - 1) := Nat.mul_le_mul hr_le (Nat.sub_le_sub_right hr_le 1)
    have hqq : 1 + q * (q - 1) ≤ q ^ 2 + 1 := by
      zify [show 1 ≤ q by omega]; nlinarith
    have hpow := hcF_gt
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_sun, hS₀_card⟩ := exists_codimFourSunflower_eq_max hr1
  obtain ⟨C₀, hC₀_card, hC₀_pair⟩ := isCodimFourSunflower_iff.mp hS₀_sun
  have hC₀_dim : Module.finrank F C₀ = D - 2 := by
    have hz := finrank_eq_of_natCard_eq_zpow hC₀_card
    omega
  have hdim_all : ∀ K ∈ kernelSet F D cF, Module.finrank F K = D := by
    rintro K hK
    obtain ⟨f, hf, rfl⟩ := mem_kernelSet_iff.mp hK
    exact finrank_circulantKernel F (hne f hf) (hdeg f hf)
  let L₀ : List (Submodule F (Polynomial.degreeLT F (D + 2))) := S₀.toList
  have hL₀_nd : L₀.Nodup := Finset.nodup_toList S₀
  have hL₀_len : L₀.length = r := by rw [Finset.length_toList, hS₀_card]
  have hL₀_mem : ∀ K ∈ L₀, K ∈ kernelSet F D cF := fun K hK ↦
    hS₀_sub ((Finset.mem_toList).mp hK)
  have hL₀_pair : ∀ i j (hi : i < L₀.length) (hj : j < L₀.length), i < j →
      Module.finrank F ↥(L₀[i] ⊓ L₀[j]) = D - 2 := by
    intro i j hi hj hij
    have hne_ij : L₀[i] ≠ L₀[j] := fun heq ↦ (by omega : i ≠ j) ((hL₀_nd.getElem_inj_iff).mp heq)
    have hiS : L₀[i] ∈ S₀ := (Finset.mem_toList).mp (List.getElem_mem hi)
    have hjS : L₀[j] ∈ S₀ := (Finset.mem_toList).mp (List.getElem_mem hj)
    rw [hC₀_pair L₀[i] hiS L₀[j] hjS hne_ij, hC₀_dim]
  let rem₀ : Finset (Submodule F (Polynomial.degreeLT F (D + 2))) := kernelSet F D cF \ S₀
  have hrem₀_disj : ∀ K ∈ L₀, K ∈ rem₀ → False := fun K hK hKr ↦
    (Finset.mem_sdiff.mp hKr).2 ((Finset.mem_toList).mp hK)
  let stage1 := greedyStageOne D rem₀.card L₀ rem₀
  obtain ⟨hpfx, hs1_nd, hs1_disj, hs1_mem, hs1_len, hs1_pair, hs1_fail⟩ :=
    greedyStageOne_spec D rem₀.card L₀ rem₀ rfl hL₀_nd hrem₀_disj hL₀_pair
  let L₁ := stage1.1
  let rem₁ := stage1.2
  have hL₁_sub : ∀ K ∈ L₁, K ∈ kernelSet F D cF := by
    intro K hK
    rcases (hs1_mem K).mp (Or.inl hK) with h0 | hr0
    · exact hL₀_mem K h0
    · exact (Finset.mem_sdiff.mp hr0).1
  have hrem₁_sub : rem₁ ⊆ kernelSet F D cF := by
    intro K hK
    rcases (hs1_mem K).mp (Or.inr hK) with h0 | hr0
    · exact hL₀_mem K h0
    · exact (Finset.mem_sdiff.mp hr0).1
  let L_all : List (Submodule F (Polynomial.degreeLT F (D + 2))) := L₁ ++ rem₁.toList
  have hL_all_nd : L_all.Nodup := by
    rw [List.nodup_append]
    refine ⟨hs1_nd, Finset.nodup_toList rem₁, fun a ha b hb heq ↦ ?_⟩
    subst heq; exact hs1_disj a ha ((Finset.mem_toList).mp hb)
  have hL_all_mem : ∀ K, K ∈ L_all ↔ K ∈ kernelSet F D cF := by
    intro K
    simp only [L_all, List.mem_append, Finset.mem_toList]
    rw [hs1_mem]
    constructor
    · rintro (h0 | hr0)
      · exact hL₀_mem K h0
      · exact (Finset.mem_sdiff.mp hr0).1
    · intro hK
      by_cases hS : K ∈ S₀
      · exact Or.inl ((Finset.mem_toList).mpr hS)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hK, hS⟩)
  have hL_all_len : L_all.length = (kernelSet F D cF).card := by
    have hcard_eq : (L_all.toFinset).card = (kernelSet F D cF).card := by
      congr 1; ext K; simp [hL_all_mem]
    rwa [List.toFinset_card_of_nodup hL_all_nd] at hcard_eq
  let K_seq : Fin (kernelSet F D cF).card ≃ kernelSet F D cF :=
    { toFun := fun m ↦ ⟨L_all[m.1]'(by omega), (hL_all_mem _).mp (List.getElem_mem _)⟩
      invFun := fun K ↦
        have hmem : K.1 ∈ L_all := (hL_all_mem K.1).mpr K.2
        ⟨L_all.idxOf K.1, by rw [← hL_all_len]; exact List.idxOf_lt_length_iff.mpr hmem⟩
      left_inv := fun m ↦ by
        ext1
        exact List.Nodup.idxOf_getElem hL_all_nd m.1 (by omega)
      right_inv := fun K ↦ by
        ext1
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hL_all_mem K.1).mpr K.2)) }
  let pickRep : kernelSet F D cF → cF := fun K ↦
    ⟨Classical.choose (mem_kernelSet_iff.mp K.2),
      (Classical.choose_spec (mem_kernelSet_iff.mp K.2)).1⟩
  have hpick_spec : ∀ K : kernelSet F D cF, circulantKernel F D 2 (pickRep K).1 = K.1 := fun K ↦
    (Classical.choose_spec (mem_kernelSet_iff.mp K.2)).2
  have hpick_inj : Function.Injective pickRep := fun K₁ K₂ h ↦ by
    have hv := congrArg Subtype.val h
    have heq := congrArg (circulantKernel F D 2) hv
    rw [hpick_spec K₁, hpick_spec K₂] at heq
    exact Subtype.ext heq
  let reps : Finset cF := Finset.univ.image pickRep
  let rest : Finset cF := Finset.univ \ reps
  have hreps_card : reps.card = (kernelSet F D cF).card := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
  have hsum_card : (kernelSet F D cF).card + rest.card = cF.card := by
    rw [← hreps_card]
    have hdisj : Disjoint reps rest := disjoint_sdiff_self_right
    have hunion : reps ∪ rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_coe] at hc
    exact hc.symm
  let listC : List cF := (List.finRange (kernelSet F D cF).card).map (fun m ↦ pickRep (K_seq m)) ++
    rest.toList
  have hlistC_nd : listC.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, Finset.nodup_toList rest, fun a ha b hb heq ↦ ?_⟩
    · refine (List.nodup_finRange _).map (hpick_inj.comp K_seq.injective)
    · subst heq
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp ha
      exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp hb)).2
        (Finset.mem_image.mpr ⟨K_seq m, Finset.mem_univ _, rfl⟩)
  have hlistC_mem : ∀ x : cF, x ∈ listC := by
    intro x
    rw [List.mem_append]
    by_cases hx : x ∈ reps
    · left
      obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_map.mpr ⟨K_seq.symm K, List.mem_finRange _, by simp⟩
    · right; exact (Finset.mem_toList).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
  have hlistC_len : listC.length = cF.card := by
    rw [List.length_append, List.length_map, List.length_finRange, Finset.length_toList, hsum_card]
  let e : Fin cF.card ≃ cF :=
    { toFun := fun m ↦ listC[m.1]'(by omega)
      invFun := fun x ↦
        ⟨listC.idxOf x, by rw [← hlistC_len]; exact List.idxOf_lt_length_iff.mpr (hlistC_mem x)⟩
      left_inv := fun m ↦ by
        ext
        exact List.Nodup.idxOf_getElem hlistC_nd m.1 (by omega)
      right_inv := fun x ↦
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hlistC_mem x)) }
  have hker_eq_stage : ∀ (m : ℕ) (hm : m < (kernelSet F D cF).card),
      circulantKernel F D 2 (e ⟨m, hm.trans_le (card_kernelSet_le D cF)⟩).1 =
        L_all[m]'(hm.trans_eq hL_all_len.symm) := by
    intro m hm
    have hlt1 : m < ((List.finRange (kernelSet F D cF).card).map
        (fun m ↦ pickRep (K_seq m))).length := by
      simp [hm]
    have hget : e ⟨m, hm.trans_le (card_kernelSet_le D cF)⟩ = pickRep (K_seq ⟨m, hm⟩) := by
      change listC[m]'(by omega) = _
      rw [List.getElem_append_left hlt1]
      simp [K_seq]
    rw [hget, hpick_spec]
    rfl
  have hker_eq_L1 : ∀ (m : ℕ) (hm : m < L₁.length),
      circulantKernel F D 2 (e ⟨m, (by
        have hlen1 : L₁.length ≤ L_all.length := by simp [L_all]
        exact (hm.trans_le hlen1).trans_eq hL_all_len |>.trans_le (card_kernelSet_le D cF))⟩).1 =
        L₁[m]'hm := by
    intro m hm
    have hlen1 : L₁.length ≤ L_all.length := by simp [L_all]
    have hm' : m < (kernelSet F D cF).card := by omega
    rw [hker_eq_stage m hm']
    exact List.getElem_append_left hm
  have hL1_len_ge : r ≤ L₁.length := hL₀_len.symm.trans_le (List.IsPrefix.length_le hpfx)
  have hL1_len_le : L₁.length ≤ (kernelSet F D cF).card := by
    have hlen1 : L₁.length ≤ L_all.length := by simp [L_all]
    exact hlen1.trans_eq hL_all_len
  have hker_sub_stage1 : ∀ (m : Fin cF.card), L₁.length ≤ m.1 →
      ∃ i : Fin L₁.length, Module.finrank F
        ↥(circulantKernel F D 2 (e ⟨i.1, (i.2.trans_le hL1_len_le).trans_le
            (card_kernelSet_le D cF)⟩).1 ⊓
          circulantKernel F D 2 (e m).1) ≠ D - 2 := by
    intro m hm
    by_cases hm_k : m.1 < (kernelSet F D cF).card
    · have hKm : circulantKernel F D 2 (e m).1 ∈ rem₁ := by
        rw [show e m = e ⟨m.1, hm_k.trans_le (card_kernelSet_le D cF)⟩ by rfl,
          hker_eq_stage m.1 hm_k]
        have hget : L_all[m.1]'(hm_k.trans_eq hL_all_len.symm) =
            rem₁.toList[m.1 - L₁.length]'(by
              rw [Finset.length_toList]; have := hL_all_len; simp [L_all] at this; omega) :=
          List.getElem_append_right hm
        rw [hget]
        exact (Finset.mem_toList).mp (List.getElem_mem _)
      obtain ⟨K', hK'_mem, hK'_ne⟩ := hs1_fail _ hKm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hK'_mem
      refine ⟨⟨i, hi⟩, ?_⟩
      rwa [hker_eq_L1 i hi]
    · have hKm_mem : circulantKernel F D 2 (e m).1 ∈ kernelSet F D cF :=
        mem_kernelSet_iff.mpr ⟨(e m).1, (e m).2, rfl⟩
      by_cases hKm_L1 : circulantKernel F D 2 (e m).1 ∈ L₁
      · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hKm_L1
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [hker_eq_L1 i hi, heq, inf_idem, hdim_all _ hKm_mem]
        omega
      · have hKm_rem : circulantKernel F D 2 (e m).1 ∈ rem₁ := by
          have hmem : circulantKernel F D 2 (e m).1 ∈ L₁ ∨
              circulantKernel F D 2 (e m).1 ∈ rem₁ := by
            rw [hs1_mem]
            by_cases hS : circulantKernel F D 2 (e m).1 ∈ S₀
            · exact Or.inl ((Finset.mem_toList).mpr hS)
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨hKm_mem, hS⟩)
          exact hmem.resolve_left hKm_L1
        obtain ⟨K', hK'_mem, hK'_ne⟩ := hs1_fail _ hKm_rem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hK'_mem
        refine ⟨⟨i, hi⟩, ?_⟩
        rwa [hker_eq_L1 i hi]
  refine ⟨e, L₁.length, hr1, hL1_len_ge, hL1_len_le.trans (card_kernelSet_le D cF), hinit_le,
    ?_, ?_, ?_, ?_⟩
  · let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
      fun m ↦ circulantKernel F D 2 (e m).1
    have hK_dim : ∀ m, Module.finrank F ↥(K m) = D := fun m ↦
      finrank_circulantKernel F (hne _ (e m).2) (hdeg _ (e m).2)
    have hK_card : ∀ m, ((K m : Set (Polynomial.degreeLT F (D + 2))).ncard : ℝ) = (q : ℝ) ^ D := by
      intro m; rw [ncard_submodule_eq_pow, hK_dim m, zpow_natCast]
    have hterm_ge : ∀ (m : ℕ) (hm : m < 1 + r * (r - 1)),
        (((K ⟨m, hm.trans_le hinit_le⟩ : Set (Polynomial.degreeLT F (D + 2))) \
          ⋃ (i : Fin cF.card) (_ : i.1 < m),
            (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) ≤
          if m = 0 then (q : ℝ) ^ D
          else if m < r then (q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)
          else (q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
            ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3) := by
      intro m hm
      have hm_lt_cF : m < cF.card := hm.trans_le hinit_le
      have hL1_Lall : L₁.length ≤ L_all.length := by simp [L_all]
      have hL0_L1 : L₀.length ≤ L₁.length := List.IsPrefix.length_le hpfx
      split_ifs with hm0 hmr
      · subst hm0
        have hemp : (⋃ (i : Fin cF.card) (_ : i.1 < 0),
            (K i : Set (Polynomial.degreeLT F (D + 2)))) = ∅ := by simp
        rw [hemp, Set.sdiff_empty, hK_card]
      · have h0_lt : 0 < m := Nat.pos_of_ne_zero hm0
        have hm_r : m < L₀.length := hL₀_len.symm ▸ hmr
        have h0_r : 0 < L₀.length := h0_lt.trans hm_r
        have h0_L1 : 0 < L₁.length := h0_r.trans_le hL0_L1
        have hm_L1 : m < L₁.length := hm_r.trans_le hL0_L1
        have h0_lt_cF : 0 < cF.card := hm_lt_cF.trans_le' h0_lt.le
        have hK0_eq : K ⟨0, h0_lt_cF⟩ = L₀[0]'h0_r := by
          dsimp [K]; rw [hker_eq_L1 0 h0_L1, hpfx.getElem h0_r]
        have hKm_eq : K ⟨m, hm_lt_cF⟩ = L₀[m]'hm_r := by
          dsimp [K]; rw [hker_eq_L1 m hm_L1, hpfx.getElem hm_r]
        have h0_S₀ : K ⟨0, h0_lt_cF⟩ ∈ S₀ := by
          rw [hK0_eq]; exact (Finset.mem_toList).mp (List.getElem_mem _)
        have hm_S₀ : K ⟨m, hm_lt_cF⟩ ∈ S₀ := by
          rw [hKm_eq]; exact (Finset.mem_toList).mp (List.getElem_mem _)
        have hne_0m : K ⟨0, h0_lt_cF⟩ ≠ K ⟨m, hm_lt_cF⟩ := by
          rw [hK0_eq, hKm_eq]
          exact fun heq ↦ (by omega : 0 ≠ m) ((hL₀_nd.getElem_inj_iff).mp heq)
        have hinf_eq : K ⟨0, h0_lt_cF⟩ ⊓ K ⟨m, hm_lt_cF⟩ = C₀ :=
          hC₀_pair _ h0_S₀ _ hm_S₀ hne_0m
        have hsub : ((K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) \
            ⋃ (i : Fin cF.card) (_ : i.1 < m),
              (K i : Set (Polynomial.degreeLT F (D + 2)))) ⊆
            ((K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) \ (C₀ : Set _)) := by
          intro x ⟨hxK, hxU⟩
          refine ⟨hxK, fun hxC ↦ hxU ?_⟩
          have hCK0 : C₀ ≤ K ⟨0, h0_lt_cF⟩ := hinf_eq ▸ inf_le_left
          exact Set.mem_iUnion.mpr ⟨⟨0, h0_lt_cF⟩, Set.mem_iUnion.mpr ⟨h0_lt, hCK0 hxC⟩⟩
        have hC_sub : (C₀ : Set (Polynomial.degreeLT F (D + 2))) ⊆
            (K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) :=
          hinf_eq ▸ inf_le_right
        have hdiff_ncard : ((K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) \
            (C₀ : Set (Polynomial.degreeLT F (D + 2)))).ncard +
            (C₀ : Set (Polynomial.degreeLT F (D + 2))).ncard =
            (K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))).ncard :=
          Set.ncard_sdiff_add_ncard_of_subset hC_sub (Set.toFinite _)
        have hle_ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hC₀_ncard : ((C₀ : Set (Polynomial.degreeLT F (D + 2))).ncard : ℝ) =
            (q : ℝ) ^ ((D : ℤ) - 2) := by
          rw [ncard_submodule_eq_pow, hC₀_dim]; congr 1; exact Int.ofNat_sub (by omega : 2 ≤ D)
        have hle_r : (((K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) \
            (C₀ : Set _)).ncard : ℝ) = (q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2) := by
          have := congrArg (Nat.cast (R := ℝ)) hdiff_ncard
          rw [Nat.cast_add, hC₀_ncard, hK_card] at this
          linarith
        exact (Nat.cast_le.mpr hle_ncard).trans_eq hle_r
      · push Not at hmr
        have hKm_card := hK_card ⟨m, hm_lt_cF⟩
        let I_set : Set (Polynomial.degreeLT F (D + 2)) :=
          (K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) ∩
            ⋃ (i : Fin cF.card) (_ : i.1 < m), (K i : Set (Polynomial.degreeLT F (D + 2)))
        have hI_sub : I_set ⊆ (K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) :=
          Set.inter_subset_left
        have hdiff_eq : ((K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))) \
            ⋃ (i : Fin cF.card) (_ : i.1 < m),
              (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard + I_set.ncard =
            (K ⟨m, hm_lt_cF⟩ : Set (Polynomial.degreeLT F (D + 2))).ncard := by
          rw [show (K ⟨m, hm_lt_cF⟩ : Set _) \
              ⋃ (i : Fin cF.card) (_ : i.1 < m), (K i : Set _) =
              (K ⟨m, hm_lt_cF⟩ : Set _) \ I_set by ext x; simp [I_set]]
          exact Set.ncard_sdiff_add_ncard_of_subset (α := Polynomial.degreeLT F (D + 2)) hI_sub
            (Set.toFinite _)
        have hI_lb : (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) -
            ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3) ≤ (I_set.ncard : ℝ) := by
          by_cases hm_lt_L1 : m < L₁.length
          · let V₀ : Fin r → Submodule F (Polynomial.degreeLT F (D + 2)) :=
              fun a ↦ L₀[a.1]'(a.2.trans_eq hL₀_len.symm)
            have hV₀_eq : ∀ a : Fin r,
                V₀ a = K ⟨a.1, (a.2.trans_le hmr).trans hm_lt_cF⟩ := fun a ↦ by
              dsimp [V₀, K]
              have ha_L0 : a.1 < L₀.length := a.2.trans_eq hL₀_len.symm
              have ha_L1 : a.1 < L₁.length := ha_L0.trans_le hL0_L1
              rw [hker_eq_L1 a.1 ha_L1, hpfx.getElem ha_L0]
            have hV₀_mem : ∀ a : Fin r, V₀ a ∈ S₀ := fun a ↦
              (Finset.mem_toList).mp (List.getElem_mem _)
            have hV₀_inj : Function.Injective V₀ := fun a b hab ↦
              Fin.ext ((hL₀_nd.getElem_inj_iff).mp hab)
            let U_sub : Set (Polynomial.degreeLT F (D + 2)) :=
              ⋃ a : Fin r, ((V₀ a ⊓ K ⟨m, hm_lt_cF⟩ : Submodule F _) : Set _)
            have hU_in_I : U_sub ⊆ I_set := by
              intro x hx
              obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
              have ha_m : a.1 < m := a.2.trans_le hmr
              refine ⟨ha.2, Set.mem_iUnion.mpr ⟨⟨a.1, ha_m.trans hm_lt_cF⟩,
                Set.mem_iUnion.mpr ⟨ha_m, ?_⟩⟩⟩
              rw [← hV₀_eq a]; exact ha.1
            have hU_le_I : (U_sub.ncard : ℝ) ≤ (I_set.ncard : ℝ) := by
              exact_mod_cast Set.ncard_le_ncard hU_in_I (Set.toFinite _)
            have hpair_a : ∀ a : Fin r,
                Module.finrank F ↥(V₀ a ⊓ K ⟨m, hm_lt_cF⟩) = D - 2 := fun a ↦ by
              have ha_L0 : a.1 < L₀.length := a.2.trans_eq hL₀_len.symm
              have ha_L1 : a.1 < L₁.length := ha_L0.trans_le hL0_L1
              have ha_m : a.1 < m := a.2.trans_le hmr
              have hKa : K ⟨a.1, ha_m.trans hm_lt_cF⟩ = L₁[a.1]'ha_L1 := by
                dsimp [K]; rw [hker_eq_L1 a.1 ha_L1]
              have hKm : K ⟨m, hm_lt_cF⟩ = L₁[m]'hm_lt_L1 := by
                dsimp [K]; rw [hker_eq_L1 m hm_lt_L1]
              rw [hV₀_eq a, hKa, hKm]
              exact hs1_pair a.1 m ha_L1 hm_lt_L1 ha_m
            have hnot_C0K : ¬ C₀ ≤ K ⟨m, hm_lt_cF⟩ := by
              intro hC0K
              have hK_not_S₀ : K ⟨m, hm_lt_cF⟩ ∉ S₀ := by
                intro hmem
                have hid : K ⟨m, hm_lt_cF⟩ ∈ L₀ := (Finset.mem_toList).mpr hmem
                obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hid
                have hj_L1 : j < L₁.length := hj.trans_le hL0_L1
                have hKm : K ⟨m, hm_lt_cF⟩ = L₁[m]'hm_lt_L1 := by
                  dsimp [K]; rw [hker_eq_L1 m hm_lt_L1]
                have hKj : L₀[j]'hj = L₁[j]'hj_L1 := hpfx.getElem hj
                have heq' : L₁[m]'hm_lt_L1 = L₁[j]'hj_L1 := hKm.symm.trans (heq.symm.trans hKj)
                have hmj : m = j := (hs1_nd.getElem_inj_iff).mp heq'
                have hj_r : j < r := hj.trans_eq hL₀_len
                omega
              obtain ⟨K', hK'_mem, hK'_ne⟩ := exists_distinct_subspaces_finrank_inf_ne_of_sunflower
                hS₀_sub hC₀_card hC₀_pair hS₀_card
                (mem_kernelSet_iff.mpr ⟨(e ⟨m, hm_lt_cF⟩).1, (e _).2, rfl⟩)
                hK_not_S₀
              have hr2 : 2 ≤ r := by
                rcases Nat.eq_zero_or_pos (r - 1) with h0 | hpos
                · exfalso; have hr1' : r = 1 := by omega
                  rw [hr1'] at hm; exact hm0 (by omega)
                · omega
              obtain ⟨K'', hK''_mem, hK''_ne⟩ :=
                Finset.exists_mem_ne (by omega : 1 < S₀.card) K'
              have hCK' : C₀ ≤ K' ⊓ K ⟨m, hm_lt_cF⟩ :=
                le_inf ((hC₀_pair K' hK'_mem K'' hK''_mem hK''_ne.symm) ▸ inf_le_left) hC0K
              have hK'_dim : Module.finrank F ↥(K' ⊓ K ⟨m, hm_lt_cF⟩) = D - 2 := by
                obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((Finset.mem_toList).mpr hK'_mem)
                exact hpair_a ⟨a, ha.trans_eq hL₀_len⟩
              exact absurd (Submodule.eq_of_le_of_finrank_eq hCK' (hC₀_dim.trans hK'_dim.symm)).symm
                hK'_ne
            have hsunV : IsSubspaceSunflower (fun a : Fin r ↦ V₀ a ⊓ K ⟨m, hm_lt_cF⟩)
                (C₀ ⊓ K ⟨m, hm_lt_cF⟩) := by
              rw [isSubspaceSunflower_iff]
              intro a b hab
              have hinf_ab : V₀ a ⊓ V₀ b = C₀ :=
                hC₀_pair _ (hV₀_mem a) _ (hV₀_mem b) (hV₀_inj.ne hab)
              calc (V₀ a ⊓ K ⟨m, hm_lt_cF⟩) ⊓
                    (V₀ b ⊓ K ⟨m, hm_lt_cF⟩)
                  = (V₀ a ⊓ V₀ b) ⊓ K ⟨m, hm_lt_cF⟩ := by ac_rfl
                _ = C₀ ⊓ K ⟨m, hm_lt_cF⟩ := by rw [hinf_ab]
            have hcore_lt : C₀ ⊓ K ⟨m, hm_lt_cF⟩ < C₀ :=
              lt_of_le_of_ne inf_le_left fun heq ↦ hnot_C0K (heq ▸ inf_le_right)
            have hcore_fin : Module.finrank F ↥(C₀ ⊓ K ⟨m, hm_lt_cF⟩) ≤ D - 3 := by
              have := Submodule.finrank_lt_finrank_of_lt hcore_lt
              rw [hC₀_dim] at this; omega
            have hsun_eq : (U_sub.ncard : ℝ) =
                (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) -
                  ((r : ℝ) - 1) * (Nat.card ↥(C₀ ⊓ K ⟨m, hm_lt_cF⟩) : ℝ) := by
              rw [sunflower_union_ncard_eq hr1 _ _ hsunV]
              have hsum_V : (∑ a : Fin r, (Nat.card ↥(V₀ a ⊓ K ⟨m, hm_lt_cF⟩) : ℝ)) =
                  (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) := by
                have hterm : ∀ a : Fin r, (Nat.card ↥(V₀ a ⊓ K ⟨m, hm_lt_cF⟩) : ℝ) =
                    (q : ℝ) ^ ((D : ℤ) - 2) := fun a ↦ by
                  rw [natCard_submodule_real, hpair_a a]; congr 1
                  exact Int.ofNat_sub (by omega : 2 ≤ D)
                rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
              rw [hsum_V]
            have hcore_le : (Nat.card ↥(C₀ ⊓ K ⟨m, hm_lt_cF⟩) : ℝ) ≤
                (q : ℝ) ^ ((D : ℤ) - 3) := by
              rw [natCard_submodule_real]
              exact zpow_le_zpow_right₀ (one_lt_card_field_real F).le (by omega)
            have hr_sub_nn : 0 ≤ (r : ℝ) - 1 := by
              have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
              linarith
            have hr_core : ((r : ℝ) - 1) * (Nat.card ↥(C₀ ⊓ K ⟨m, hm_lt_cF⟩) : ℝ) ≤
                ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3) :=
              mul_le_mul_of_nonneg_left hcore_le hr_sub_nn
            have hU_ge : (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) -
                ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3) ≤ (U_sub.ncard : ℝ) := by
              linarith
            exact hU_ge.trans hU_le_I
          · obtain ⟨i₀, hi₀_ne⟩ :=
              hker_sub_stage1 ⟨m, hm_lt_cF⟩ (not_lt.mp hm_lt_L1)
            have hi₀_lt : i₀.1 < m := lt_of_lt_of_le i₀.2 (not_lt.mp hm_lt_L1)
            have hi₀_lt_cF : i₀.1 < cF.card := hi₀_lt.trans hm_lt_cF
            have hinf_ge := finrank_inf_ge_of_codim_two
              (K ⟨i₀.1, hi₀_lt_cF⟩) (K ⟨m, hm_lt_cF⟩) (hK_dim _) (hK_dim _) (finrank_degreeLT F _)
            have hinf_ge1 : D - 1 ≤
                Module.finrank F ↥(K ⟨i₀.1, hi₀_lt_cF⟩ ⊓ K ⟨m, hm_lt_cF⟩) := by
              have : Module.finrank F ↥(K ⟨i₀.1, hi₀_lt_cF⟩ ⊓ K ⟨m, hm_lt_cF⟩) ≠
                  D - 2 := hi₀_ne
              omega
            have hsub_i0 : ((K ⟨i₀.1, hi₀_lt_cF⟩ ⊓ K ⟨m, hm_lt_cF⟩ :
                Submodule F _) : Set (Polynomial.degreeLT F (D + 2))) ⊆ I_set := by
              intro x ⟨hx0, hxm⟩
              exact ⟨hxm, Set.mem_iUnion.mpr ⟨⟨i₀.1, hi₀_lt_cF⟩, Set.mem_iUnion.mpr ⟨hi₀_lt, hx0⟩⟩⟩
            have hI_pow : (q : ℝ) ^ (D - 1) ≤ (I_set.ncard : ℝ) := by
              have hcard_le : ((K ⟨i₀.1, hi₀_lt_cF⟩ ⊓ K ⟨m, hm_lt_cF⟩ :
                  Submodule F _) : Set (Polynomial.degreeLT F (D + 2))).ncard ≤ I_set.ncard :=
                Set.ncard_le_ncard hsub_i0 (Set.toFinite _)
              have hpow_le : (q : ℝ) ^ (D - 1) ≤
                  ((K ⟨i₀.1, hi₀_lt_cF⟩ ⊓ K ⟨m, hm_lt_cF⟩ :
                    Submodule F _) : Set (Polynomial.degreeLT F (D + 2))).ncard := by
                rw [ncard_submodule_eq_pow, zpow_natCast]
                exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hinf_ge1
              exact hpow_le.trans (by exact_mod_cast hcard_le)
            have hpow_alg : (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) -
                ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3) ≤ (q : ℝ) ^ (D - 1) := by
              have hq3_nn : 0 ≤ (q : ℝ) ^ ((D : ℤ) - 3) := by positivity
              have h1 : (q : ℝ) ^ (D - 1) = (q : ℝ) ^ 2 * (q : ℝ) ^ ((D : ℤ) - 3) := by
                rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq_pos_r.ne']
                congr 1; omega
              have h2 : (q : ℝ) ^ ((D : ℤ) - 2) = (q : ℝ) ^ (1 : ℤ) * (q : ℝ) ^ ((D : ℤ) - 3) := by
                rw [← zpow_add₀ hq_pos_r.ne']
                congr 1; omega
              rw [zpow_one] at h2
              rw [h1, h2]
              have hrq : (r : ℝ) ≤ q := by exact_mod_cast hr_le
              have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
              have hdiff_nn : 0 ≤ ((q : ℝ) - 1) * ((q : ℝ) - ((r : ℝ) - 1)) :=
                mul_nonneg (by linarith) (by linarith)
              have hpoly : (r : ℝ) * ((q : ℝ) * (q : ℝ) ^ ((D : ℤ) - 3)) -
                  ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3) =
                  ((q : ℝ) ^ 2 - ((q : ℝ) - 1) * ((q : ℝ) - ((r : ℝ) - 1))) *
                    (q : ℝ) ^ ((D : ℤ) - 3) := by ring
              have hle_q2 : (q : ℝ) ^ 2 - ((q : ℝ) - 1) * ((q : ℝ) - ((r : ℝ) - 1)) ≤
                  (q : ℝ) ^ 2 := by linarith
              calc (r : ℝ) * ((q : ℝ) * (q : ℝ) ^ ((D : ℤ) - 3)) -
                    ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3)
                  = ((q : ℝ) ^ 2 - ((q : ℝ) - 1) * ((q : ℝ) - ((r : ℝ) - 1))) *
                      (q : ℝ) ^ ((D : ℤ) - 3) := hpoly
                _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ ((D : ℤ) - 3) :=
                    mul_le_mul_of_nonneg_right hle_q2 hq3_nn
            exact hpow_alg.trans hI_pow
        have hI_r := congrArg (Nat.cast (R := ℝ)) hdiff_eq
        rw [Nat.cast_add, hKm_card] at hI_r
        linarith
    have hsum_le : (∑ m : Fin (1 + r * (r - 1)),
        (((K ⟨m.1, m.2.trans_le hinit_le⟩ : Set (Polynomial.degreeLT F (D + 2))) \
          ⋃ (i : Fin cF.card) (_ : i.1 < m.1),
            (K i : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ)) ≤
        ∑ m : Fin (1 + r * (r - 1)),
          (if m.1 = 0 then (q : ℝ) ^ D
           else if m.1 < r then (q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)
           else (q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
             ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3)) :=
      Finset.sum_le_sum fun m _ ↦ hterm_ge m.1 m.2
    refine hsum_le.trans_eq ?_
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
      if m = 0 then (q : ℝ) ^ D
      else if m < r then (q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)
      else (q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
        ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3))]
    have hsplit2 : r ≤ 1 + r * (r - 1) := by
      have : r - 1 ≤ r * (r - 1) := Nat.le_mul_of_pos_left _ hr1
      omega
    rw [← Finset.sum_range_add_sum_Ico _ hsplit2]
    conv_lhs => arg 1; rw [← Finset.sum_range_add_sum_Ico _ hr1]
    have hs1 : ∑ m ∈ Finset.range 1,
        (if m = 0 then (q : ℝ) ^ D
         else if m < r then (q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)
         else (q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
           ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3)) = (q : ℝ) ^ D := by
      simp
    have hs2 : ∑ m ∈ Finset.Ico 1 r,
        (if m = 0 then (q : ℝ) ^ D
         else if m < r then (q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)
         else (q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
           ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3)) =
        ((r : ℝ) - 1) * ((q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)) := by
      rw [Finset.sum_congr rfl fun m hm ↦ by
        obtain ⟨hm1, hmr⟩ := Finset.mem_Ico.mp hm
        rw [ite_eq_right (by omega), ite_eq_left hmr]]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hr1, Nat.cast_one]
    have hs3 : ∑ m ∈ Finset.Ico r (1 + r * (r - 1)),
        (if m = 0 then (q : ℝ) ^ D
         else if m < r then (q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)
         else (q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
           ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3)) =
        ((r : ℝ) - 1) ^ 2 * ((q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
          ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3)) := by
      rw [Finset.sum_congr rfl fun m hm ↦ by
        obtain ⟨hmr, _⟩ := Finset.mem_Ico.mp hm
        rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hmr)]]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard_ico : 1 + r * (r - 1) - r = (r - 1) ^ 2 := by
        zify [hr1, show r ≤ 1 + r * (r - 1) from hsplit2]; ring
      rw [hcard_ico, Nat.cast_pow, Nat.cast_sub hr1, Nat.cast_one]
    rw [hs1, hs2, hs3, initialCoveringBound_def]
  · intro m hm_lo hm_hi
    let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
      fun i ↦ circulantKernel F D 2 (e i).1
    have hK_dim : ∀ i, Module.finrank F ↥(K i) = D := fun i ↦
      finrank_circulantKernel F (hne _ (e i).2) (hdeg _ (e i).2)
    let V : Fin m.1 → Submodule F (Polynomial.degreeLT F (D + 2)) :=
      fun i ↦ K ⟨i.1, i.2.trans m.2⟩ ⊓ K m
    have hV_dim : ∀ i : Fin m.1, Module.finrank F ↥(V i) = D - 2 := fun i ↦ by
      have h1 : K ⟨i.1, i.2.trans m.2⟩ = L₁[i.1]'(i.2.trans hm_hi) :=
        hker_eq_L1 i.1 (i.2.trans hm_hi)
      have h2 : K m = L₁[m.1]'hm_hi := hker_eq_L1 m.1 hm_hi
      change Module.finrank F ↥(K ⟨i.1, i.2.trans m.2⟩ ⊓ K m) = D - 2
      rw [h1, h2]
      exact hs1_pair i.1 m.1 (i.2.trans hm_hi) hm_hi i.2
    refine ⟨?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · intro t ht
      let fibers := Finset.univ.image V
      by_contra hlt_t
      push Not at hlt_t
      have hfib_le : fibers.card ≤ t - 1 := Nat.lt_iff_le_pred (by omega) |>.mp hlt_t
      by_cases hfib0 : fibers.card = 0
      · have hne_f : fibers.Nonempty := Finset.image_nonempty.mpr
          (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
        rw [Finset.card_eq_zero] at hfib0; exact absurd hfib0 hne_f.ne_empty
      · have hmul_lt : fibers.card * (r - 1) < m.1 := by
          have : fibers.card * (r - 1) ≤ (t - 1) * (r - 1) := Nat.mul_le_mul_right (r - 1) hfib_le
          have ht_le : (t - 1) * (r - 1) < m.1 := ht
          omega
        have hsum_eq : ∑ W ∈ fibers, (Finset.univ.filter (fun i : Fin m.1 ↦ V i = W)).card =
            m.1 := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := V) (t := fibers)
            (fun i _ ↦ Finset.mem_image_of_mem V (Finset.mem_univ i)), Finset.card_univ,
            Fintype.card_fin]
        have hsum_lt : ∑ W ∈ fibers, (r - 1) <
            ∑ W ∈ fibers, (Finset.univ.filter (fun i : Fin m.1 ↦ V i = W)).card := by
          rw [Finset.sum_const, nsmul_eq_mul, hsum_eq]; exact hmul_lt
        obtain ⟨W, hW_mem, hW_gt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
        let fib := Finset.univ.filter (fun i : Fin m.1 ↦ V i = W)
        have hfib_ge : r ≤ fib.card := by change r - 1 < fib.card at hW_gt; omega
        let S_fib : Finset (Submodule F (Polynomial.degreeLT F (D + 2))) :=
          fib.image fun i : Fin m.1 ↦ K ⟨i.1, i.2.trans m.2⟩
        have hS_fib_sub : S_fib ⊆ kernelSet F D cF := by
          intro L hL
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL
          exact mem_kernelSet_iff.mpr ⟨(e ⟨i.1, i.2.trans m.2⟩).1, (e _).2, rfl⟩
        have hS_fib_sun' : IsCodimFourSunflower F D (insert (K m) S_fib) := by
          rw [isCodimFourSunflower_iff]
          refine ⟨W, ?_, fun K₁ h₁ K₂ h₂ hne ↦ ?_⟩
          · obtain ⟨i₀, hi₀⟩ := Finset.mem_image.mp hW_mem
            rw [← hi₀.2, natCard_submodule_real, hV_dim i₀]
            congr 1; exact Int.ofNat_sub (by omega : 2 ≤ D)
          · rcases Finset.mem_insert.mp h₁ with rfl | h₁S <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂S
            · exact absurd rfl hne
            · obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h₂S
              have hV₂ := (Finset.mem_filter.mp hi₂).2
              rw [inf_comm]; exact hV₂
            · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h₁S
              have hV₁ := (Finset.mem_filter.mp hi₁).2
              exact hV₁
            · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h₁S
              obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h₂S
              have hV₁ := (Finset.mem_filter.mp hi₁).2
              have hV₂ := (Finset.mem_filter.mp hi₂).2
              have hW_dim : Module.finrank F W = D - 2 := by rw [← hV₁]; exact hV_dim i₁
              have hle_W : W ≤ K ⟨i₁.1, i₁.2.trans m.2⟩ ⊓ K ⟨i₂.1, i₂.2.trans m.2⟩ := by
                rw [← hV₁]; exact le_inf inf_le_left (by rw [hV₁, ← hV₂]; exact inf_le_left)
              have hine : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
              have hinf_dim : Module.finrank F ↥(K ⟨i₁.1, i₁.2.trans m.2⟩ ⊓
                  K ⟨i₂.1, i₂.2.trans m.2⟩) = D - 2 := by
                have h1 : K ⟨i₁.1, i₁.2.trans m.2⟩ = L₁[i₁.1]'(i₁.2.trans hm_hi) := by
                  dsimp [K]; exact hker_eq_L1 i₁.1 (i₁.2.trans hm_hi)
                have h2 : K ⟨i₂.1, i₂.2.trans m.2⟩ = L₁[i₂.1]'(i₂.2.trans hm_hi) := by
                  dsimp [K]; exact hker_eq_L1 i₂.1 (i₂.2.trans hm_hi)
                rw [h1, h2]
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hine) with hlt | hgt
                · exact hs1_pair i₁.1 i₂.1 (i₁.2.trans hm_hi) (i₂.2.trans hm_hi) hlt
                · rw [inf_comm]
                  exact hs1_pair i₂.1 i₁.1 (i₂.2.trans hm_hi) (i₁.2.trans hm_hi) hgt
              exact (Submodule.eq_of_le_of_finrank_eq hle_W (hW_dim.trans hinf_dim.symm)).symm
        have hKm_not : K m ∉ S_fib := by
          intro hmem
          obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hmem
          have hi : i.1 < L₁.length := i.2.trans hm_hi
          dsimp [K] at heq
          rw [hker_eq_L1 i.1 hi, hker_eq_L1 m.1 hm_hi] at heq
          have : i.1 = m.1 := (hs1_nd.getElem_inj_iff).mp heq
          omega
        have hmax_le := card_le_maxCodimFourSunflower
          (Finset.insert_subset (mem_kernelSet_iff.mpr ⟨(e m).1, (e m).2, rfl⟩) hS_fib_sub)
          hS_fib_sun'
        rw [Finset.card_insert_of_notMem hKm_not] at hmax_le
        have hS_fib_card : S_fib.card = fib.card := by
          rw [Finset.card_image_of_injective fib fun i₁ i₂ heq ↦ by
            have hi₁ : i₁.1 < L₁.length := i₁.2.trans hm_hi
            have hi₂ : i₂.1 < L₁.length := i₂.2.trans hm_hi
            dsimp [K] at heq
            rw [hker_eq_L1 i₁.1 hi₁, hker_eq_L1 i₂.1 hi₂] at heq
            exact Fin.ext ((hs1_nd.getElem_inj_iff).mp heq)]
        omega
    · rw [natCard_submodule_real, hV_dim i]; congr 1; exact Int.ofNat_sub (by omega : 2 ≤ D)
    · exact codimTwo_inf_eq_or_le_sub_three hD3 (hV_dim i) (hV_dim j) hij
  · intro m hm_lo hm_hi
    let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
      fun i ↦ circulantKernel F D 2 (e i).1
    have hK_dim : ∀ i, Module.finrank F ↥(K i) = D := fun i ↦
      finrank_circulantKernel F (hne _ (e i).2) (hdeg _ (e i).2)
    let V : Fin m.1 → Submodule F (Polynomial.degreeLT F (D + 2)) :=
      fun i ↦ K ⟨i.1, i.2.trans m.2⟩ ⊓ K m
    let idx : Fin r → Fin m.1 := fun a ↦ ⟨a.1, a.2.trans_le hm_lo⟩
    have hKa_eq : ∀ a : Fin r, K ⟨(idx a).1, (idx a).2.trans m.2⟩ =
        L₀[a.1]'(a.2.trans_eq hL₀_len.symm) := fun a ↦ by
      dsimp [idx, K]
      have ha_L0 : a.1 < L₀.length := a.2.trans_eq hL₀_len.symm
      have ha_L1 : a.1 < L₁.length := ha_L0.trans_le (List.IsPrefix.length_le hpfx)
      rw [hker_eq_L1 a.1 ha_L1, hpfx.getElem ha_L0]
    have hVa_dim : ∀ a : Fin r, Module.finrank F ↥(V (idx a)) = D - 2 := fun a ↦ by
      have h1 : K ⟨(idx a).1, (idx a).2.trans m.2⟩ = L₁[(idx a).1]'((idx a).2.trans hm_hi) :=
        hker_eq_L1 (idx a).1 ((idx a).2.trans hm_hi)
      have h2 : K m = L₁[m.1]'hm_hi := hker_eq_L1 m.1 hm_hi
      change Module.finrank F ↥(K ⟨(idx a).1, (idx a).2.trans m.2⟩ ⊓ K m) = D - 2
      rw [h1, h2]
      exact hs1_pair (idx a).1 m.1 ((idx a).2.trans hm_hi) hm_hi (idx a).2
    by_cases hr_eq1 : r = 1
    · refine ⟨idx, ⊥, fun a b _ ↦ by ext; have := a.2; have := b.2; omega, ?_, ?_⟩
      · rw [isSubspaceSunflower_iff]
        intro a b hab; exact absurd (by ext; have := a.2; have := b.2; omega) hab
      · rw [natCard_submodule_real, finrank_bot, Nat.cast_zero, zpow_zero]
        exact one_le_zpow₀ (one_lt_card_field_real F).le (by omega)
    · have hr2 : 2 ≤ r := by omega
      have hnot_C0K : ¬ C₀ ≤ K m := by
        intro hC0K
        have hK_not_S₀ : K m ∉ S₀ := by
          intro hmem
          obtain ⟨j, hj, heq⟩ := List.getElem_of_mem ((Finset.mem_toList).mpr hmem)
          have hKm : K m = L₁[m.1]'hm_hi := by dsimp [K]; rw [hker_eq_L1 m.1 hm_hi]
          have hj_L1 : j < L₁.length := hj.trans_le (List.IsPrefix.length_le hpfx)
          have hKj : L₀[j]'hj = L₁[j]'hj_L1 := hpfx.getElem hj
          have heq' : L₁[m.1]'hm_hi = L₁[j]'hj_L1 := hKm.symm.trans (heq.symm.trans hKj)
          have hmj : m.1 = j := (hs1_nd.getElem_inj_iff).mp heq'
          have hj_r : j < r := hj.trans_eq hL₀_len
          omega
        obtain ⟨K', hK'_mem, hK'_ne⟩ := exists_distinct_subspaces_finrank_inf_ne_of_sunflower
          hS₀_sub hC₀_card hC₀_pair hS₀_card
          (mem_kernelSet_iff.mpr ⟨(e m).1, (e m).2, rfl⟩) hK_not_S₀
        obtain ⟨K'', hK''_mem, hK''_ne⟩ := Finset.exists_mem_ne (by omega : 1 < S₀.card) K'
        have hCK' : C₀ ≤ K' ⊓ K m :=
          le_inf ((hC₀_pair K' hK'_mem K'' hK''_mem hK''_ne.symm) ▸ inf_le_left) hC0K
        have hK'_dim : Module.finrank F ↥(K' ⊓ K m) = D - 2 := by
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ((Finset.mem_toList).mpr hK'_mem)
          rw [← hKa_eq ⟨a, ha.trans_eq hL₀_len⟩]; exact hVa_dim ⟨a, ha.trans_eq hL₀_len⟩
        exact absurd (Submodule.eq_of_le_of_finrank_eq hCK' (hC₀_dim.trans hK'_dim.symm)).symm
          hK'_ne
      have hV_inj : Function.Injective (fun a : Fin r ↦ V (idx a)) := by
        intro a b hab
        by_contra hne_ab
        have ha0 : a.1 < L₀.length := a.2.trans_eq hL₀_len.symm
        have hb0 : b.1 < L₀.length := b.2.trans_eq hL₀_len.symm
        have hVa_ne : L₀[a.1]'ha0 ≠ L₀[b.1]'hb0 := fun heq ↦
          hne_ab (Fin.ext ((hL₀_nd.getElem_inj_iff).mp heq))
        have haS : L₀[a.1]'ha0 ∈ S₀ := (Finset.mem_toList).mp (List.getElem_mem _)
        have hbS : L₀[b.1]'hb0 ∈ S₀ := (Finset.mem_toList).mp (List.getElem_mem _)
        have hab' : L₀[a.1]'ha0 ⊓ K m = L₀[b.1]'hb0 ⊓ K m := by
          simpa only [V, hKa_eq] using hab
        exact absurd hab' (inf_eq_of_codimTwo_sunflower_intersection
          (by rw [← hKa_eq a]; exact hVa_dim a)
          (hC₀_pair _ haS _ hbS hVa_ne) hC₀_dim hnot_C0K)
      refine ⟨idx, C₀ ⊓ K m, hV_inj, ?_, ?_⟩
      · rw [isSubspaceSunflower_iff]
        intro a b hab
        have ha0 : a.1 < L₀.length := a.2.trans_eq hL₀_len.symm
        have hb0 : b.1 < L₀.length := b.2.trans_eq hL₀_len.symm
        have hVa_ne : L₀[a.1]'ha0 ≠ L₀[b.1]'hb0 := fun heq ↦
          hab (Fin.ext ((hL₀_nd.getElem_inj_iff).mp heq))
        have haS : L₀[a.1]'ha0 ∈ S₀ := (Finset.mem_toList).mp (List.getElem_mem _)
        have hbS : L₀[b.1]'hb0 ∈ S₀ := (Finset.mem_toList).mp (List.getElem_mem _)
        change (K ⟨(idx a).1, (idx a).2.trans m.2⟩ ⊓ K m) ⊓
            (K ⟨(idx b).1, (idx b).2.trans m.2⟩ ⊓ K m) = C₀ ⊓ K m
        rw [hKa_eq a, hKa_eq b]
        calc (L₀[a.1]'ha0 ⊓ K m) ⊓ (L₀[b.1]'hb0 ⊓ K m)
            = (L₀[a.1]'ha0 ⊓ L₀[b.1]'hb0) ⊓ K m := by ac_rfl
          _ = C₀ ⊓ K m := by rw [hC₀_pair _ haS _ hbS hVa_ne]
      · have hcore_lt : C₀ ⊓ K m < C₀ :=
          lt_of_le_of_ne inf_le_left fun heq ↦ hnot_C0K (heq ▸ inf_le_right)
        have hcore_fin : Module.finrank F ↥(C₀ ⊓ K m) ≤ D - 3 := by
          have := Submodule.finrank_lt_finrank_of_lt hcore_lt
          rw [hC₀_dim] at this; omega
        rw [natCard_submodule_real]
        exact zpow_le_zpow_right₀ (one_lt_card_field_real F).le (by omega)
  · intro m hm
    let K : Fin cF.card → Submodule F (Polynomial.degreeLT F (D + 2)) :=
      fun i ↦ circulantKernel F D 2 (e i).1
    have hK_dim : ∀ i, Module.finrank F ↥(K i) = D := fun i ↦
      finrank_circulantKernel F (hne _ (e i).2) (hdeg _ (e i).2)
    obtain ⟨i₀, hi₀_ne⟩ := hker_sub_stage1 m hm
    have hi₀_lt : i₀.1 < m.1 := lt_of_lt_of_le i₀.2 hm
    have hinf_ge := finrank_inf_ge_of_codim_two (K ⟨i₀.1, hi₀_lt.trans m.2⟩) (K m)
      (hK_dim _) (hK_dim _) (finrank_degreeLT F _)
    have hinf_ge1 : D - 1 ≤ Module.finrank F ↥(K ⟨i₀.1, hi₀_lt.trans m.2⟩ ⊓ K m) := by
      have : Module.finrank F ↥(K ⟨i₀.1, hi₀_lt.trans m.2⟩ ⊓ K m) ≠ D - 2 := hi₀_ne
      omega
    have hsub_i0 : ((K ⟨i₀.1, hi₀_lt.trans m.2⟩ ⊓ K m : Submodule F _) :
        Set (Polynomial.degreeLT F (D + 2))) ⊆
        ((K m : Set (Polynomial.degreeLT F (D + 2))) ∩
          ⋃ (i : Fin cF.card) (_ : i.1 < m.1), (K i : Set (Polynomial.degreeLT F (D + 2)))) := by
      intro x ⟨hx0, hxm⟩
      exact ⟨hxm, Set.mem_iUnion.mpr ⟨⟨i₀.1, hi₀_lt.trans m.2⟩, Set.mem_iUnion.mpr ⟨hi₀_lt, hx0⟩⟩⟩
    have hcard_le := Set.ncard_le_ncard hsub_i0 (Set.toFinite _)
    have hpow_le : (q : ℝ) ^ (D - 1) ≤
        ((K ⟨i₀.1, hi₀_lt.trans m.2⟩ ⊓ K m : Submodule F _) :
          Set (Polynomial.degreeLT F (D + 2))).ncard := by
      rw [ncard_submodule_eq_pow, zpow_natCast]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hinf_ge1
    exact hpow_le.trans (by exact_mod_cast hcard_le)

end ChowRimanicOrdering

end Papers.arxiv_2608_18818
