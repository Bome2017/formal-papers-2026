module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16040.Extremal
public import PaperLib.Combinatorics.SetFamily.DedekindNumber
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Partition Function Asymptotics and Gibbs Concentration

This module formalizes Section 4, the general-$B$ asymptotic bounds of
Section 5.3, and the proof of Theorem `\ref{thm:main}` and Corollary
`\ref{cor:gibbs}` of El'mira Yu. Kalimulina, *A gap theorem for non-trivial maximal intersecting
families and an exact weighted asymptotic* (`arXiv:2607.16040`).

## Main declarations

- **Kernel-bearing inclusion--exclusion**: `Z_cap_B_eq_sum`, `Z_cap_eq_sum`, `Z_cap_one_eq`,
  `Z_cap_two_eq`, `Z_cap_three_eq`, `Z_cap_four_eq`, `Z_cap_five_eq`, `Z_cap_B_le_mul_pow`,
  `Z_cap_B_ge_bonferroni`, `Z_cap_B_ge_pred_mul`, `Z_cap_ge_pred_mul`,
  `tendsto_Z_cap_B_div_mul_pow`, `isEquivalent_Z_cap`.
- **Kernel-free MLS count**: `card_mlsFinset_le_dedekindNumber`, `card_mlsFinset_eq_lambda_add`,
  `lambda_le_dedekindNumber`, `one_le_lambda`,
  `eventually_logb_lambda_le_one_add_mul_choose_half`, `isBigO_logb_lambda_two_pow_div_sqrt`,
  `isLittleO_logb_lambda_two_pow_sub_two`, `isLittleO_logb_lambda_two_pow_sub_one`.
- **MLS reduction and sector bounds**: `Lambda_B_le_M_star_B_of_isKernelFree`,
  `R_B_le_lambda_mul_pow`, `R_le_lambda_mul_pow`,
  `sectorWeight_B`, `sectorWeight`, `sectorWeight_B_le`, `sectorWeight_le`, `sectorWeight_B_ge`,
  `sectorWeight_ge`, `Lambda_B_inter_oneFlipStar_eq`, `Lambda_inter_oneFlipStar_eq`, `R_B_top`,
  `R_B_nonTop`, `R_B_eq_top_add_nonTop`, `R_B_top_le_sum_sectorWeight_B`,
  `R_B_top_ge_sum_sectorWeight_B_sub`, `R_B_ge_sum_sectorWeight_B_sub`,
  `tendsto_R_B_top_div_mul_pow`, `eventually_R_ge`.
- **Main partition asymptotics and Gibbs concentration**: `R_div_Z_cap_le`,
  `eventually_R_div_Z_cap_ge`, `isEquivalent_W`, `tendsto_logb_Z_cap_div_R_div_two_pow`,
  `tendsto_logb_gibbsProb_kernelFree_div_two_pow`, `tendsto_sum_gibbsProb_kernelBearing`.

## Source correspondence

- Section 4.1: `Z_cap_B_eq_sum`, `Z_cap_eq_sum`,
  `Z_cap_B_le_mul_pow`, `Z_cap_B_ge_bonferroni`, `Z_cap_B_ge_pred_mul`, `Z_cap_ge_pred_mul`,
  `tendsto_Z_cap_B_div_mul_pow`, `isEquivalent_Z_cap`.
- Section 4.2: `card_mlsFinset_le_dedekindNumber`,
  `card_mlsFinset_eq_lambda_add`, `lambda_le_dedekindNumber`, `one_le_lambda`,
  `eventually_logb_lambda_le_one_add_mul_choose_half`, `isBigO_logb_lambda_two_pow_div_sqrt`,
  `isLittleO_logb_lambda_two_pow_sub_two`, `isLittleO_logb_lambda_two_pow_sub_one`.
- Section 4.3:
  `R_B_le_lambda_mul_pow`, `R_le_lambda_mul_pow`, `sectorWeight_B`, `sectorWeight`,
  `sectorWeight_B_le`, `sectorWeight_le`, `sectorWeight_B_ge`, `sectorWeight_ge`,
  `Lambda_B_inter_oneFlipStar_eq`, `R_B_top`, `R_B_nonTop`, `R_B_eq_top_add_nonTop`,
  `R_B_top_le_sum_sectorWeight_B`, `R_B_top_ge_sum_sectorWeight_B_sub`,
  `R_B_ge_sum_sectorWeight_B_sub`, `tendsto_R_B_top_div_mul_pow`, `eventually_R_ge`.
- Sections 1.3 and 4.3: `R_div_Z_cap_le`, `eventually_R_div_Z_cap_ge`,
  `isEquivalent_W`, `tendsto_logb_Z_cap_div_R_div_two_pow`,
  `tendsto_logb_gibbsProb_kernelFree_div_two_pow`, `tendsto_sum_gibbsProb_kernelBearing`.
- Appendix B: `Z_cap_one_eq`, `Z_cap_two_eq`, `Z_cap_three_eq`,
  `Z_cap_four_eq`, `Z_cap_five_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset Asymptotics Topology

/-! ### 1. Kernel-Bearing Inclusion--Exclusion and Asymptotics -/

section KernelContribution

private lemma sum_pow_sub_card_powerset {α : Type*} (U : Finset α) (B : ℕ) :
    ∑ T ∈ U.powerset, B ^ (#U - #T) = (B + 1) ^ #U := by
  classical
  have hprod : ∏ _x ∈ U, (1 + B) = ∑ T ∈ U.powerset,
      (∏ _x ∈ T, (1 : ℕ)) * (∏ _x ∈ U \ T, B) :=
    Finset.prod_add (s := U) (fun _ ↦ (1 : ℕ)) (fun _ ↦ B)
  rw [Finset.prod_const, add_comm 1 B] at hprod
  rw [hprod]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.prod_const, one_pow, one_mul, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]

private lemma Lambda_B_filter_subset {n B : ℕ} (J : Finset (Fin n)) :
    Lambda_B n B (Finset.univ.filter (J ⊆ ·)) = (B + 1) ^ (n - #J) := by
  rw [Lambda_B_def]
  have hbij : ∑ S ∈ Finset.univ.filter (J ⊆ ·), B ^ (n - #S) =
      ∑ T ∈ Jᶜ.powerset, B ^ (#(Jᶜ) - #T) := by
    refine Finset.sum_bij (fun S _ ↦ S \ J) ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, hEq]
    · intro T hT
      refine ⟨J ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have hTc := Finset.mem_powerset.mp hT
      exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_left hnx,
        fun hxT ↦ ⟨Or.inr hxT, Finset.mem_compl.mp (hTc hxT)⟩⟩
    · intro S hS
      have hJS : J ⊆ S := (Finset.mem_filter.mp hS).2
      have hJn : #J ≤ #S := Finset.card_le_card hJS
      have hSn : #S ≤ n := by simpa using S.card_le_univ
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_sdiff_of_subset hJS]
      congr 1; omega
  rw [hbij, sum_pow_sub_card_powerset, Finset.card_compl, Fintype.card_fin]

private lemma Lambda_B_star {n B : ℕ} (a : Fin n) :
    Lambda_B n B (Star n a) = (B + 1) ^ (n - 1) := by
  have hEq : Star n a = Finset.univ.filter ({a} ⊆ ·) := by
    ext S; simp [mem_star_iff, Finset.singleton_subset_iff]
  rw [hEq, Lambda_B_filter_subset, Finset.card_singleton]

private lemma Lambda_B_inter_star {n B : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Lambda_B n B (Star n a ∩ Star n b) = (B + 1) ^ (n - 2) := by
  have hEq : Star n a ∩ Star n b = Finset.univ.filter ({a, b} ⊆ ·) := by
    ext S; simp [mem_star_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [hEq, Lambda_B_filter_subset, Finset.card_pair hab]

private lemma int_indicator_nonempty_eq_sum {n : ℕ} (K : Finset (Fin n)) :
    (if K.Nonempty then (1 : ℤ) else 0) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (#J + 1) * (if J ⊆ K then 1 else 0) := by
  classical
  have hsum : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ #J * (if J ⊆ K then 1 else 0) = if K = ∅ then 1 else 0 := by
    have hfilt : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ #J * (if J ⊆ K then 1 else 0) = ∑ J ∈ K.powerset, (-1 : ℤ) ^ #J := by
      simp_rw [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
      congr 1; ext J; simp
    rw [hfilt]
    have hprod := Finset.prod_add (s := K) (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ))
    have hlhs : ∏ _x ∈ K, ((-1 : ℤ) + 1) = if K = ∅ then 1 else 0 := by
      rw [neg_add_cancel, Finset.prod_const]
      by_cases hK : K = ∅ <;> simp [hK, Finset.card_eq_zero]
    have hrhs : ∑ J ∈ K.powerset, (∏ _x ∈ J, (-1 : ℤ)) * (∏ _x ∈ K \ J, (1 : ℤ)) =
        ∑ J ∈ K.powerset, (-1 : ℤ) ^ #J :=
      Finset.sum_congr rfl fun J _ ↦ by rw [Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    rw [← hrhs, ← hprod, hlhs]
  have hsplit : (Finset.univ : Finset (Fin n)).powerset =
      insert ∅ ((Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty) := by
    ext J; simp [Finset.nonempty_iff_ne_empty]; tauto
  rw [hsplit, Finset.sum_insert (by simp)] at hsum
  simp only [Finset.card_empty, pow_zero, Finset.empty_subset, ↓reduceIte, mul_one] at hsum
  have hneg : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (#J + 1) * (if J ⊆ K then 1 else 0) =
      -(∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ #J * (if J ⊆ K then 1 else 0)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [pow_succ', neg_one_mul, neg_mul]
  rw [hneg]
  by_cases hK : K = ∅
  · subst hK; simp at hsum ⊢
  · simp [hK, Finset.nonempty_iff_ne_empty.mpr hK] at hsum ⊢; linarith

/-- Exact inclusion--exclusion formula for the $B$-parameter kernel-bearing contribution
$Z_\cap^{(B)}(n)$. -/
theorem Z_cap_B_eq_sum {n B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (Z_cap_B n B : ℤ) =
      ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (j + 1) * (n.choose j : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - j)) := by
  classical
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hZ : (Z_cap_B (m + 1) B : ℤ) = ∑ ℱ ∈ intFam (m + 1),
        (if (ker (m + 1) ℱ).Nonempty then (1 : ℤ) else 0) *
          (∏ S ∈ ℱ, (w_B (m + 1) B S : ℤ)) := by
      rw [Z_cap_B_def, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
      by_cases hkb : IsKernelBearing (m + 1) ℱ
      · simp [hkb, (isKernelBearing_def _ _).mp hkb, Nat.cast_prod]
      · simp [hkb, show ¬(ker (m + 1) ℱ).Nonempty by simpa [isKernelBearing_def] using hkb]
    let P : Finset (Finset (Fin (m + 1))) :=
      (Finset.univ : Finset (Fin (m + 1))).powerset.filter Finset.Nonempty
    have h1 : (Z_cap_B (m + 1) B : ℤ) = ∑ ℱ ∈ intFam (m + 1), ∑ J ∈ P,
        (-1 : ℤ) ^ (#J + 1) * (if J ⊆ ker (m + 1) ℱ then 1 else 0) *
          (∏ S ∈ ℱ, (w_B (m + 1) B S : ℤ)) := by
      rw [hZ]; refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
      rw [int_indicator_nonempty_eq_sum (ker (m + 1) ℱ), Finset.sum_mul]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ J ∈ P, (∑ ℱ ∈ intFam (m + 1),
        (-1 : ℤ) ^ (#J + 1) * (if J ⊆ ker (m + 1) ℱ then 1 else 0) *
          (∏ S ∈ ℱ, (w_B (m + 1) B S : ℤ))) =
        (-1 : ℤ) ^ (#J + 1) * (B : ℤ) ^ ((B + 1) ^ (m + 1 - #J)) := fun J hJ ↦ by
      obtain ⟨i, hiJ⟩ := (Finset.mem_filter.mp hJ).2
      let upJ : Finset (Finset (Fin (m + 1))) := Finset.univ.filter (J ⊆ ·)
      have hpow_sub : upJ.powerset ⊆ intFam (m + 1) := fun ℱ hℱ ↦ by
        have hsub := Finset.mem_powerset.mp hℱ
        exact mem_intFam_iff.mpr
          ⟨fun hE ↦ Finset.notMem_empty i ((Finset.mem_filter.mp (hsub hE)).2 hiJ),
           fun S hS T hT hdisj ↦ Finset.disjoint_left.mp hdisj
             ((Finset.mem_filter.mp (hsub hS)).2 hiJ) ((Finset.mem_filter.mp (hsub hT)).2 hiJ)⟩
      have hker_iff : ∀ ℱ ∈ intFam (m + 1), (J ⊆ ker (m + 1) ℱ ↔ ℱ ∈ upJ.powerset) :=
        fun ℱ _ ↦ by
          simp only [upJ, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun hJK S hS i hiJ ↦ mem_ker_iff.mp (hJK hiJ) S hS,
            fun hFS i hiJ ↦ mem_ker_iff.mpr fun S hS ↦ hFS hS hiJ⟩
      have hmul : ∑ ℱ ∈ intFam (m + 1),
          (-1 : ℤ) ^ (#J + 1) * (if J ⊆ ker (m + 1) ℱ then 1 else 0) *
            (∏ S ∈ ℱ, (w_B (m + 1) B S : ℤ)) =
          (-1 : ℤ) ^ (#J + 1) * ∑ ℱ ∈ upJ.powerset, (∏ S ∈ ℱ, (w_B (m + 1) B S : ℤ)) := by
        have hsum_eq : ∑ ℱ ∈ intFam (m + 1),
            (if J ⊆ ker (m + 1) ℱ then 1 else 0) * (∏ S ∈ ℱ, (w_B (m + 1) B S : ℤ)) =
            ∑ ℱ ∈ upJ.powerset, (∏ S ∈ ℱ, (w_B (m + 1) B S : ℤ)) := by
          simp_rw [ite_mul, one_mul, zero_mul]; rw [← Finset.sum_filter]
          congr 1; ext ℱ; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hℱ, hJℱ⟩ ↦ (hker_iff ℱ hℱ).mp hJℱ,
            fun hℱ ↦ ⟨hpow_sub hℱ, (hker_iff ℱ (hpow_sub hℱ)).mpr hℱ⟩⟩
        rw [← hsum_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℱ _ ↦ by ring
      rw [hmul]
      congr 1
      have hnat := sum_powerset_prod_w_B_eq_pow_Lambda_B hB upJ
      rw [Lambda_B_filter_subset J] at hnat
      simpa [Nat.cast_sum, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℤ) hnat
    rw [Finset.sum_congr rfl hinner]
    have hmaps : ∀ J ∈ P, #J ∈ Finset.Icc 1 (m + 1) := fun J hJ ↦
      Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hJ).2,
        by simpa using J.card_le_univ⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt : P.filter (fun J ↦ #J = j) = Finset.univ.powersetCard j := by
      ext J; simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_powersetCard]
      exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨Finset.card_pos.mp (by omega), hc⟩⟩
    rw [hfilt]
    have hconst : ∑ _J ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard j,
        (-1 : ℤ) ^ (j + 1) * (B : ℤ) ^ ((B + 1) ^ (m + 1 - j)) =
        ∑ J ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard j,
          (-1 : ℤ) ^ (#J + 1) * (B : ℤ) ^ ((B + 1) ^ (m + 1 - #J)) :=
      Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2]
    rw [← hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring

/-- Exact inclusion--exclusion formula for the kernel-bearing contribution $Z_\cap(n)$. -/
theorem Z_cap_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    (Z_cap n : ℤ) =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (j + 1) * (n.choose j : ℤ) * (2 : ℤ) ^ (3 ^ (n - j)) := by
  simpa [Z_cap_def] using Z_cap_B_eq_sum (B := 2) hn (by decide)

/-- Exact value $Z_\cap(1) = 2$. -/
theorem Z_cap_one_eq : Z_cap 1 = 2 := by
  exact_mod_cast (by rw [Z_cap_eq_sum (by decide)]; decide : (Z_cap 1 : ℤ) = 2)

/-- Exact value $Z_\cap(2) = 14$. -/
theorem Z_cap_two_eq : Z_cap 2 = 14 := by
  exact_mod_cast (by rw [Z_cap_eq_sum (by decide)]; decide : (Z_cap 2 : ℤ) = 14)

/-- Exact value $Z_\cap(3) = 1514$. -/
theorem Z_cap_three_eq : Z_cap 3 = 1514 := by
  exact_mod_cast (by rw [Z_cap_eq_sum (by decide)]; decide : (Z_cap 3 : ℤ) = 1514)

/-- Exact value $Z_\cap(4) = 536\,867\,870$. -/
theorem Z_cap_four_eq : Z_cap 4 = 536867870 := by
  exact_mod_cast (by rw [Z_cap_eq_sum (by decide)]; decide : (Z_cap 4 : ℤ) = 536867870)

/-- Exact value $Z_\cap(5) = 12\,089\,258\,196\,146\,290\,404\,889\,562$. -/
theorem Z_cap_five_eq : Z_cap 5 = 12089258196146290404889562 := by
  exact_mod_cast (by
    rw [Z_cap_eq_sum (by decide)]; decide : (Z_cap 5 : ℤ) = 12089258196146290404889562)

private lemma sum_biUnion_le_sum {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (P : ι → Finset β) (g : β → ℕ) :
    ∑ x ∈ s.biUnion P, g x ≤ ∑ i ∈ s, ∑ x ∈ P i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hsplit : ∑ x ∈ P a ∪ s.biUnion P, g x ≤
        ∑ x ∈ P a, g x + ∑ x ∈ s.biUnion P, g x := by
      have hdisj : P a ∪ s.biUnion P = P a ∪ (s.biUnion P \ P a) :=
        (Finset.union_sdiff_self_eq_union).symm
      rw [hdisj, Finset.sum_union disjoint_sdiff_self_right]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
    exact hsplit.trans (Nat.add_le_add_left ih _)

private lemma int_sub_choose_two_le_one (k : ℕ) : (k : ℤ) - (k.choose 2 : ℤ) ≤ 1 := by
  have hnat : k ≤ 1 + k.choose 2 := by
    rcases k with _ | _ | j
    · simp
    · simp
    · let r := j + 2
      have h2 : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
      have hmul : 2 * r ≤ 2 + r * (r - 1) := by
        have hr : 2 ≤ r := by omega
        have : r = (r - 1) + 1 := by omega
        nlinarith
      change r ≤ 1 + r.choose 2; omega
  omega

private lemma card_filter_lt_pairs_eq_choose_two {n : ℕ} (Q : Fin n → Prop) [DecidablePred Q] :
    #((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ Q p.1 ∧ Q p.2) =
      (#(Finset.univ.filter Q)).choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, h1, h2⟩
    refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, Finset.card_pair hlt.ne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  · intro p hp q hq hEq
    have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
    have hltq : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self p.1 {p.2}
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
    have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := hEq.symm ▸ Finset.mem_insert_self q.1 {q.2}
    have h4 : q.2 ∈ ({p.1, p.2} : Finset (Fin n)) :=
      hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
    ext <;> omega
  · intro T hT
    have hTS := Finset.mem_powersetCard.mp hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTS.2
    have ha : Q a := (Finset.mem_filter.mp (hTS.1 (Finset.mem_insert_self a {b}))).2
    have hb : Q b :=
      (Finset.mem_filter.mp (hTS.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ha, hb⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hb, ha⟩, Finset.pair_comm b a⟩

private lemma card_lt_pairs_eq_choose_two (n : ℕ) :
    #((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2) = n.choose 2 := by
  simpa using card_filter_lt_pairs_eq_choose_two (n := n) (fun _ ↦ True)

private lemma sum_biUnion_ge_bonferroni {n : ℕ} {β : Type*} [DecidableEq β]
    (P : Fin n → Finset β) (g : β → ℕ) :
    (∑ i : Fin n, ∑ x ∈ P i, (g x : ℤ)) -
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ∑ x ∈ P p.1 ∩ P p.2, (g x : ℤ) ≤
      ∑ x ∈ Finset.univ.biUnion P, (g x : ℤ) := by
  classical
  let U : Finset β := Finset.univ.biUnion P
  let S : β → Finset (Fin n) := fun x ↦ Finset.univ.filter fun i ↦ x ∈ P i
  let pairs : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  have h1 : ∑ i : Fin n, ∑ x ∈ P i, (g x : ℤ) = ∑ x ∈ U, (#(S x) : ℤ) * (g x : ℤ) := by
    have hsplit : ∀ i : Fin n, ∑ x ∈ P i, (g x : ℤ) =
        ∑ x ∈ U, (if x ∈ P i then (g x : ℤ) else 0) := fun i ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ ⟨⟨i, hx⟩, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ p ∈ pairs, ∑ x ∈ P p.1 ∩ P p.2, (g x : ℤ) =
      ∑ x ∈ U, ((#(S x)).choose 2 : ℤ) * (g x : ℤ) := by
    have hsplit : ∀ p ∈ pairs, ∑ x ∈ P p.1 ∩ P p.2, (g x : ℤ) =
        ∑ x ∈ U, (if x ∈ P p.1 ∧ x ∈ P p.2 then (g x : ℤ) else 0) := fun p _ ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp only [U, Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨⟨p.1, hx1⟩, hx1, hx2⟩, fun ⟨_, hx1, hx2⟩ ↦ ⟨hx1, hx2⟩⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hfilt_eq : pairs.filter (fun p ↦ x ∈ P p.1 ∧ x ∈ P p.2) =
        (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p ↦ p.1 < p.2 ∧ x ∈ P p.1 ∧ x ∈ P p.2) := by ext p; simp [pairs]
    rw [hfilt_eq, card_filter_lt_pairs_eq_choose_two (fun i ↦ x ∈ P i)]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hmul : ((#(S x) : ℤ) - ((#(S x)).choose 2 : ℤ)) * (g x : ℤ) ≤ 1 * (g x : ℤ) :=
    mul_le_mul_of_nonneg_right (int_sub_choose_two_le_one #(S x)) (Int.natCast_nonneg _)
  linarith

private lemma filter_isKernelBearing_eq_biUnion_powerset_star (n : ℕ) :
    (intFam n).filter (IsKernelBearing n) =
      Finset.univ.biUnion (fun i : Fin n ↦ (Star n i).powerset) := by
  ext ℱ
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_powerset,
    true_and]
  constructor
  · rintro ⟨hℱ, i, hi⟩
    refine ⟨i, fun S hS ↦ mem_star_iff.mpr (mem_ker_iff.mp hi S hS)⟩
  · rintro ⟨i, hsub⟩
    refine ⟨mem_intFam_of_subset (star_mem_intFam n i) hsub, ?_⟩
    exact isKernelBearing_iff.mpr ⟨i, fun S hS ↦ mem_star_iff.mp (hsub hS)⟩

/-- Non-asymptotic upper bound $Z_\cap^{(B)}(n) \le n B^{(B + 1)^{n - 1}}$ for $1 \le n$ and
$2 \le B$. -/
theorem Z_cap_B_le_mul_pow {n B : ℕ} (hn : 1 ≤ n) (hB : 2 ≤ B) :
    Z_cap_B n B ≤ n * B ^ ((B + 1) ^ (n - 1)) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    rw [Z_cap_B_def, filter_isKernelBearing_eq_biUnion_powerset_star (m + 1)]
    have hle := sum_biUnion_le_sum (Finset.univ : Finset (Fin (m + 1)))
      (fun i ↦ (Star (m + 1) i).powerset) (fun ℱ ↦ ∏ S ∈ ℱ, w_B (m + 1) B S)
    have hterm : ∀ i : Fin (m + 1),
        ∑ ℱ ∈ (Star (m + 1) i).powerset, ∏ S ∈ ℱ, w_B (m + 1) B S =
          B ^ ((B + 1) ^ (m + 1 - 1)) := fun i ↦ by
      rw [sum_powerset_prod_w_B_eq_pow_Lambda_B (by omega), Lambda_B_star i]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    exact hle

/-- Bonferroni lower bound on $Z_\cap^{(B)}(n)$ for $2 \le n$ and $2 \le B$. -/
theorem Z_cap_B_ge_bonferroni {n B : ℕ} (hn : 2 ≤ n) (hB : 2 ≤ B) :
    (n : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 1)) -
        (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2)) ≤
      (Z_cap_B n B : ℤ) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    cases m with
    | zero => exact absurd hn (by decide)
    | succ k =>
      let n := k + 2
      change (n : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 1)) -
          (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2)) ≤ (Z_cap_B n B : ℤ)
      rw [Z_cap_B_def, filter_isKernelBearing_eq_biUnion_powerset_star n]
      have hbonf := sum_biUnion_ge_bonferroni (n := n) (fun i ↦ (Star n i).powerset)
        (fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)
      have hsum1 : ∑ i : Fin n, ∑ ℱ ∈ (Star n i).powerset, ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) =
          (n : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 1)) := by
        have hterm : ∀ i : Fin n, ∑ ℱ ∈ (Star n i).powerset,
            ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) = (B : ℤ) ^ ((B + 1) ^ (n - 1)) := fun i ↦ by
          have hnat := sum_powerset_prod_w_B_eq_pow_Lambda_B (by omega : 1 ≤ B) (Star n i)
          rw [Lambda_B_star i] at hnat
          simpa [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℤ) hnat
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum2 : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ∑ ℱ ∈ (Star n p.1).powerset ∩ (Star n p.2).powerset, ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) =
          (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2)) := by
        have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
            ∑ ℱ ∈ (Star n p.1).powerset ∩ (Star n p.2).powerset,
              ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) = (B : ℤ) ^ ((B + 1) ^ (n - 2)) := fun p hp ↦ by
          have hinter : (Star n p.1).powerset ∩ (Star n p.2).powerset =
              (Star n p.1 ∩ Star n p.2).powerset := by ext ℱ; simp [Finset.subset_inter_iff]
          rw [hinter]
          have hnat := sum_powerset_prod_w_B_eq_pow_Lambda_B (by omega : 1 ≤ B)
            (Star n p.1 ∩ Star n p.2)
          rw [Lambda_B_inter_star (Finset.mem_filter.mp hp).2.ne] at hnat
          simpa [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℤ) hnat
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_lt_pairs_eq_choose_two n,
          nsmul_eq_mul]
      rw [hsum1, hsum2] at hbonf
      simpa [Nat.cast_sum] using hbonf

private lemma two_mul_three_pow_ge (k : ℕ) : k + 2 ≤ 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [pow_succ']; omega

private lemma choose_two_le_pow_mul_pow {n B : ℕ} (hn : 2 ≤ n) (hB : 2 ≤ B) :
    n.choose 2 ≤ B ^ (B * (B + 1) ^ (n - 2)) := by
  have h1 : n.choose 2 ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have h2 : n ≤ 2 * 3 ^ (n - 2) := by have := two_mul_three_pow_ge (n - 2); omega
  have h3 : 2 * 3 ^ (n - 2) ≤ B * (B + 1) ^ (n - 2) :=
    Nat.mul_le_mul hB (Nat.pow_le_pow_left (by omega) _)
  exact h1.trans ((Nat.pow_le_pow_right (by decide) (h2.trans h3)).trans (Nat.pow_le_pow_left hB _))

/-- Explicit Bonferroni lower bound $(n - 1) B^{(B + 1)^{n - 1}} \le Z_\cap^{(B)}(n)$ for
$2 \le n$ and $2 \le B$. -/
theorem Z_cap_B_ge_pred_mul {n B : ℕ} (hn : 2 ≤ n) (hB : 2 ≤ B) :
    (n - 1) * B ^ ((B + 1) ^ (n - 1)) ≤ Z_cap_B n B := by
  have hbonf := Z_cap_B_ge_bonferroni hn hB
  have hpow_split : (B + 1) ^ (n - 1) = (B + 1) ^ (n - 2) + B * (B + 1) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ', add_mul, one_mul, add_comm]
  have hchoose_z : (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2)) ≤
      (B : ℤ) ^ ((B + 1) ^ (n - 1)) := by
    exact_mod_cast (by
      rw [hpow_split, pow_add, mul_comm (B ^ ((B + 1) ^ (n - 2))) _]
      exact Nat.mul_le_mul_right _ (choose_two_le_pow_mul_pow hn hB))
  have hsplit_z : ((n - 1 : ℕ) : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 1)) =
      (n : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 1)) - (B : ℤ) ^ ((B + 1) ^ (n - 1)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hle_z : (((n - 1) * B ^ ((B + 1) ^ (n - 1)) : ℕ) : ℤ) ≤ (Z_cap_B n B : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hsplit_z]; linarith
  exact Int.ofNat_le.mp hle_z

/-- Bonferroni lower bound $(n - 1) 2^{3^{n - 1}} \le Z_\cap(n)$ for $2 \le n$. -/
theorem Z_cap_ge_pred_mul {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) * 2 ^ (3 ^ (n - 1)) ≤ Z_cap n := by
  simpa [Z_cap_def] using Z_cap_B_ge_pred_mul (B := 2) hn (by decide)

/-- Asymptotic limit $Z_\cap^{(B)}(n) / \bigl(n B^{(B + 1)^{n - 1}}\bigr) \to 1$ for $2 \le B$. -/
theorem tendsto_Z_cap_B_div_mul_pow {B : ℕ} (hB : 2 ≤ B) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Z_cap_B n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 1))))
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hden_pos : (0 : ℝ) < (n : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 1)) := by positivity
    have hlow : ((n - 1 : ℕ) : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 1)) ≤ (Z_cap_B n B : ℝ) := by
      exact_mod_cast Z_cap_B_ge_pred_mul hn hB
    have hmul : (1 - 1 / (n : ℝ)) * ((n : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 1))) =
        ((n - 1 : ℕ) : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 1)) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
    rw [le_div_iff₀ hden_pos, hmul]; exact hlow
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hden_pos : (0 : ℝ) < (n : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 1)) := by positivity
    exact (div_le_one hden_pos).mpr (by exact_mod_cast Z_cap_B_le_mul_pow hn hB)

/-- Asymptotic equivalence $Z_\cap(n) \sim n \cdot 2^{3^{n - 1}}$ as $n \to \infty$. -/
theorem isEquivalent_Z_cap :
    (fun n : ℕ ↦ (Z_cap n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  convert tendsto_Z_cap_B_div_mul_pow (B := 2) (by decide) using 1
  ext n; simp [Z_cap_def]

end KernelContribution

/-! ### 2. Kernel-Free Maximal Linked System Count -/

section KernelFreeMLSCount

/-- The number of MLS on `Fin n` is at most the $n$-th Dedekind number $D(n)$. -/
theorem card_mlsFinset_le_dedekindNumber (n : ℕ) :
    #(mlsFinset n) ≤ Finset.dedekindNumber n := by
  classical
  let toUpper : Finset (Finset (Fin n)) → UpperSet (Finset (Fin n)) := fun M ↦
    if h : IsMLS n M then ⟨(M : Set (Finset (Fin n))), h.isUpperSet⟩ else ⊥
  refine Finset.card_finset_le_dedekindNumber_of_injOn_upperSet (f := toUpper) ?_
  intro M₁ hM₁ M₂ hM₂ hEq
  have h1 : IsMLS n M₁ := mem_mlsFinset_iff.mp (Finset.mem_coe.mp hM₁)
  have h2 : IsMLS n M₂ := mem_mlsFinset_iff.mp (Finset.mem_coe.mp hM₂)
  have hset : (M₁ : Set (Finset (Fin n))) = (M₂ : Set (Finset (Fin n))) := by
    have hval := congrArg (SetLike.coe : UpperSet (Finset (Fin n)) → Set (Finset (Fin n))) hEq
    simpa [toUpper, h1, h2] using hval
  exact Finset.coe_injective hset

/-- The total number of MLS on `Fin n` equals $\lambda(n) + n$. -/
theorem card_mlsFinset_eq_lambda_add (n : ℕ) :
    #(mlsFinset n) = lambda n + n := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := mlsFinset n) (p := IsKernelFree n)
  have hkf : (mlsFinset n).filter (IsKernelFree n) = kernelFreeMLSFinset n := by
    ext M; simp [mem_kernelFreeMLSFinset_iff, mem_mlsFinset_iff]
  have hkb : (mlsFinset n).filter (fun M ↦ ¬ IsKernelFree n M) = Finset.univ.image (Star n) := by
    ext M
    simp only [Finset.mem_filter, mem_mlsFinset_iff, isKernelFree_def, not_not,
      Finset.mem_image, Finset.mem_univ, true_and]
    rw [isMLS_and_isKernelBearing_iff_exists_star]
    exact exists_congr fun i ↦ eq_comm
  rw [hkf, hkb, ← lambda_def, Finset.card_image_of_injective _ (star_injective n),
    Finset.card_univ, Fintype.card_fin] at hpart
  exact hpart.symm

/-- The number of kernel-free MLS is bounded above by the $n$-th Dedekind number. -/
theorem lambda_le_dedekindNumber (n : ℕ) :
    lambda n ≤ Finset.dedekindNumber n := by
  have h := card_mlsFinset_le_dedekindNumber n
  rw [card_mlsFinset_eq_lambda_add n] at h
  omega

/-- For $3 \le n$, there is at least one kernel-free MLS on `Fin n`. -/
theorem one_le_lambda {n : ℕ} (hn : 3 ≤ n) : 1 ≤ lambda n := by
  let a : Fin n := ⟨0, by omega⟩
  have hmem : oneFlipStar n a ∈ kernelFreeMLSFinset n :=
    mem_kernelFreeMLSFinset_iff.mpr
      ⟨isMLS_oneFlipStar (by omega) a, isKernelFree_oneFlipStar hn a⟩
  rw [lambda_def, Finset.one_le_card]
  exact ⟨oneFlipStar n a, hmem⟩

/-- Asymptotic upper bound
$\log_2 \lambda(n) \le (1 + \varepsilon) \binom{n}{\lfloor n / 2 \rfloor}$ eventually for
every $\varepsilon > 0$. -/
theorem eventually_logb_lambda_le_one_add_mul_choose_half {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      Real.logb 2 (lambda n : ℝ) ≤ (1 + ε) * (n.choose (n / 2) : ℝ) := by
  have htend := Finset.tendsto_logb_dedekindNumber_div_choose_half
  filter_upwards [htend.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)),
    Filter.eventually_ge_atTop (3 : ℕ)] with n hdiv hn
  have hN_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hlam_pos : (0 : ℝ) < (lambda n : ℝ) := Nat.cast_pos.mpr (one_le_lambda hn)
  have hle_D : (lambda n : ℝ) ≤ (Finset.dedekindNumber n : ℝ) := by
    exact_mod_cast lambda_le_dedekindNumber n
  have hlog_le : Real.logb 2 (lambda n : ℝ) ≤ Real.logb 2 (Finset.dedekindNumber n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hlam_pos hle_D
  have hD_le : Real.logb 2 (Finset.dedekindNumber n : ℝ) ≤ (1 + ε) * (n.choose (n / 2) : ℝ) :=
    (div_le_iff₀ hN_pos).mp hdiv.le
  exact hlog_le.trans hD_le

private lemma isBigO_logb_lambda_dedekindNumber :
    (fun n : ℕ ↦ Real.logb 2 (lambda n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.logb 2 (Finset.dedekindNumber n : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
  have h1lam : (1 : ℝ) ≤ (lambda n : ℝ) := by exact_mod_cast one_le_lambda hn
  have hlam_le : (lambda n : ℝ) ≤ (Finset.dedekindNumber n : ℝ) := by
    exact_mod_cast lambda_le_dedekindNumber n
  have hlog_nn : 0 ≤ Real.logb 2 (lambda n : ℝ) := Real.logb_nonneg (by norm_num) h1lam
  have hlog_le : Real.logb 2 (lambda n : ℝ) ≤ Real.logb 2 (Finset.dedekindNumber n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hlam_le
  rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (hlog_nn.trans hlog_le)]
  exact hlog_le

/-- Big-$O$ bound $\log_2 \lambda(n) = O(2^n / \sqrt{n})$ as $n \to \infty$. -/
theorem isBigO_logb_lambda_two_pow_div_sqrt :
    (fun n : ℕ ↦ Real.logb 2 (lambda n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) :=
  isBigO_logb_lambda_dedekindNumber.trans Finset.isBigO_logb_dedekindNumber_two_pow_div_sqrt

/-- Little-$o$ bound $\log_2 \lambda(n) = o(2^{n - 2})$ as $n \to \infty$. -/
theorem isLittleO_logb_lambda_two_pow_sub_two :
    (fun n : ℕ ↦ Real.logb 2 (lambda n : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ (n - 2) :=
  isBigO_logb_lambda_dedekindNumber.trans_isLittleO
    Finset.isLittleO_logb_dedekindNumber_two_pow_sub_two

/-- Little-$o$ bound $\log_2 \lambda(n) = o(2^{n - 1})$ as $n \to \infty$. -/
theorem isLittleO_logb_lambda_two_pow_sub_one :
    (fun n : ℕ ↦ Real.logb 2 (lambda n : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ (n - 1) :=
  isBigO_logb_lambda_dedekindNumber.trans_isLittleO
    Finset.isLittleO_logb_dedekindNumber_two_pow_sub_one

end KernelFreeMLSCount

/-! ### 3. MLS Reduction and One-Flip Sector Bounds -/

section MLSReductionAndSectors

/-- Extremal $B$-exponent bound (`\label{thm:generalB}` (i)): for $3 \le n$ and $2 \le B$, every
kernel-free intersecting family satisfies $\Lambda_B(\mathcal{F}) \le M_n^*(B)$. -/
theorem Lambda_B_le_M_star_B_of_isKernelFree {n B : ℕ} (hn : 3 ≤ n) (hB : 2 ≤ B)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    Lambda_B n B ℱ ≤ M_star_B n B := by
  rw [Lambda_B_eq_Lambda_Q, M_star_B_def]
  have hQ := Lambda_Q_le_of_isKernelFree hn (by omega : 2 ≤ B + 1) hℱ hkf
  simpa using hQ

/-- MLS reduction upper bound: $R_B(n) \le \lambda(n) B^{M_n^*(B)}$ for $3 \le n$ and $2 \le B$. -/
theorem R_B_le_lambda_mul_pow {n B : ℕ} (hn : 3 ≤ n) (hB : 2 ≤ B) :
    R_B n B ≤ lambda n * B ^ (M_star_B n B) := by
  classical
  have hsub : kernelFreeIntFam n ⊆ (kernelFreeMLSFinset n).biUnion Finset.powerset := by
    intro ℱ hℱ
    rw [mem_kernelFreeIntFam_iff] at hℱ
    obtain ⟨M, hM, hMkf, hFM⟩ := exists_kernelFreeMLS_superset hℱ.1 hℱ.2
    exact Finset.mem_biUnion.mpr
      ⟨M, mem_kernelFreeMLSFinset_iff.mpr ⟨hM, hMkf⟩, Finset.mem_powerset.mpr hFM⟩
  have hle1 : R_B n B ≤
      ∑ ℱ ∈ (kernelFreeMLSFinset n).biUnion Finset.powerset, ∏ S ∈ ℱ, w_B n B S := by
    rw [R_B_def]
    exact Finset.sum_le_sum_of_subset hsub
  have hle2 := sum_biUnion_le_sum (kernelFreeMLSFinset n) Finset.powerset
    (fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)
  have hle3 : ∑ M ∈ kernelFreeMLSFinset n, ∑ ℱ ∈ M.powerset, ∏ S ∈ ℱ, w_B n B S ≤
      ∑ _M ∈ kernelFreeMLSFinset n, B ^ (M_star_B n B) := by
    refine Finset.sum_le_sum fun M hM ↦ ?_
    rw [sum_powerset_prod_w_B_eq_pow_Lambda_B (by omega)]
    rw [mem_kernelFreeMLSFinset_iff] at hM
    exact Nat.pow_le_pow_right (by omega)
      (Lambda_B_le_M_star_B_of_isKernelFree hn hB hM.1.mem_intFam hM.2)
  rw [Finset.sum_const, ← lambda_def, smul_eq_mul] at hle3
  exact hle1.trans (hle2.trans hle3)

/-- MLS reduction upper bound: $R(n) \le \lambda(n) 2^{M_n^*}$ for $3 \le n$. -/
theorem R_le_lambda_mul_pow {n : ℕ} (hn : 3 ≤ n) :
    R n ≤ lambda n * 2 ^ (M_star n) := by
  simpa [R_def, M_star_def] using R_B_le_lambda_mul_pow (B := 2) hn (by decide)

/-- The $B$-parameter kernel-free weight $S_B(n, a)$ inside the one-flip star $\mathcal{F}_a^*$. -/
noncomputable def sectorWeight_B (n B : ℕ) (a : Fin n) : ℕ :=
  ∑ ℱ ∈ (oneFlipStar n a).powerset.filter (IsKernelFree n), ∏ S ∈ ℱ, w_B n B S

/-- Definitional unfolding of `sectorWeight_B`. -/
lemma sectorWeight_B_def (n B : ℕ) (a : Fin n) :
    sectorWeight_B n B a =
      ∑ ℱ ∈ (oneFlipStar n a).powerset.filter (IsKernelFree n), ∏ S ∈ ℱ, w_B n B S := rfl

/-- The kernel-free weight $S(n, a) = S_2(n, a)$ inside the one-flip star $\mathcal{F}_a^*$. -/
noncomputable def sectorWeight (n : ℕ) (a : Fin n) : ℕ := sectorWeight_B n 2 a

/-- Definitional unfolding of `sectorWeight`. -/
lemma sectorWeight_def (n : ℕ) (a : Fin n) :
    sectorWeight n a = sectorWeight_B n 2 a := rfl

/-- `sectorWeight n a` equals `sectorWeight_B n 2 a`. -/
lemma sectorWeight_eq_sectorWeight_B (n : ℕ) (a : Fin n) :
    sectorWeight n a = sectorWeight_B n 2 a := rfl

private lemma mem_compl_singleton_of_subset_oneFlipStar_of_isKernelFree {n : ℕ} {a : Fin n}
    {ℱ : Finset (Finset (Fin n))} (hsub : ℱ ⊆ oneFlipStar n a) (hkf : IsKernelFree n ℱ) :
    ({a}ᶜ : Finset (Fin n)) ∈ ℱ := by
  by_contra hnot
  apply hkf
  refine isKernelBearing_iff.mpr ⟨a, fun S hS ↦ ?_⟩
  rcases mem_oneFlipStar_iff.mp (hsub hS) with rfl | ⟨haS, _⟩
  · exact absurd hS hnot
  · exact haS

private lemma card_compl_singleton {n : ℕ} (a : Fin n) :
    #({a}ᶜ : Finset (Fin n)) = n - 1 := by
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

private lemma M_star_B_split {n B : ℕ} (hn : 2 ≤ n) :
    M_star_B n B = (B + 1) ^ (n - 2) + B + B * ((B + 1) ^ (n - 2) - B ^ (n - 2)) := by
  have hle : B ^ (n - 2) ≤ (B + 1) ^ (n - 2) := Nat.pow_le_pow_left (Nat.le_succ B) _
  have hle1 : B ^ (n - 1) ≤ (B + 1) ^ (n - 1) := Nat.pow_le_pow_left (Nat.le_succ B) _
  zify [hle, hle1]
  rw [M_star_B_def]
  zify [hle1]
  rw [show n - 1 = (n - 2) + 1 by omega, pow_succ', pow_succ']
  ring

private lemma sum_powerset_insert_mem {n B : ℕ} (hB : 1 ≤ B) {A : Finset (Fin n)}
    {U : Finset (Finset (Fin n))} (hA : A ∉ U) :
    ∑ ℱ ∈ (insert A U).powerset.filter (A ∈ ·), ∏ S ∈ ℱ, w_B n B S =
      w_B n B A * B ^ Lambda_B n B U := by
  classical
  have hbij :
      ∑ ℱ ∈ (insert A U).powerset.filter (A ∈ ·), ∏ S ∈ ℱ, w_B n B S =
        ∑ 𝒢 ∈ U.powerset, w_B n B A * ∏ S ∈ 𝒢, w_B n B S := by
    refine Finset.sum_bij (fun ℱ _ ↦ ℱ.erase A) ?_ ?_ ?_ ?_
    · intro ℱ hℱ
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ).1
      rw [Finset.mem_powerset]
      intro S hS
      have hSe := Finset.mem_erase.mp hS
      rcases Finset.mem_insert.mp (hsub hSe.2) with hSA | hSU
      · exact absurd hSA hSe.1
      · exact hSU
    · intro ℱ₁ hℱ₁ ℱ₂ hℱ₂ hEq
      have hA₁ : A ∈ ℱ₁ := (Finset.mem_filter.mp hℱ₁).2
      have hA₂ : A ∈ ℱ₂ := (Finset.mem_filter.mp hℱ₂).2
      rw [← Finset.insert_erase hA₁, ← Finset.insert_erase hA₂, hEq]
    · intro 𝒢 h𝒢
      have hsub := Finset.mem_powerset.mp h𝒢
      have hAG : A ∉ 𝒢 := fun h ↦ hA (hsub h)
      refine ⟨insert A 𝒢, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_insert A hsub), Finset.mem_insert_self A 𝒢⟩,
        Finset.erase_insert hAG⟩
    · intro ℱ hℱ
      exact (Finset.mul_prod_erase ℱ (w_B n B) (Finset.mem_filter.mp hℱ).2).symm
  rw [hbij, ← Finset.mul_sum, sum_powerset_prod_w_B_eq_pow_Lambda_B hB]

private lemma sum_powerset_oneFlipStar_mem_compl {n B : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B)
    (a : Fin n) :
    ∑ ℱ ∈ (oneFlipStar n a).powerset.filter (({a}ᶜ : Finset (Fin n)) ∈ ·),
        ∏ S ∈ ℱ, w_B n B S =
      (B ^ B - 1) * B ^ (M_star_B n B - B) := by
  let A : Finset (Fin n) := {a}ᶜ
  have hA_mem : A ∈ oneFlipStar n a := mem_oneFlipStar_iff.mpr (Or.inl rfl)
  rw [← Finset.insert_erase hA_mem, sum_powerset_insert_mem hB (Finset.notMem_erase _ _)]
  have hlam_add : B ^ (n - #A) + Lambda_B n B ((oneFlipStar n a).erase A) = M_star_B n B := by
    have h := Lambda_B_insert n B (S := A) (ℱ := (oneFlipStar n a).erase A)
      (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hA_mem, Lambda_B_oneFlipStar hn a] at h
    exact h.symm
  have hcardA : n - #A = 1 := by rw [card_compl_singleton a]; omega
  rw [hcardA, pow_one] at hlam_add
  have hlam_eq : Lambda_B n B ((oneFlipStar n a).erase A) = M_star_B n B - B := by omega
  rw [w_B_def, hcardA, pow_one, hlam_eq]

/-- Exact upper bound $B^B S_B(n, a) \le (B^B - 1) B^{M_n^*(B)}$ for $2 \le n$ and $2 \le B$. -/
theorem sectorWeight_B_le {n B : ℕ} (hn : 2 ≤ n) (hB : 2 ≤ B) (a : Fin n) :
    B ^ B * sectorWeight_B n B a ≤ (B ^ B - 1) * B ^ (M_star_B n B) := by
  classical
  let A : Finset (Fin n) := {a}ᶜ
  have hsub : (oneFlipStar n a).powerset.filter (IsKernelFree n) ⊆
      (oneFlipStar n a).powerset.filter (A ∈ ·) := fun ℱ hℱ ↦ by
    have hm := Finset.mem_filter.mp hℱ
    exact Finset.mem_filter.mpr ⟨hm.1, mem_compl_singleton_of_subset_oneFlipStar_of_isKernelFree
      (Finset.mem_powerset.mp hm.1) hm.2⟩
  have hle : sectorWeight_B n B a ≤
      ∑ ℱ ∈ (oneFlipStar n a).powerset.filter (A ∈ ·), ∏ S ∈ ℱ, w_B n B S := by
    rw [sectorWeight_B_def]; exact Finset.sum_le_sum_of_subset hsub
  rw [sum_powerset_oneFlipStar_mem_compl hn (by omega) a] at hle
  have hB_le_M : B ≤ M_star_B n B := by rw [M_star_B_split hn]; omega
  calc B ^ B * sectorWeight_B n B a
      ≤ B ^ B * ((B ^ B - 1) * B ^ (M_star_B n B - B)) := Nat.mul_le_mul_left _ hle
    _ = (B ^ B - 1) * (B ^ B * B ^ (M_star_B n B - B)) := by ring
    _ = (B ^ B - 1) * B ^ (M_star_B n B) := by rw [← pow_add, Nat.add_sub_of_le hB_le_M]

/-- Real upper bound $S_B(n, a) \le (1 - B^{-B}) B^{M_n^*(B)}$ for $2 \le n$ and $2 \le B$. -/
theorem sectorWeight_B_le_real {n B : ℕ} (hn : 2 ≤ n) (hB : 2 ≤ B) (a : Fin n) :
    (sectorWeight_B n B a : ℝ) ≤ (1 - (B : ℝ) ^ (-(B : ℤ))) * (B : ℝ) ^ (M_star_B n B) := by
  have hnat : ((B ^ B * sectorWeight_B n B a : ℕ) : ℝ) ≤
      (((B ^ B - 1) * B ^ (M_star_B n B) : ℕ) : ℝ) := by
    exact_mod_cast sectorWeight_B_le hn hB a
  have h1le : 1 ≤ B ^ B := Nat.one_le_pow B B (by omega)
  have hBB_pos : (0 : ℝ) < (B : ℝ) ^ B := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one, Nat.cast_pow,
    Nat.cast_pow] at hnat
  have hdiv := (le_div_iff₀' hBB_pos).mpr hnat
  have hfac : ((B : ℝ) ^ B - 1) * (B : ℝ) ^ (M_star_B n B) / (B : ℝ) ^ B =
      (1 - (B : ℝ) ^ (-(B : ℤ))) * (B : ℝ) ^ (M_star_B n B) := by
    rw [zpow_neg, zpow_natCast]; field_simp [hBB_pos.ne']
  linarith

/-- Binary upper bound $4 S(n, a) \le 3 \cdot 2^{M_n^*}$ for $2 \le n$. -/
theorem sectorWeight_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    4 * sectorWeight n a ≤ 3 * 2 ^ (M_star n) := by
  simpa [sectorWeight_def, M_star_def] using sectorWeight_B_le (B := 2) hn (by decide) a

/-- Real lower bound on $S_B(n, a)$ for $3 \le n$ and $2 \le B$. -/
theorem sectorWeight_B_ge {n B : ℕ} (hn : 3 ≤ n) (hB : 2 ≤ B) (a : Fin n) :
    (1 - (B : ℝ) ^ (-(B : ℤ))) * (B : ℝ) ^ (M_star_B n B) *
        (1 - ((n - 1 : ℕ) : ℝ) *
          (B : ℝ) ^ (-((B * ((B + 1) ^ (n - 2) - B ^ (n - 2)) : ℕ) : ℤ))) ≤
      (sectorWeight_B n B a : ℝ) := by
  classical
  let A : Finset (Fin n) := {a}ᶜ
  let P_A : Finset (Finset (Finset (Fin n))) := (oneFlipStar n a).powerset.filter (A ∈ ·)
  have hpart := Finset.sum_filter_add_sum_filter_not (s := P_A) (p := IsKernelFree n)
    (f := fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)
  have hkf_eq : P_A.filter (IsKernelFree n) =
      (oneFlipStar n a).powerset.filter (IsKernelFree n) := by
    ext ℱ; simp only [P_A, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1,
      mem_compl_singleton_of_subset_oneFlipStar_of_isKernelFree h1 h3⟩, h3⟩⟩
  have hbad_sub : P_A.filter (fun ℱ ↦ ¬ IsKernelFree n ℱ) ⊆
      (Finset.univ.erase a).biUnion fun j ↦
        (insert A (Finset.univ.filter ({a, j} ⊆ ·))).powerset.filter (A ∈ ·) := by
    intro ℱ hℱ
    have hm := Finset.mem_filter.mp hℱ; have hPA := Finset.mem_filter.mp hm.1
    obtain ⟨j, hj⟩ := isKernelBearing_iff.mp (by simpa [isKernelFree_def] using hm.2)
    have hja : j ≠ a := fun hja_eq ↦
      Finset.mem_compl.mp (hj A hPA.2) (Finset.mem_singleton.mpr hja_eq)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun S hS ↦ ?_, hPA.2⟩⟩
    by_cases hSA : S = A
    · rw [hSA]; exact Finset.mem_insert_self A _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rcases mem_oneFlipStar_iff.mp (Finset.mem_powerset.mp hPA.1 hS) with hEq | ⟨haS, _⟩
      · exact absurd hEq hSA
      · exact Finset.insert_subset_iff.mpr ⟨haS, Finset.singleton_subset_iff.mpr (hj S hS)⟩
  have hbad_le : ∑ ℱ ∈ P_A.filter (fun ℱ ↦ ¬ IsKernelFree n ℱ), ∏ S ∈ ℱ, w_B n B S ≤
      (n - 1) * (B ^ B - 1) * B ^ ((B + 1) ^ (n - 2)) := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S) hbad_sub
    have h2 := sum_biUnion_le_sum (Finset.univ.erase a)
      (fun j ↦ (insert A (Finset.univ.filter ({a, j} ⊆ ·))).powerset.filter (A ∈ ·))
      (fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)
    have hterm : ∀ j ∈ Finset.univ.erase a,
        ∑ ℱ ∈ (insert A (Finset.univ.filter ({a, j} ⊆ ·))).powerset.filter (A ∈ ·),
            ∏ S ∈ ℱ, w_B n B S = (B ^ B - 1) * B ^ ((B + 1) ^ (n - 2)) := fun j hj ↦ by
      have hA_not : A ∉ Finset.univ.filter ({a, j} ⊆ ·) := fun h ↦ by
        have haA := (Finset.mem_filter.mp h).2 (Finset.mem_insert_self a {j}); simp [A] at haA
      rw [sum_powerset_insert_mem (by omega : 1 ≤ B) hA_not, Lambda_B_filter_subset,
        Finset.card_pair (Finset.mem_erase.mp hj).1.symm, w_B_def, card_compl_singleton a,
        show n - (n - 1) = 1 by omega, pow_one]
    exact h1.trans (h2.trans_eq (by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]; ring))
  have hrhs_eq : ∑ ℱ ∈ P_A, ∏ S ∈ ℱ, w_B n B S = (B ^ B - 1) * B ^ (M_star_B n B - B) :=
    sum_powerset_oneFlipStar_mem_compl (by omega) (by omega) a
  rw [hkf_eq, ← sectorWeight_B_def, hrhs_eq] at hpart
  have hnat_lb : (B ^ B - 1) * B ^ (M_star_B n B - B) ≤
      sectorWeight_B n B a + (n - 1) * (B ^ B - 1) * B ^ ((B + 1) ^ (n - 2)) := by omega
  have hreal_lb : ((B ^ B - 1 : ℕ) : ℝ) * (B : ℝ) ^ (M_star_B n B - B) ≤
      (sectorWeight_B n B a : ℝ) +
        ((n - 1 : ℕ) : ℝ) * ((B ^ B - 1 : ℕ) : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 2)) := by
    exact_mod_cast hnat_lb
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_le_M : B ≤ M_star_B n B := by rw [M_star_B_split (by omega)]; omega
  have hsub_cast : ((B ^ B - 1 : ℕ) : ℝ) = (1 - (B : ℝ) ^ (-(B : ℤ))) * (B : ℝ) ^ B := by
    rw [Nat.cast_sub (Nat.one_le_pow B B (by omega)), Nat.cast_one, Nat.cast_pow, zpow_neg,
      zpow_natCast]; field_simp
  have hpow1 : (B : ℝ) ^ B * (B : ℝ) ^ (M_star_B n B - B) = (B : ℝ) ^ (M_star_B n B) := by
    rw [← pow_add, Nat.add_sub_of_le hB_le_M]
  have hpow2 : (B : ℝ) ^ (M_star_B n B) *
      (B : ℝ) ^ (-((B * ((B + 1) ^ (n - 2) - B ^ (n - 2)) : ℕ) : ℤ)) =
      (B : ℝ) ^ ((B + 1) ^ (n - 2) + B) := by
    rw [M_star_B_split (by omega), pow_add, mul_assoc, zpow_neg, zpow_natCast, ← Nat.cast_pow,
      mul_inv_cancel₀ (by positivity), mul_one]
  have heq1 : ((B ^ B - 1 : ℕ) : ℝ) * (B : ℝ) ^ (M_star_B n B - B) =
      (1 - (B : ℝ) ^ (-(B : ℤ))) * (B : ℝ) ^ (M_star_B n B) := by rw [hsub_cast, mul_assoc, hpow1]
  have heq2 : ((B ^ B - 1 : ℕ) : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 2)) =
      (1 - (B : ℝ) ^ (-(B : ℤ))) * ((B : ℝ) ^ (M_star_B n B) *
        (B : ℝ) ^ (-((B * ((B + 1) ^ (n - 2) - B ^ (n - 2)) : ℕ) : ℤ))) := by
    rw [hpow2, pow_add, hsub_cast]; ring
  nlinarith

/-- Binary lower bound on $S(n, a)$ for $3 \le n$. -/
theorem sectorWeight_ge {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ (M_star n) *
        (1 - ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 * (3 ^ (n - 2) - 2 ^ (n - 2)) : ℕ) : ℤ))) ≤
      (sectorWeight n a : ℝ) := by
  have h := sectorWeight_B_ge (B := 2) hn (by decide) a
  simpa [sectorWeight_def, M_star_def] using
    (by convert h using 2; norm_num :
      (3 / 4 : ℝ) * (2 : ℝ) ^ (M_star_B n 2) *
          (1 - ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 * (3 ^ (n - 2) - 2 ^ (n - 2)) : ℕ) : ℤ))) ≤
        (sectorWeight_B n 2 a : ℝ))

/-- Exact overlap exponent for two distinct one-flip stars:
$\Lambda_B(\mathcal{F}_a^* \cap \mathcal{F}_b^*) = (B + 1)^{n - 2} + 2B$ for $3 \le n$. -/
theorem Lambda_B_inter_oneFlipStar_eq {n B : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    Lambda_B n B (oneFlipStar n a ∩ oneFlipStar n b) = (B + 1) ^ (n - 2) + 2 * B := by
  have hinter : oneFlipStar n a ∩ oneFlipStar n b =
      insert ({a}ᶜ : Finset (Fin n))
        (insert ({b}ᶜ : Finset (Fin n)) (Finset.univ.filter ({a, b} ⊆ ·))) := by
    ext S; simp only [Finset.mem_inter, mem_oneFlipStar_iff, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | ⟨haS, _⟩, hEb | ⟨hbS, _⟩⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hEb)
      · exact Or.inr (Or.inr (Finset.insert_subset_iff.mpr ⟨haS,
          Finset.singleton_subset_iff.mpr hbS⟩))
    · rintro (rfl | rfl | hsub)
      · refine ⟨Or.inl rfl, Or.inr ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hab.symm),
          fun hEq ↦ ?_⟩⟩
        have h1 := congrArg Finset.card hEq
        rw [card_compl_singleton a, Finset.card_singleton] at h1; omega
      · refine ⟨Or.inr ⟨Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hab),
          fun hEq ↦ ?_⟩, Or.inl rfl⟩
        have h1 := congrArg Finset.card hEq
        rw [card_compl_singleton b, Finset.card_singleton] at h1; omega
      · have haS : a ∈ S := hsub (Finset.mem_insert_self a {b})
        have hbS : b ∈ S := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        refine ⟨Or.inr ⟨haS, fun hEq ↦ hab.symm (Finset.mem_singleton.mp (hEq ▸ hbS))⟩,
          Or.inr ⟨hbS, fun hEq ↦ hab (Finset.mem_singleton.mp (hEq ▸ haS))⟩⟩
  have hnot1 : ({a}ᶜ : Finset (Fin n)) ∉
      insert ({b}ᶜ : Finset (Fin n)) (Finset.univ.filter ({a, b} ⊆ ·)) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (hEq | hsub)
    · have ha_in : a ∈ ({b}ᶜ : Finset (Fin n)) :=
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hab)
      rw [← hEq] at ha_in; simp at ha_in
    · have ha_in := hsub (Finset.mem_insert_self a {b}); simp at ha_in
  have hnot2 : ({b}ᶜ : Finset (Fin n)) ∉ Finset.univ.filter ({a, b} ⊆ ·) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hsub
    have hb_in := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)); simp at hb_in
  rw [hinter, Lambda_B_insert n B hnot1, Lambda_B_insert n B hnot2, Lambda_B_filter_subset,
    card_compl_singleton a, card_compl_singleton b, Finset.card_pair hab,
    show n - (n - 1) = 1 by omega, pow_one]
  ring

/-- Exact overlap exponent for two distinct one-flip stars:
$\Lambda(\mathcal{F}_a^* \cap \mathcal{F}_b^*) = 3^{n - 2} + 4$ for $3 \le n$. -/
theorem Lambda_inter_oneFlipStar_eq {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    Lambda n (oneFlipStar n a ∩ oneFlipStar n b) = 3 ^ (n - 2) + 4 := by
  simpa [Lambda_def] using Lambda_B_inter_oneFlipStar_eq (B := 2) hn hab

/-- The top-sector weight $R_B^{\mathrm{top}}(n)$ summed over kernel-free families lying in at
least one one-flip star $\mathcal{F}_a^*$. -/
noncomputable def R_B_top (n B : ℕ) : ℕ :=
  ∑ ℱ ∈ (kernelFreeIntFam n).filter (fun ℱ ↦ ∃ a : Fin n, ℱ ⊆ oneFlipStar n a),
    ∏ S ∈ ℱ, w_B n B S

/-- Definitional unfolding of `R_B_top`. -/
lemma R_B_top_def (n B : ℕ) :
    R_B_top n B =
      ∑ ℱ ∈ (kernelFreeIntFam n).filter (fun ℱ ↦ ∃ a : Fin n, ℱ ⊆ oneFlipStar n a),
        ∏ S ∈ ℱ, w_B n B S := rfl

/-- The non-top remainder $R_B^{\mathrm{nonTop}}(n)$ summed over kernel-free families not lying in
any one-flip star $\mathcal{F}_a^*$. -/
noncomputable def R_B_nonTop (n B : ℕ) : ℕ :=
  ∑ ℱ ∈ (kernelFreeIntFam n).filter (fun ℱ ↦ ¬ ∃ a : Fin n, ℱ ⊆ oneFlipStar n a),
    ∏ S ∈ ℱ, w_B n B S

/-- Definitional unfolding of `R_B_nonTop`. -/
lemma R_B_nonTop_def (n B : ℕ) :
    R_B_nonTop n B =
      ∑ ℱ ∈ (kernelFreeIntFam n).filter (fun ℱ ↦ ¬ ∃ a : Fin n, ℱ ⊆ oneFlipStar n a),
        ∏ S ∈ ℱ, w_B n B S := rfl

/-- Decomposition $R_B(n) = R_B^{\mathrm{top}}(n) + R_B^{\mathrm{nonTop}}(n)$. -/
theorem R_B_eq_top_add_nonTop (n B : ℕ) :
    R_B n B = R_B_top n B + R_B_nonTop n B := by
  rw [R_B_def, R_B_top_def, R_B_nonTop_def]
  exact (Finset.sum_filter_add_sum_filter_not (kernelFreeIntFam n)
    (fun ℱ ↦ ∃ a : Fin n, ℱ ⊆ oneFlipStar n a) (fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)).symm

private lemma filter_top_eq_biUnion {n : ℕ} (hn : 2 ≤ n) :
    (kernelFreeIntFam n).filter (fun ℱ ↦ ∃ a : Fin n, ℱ ⊆ oneFlipStar n a) =
      Finset.univ.biUnion fun a : Fin n ↦ (oneFlipStar n a).powerset.filter (IsKernelFree n) := by
  ext ℱ
  simp only [Finset.mem_filter, mem_kernelFreeIntFam_iff, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_powerset, true_and]
  exact ⟨fun ⟨⟨_, hkf⟩, a, hsub⟩ ↦ ⟨a, hsub, hkf⟩,
    fun ⟨a, hsub, hkf⟩ ↦ ⟨⟨mem_intFam_of_subset (oneFlipStar_mem_intFam hn a) hsub, hkf⟩, a, hsub⟩⟩

/-- Upper bound on the top-sector contribution:
$R_B^{\mathrm{top}}(n) \le \sum_{a \in [n]} S_B(n, a)$ for $2 \le n$. -/
theorem R_B_top_le_sum_sectorWeight_B {n B : ℕ} (hn : 2 ≤ n) :
    R_B_top n B ≤ ∑ a : Fin n, sectorWeight_B n B a := by
  rw [R_B_top_def, filter_top_eq_biUnion hn]
  simpa [sectorWeight_B_def] using sum_biUnion_le_sum (Finset.univ : Finset (Fin n))
    (fun a ↦ (oneFlipStar n a).powerset.filter (IsKernelFree n))
    (fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)

/-- Bonferroni lower bound on the top-sector contribution for $3 \le n$. -/
theorem R_B_top_ge_sum_sectorWeight_B_sub {n B : ℕ} (hn : 3 ≤ n) :
    (∑ a : Fin n, (sectorWeight_B n B a : ℤ)) -
        (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2) + 2 * B) ≤
      (R_B_top n B : ℤ) := by
  cases B with
  | zero =>
    have hw0 : ∀ S : Finset (Fin n), w_B n 0 S = 0 := fun S ↦ by
      rw [w_B_def]; cases n - #S <;> simp
    have hsec0 : ∀ a : Fin n, sectorWeight_B n 0 a = 0 := fun a ↦ by
      rw [sectorWeight_B_def]
      exact Finset.sum_eq_zero fun ℱ hℱ ↦ by
        obtain ⟨S, hS⟩ := ((Finset.mem_filter.mp hℱ).2).nonempty (by omega)
        exact Finset.prod_eq_zero hS (hw0 S)
    simp [hsec0]
  | succ B0 =>
    let B := B0 + 1
    change (∑ a : Fin n, (sectorWeight_B n B a : ℤ)) -
        (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2) + 2 * B) ≤ (R_B_top n B : ℤ)
    have hbonf := sum_biUnion_ge_bonferroni (n := n)
      (fun a ↦ (oneFlipStar n a).powerset.filter (IsKernelFree n))
      (fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)
    have hsum1 : ∑ a : Fin n, ∑ ℱ ∈ (oneFlipStar n a).powerset.filter (IsKernelFree n),
        ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) = ∑ a : Fin n, (sectorWeight_B n B a : ℤ) :=
      Finset.sum_congr rfl fun a _ ↦ by simp [sectorWeight_B_def, Nat.cast_sum]
    have hsum2 : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        ∑ ℱ ∈ ((oneFlipStar n p.1).powerset.filter (IsKernelFree n)) ∩
          ((oneFlipStar n p.2).powerset.filter (IsKernelFree n)),
          ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) ≤
        (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2) + 2 * B) := by
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ∑ ℱ ∈ ((oneFlipStar n p.1).powerset.filter (IsKernelFree n)) ∩
            ((oneFlipStar n p.2).powerset.filter (IsKernelFree n)),
            ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) ≤
          (B : ℤ) ^ ((B + 1) ^ (n - 2) + 2 * B) := fun p hp ↦ by
        have hsub : ((oneFlipStar n p.1).powerset.filter (IsKernelFree n)) ∩
            ((oneFlipStar n p.2).powerset.filter (IsKernelFree n)) ⊆
            (oneFlipStar n p.1 ∩ oneFlipStar n p.2).powerset := fun ℱ hℱ ↦ by
          rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset,
            Finset.mem_powerset] at hℱ
          exact Finset.mem_powerset.mpr (Finset.subset_inter hℱ.1.1 hℱ.2.1)
        have hnat1 := Finset.sum_le_sum_of_subset (f := fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S) hsub
        rw [sum_powerset_prod_w_B_eq_pow_Lambda_B (by omega : 1 ≤ B),
          Lambda_B_inter_oneFlipStar_eq hn (Finset.mem_filter.mp hp).2.ne] at hnat1
        simpa [Nat.cast_sum] using Int.ofNat_le.mpr hnat1
      exact (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_const, card_lt_pairs_eq_choose_two n, nsmul_eq_mul])
    have hrhs : (R_B_top n B : ℤ) =
        ∑ ℱ ∈ Finset.univ.biUnion
          (fun a : Fin n ↦ (oneFlipStar n a).powerset.filter (IsKernelFree n)),
          ((∏ S ∈ ℱ, w_B n B S : ℕ) : ℤ) := by
      rw [R_B_top_def, filter_top_eq_biUnion (by omega), Nat.cast_sum]
    rw [hsum1, ← hrhs] at hbonf; linarith

/-- Bonferroni lower bound on $R_B(n)$ for $3 \le n$. -/
theorem R_B_ge_sum_sectorWeight_B_sub {n B : ℕ} (hn : 3 ≤ n) :
    (∑ a : Fin n, (sectorWeight_B n B a : ℤ)) -
        (n.choose 2 : ℤ) * (B : ℤ) ^ ((B + 1) ^ (n - 2) + 2 * B) ≤ (R_B n B : ℤ) :=
  (R_B_top_ge_sum_sectorWeight_B_sub (B := B) hn).trans
    (by exact_mod_cast (by rw [R_B_eq_top_add_nonTop]; omega : R_B_top n B ≤ R_B n B))

private lemma pow_sub_pow_ge_self {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    k ≤ (B + 1) ^ k - B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : B ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ B) _
    have hle1 : B ^ (k + 1) ≤ (B + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ B) _
    zify [hle, hle1]; rw [pow_succ', pow_succ']
    have hdiff : (k : ℤ) ≤ ((B : ℤ) + 1) ^ k - (B : ℤ) ^ k := by
      zify [hle] at ih; simpa using ih
    have hB2 : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    have hBk_z : (1 : ℤ) ≤ (B : ℤ) ^ k := by exact_mod_cast Nat.one_le_pow k B (by omega)
    nlinarith

private lemma tendsto_nat_div_two_pow_sub :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ (2 * n)) Filter.atTop (nhds 0) := by
  have h12 : Filter.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
    (Filter.Eventually.of_forall fun n ↦ by positivity) (Filter.Eventually.of_forall fun n ↦ ?_)
  have hlt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2pow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [two_mul, pow_add]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [h2pow, one_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) h2pos]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hlt h2pos.le

private lemma inv_pow_le_div_two_pow {B k n a : ℕ} (hB : 2 ≤ B) (hn : k ≤ n)
    (hle : 2 * (n - k) ≤ a) :
    ((B : ℝ) ^ a)⁻¹ ≤ (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ (2 * n) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hpow : (2 : ℝ) ^ (2 * (n - k)) ≤ (B : ℝ) ^ a :=
    (by exact_mod_cast Nat.pow_le_pow_left hB _ : (2 : ℝ) ^ (2 * (n - k)) ≤ _).trans
      (pow_le_pow_right₀ hB1 hle)
  have h2eq : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (n - k)) := by
    rw [show 2 * n = 2 * (n - k) + 2 * k by omega, pow_add]; ring
  calc ((B : ℝ) ^ a)⁻¹ ≤ ((2 : ℝ) ^ (2 * (n - k)))⁻¹ := inv_anti₀ (by positivity) hpow
    _ = (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ (2 * n) := by rw [h2eq]; field_simp

/-- Asymptotic limit $R_B^{\mathrm{top}}(n) / \bigl(n B^{M_n^*(B)}\bigr) \to 1 - B^{-B}$ for
$2 \le B$. -/
theorem tendsto_R_B_top_div_mul_pow {B : ℕ} (hB : 2 ≤ B) :
    Filter.Tendsto
      (fun n : ℕ ↦ (R_B_top n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)))
      Filter.atTop (nhds (1 - (B : ℝ) ^ (-(B : ℤ)))) := by
  let c : ℝ := 1 - (B : ℝ) ^ (-(B : ℤ))
  let err1 : ℕ → ℝ := fun n ↦
    ((n - 1 : ℕ) : ℝ) * (B : ℝ) ^ (-((B * ((B + 1) ^ (n - 2) - B ^ (n - 2)) : ℕ) : ℤ))
  let err2 : ℕ → ℝ := fun n ↦
    ((n.choose 2 : ℝ) / (n : ℝ)) *
      (B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) / (B : ℝ) ^ (M_star_B n B)
  have herr1 : Filter.Tendsto err1 Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul tendsto_nat_div_two_pow_sub :
        Filter.Tendsto (fun n : ℕ ↦ 16 * ((n : ℝ) / (2 : ℝ) ^ (2 * n))) Filter.atTop (nhds 0))
      (Filter.Eventually.of_forall fun n ↦ by dsimp [err1]; positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
    change ((n - 1 : ℕ) : ℝ) *
        (B : ℝ) ^ (-((B * ((B + 1) ^ (n - 2) - B ^ (n - 2)) : ℕ) : ℤ)) ≤
      16 * ((n : ℝ) / (2 : ℝ) ^ (2 * n))
    have hinv := inv_pow_le_div_two_pow hB (by omega : 2 ≤ n)
      (Nat.mul_le_mul hB (pow_sub_pow_ge_self hB (n - 2)))
    rw [zpow_neg, zpow_natCast]
    calc ((n - 1 : ℕ) : ℝ) * ((B : ℝ) ^ (B * ((B + 1) ^ (n - 2) - B ^ (n - 2))))⁻¹
        ≤ (n : ℝ) * ((2 : ℝ) ^ (2 * 2) / (2 : ℝ) ^ (2 * n)) :=
          mul_le_mul (by exact_mod_cast Nat.sub_le n 1) hinv (by positivity) (by positivity)
      _ = 16 * ((n : ℝ) / (2 : ℝ) ^ (2 * n)) := by norm_num; ring
  have herr2 : Filter.Tendsto err2 Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul tendsto_nat_div_two_pow_sub :
        Filter.Tendsto (fun n : ℕ ↦ 64 * ((n : ℝ) / (2 : ℝ) ^ (2 * n))) Filter.atTop (nhds 0))
      (Filter.Eventually.of_forall fun n ↦ by dsimp [err2]; positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with n hn
    dsimp [err2]
    have h1 : 1 ≤ (B + 1) ^ (n - 2) - B ^ (n - 2) := by
      have := pow_sub_pow_ge_self hB (n - 2); omega
    have hdiff_exp : B * ((B + 1) ^ (n - 2) - B ^ (n - 2) - 1) +
        ((B + 1) ^ (n - 2) + 2 * B) = M_star_B n B := by
      zify [h1]; rw [M_star_B_split (by omega)]; push_cast; ring
    have hinv := inv_pow_le_div_two_pow hB (by omega : 3 ≤ n)
      (a := B * ((B + 1) ^ (n - 2) - B ^ (n - 2) - 1))
      (Nat.mul_le_mul hB (by have := pow_sub_pow_ge_self hB (n - 2); omega))
    have hdiv_pow : (B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) / (B : ℝ) ^ (M_star_B n B) ≤
        64 / (2 : ℝ) ^ (2 * n) := by
      have hpos1 : (0 : ℝ) < (B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) := by positivity
      have heq : (B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) / (B : ℝ) ^ (M_star_B n B) =
          ((B : ℝ) ^ (B * ((B + 1) ^ (n - 2) - B ^ (n - 2) - 1)))⁻¹ := by
        rw [← hdiff_exp, add_comm _ ((B + 1) ^ (n - 2) + 2 * B), pow_add (B : ℝ)
          ((B + 1) ^ (n - 2) + 2 * B)]
        field_simp [hpos1.ne']
      rw [heq]
      exact hinv.trans_eq (by norm_num)
    have hchoose_le : (n.choose 2 : ℝ) / (n : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      exact_mod_cast (by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
    calc ((n.choose 2 : ℝ) / (n : ℝ)) *
          (B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) / (B : ℝ) ^ (M_star_B n B)
        = ((n.choose 2 : ℝ) / (n : ℝ)) *
            ((B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) / (B : ℝ) ^ (M_star_B n B)) := by ring
      _ ≤ (n : ℝ) * (64 / (2 : ℝ) ^ (2 * n)) :=
          mul_le_mul hchoose_le hdiv_pow (by positivity) (by positivity)
      _ = 64 * ((n : ℝ) / (2 : ℝ) ^ (2 * n)) := by ring
  have hlow : Filter.Tendsto (fun n : ℕ ↦ c * (1 - err1 n) - err2 n) Filter.atTop (nhds c) := by
    simpa using ((tendsto_const_nhds (x := c)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub herr1)).sub herr2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
    have hden_pos : (0 : ℝ) < (n : ℝ) * (B : ℝ) ^ (M_star_B n B) := by positivity
    have hbonf : (∑ a : Fin n, (sectorWeight_B n B a : ℝ)) -
        (n.choose 2 : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) ≤ (R_B_top n B : ℝ) := by
      exact_mod_cast R_B_top_ge_sum_sectorWeight_B_sub (B := B) hn
    have hsec : (n : ℝ) * (c * (B : ℝ) ^ (M_star_B n B) * (1 - err1 n)) ≤
        ∑ a : Fin n, (sectorWeight_B n B a : ℝ) := by
      have hsum := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) ↦
        sectorWeight_B_ge hn hB a
      simpa [c, err1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        hsum
    have herr2_mul : err2 n * ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)) =
        (n.choose 2 : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 2) + 2 * B) := by
      dsimp [err2]; field_simp
    rw [le_div_iff₀ hden_pos]; linarith
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hden_pos : (0 : ℝ) < (n : ℝ) * (B : ℝ) ^ (M_star_B n B) := by positivity
    have hub1 : (R_B_top n B : ℝ) ≤ ∑ a : Fin n, (sectorWeight_B n B a : ℝ) := by
      exact_mod_cast R_B_top_le_sum_sectorWeight_B (B := B) hn
    have hub2 : ∑ a : Fin n, (sectorWeight_B n B a : ℝ) ≤
        (n : ℝ) * (c * (B : ℝ) ^ (M_star_B n B)) := by
      have hsum := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) ↦
        sectorWeight_B_le_real hn hB a
      simpa [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
    rw [div_le_iff₀ hden_pos]; linarith

/-- Eventual lower bound $R(n) \ge (3/4 - \varepsilon) n \cdot 2^{M_n^*}$ for every
$\varepsilon > 0$. -/
theorem eventually_R_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (3 / 4 - ε) * (n : ℝ) * (2 : ℝ) ^ (M_star n) ≤ (R n : ℝ) := by
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (R_B_top n 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (M_star_B n 2)))
      Filter.atTop (nhds (3 / 4)) := by
    convert tendsto_R_B_top_div_mul_pow (B := 2) (by decide) using 2; norm_num
  filter_upwards [htend.eventually (Ioi_mem_nhds (by linarith : 3 / 4 - ε < 3 / 4)),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn_div hn1
  have hden_pos : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ (M_star_B n 2) := by positivity
  have htop_le : (R_B_top n 2 : ℝ) ≤ (R n : ℝ) := by
    exact_mod_cast (by rw [R_def, R_B_eq_top_add_nonTop]; omega : R_B_top n 2 ≤ R n)
  have hlow := (le_div_iff₀ hden_pos).mp hn_div.le
  rw [← M_star_def] at hlow
  linarith

end MLSReductionAndSectors

/-! ### 4. Main Partition Asymptotics and Gibbs Concentration -/

section MainAsymptoticsAndGibbs

private lemma Z_cap_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (Z_cap n : ℝ) := by
  have : 0 < (n - 1) * 2 ^ (3 ^ (n - 1)) := by
    have : 0 < n - 1 := by omega
    positivity
  exact_mod_cast this.trans_le (Z_cap_ge_pred_mul hn)

private lemma eventually_R_pos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (R n : ℝ) := by
  filter_upwards [eventually_R_ge (by norm_num : (0 : ℝ) < 1 / 4),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hR hn
  have : (0 : ℝ) < (3 / 4 - 1 / 4 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (M_star n) := by positivity
  linarith

private lemma tendsto_two_pow_sub_one :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n - 1)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b; obtain ⟨m, hm⟩ := exists_nat_gt b
  refine ⟨m + 1, fun n hn ↦ hm.le.trans ?_⟩
  exact_mod_cast (lt_of_lt_of_le (Nat.lt_two_pow_self (n := m))
    (Nat.pow_le_pow_right (by decide) (by omega))).le

private lemma M_star_add_two_pow_sub_two {n : ℕ} (hn : 3 ≤ n) :
    M_star n + (2 ^ (n - 1) - 2) = 3 ^ (n - 1) := by
  have h1 : 2 ≤ 2 ^ (n - 1) :=
    (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 2 ^ (n - 1) ≤ 3 ^ (n - 1) := Nat.pow_le_pow_left (by decide) _
  rw [M_star_eq]; omega

private lemma two_pow_M_star_div {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (M_star n) / (2 : ℝ) ^ (3 ^ (n - 1)) = (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (M_star n) := by positivity
  rw [← M_star_add_two_pow_sub_two hn, pow_add, zpow_neg, zpow_natCast]
  field_simp [hpos.ne']

/-- Upper bound on the kernel-free to kernel-bearing ratio:
$R(n) / Z_\cap(n) \le \frac{\lambda(n)}{n - 1} 2^{-(2^{n - 1} - 2)}$ for $3 \le n$. -/
theorem R_div_Z_cap_le {n : ℕ} (hn : 3 ≤ n) :
    (R n : ℝ) / (Z_cap n : ℝ) ≤
      (lambda n : ℝ) / ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) := by
  have hR : (R n : ℝ) ≤ (lambda n : ℝ) * (2 : ℝ) ^ (M_star n) := by
    exact_mod_cast R_le_lambda_mul_pow hn
  have hZ : ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1)) ≤ (Z_cap n : ℝ) := by
    exact_mod_cast Z_cap_ge_pred_mul (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1)) := by positivity
  calc (R n : ℝ) / (Z_cap n : ℝ)
      ≤ ((lambda n : ℝ) * (2 : ℝ) ^ (M_star n)) /
          (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1))) :=
        div_le_div₀ (by positivity) hR hden_pos hZ
    _ = (lambda n : ℝ) / ((n - 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (M_star n) / (2 : ℝ) ^ (3 ^ (n - 1))) := by ring
    _ = (lambda n : ℝ) / ((n - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) := by rw [two_pow_M_star_div hn]

/-- Eventual lower bound on the kernel-free to kernel-bearing ratio:
$R(n) / Z_\cap(n) \ge (3/4 - \varepsilon) 2^{-(2^{n - 1} - 2)}$ for every $\varepsilon > 0$. -/
theorem eventually_R_div_Z_cap_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (3 / 4 - ε) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) ≤ (R n : ℝ) / (Z_cap n : ℝ) := by
  filter_upwards [eventually_R_ge hε, Filter.eventually_ge_atTop (3 : ℕ)] with n hR hn
  by_cases hneg : 3 / 4 - ε ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
  · push Not at hneg
    have hZ : (Z_cap n : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1)) := by
      simpa [Z_cap_def] using
        (by exact_mod_cast Z_cap_B_le_mul_pow (B := 2) (by omega) (by decide) :
          (Z_cap_B n 2 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ ((2 + 1) ^ (n - 1)))
    have hZpos : (0 : ℝ) < (Z_cap n : ℝ) := Z_cap_pos_of_two_le (by omega)
    calc (3 / 4 - ε) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ))
        = (3 / 4 - ε) * ((2 : ℝ) ^ (M_star n) / (2 : ℝ) ^ (3 ^ (n - 1))) := by
          rw [two_pow_M_star_div hn]
      _ = ((3 / 4 - ε) * (n : ℝ) * (2 : ℝ) ^ (M_star n)) /
            ((n : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1))) := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (R n : ℝ) / (Z_cap n : ℝ) := div_le_div₀ (by positivity) hR hZpos hZ

private lemma tendsto_R_div_Z_cap :
    Filter.Tendsto (fun n : ℕ ↦ (R n : ℝ) / (Z_cap n : ℝ)) Filter.atTop (nhds 0) := by
  have h12 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
    (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
  have hlo := isLittleO_logb_lambda_two_pow_sub_one.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlo, Filter.eventually_ge_atTop (6 : ℕ)] with n hn_log hn
  have hn3 : 3 ≤ n := by omega
  have hlam_pos : (0 : ℝ) < (lambda n : ℝ) := Nat.cast_pos.mpr (one_le_lambda hn3)
  have hlog_nn : 0 ≤ Real.logb 2 (lambda n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_lambda hn3)
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hn_log
  have hpow_ge : 2 * (n + 2) ≤ 2 ^ (n - 1) := by
    have hrec : ∀ k : ℕ, 2 * ((k + 6) + 2) ≤ 2 ^ (k + 5) := fun k ↦ by
      induction k with
      | zero => decide
      | succ k ih => have : 1 ≤ 2 ^ (k + 5) := Nat.one_le_pow _ _ (by decide); rw [pow_succ']; omega
    simpa [show n - 6 + 6 = n by omega, show n - 6 + 5 = n - 1 by omega] using hrec (n - 6)
  have hexp_le : Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 1) - 2 : ℕ) : ℝ) ≤ -(n : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ (n - 1))]; push_cast
    have hpow_r : (2 : ℝ) * ((n : ℝ) + 2) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hpow_ge
    linarith
  have hR_le : (R n : ℝ) / (Z_cap n : ℝ) ≤
      (lambda n : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) :=
    (R_div_Z_cap_le hn3).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ n - 1))) (by positivity))
  have hlam_eq : (lambda n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hlam_pos).symm
  have h2eq : (lambda n : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 1) - 2 : ℕ) : ℝ)) := by
    conv_lhs => rw [hlam_eq]
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), Int.cast_neg,
      Int.cast_natCast, sub_eq_add_neg]
  calc (R n : ℝ) / (Z_cap n : ℝ)
      ≤ (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 1) - 2 : ℕ) : ℝ)) := h2eq ▸ hR_le
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (1 / 2 : ℝ) ^ n := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- Main weighted asymptotic equivalence: $W(n) \sim n \cdot 2^{3^{n - 1}}$ as $n \to \infty$. -/
theorem isEquivalent_W :
    (fun n : ℕ ↦ (W n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1)) := by
  have hWZ : (fun n : ℕ ↦ (W n : ℝ)) ~[Filter.atTop] fun n : ℕ ↦ (Z_cap n : ℝ) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_R_div_Z_cap :
      Filter.Tendsto (fun n : ℕ ↦ 1 + (R n : ℝ) / (Z_cap n : ℝ)) Filter.atTop (nhds 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    dsimp only [Pi.div_apply]
    rw [W_eq_Z_cap_add_R, Nat.cast_add, add_div, div_self (Z_cap_pos_of_two_le hn).ne']
  exact hWZ.trans isEquivalent_Z_cap

/-- Sharp logarithmic gap rate:
$\log_2 \bigl(Z_\cap(n) / R(n)\bigr) / 2^{n - 1} \to 1$ as $n \to \infty$. -/
theorem tendsto_logb_Z_cap_div_R_div_two_pow :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((Z_cap n : ℝ) / (R n : ℝ)) / (2 : ℝ) ^ (n - 1))
      Filter.atTop (nhds 1) := by
  have hlow_t : Filter.Tendsto (fun n : ℕ ↦
      1 - 2 / (2 : ℝ) ^ (n - 1) - Real.logb 2 (lambda n : ℝ) / (2 : ℝ) ^ (n - 1))
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_two_pow_sub_one)).sub
      isLittleO_logb_lambda_two_pow_sub_one.tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_R_pos, Filter.eventually_ge_atTop (3 : ℕ)] with n hRpos hn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hZpos : (0 : ℝ) < (Z_cap n : ℝ) := Z_cap_pos_of_two_le (by omega)
    have hlam_pos : (0 : ℝ) < (lambda n : ℝ) := Nat.cast_pos.mpr (one_le_lambda hn)
    have hn1_ge : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
    have h2_ge : 2 ≤ 2 ^ (n - 1) :=
      (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hinv_le : ((n - 1 : ℕ) : ℝ) / (lambda n : ℝ) * (2 : ℝ) ^ (2 ^ (n - 1) - 2) ≤
        (Z_cap n : ℝ) / (R n : ℝ) := by
      have h1 := (div_le_iff₀ hZpos).mp (R_div_Z_cap_le hn)
      have hdiv2 : (2 : ℝ) ^ (2 ^ (n - 1) - 2) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      rw [le_div_iff₀ hRpos]
      calc ((n - 1 : ℕ) : ℝ) / (lambda n : ℝ) * (2 : ℝ) ^ (2 ^ (n - 1) - 2) * (R n : ℝ)
          ≤ ((n - 1 : ℕ) : ℝ) / (lambda n : ℝ) * (2 : ℝ) ^ (2 ^ (n - 1) - 2) *
              ((lambda n : ℝ) / ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) *
                (Z_cap n : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 : ℝ) ^ (2 ^ (n - 1) - 2) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ))) *
              (((n - 1 : ℕ) : ℝ) / (lambda n : ℝ) * ((lambda n : ℝ) / ((n - 1 : ℕ) : ℝ))) *
              (Z_cap n : ℝ) := by ring
        _ = (Z_cap n : ℝ) := by rw [hdiv2]; field_simp [hn1_pos.ne', hlam_pos.ne']
    have hlog_ge : (2 : ℝ) ^ (n - 1) - 2 - Real.logb 2 (lambda n : ℝ) ≤
        Real.logb 2 ((Z_cap n : ℝ) / (R n : ℝ)) := by
      have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hinv_le
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_div hn1_pos.ne' hlam_pos.ne', Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub h2_ge] at hm
      push_cast at hm
      have hlog_n1 : 0 ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) hn1_ge
      linarith
    rw [le_div_iff₀ h2pos, sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ h2pos.ne',
      div_mul_cancel₀ _ h2pos.ne']
    exact hlog_ge
  · filter_upwards [eventually_R_div_Z_cap_ge (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_R_pos, Filter.eventually_ge_atTop (3 : ℕ)] with n hRZ hRpos hn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hZpos : (0 : ℝ) < (Z_cap n : ℝ) := Z_cap_pos_of_two_le (by omega)
    have h2_ge : 2 ≤ 2 ^ (n - 1) :=
      (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hZR_le : (Z_cap n : ℝ) / (R n : ℝ) ≤ 2 * (2 : ℝ) ^ (2 ^ (n - 1) - 2) := by
      have h1 := (le_div_iff₀ hZpos).mp hRZ
      have hdiv2 : (2 : ℝ) ^ (2 ^ (n - 1) - 2) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      rw [div_le_iff₀ hRpos]
      calc (Z_cap n : ℝ)
          = (2 * (3 / 4 - 1 / 4)) * ((2 : ℝ) ^ (2 ^ (n - 1) - 2) *
              (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ))) * (Z_cap n : ℝ) := by
            rw [hdiv2]; norm_num
        _ = 2 * (2 : ℝ) ^ (2 ^ (n - 1) - 2) *
              ((3 / 4 - 1 / 4) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) * (Z_cap n : ℝ)) := by
            ring
        _ ≤ 2 * (2 : ℝ) ^ (2 ^ (n - 1) - 2) * (R n : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hlog_le : Real.logb 2 ((Z_cap n : ℝ) / (R n : ℝ)) ≤ (2 : ℝ) ^ (n - 1) := by
      have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hZpos hRpos) hZR_le
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub h2_ge] at hm
      push_cast at hm; linarith
    exact (div_le_one h2pos).mpr hlog_le

/-- Gibbs concentration rate for kernel-free families:
$\log_2 \mathbb{P}_n(\text{kernel-free}) / 2^{n - 1} \to -1$ as $n \to \infty$. -/
theorem tendsto_logb_gibbsProb_kernelFree_div_two_pow :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 (∑ ℱ ∈ kernelFreeIntFam n, gibbsProb n ℱ) / (2 : ℝ) ^ (n - 1))
      Filter.atTop (nhds (-1)) := by
  have hZW : Filter.Tendsto (fun n : ℕ ↦ (Z_cap n : ℝ) / (W n : ℝ)) Filter.atTop (nhds 1) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ (1 + (R n : ℝ) / (Z_cap n : ℝ))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_R_div_Z_cap).inv₀ (by norm_num)
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    rw [W_eq_Z_cap_add_R, Nat.cast_add]; field_simp [(Z_cap_pos_of_two_le hn).ne']
  have hlogZW : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 ((Z_cap n : ℝ) / (W n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (Real.logb 2) 1 :=
      (Real.continuousAt_log (by norm_num)).div_const (Real.log 2)
    simpa [Function.comp_def, Real.logb_one] using hcont.tendsto.comp hZW
  have hmain := tendsto_logb_Z_cap_div_R_div_two_pow.neg.add
    (hlogZW.div_atTop tendsto_two_pow_sub_one)
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_R_pos, Filter.eventually_ge_atTop (3 : ℕ)] with n hRpos hn
  have hZpos : (0 : ℝ) < (Z_cap n : ℝ) := Z_cap_pos_of_two_le (by omega)
  have hWpos : (0 : ℝ) < (W n : ℝ) := Nat.cast_pos.mpr (W_pos n)
  rw [sum_gibbsProb_kernelFree_eq_R_div_W]
  have hdiv_eq : (R n : ℝ) / (W n : ℝ) = ((Z_cap n : ℝ) / (R n : ℝ))⁻¹ *
      ((Z_cap n : ℝ) / (W n : ℝ)) := by field_simp [hRpos.ne', hZpos.ne', hWpos.ne']
  rw [hdiv_eq, Real.logb_mul (inv_ne_zero (div_pos hZpos hRpos).ne') (div_pos hZpos hWpos).ne',
    Real.logb_inv]
  ring

/-- Gibbs concentration: $\mathbb{P}_n(\text{kernel-bearing}) \to 1$ as $n \to \infty$. -/
theorem tendsto_sum_gibbsProb_kernelBearing :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ ℱ ∈ (intFam n).filter (IsKernelBearing n), gibbsProb n ℱ)
      Filter.atTop (nhds 1) := by
  have hRW : Filter.Tendsto (fun n : ℕ ↦ (R n : ℝ) / (W n : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_R_div_Z_cap
      (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    exact div_le_div_of_nonneg_left (by positivity) (Z_cap_pos_of_two_le hn)
      (by exact_mod_cast (by rw [W_eq_Z_cap_add_R]; omega : Z_cap n ≤ W n))
  refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hRW :
    Filter.Tendsto (fun n : ℕ ↦ 1 - (R n : ℝ) / (W n : ℝ)) Filter.atTop (nhds 1)).congr'
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hpart := Finset.sum_filter_add_sum_filter_not (intFam n) (IsKernelBearing n) (gibbsProb n)
  simp only [← isKernelFree_def, ← kernelFreeIntFam_def] at hpart
  rw [sum_gibbsProb_eq_one, sum_gibbsProb_kernelFree_eq_R_div_W] at hpart
  linarith

end MainAsymptoticsAndGibbs

end Papers.arxiv_2607_16040
