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
public import PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.Combinatorics.SetFamily.HiltonMilner
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-$n$ Exact Enumerative Data (`n ≤ 4`)

This module formalizes Appendix B (`sec:data`, Table `tab:data`, Examples `n = 3, 4`) of
El'mira Yu. Kalimulina, *A gap theorem for non-trivial maximal intersecting families and an exact
weighted asymptotic* (`arXiv:2607.16040`): exact values of `R n`, `#(intFam n)`, `lambda n`, and
the overlap `Lambda 4 (oneFlipStar 4 a ∩ oneFlipStar 4 b) = 13` (complementing
`Z_cap_one_eq`--`Z_cap_five_eq` in `PartitionFunction`).

## Main declarations

- **Kernel-free weights (`R n`)**: `R_one_eq`, `R_two_eq`, `R_three_eq`, `R_four_eq`.
- **Intersecting-family counts**: `card_intFam_one`, `card_intFam_two`, `card_intFam_three`,
  `card_intFam_four`.
- **Kernel-free MLS counts and `n = 4` overlaps**: `lambda_three_eq`, `lambda_four_eq`,
  `Lambda_eq_21_of_mem_kernelFreeMLSFinset_four`, `Lambda_four_inter_oneFlipStar`.

## Source correspondence

- Appendix B (`\label{sec:data}`, Table `tab:data`, Examples `n = 3, 4`): `R_one_eq`..`R_four_eq`,
  `card_intFam_one`..`card_intFam_four`, `lambda_three_eq`, `lambda_four_eq`,
  `Lambda_eq_21_of_mem_kernelFreeMLSFinset_four`, `Lambda_four_inter_oneFlipStar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

/-! ### 1. Appendix B: Small-$n$ Exact Enumerative Data (`n ≤ 4`) -/

section SmallNData

private lemma kernelFreeIntFam_eq_empty_of_le_two {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    kernelFreeIntFam n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ℱ hℱ
  rw [mem_kernelFreeIntFam_iff] at hℱ
  exact not_exists_kernelFree_intFam_of_le_two hn1 hn2 ⟨ℱ, hℱ.1, hℱ.2⟩

/-- $R(1) = 0$: there are no kernel-free intersecting families on `Fin 1`. -/
theorem R_one_eq : R 1 = 0 := by
  rw [R_def, R_B_def, kernelFreeIntFam_eq_empty_of_le_two le_rfl (by decide), Finset.sum_empty]

/-- $R(2) = 0$: there are no kernel-free intersecting families on `Fin 2`. -/
theorem R_two_eq : R 2 = 0 := by
  rw [R_def, R_B_def, kernelFreeIntFam_eq_empty_of_le_two (by decide) le_rfl, Finset.sum_empty]

/-- Example B.1 ($n = 3$): the two non-trivial (kernel-free) intersecting families on `Fin 3` are
$M = \mathrm{akBall}(3, [3], 2)$ and $M \setminus \{[3]\}$. -/
theorem kernelFreeIntFam_three_eq :
    kernelFreeIntFam 3 =
      {akBall 3 Finset.univ 2, (akBall 3 Finset.univ 2).erase Finset.univ} := by
  let M : Finset (Finset (Fin 3)) := akBall 3 Finset.univ 2
  ext ℱ
  rw [mem_kernelFreeIntFam_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hℱ, hkf⟩
    obtain ⟨N, hN, hNkf, hsub⟩ := exists_kernelFreeMLS_superset hℱ hkf
    rw [isMLS_three_isKernelFree_iff.mp ⟨hN, hNkf⟩] at hsub
    have h_erase_sub : M.erase Finset.univ ⊆ ℱ := fun S hS ↦ by
      obtain ⟨hSne, hSM⟩ := Finset.mem_erase.mp hS
      rw [mem_akBall_iff, Finset.inter_univ] at hSM
      have hcard3 : #S ≤ 3 := by simpa using S.card_le_univ
      have hScard : #S = 2 := by
        by_contra h2
        exact hSne (Finset.eq_univ_of_card S (by simp [show #S = 3 by omega]))
      by_contra hSnot
      have hc1 : #Sᶜ = 1 := by rw [Finset.card_compl S, Fintype.card_fin, hScard]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      apply hkf
      refine isKernelBearing_iff.mpr ⟨a, fun T hT ↦ ?_⟩
      by_contra haT
      have hT_sub_S : T ⊆ S := fun x hxT ↦ by
        by_contra hxS
        have hxc : x ∈ Sᶜ := Finset.mem_compl.mpr hxS
        rw [ha, Finset.mem_singleton] at hxc; exact haT (hxc ▸ hxT)
      have hTM := hsub hT; rw [mem_akBall_iff, Finset.inter_univ] at hTM
      exact hSnot ((Finset.eq_of_subset_of_card_le hT_sub_S (by omega)) ▸ hT)
    by_cases huniv : Finset.univ ∈ ℱ
    · left; refine Finset.Subset.antisymm hsub fun S hS ↦ ?_
      by_cases hSu : S = Finset.univ
      · exact hSu ▸ huniv
      · exact h_erase_sub (Finset.mem_erase.mpr ⟨hSu, hS⟩)
    · right
      refine Finset.Subset.antisymm (fun S hS ↦ Finset.mem_erase.mpr ⟨?_, hsub hS⟩) h_erase_sub
      rintro rfl; exact huniv hS
  · rintro (rfl | rfl)
    · exact ⟨(isMLS_three_isKernelFree_iff.mpr rfl).1.mem_intFam,
        (isMLS_three_isKernelFree_iff.mpr rfl).2⟩
    · refine ⟨mem_intFam_of_subset (isMLS_three_isKernelFree_iff.mpr rfl).1.mem_intFam
        (Finset.erase_subset _ _), isKernelFree_iff_forall.mpr fun i ↦ ⟨{i}ᶜ, Finset.mem_erase.mpr
        ⟨fun hEq ↦ by simpa using (hEq ▸ Finset.mem_univ i : i ∈ ({i}ᶜ : Finset (Fin 3))),
          mem_akBall_iff.mpr (by rw [Finset.inter_univ, Finset.card_compl,
            Finset.card_singleton, Fintype.card_fin])⟩, by simp⟩⟩

private lemma card_akBall_three_erase_univ :
    ((akBall 3 Finset.univ 2).erase Finset.univ).card = 3 ∧
      ∀ S ∈ (akBall 3 Finset.univ 2).erase Finset.univ, #S = 2 := by
  have hmem : ∀ S : Finset (Fin 3),
      S ∈ (akBall 3 Finset.univ 2).erase Finset.univ ↔ #S = 2 := fun S ↦ by
    rw [Finset.mem_erase, mem_akBall_iff, Finset.inter_univ]
    have hle : #S ≤ 3 := by simpa using S.card_le_univ
    refine ⟨fun ⟨hne, h2⟩ ↦ ?_, fun h2 ↦ ⟨fun hEq ↦ ?_, by omega⟩⟩
    · by_contra hnot
      exact hne (Finset.eq_univ_of_card S (by simp [show #S = 3 by omega]))
    · have hc := congrArg Finset.card hEq; rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  have hEq : (akBall 3 Finset.univ 2).erase Finset.univ = Finset.univ.powersetCard 2 := by
    ext S; rw [hmem, Finset.mem_powersetCard_univ]
  refine ⟨?_, fun S hS ↦ (hmem S).mp hS⟩
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

/-- Example B.1 ($n = 3$): both kernel-free intersecting families on `Fin 3` have product weight
$27$. -/
theorem prod_w_akBall_three_eq :
    (∏ S ∈ akBall 3 Finset.univ 2, w 3 S = 27) ∧
      (∏ S ∈ (akBall 3 Finset.univ 2).erase Finset.univ, w 3 S = 27) := by
  set M : Finset (Finset (Fin 3)) := akBall 3 Finset.univ 2
  have huniv_mem : Finset.univ ∈ M := mem_akBall_iff.mpr (by decide)
  have hprod_erase : ∏ S ∈ M.erase Finset.univ, w 3 S = 27 := by
    have ⟨hcard, hsz⟩ := card_akBall_three_erase_univ
    have hconst : ∀ S ∈ M.erase Finset.univ, w 3 S = 3 := fun S hS ↦ by
      rw [w_def, w_B_def, hsz S hS]; decide
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard]; norm_num
  refine ⟨?_, hprod_erase⟩
  have hw_univ : w 3 (Finset.univ : Finset (Fin 3)) = 1 := by
    rw [w_def, w_B_def, Finset.card_univ, Fintype.card_fin]; decide
  rw [← Finset.insert_erase huniv_mem, Finset.prod_insert (Finset.notMem_erase _ _),
    hw_univ, one_mul, hprod_erase]

/-- Example B.1 ($n = 3$): the unique kernel-free MLS on `Fin 3` satisfies
$\Lambda(\mathcal{F}_a^*) = 7$. -/
theorem Lambda_three_oneFlipStar (a : Fin 3) : Lambda 3 (oneFlipStar 3 a) = 7 := by
  rw [Lambda_oneFlipStar (by decide) a, M_star_eq]; decide

/-- $R(3) = 54$: the two kernel-free intersecting families on `Fin 3` are `akBall 3 univ 2` and
`(akBall 3 univ 2).erase univ`, each of weight `27`. -/
theorem R_three_eq : R 3 = 54 := by
  let M : Finset (Finset (Fin 3)) := akBall 3 Finset.univ 2
  have huniv_mem : Finset.univ ∈ M := mem_akBall_iff.mpr (by decide)
  have hne : M ≠ M.erase Finset.univ := fun hEq ↦
    Finset.notMem_erase _ _ (hEq ▸ huniv_mem)
  rw [R_def, R_B_def, kernelFreeIntFam_three_eq]
  change (∑ ℱ ∈ ({M, M.erase Finset.univ} : Finset _), ∏ S ∈ ℱ, w 3 S) = 54
  rw [Finset.sum_pair hne, prod_w_akBall_three_eq.1, prod_w_akBall_three_eq.2]

private lemma filter_isKernelBearing_intFam_eq (n : ℕ) :
    (intFam n).filter (IsKernelBearing n) =
      (Finset.univ : Finset (Fin n)).biUnion fun i ↦ (Star n i).powerset := by
  ext ℱ
  simp only [Finset.mem_filter, mem_intFam_iff, isKernelBearing_iff, Finset.mem_biUnion,
    Finset.mem_univ, Finset.mem_powerset, true_and]
  refine ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, fun S hS ↦ mem_star_iff.mpr (hi S hS)⟩,
    fun ⟨i, hsub⟩ ↦ ⟨⟨fun hE ↦ Finset.notMem_empty i (mem_star_iff.mp (hsub hE)),
      fun _ hS _ hT hd ↦ Finset.disjoint_left.mp hd
        (mem_star_iff.mp (hsub hS)) (mem_star_iff.mp (hsub hT))⟩,
      i, fun _ hS ↦ mem_star_iff.mp (hsub hS)⟩⟩

private lemma card_intFam_eq_kernelBearing_add_kernelFree (n : ℕ) :
    #(intFam n) = #((intFam n).filter (IsKernelBearing n)) + #(kernelFreeIntFam n) := by
  rw [kernelFreeIntFam_def]
  exact (Finset.card_filter_add_card_filter_not (s := intFam n) (IsKernelBearing n)).symm

private lemma card_filter_subset_fin (n : ℕ) (J : Finset (Fin n)) :
    #(Finset.univ.filter fun S : Finset (Fin n) ↦ J ⊆ S) = 2 ^ (n - #J) := by
  have hbij : #(Finset.univ.filter fun S : Finset (Fin n) ↦ J ⊆ S) = #(Jᶜ.powerset) :=
    Finset.card_bij (fun S _ ↦ S \ J)
      (fun _ _ ↦ Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
      (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, hEq])
      (fun T hT ↦ ⟨T ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun _ hxT hxJ ↦
          (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hxT)) hxJ)⟩)
  rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

private lemma sum_powerset_filter_subset_w (n : ℕ) (J : Finset (Fin n)) :
    ∑ ℱ ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ J ⊆ S).powerset, ∏ S ∈ ℱ, w n S =
      2 ^ (3 ^ (n - #J)) := by
  rw [sum_powerset_prod_w_eq_pow_Lambda]; congr 1
  have hsum : Lambda n (Finset.univ.filter fun S : Finset (Fin n) ↦ J ⊆ S) =
      ∑ T ∈ (Jᶜ).powerset, 2 ^ (n - #J - #T) := by
    rw [Lambda_eq_sum]
    refine Finset.sum_bij (fun S _ ↦ S \ J)
      (fun _ _ ↦ Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
      (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, hEq])
      (fun T hT ↦ ⟨T ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun _ hxT hxJ ↦
          (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hxT)) hxJ)⟩)
      fun S hS ↦ by
        have hJS : J ⊆ S := (Finset.mem_filter.mp hS).2
        have hle : #J ≤ #S := Finset.card_le_card hJS
        have hSn : #S ≤ n := by simpa using S.card_le_univ
        rw [Finset.card_sdiff_of_subset hJS]; congr 1; omega
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) fun T hT ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa [Finset.card_compl, Fintype.card_fin] using
      Finset.card_le_card (Finset.mem_powerset.mp hT)]
  have hbin : ∑ k ∈ Finset.range (n - #J + 1),
        ∑ T ∈ (Jᶜ).powerset with #T = k, 2 ^ (n - #J - #T) =
      ∑ k ∈ Finset.range (n - #J + 1), (n - #J).choose k * 2 ^ (n - #J - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (Jᶜ).powerset.filter (fun T ↦ #T = k) = (Jᶜ).powersetCard k := by
      ext T; simp [Finset.mem_powerset, Finset.mem_powersetCard]
    rw [hfilt, Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, smul_eq_mul]
  rw [hbin, show 3 ^ (n - #J) = (1 + 2) ^ (n - #J) by norm_num, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma sum_union_three {α : Type*} [DecidableEq α] (f : α → ℕ) (A B C : Finset α) :
    ∑ x ∈ A ∪ B ∪ C, f x + ∑ x ∈ A ∩ B, f x + ∑ x ∈ A ∩ C, f x + ∑ x ∈ B ∩ C, f x =
      ∑ x ∈ A, f x + ∑ x ∈ B, f x + ∑ x ∈ C, f x + ∑ x ∈ A ∩ B ∩ C, f x := by
  have h1 := Finset.sum_union_inter (s₁ := A ∪ B) (s₂ := C) (f := f)
  have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h3 := Finset.sum_union_inter (s₁ := A ∩ C) (s₂ := B ∩ C) (f := f)
  rw [← Finset.union_inter_distrib_right,
    show (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C by ext x; simp only [Finset.mem_inter]; tauto] at h3
  omega

private lemma sum_union_four {α : Type*} [DecidableEq α] (f : α → ℕ) (A B C D : Finset α) :
    ∑ x ∈ A ∪ B ∪ C ∪ D, f x +
        (∑ x ∈ A ∩ B, f x + ∑ x ∈ A ∩ C, f x + ∑ x ∈ A ∩ D, f x +
          ∑ x ∈ B ∩ C, f x + ∑ x ∈ B ∩ D, f x + ∑ x ∈ C ∩ D, f x) +
        ∑ x ∈ A ∩ B ∩ C ∩ D, f x =
      (∑ x ∈ A, f x + ∑ x ∈ B, f x + ∑ x ∈ C, f x + ∑ x ∈ D, f x) +
        (∑ x ∈ A ∩ B ∩ C, f x + ∑ x ∈ A ∩ B ∩ D, f x +
          ∑ x ∈ A ∩ C ∩ D, f x + ∑ x ∈ B ∩ C ∩ D, f x) := by
  have hABC := sum_union_three f A B C
  have hD := Finset.sum_union_inter (s₁ := A ∪ B ∪ C) (s₂ := D) (f := f)
  have h3 := sum_union_three f (A ∩ D) (B ∩ D) (C ∩ D)
  rw [show (A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D) = (A ∪ B ∪ C) ∩ D by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto,
    show (A ∩ D) ∩ (B ∩ D) = A ∩ B ∩ D by ext x; simp only [Finset.mem_inter]; tauto,
    show (A ∩ D) ∩ (C ∩ D) = A ∩ C ∩ D by ext x; simp only [Finset.mem_inter]; tauto,
    show (B ∩ D) ∩ (C ∩ D) = B ∩ C ∩ D by ext x; simp only [Finset.mem_inter]; tauto,
    show A ∩ B ∩ D ∩ (C ∩ D) = A ∩ B ∩ C ∩ D by
      ext x; simp only [Finset.mem_inter]; tauto] at h3
  omega

private lemma powerset_star_eq_filter (n : ℕ) (i : Fin n) :
    (Star n i).powerset = (Finset.univ.filter fun S : Finset (Fin n) ↦ {i} ⊆ S).powerset := by
  ext ℱ; simp [Finset.mem_powerset, Finset.subset_iff, mem_star_iff]

private lemma powerset_filter_inter_star (n : ℕ) (J : Finset (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun S : Finset (Fin n) ↦ J ⊆ S).powerset ∩ (Star n i).powerset =
      (Finset.univ.filter fun S : Finset (Fin n) ↦ insert i J ⊆ S).powerset := by
  ext ℱ
  simp only [Finset.mem_inter, Finset.mem_powerset]
  exact ⟨fun ⟨hJ, hi⟩ S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.insert_subset (mem_star_iff.mp (hi hS)) (Finset.mem_filter.mp (hJ hS)).2⟩,
    fun h ↦ ⟨fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.Subset.trans (Finset.subset_insert i J) (Finset.mem_filter.mp (h hS)).2⟩,
      fun S hS ↦ mem_star_iff.mpr ((Finset.mem_filter.mp (h hS)).2 (Finset.mem_insert_self i J))⟩⟩

private lemma card_powerset_star_one (n : ℕ) (i : Fin n) :
    #((Star n i).powerset) = 2 ^ (2 ^ (n - 1)) := by rw [Finset.card_powerset, card_star]

private lemma sum_powerset_star_one_w (n : ℕ) (i : Fin n) :
    ∑ ℱ ∈ (Star n i).powerset, ∏ S ∈ ℱ, w n S = 2 ^ (3 ^ (n - 1)) := by
  rw [powerset_star_eq_filter]; simpa using sum_powerset_filter_subset_w n {i}

private lemma card_powerset_star_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    #((Star n a).powerset ∩ (Star n b).powerset) = 2 ^ (2 ^ (n - 2)) := by
  rw [powerset_star_eq_filter n a, powerset_filter_inter_star, Finset.card_powerset,
    card_filter_subset_fin, Finset.card_pair hab.symm]

private lemma card_powerset_star_three {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #((Star n a).powerset ∩ (Star n b).powerset ∩ (Star n c).powerset) = 2 ^ (2 ^ (n - 3)) := by
  rw [powerset_star_eq_filter n a, powerset_filter_inter_star, powerset_filter_inter_star,
    Finset.card_powerset, card_filter_subset_fin,
    Finset.card_insert_of_notMem (by simp [hac.symm, hbc.symm]), Finset.card_pair hab.symm]

private lemma card_powerset_star_four {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #((Star n a).powerset ∩ (Star n b).powerset ∩ (Star n c).powerset ∩ (Star n d).powerset) =
      2 ^ (2 ^ (n - 4)) := by
  rw [powerset_star_eq_filter n a, powerset_filter_inter_star, powerset_filter_inter_star,
    powerset_filter_inter_star, Finset.card_powerset, card_filter_subset_fin,
    Finset.card_insert_of_notMem (by simp [had.symm, hbd.symm, hcd.symm]),
    Finset.card_insert_of_notMem (by simp [hac.symm, hbc.symm]), Finset.card_pair hab.symm]

/-- $|\mathrm{Int}_1| = 2$. -/
theorem card_intFam_one : #(intFam 1) = 2 := by
  rw [card_intFam_eq_kernelBearing_add_kernelFree,
    kernelFreeIntFam_eq_empty_of_le_two le_rfl (by decide), Finset.card_empty, add_zero,
    filter_isKernelBearing_intFam_eq, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
    Finset.singleton_biUnion, card_powerset_star_one]
  simp only [Nat.reduceSub, Nat.reducePow]

/-- $|\mathrm{Int}_2| = 6$. -/
theorem card_intFam_two : #(intFam 2) = 6 := by
  rw [card_intFam_eq_kernelBearing_add_kernelFree,
    kernelFreeIntFam_eq_empty_of_le_two (by decide) le_rfl, Finset.card_empty, add_zero,
    filter_isKernelBearing_intFam_eq, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.biUnion_insert, Finset.singleton_biUnion]
  have h := Finset.card_union_add_card_inter (Star 2 0).powerset (Star 2 1).powerset
  rw [card_powerset_star_one, card_powerset_star_one,
    card_powerset_star_two (by decide : (0 : Fin 2) ≠ 1)] at h
  simp only [Nat.reduceSub, Nat.reducePow] at h; omega

/-- $|\mathrm{Int}_3| = 40$. -/
theorem card_intFam_three : #(intFam 3) = 40 := by
  rw [card_intFam_eq_kernelBearing_add_kernelFree, kernelFreeIntFam_three_eq]
  have hne : akBall 3 Finset.univ 2 ≠ (akBall 3 Finset.univ 2).erase Finset.univ := fun hEq ↦
    Finset.notMem_erase _ _ (hEq ▸ mem_akBall_iff.mpr (by decide))
  rw [Finset.card_pair hne, filter_isKernelBearing_intFam_eq,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, Finset.biUnion_insert,
    Finset.biUnion_insert, Finset.singleton_biUnion, ← Finset.union_assoc]
  have h := sum_union_three (fun _ ↦ 1) (Star 3 0).powerset (Star 3 1).powerset (Star 3 2).powerset
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [card_powerset_star_one, card_powerset_star_one, card_powerset_star_one,
    card_powerset_star_two (by decide : (0 : Fin 3) ≠ 1),
    card_powerset_star_two (by decide : (0 : Fin 3) ≠ 2),
    card_powerset_star_two (by decide : (1 : Fin 3) ≠ 2),
    card_powerset_star_three (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)] at h
  simp only [Nat.reduceSub, Nat.reducePow] at h; omega

private lemma card_kb_four : #((intFam 4).filter (IsKernelBearing 4)) = 942 := by
  let P0 := (Star 4 0).powerset
  let P1 := (Star 4 1).powerset
  let P2 := (Star 4 2).powerset
  let P3 := (Star 4 3).powerset
  have hU : (Finset.univ : Finset (Fin 4)).biUnion (fun i ↦ (Star 4 i).powerset) =
      P0 ∪ P1 ∪ P2 ∪ P3 := by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide, Finset.biUnion_insert,
      Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
      ← Finset.union_assoc, ← Finset.union_assoc]
  rw [filter_isKernelBearing_intFam_eq, hU]
  have h := sum_union_four (fun _ ↦ 1) P0 P1 P2 P3
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have h1 : ∀ i : Fin 4, #(Star 4 i).powerset = 256 := fun i ↦ by
    rw [card_powerset_star_one]; simp only [Nat.reduceSub, Nat.reducePow]
  have h2 : ∀ a b : Fin 4, a ≠ b → #((Star 4 a).powerset ∩ (Star 4 b).powerset) = 16 :=
    fun a b hab ↦ by rw [card_powerset_star_two hab]; simp only [Nat.reduceSub, Nat.reducePow]
  have h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      #((Star 4 a).powerset ∩ (Star 4 b).powerset ∩ (Star 4 c).powerset) = 4 :=
    fun a b c hab hac hbc ↦ by
      rw [card_powerset_star_three hab hac hbc]; simp only [Nat.reduceSub, Nat.reducePow]
  have h4 : #((Star 4 0).powerset ∩ (Star 4 1).powerset ∩ (Star 4 2).powerset ∩
      (Star 4 3).powerset) = 2 := by
    rw [card_powerset_star_four (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [Nat.reduceSub, Nat.reducePow]
  change #(P0 ∪ P1 ∪ P2 ∪ P3) +
      (#((Star 4 0).powerset ∩ (Star 4 1).powerset) +
        #((Star 4 0).powerset ∩ (Star 4 2).powerset) +
        #((Star 4 0).powerset ∩ (Star 4 3).powerset) +
        #((Star 4 1).powerset ∩ (Star 4 2).powerset) +
        #((Star 4 1).powerset ∩ (Star 4 3).powerset) +
        #((Star 4 2).powerset ∩ (Star 4 3).powerset)) +
      #((Star 4 0).powerset ∩ (Star 4 1).powerset ∩ (Star 4 2).powerset ∩
        (Star 4 3).powerset) =
    (#(Star 4 0).powerset + #(Star 4 1).powerset + #(Star 4 2).powerset + #(Star 4 3).powerset) +
      (#((Star 4 0).powerset ∩ (Star 4 1).powerset ∩ (Star 4 2).powerset) +
        #((Star 4 0).powerset ∩ (Star 4 1).powerset ∩ (Star 4 3).powerset) +
        #((Star 4 0).powerset ∩ (Star 4 2).powerset ∩ (Star 4 3).powerset) +
        #((Star 4 1).powerset ∩ (Star 4 2).powerset ∩ (Star 4 3).powerset)) at h
  rw [h1 0, h1 1, h1 2, h1 3, h2 0 1 (by decide), h2 0 2 (by decide), h2 0 3 (by decide),
    h2 1 2 (by decide), h2 1 3 (by decide), h2 2 3 (by decide),
    h3 0 1 2 (by decide) (by decide) (by decide),
    h3 0 1 3 (by decide) (by decide) (by decide),
    h3 0 2 3 (by decide) (by decide) (by decide),
    h3 1 2 3 (by decide) (by decide) (by decide), h4] at h
  omega

private def pickPair4 (a b : Finset (Fin 4)) (c : Fin 3) : Finset (Finset (Fin 4)) :=
  match c with | ⟨0, _⟩ => ∅ | ⟨1, _⟩ => {a} | ⟨2, _⟩ => {b}

private def famOfTriple (c : Fin 3 × Fin 3 × Fin 3) : Finset (Finset (Fin 4)) :=
  pickPair4 {0, 1} {2, 3} c.1 ∪
    (pickPair4 {0, 2} {1, 3} c.2.1 ∪ pickPair4 {0, 3} {1, 2} c.2.2)

private def kerBool (c : Fin 3 × Fin 3 × Fin 3) (i : Fin 4) : Bool :=
  (match c.1 with
    | ⟨0, _⟩ => true | ⟨1, _⟩ => decide (i = 0 ∨ i = 1) | ⟨2, _⟩ => decide (i = 2 ∨ i = 3)) &&
  (match c.2.1 with
    | ⟨0, _⟩ => true | ⟨1, _⟩ => decide (i = 0 ∨ i = 2) | ⟨2, _⟩ => decide (i = 1 ∨ i = 3)) &&
  (match c.2.2 with
    | ⟨0, _⟩ => true | ⟨1, _⟩ => decide (i = 0 ∨ i = 3) | ⟨2, _⟩ => decide (i = 1 ∨ i = 2))

private def kerCountOfTriple (c : Fin 3 × Fin 3 × Fin 3) : ℕ :=
  (if kerBool c 0 then 1 else 0) + (if kerBool c 1 then 1 else 0) +
    (if kerBool c 2 then 1 else 0) + (if kerBool c 3 then 1 else 0)

private def szOfTriple (c : Fin 3 × Fin 3 × Fin 3) : ℕ :=
  (if c.1 = 0 then 0 else 1) + (if c.2.1 = 0 then 0 else 1) + (if c.2.2 = 0 then 0 else 1)

private lemma mem_L2_four_iff {S : Finset (Fin 4)} :
    S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 ↔
      S = {0, 1} ∨ S = {2, 3} ∨ S = {0, 2} ∨ S = {1, 3} ∨ S = {0, 3} ∨ S = {1, 2} := by
  rw [Finset.mem_powersetCard_univ]; revert S; decide

private lemma mem_pickPair4_subset {a b : Finset (Fin 4)} {c : Fin 3} {S : Finset (Fin 4)} :
    S ∈ pickPair4 a b c → S = a ∨ S = b := by
  intro hS; fin_cases c <;> simp [pickPair4] at hS <;> tauto

private lemma famOfTriple_bij :
    ∀ c ∈ (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)),
      famOfTriple c ∈ (intFam 4).filter
        (fun A ↦ A ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2) := by
  have hcheck : ∀ c : Fin 3 × Fin 3 × Fin 3,
      (∀ S ∈ famOfTriple c, #S = 2) ∧
        (∀ S ∈ famOfTriple c, ∀ T ∈ famOfTriple c, ¬ Disjoint S T) := by decide
  intro c _
  rw [Finset.mem_filter, mem_intFam_iff_intersecting]
  exact ⟨fun S hS T hT hdisj ↦ (hcheck c).2 S hS T hT hdisj,
    fun S hS ↦ Finset.mem_powersetCard_univ.mpr ((hcheck c).1 S hS)⟩

private lemma pickPair4_inj_of_eq {a b : Finset (Fin 4)} {x y : Fin 3}
    (ha : a ∈ pickPair4 a b x ↔ a ∈ pickPair4 a b y)
    (hb : b ∈ pickPair4 a b x ↔ b ∈ pickPair4 a b y) (hab : a ≠ b) : x = y := by
  fin_cases x <;> fin_cases y <;> simp [pickPair4, hab, hab.symm] at ha hb ⊢

private lemma famOfTriple_inj :
    ∀ c₁ c₂ : Fin 3 × Fin 3 × Fin 3, famOfTriple c₁ = famOfTriple c₂ → c₁ = c₂ := by
  rintro ⟨a₁, b₁, d₁⟩ ⟨a₂, b₂, d₂⟩ hEq
  have hmem : ∀ S : Finset (Fin 4), S ∈ famOfTriple (a₁, b₁, d₁) ↔
      S ∈ famOfTriple (a₂, b₂, d₂) := fun S ↦ hEq ▸ Iff.rfl
  have ha1 : {0, 1} ∈ famOfTriple (a₁, b₁, d₁) ↔ {0, 1} ∈ pickPair4 {0, 1} {2, 3} a₁ := by
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases d₁ <;> decide
  have ha2 : {0, 1} ∈ famOfTriple (a₂, b₂, d₂) ↔ {0, 1} ∈ pickPair4 {0, 1} {2, 3} a₂ := by
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases d₂ <;> decide
  have ha3 : {2, 3} ∈ famOfTriple (a₁, b₁, d₁) ↔ {2, 3} ∈ pickPair4 {0, 1} {2, 3} a₁ := by
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases d₁ <;> decide
  have ha4 : {2, 3} ∈ famOfTriple (a₂, b₂, d₂) ↔ {2, 3} ∈ pickPair4 {0, 1} {2, 3} a₂ := by
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases d₂ <;> decide
  have hb1 : {0, 2} ∈ famOfTriple (a₁, b₁, d₁) ↔ {0, 2} ∈ pickPair4 {0, 2} {1, 3} b₁ := by
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases d₁ <;> decide
  have hb2 : {0, 2} ∈ famOfTriple (a₂, b₂, d₂) ↔ {0, 2} ∈ pickPair4 {0, 2} {1, 3} b₂ := by
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases d₂ <;> decide
  have hb3 : {1, 3} ∈ famOfTriple (a₁, b₁, d₁) ↔ {1, 3} ∈ pickPair4 {0, 2} {1, 3} b₁ := by
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases d₁ <;> decide
  have hb4 : {1, 3} ∈ famOfTriple (a₂, b₂, d₂) ↔ {1, 3} ∈ pickPair4 {0, 2} {1, 3} b₂ := by
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases d₂ <;> decide
  have hd1 : {0, 3} ∈ famOfTriple (a₁, b₁, d₁) ↔ {0, 3} ∈ pickPair4 {0, 3} {1, 2} d₁ := by
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases d₁ <;> decide
  have hd2 : {0, 3} ∈ famOfTriple (a₂, b₂, d₂) ↔ {0, 3} ∈ pickPair4 {0, 3} {1, 2} d₂ := by
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases d₂ <;> decide
  have hd3 : {1, 2} ∈ famOfTriple (a₁, b₁, d₁) ↔ {1, 2} ∈ pickPair4 {0, 3} {1, 2} d₁ := by
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases d₁ <;> decide
  have hd4 : {1, 2} ∈ famOfTriple (a₂, b₂, d₂) ↔ {1, 2} ∈ pickPair4 {0, 3} {1, 2} d₂ := by
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases d₂ <;> decide
  have ha : a₁ = a₂ := pickPair4_inj_of_eq
    (ha1.symm.trans ((hmem {0, 1}).trans ha2))
    (ha3.symm.trans ((hmem {2, 3}).trans ha4)) (by decide)
  have hb : b₁ = b₂ := pickPair4_inj_of_eq
    (hb1.symm.trans ((hmem {0, 2}).trans hb2))
    (hb3.symm.trans ((hmem {1, 3}).trans hb4)) (by decide)
  have hd : d₁ = d₂ := pickPair4_inj_of_eq
    (hd1.symm.trans ((hmem {0, 3}).trans hd2))
    (hd3.symm.trans ((hmem {1, 2}).trans hd4)) (by decide)
  subst ha; subst hb; subst hd; rfl

private lemma famOfTriple_card_eq (c : Fin 3 × Fin 3 × Fin 3) :
    #(famOfTriple c) = szOfTriple c := by
  have hcheck : ∀ x : Fin 3 × Fin 3 × Fin 3, #(famOfTriple x) = szOfTriple x := by decide
  exact hcheck c

private lemma famOfTriple_ker_card_eq (c : Fin 3 × Fin 3 × Fin 3) :
    #(ker 4 (famOfTriple c)) = kerCountOfTriple c := by
  have hcheck : ∀ x : Fin 3 × Fin 3 × Fin 3, ∀ i : Fin 4,
      (∀ S ∈ famOfTriple x, i ∈ S) ↔ kerBool x i = true := by decide
  have hfilt : ker 4 (famOfTriple c) = Finset.univ.filter (fun i : Fin 4 ↦ kerBool c i = true) := by
    ext i; simp [mem_ker_iff, hcheck c i]
  rw [hfilt, Finset.card_filter, Fin.sum_univ_four]
  simp only [kerCountOfTriple, add_assoc]

private lemma exists_triple_of_mem_L2_intersecting {A : Finset (Finset (Fin 4))}
    (hA : A ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2)
    (hint : (A : Set (Finset (Fin 4))).Intersecting) :
    ∃ c : Fin 3 × Fin 3 × Fin 3, famOfTriple c = A := by
  have hpick : ∀ a b : Finset (Fin 4), Disjoint a b →
      ∃ c : Fin 3, pickPair4 a b c = A ∩ {a, b} := fun a b hdisj ↦ by
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ A
      · exact False.elim (hint ha hb hdisj)
      · refine ⟨1, by
          ext S; dsimp only [pickPair4]
          simp only [Finset.mem_singleton, Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun h ↦ by subst h; exact ⟨ha, Or.inl rfl⟩,
            fun ⟨hS, hOr⟩ ↦ hOr.elim id fun hSb ↦ absurd (hSb ▸ hS) hb⟩⟩
    · by_cases hb : b ∈ A
      · refine ⟨2, by
          ext S; dsimp only [pickPair4]
          simp only [Finset.mem_singleton, Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun h ↦ by subst h; exact ⟨hb, Or.inr rfl⟩,
            fun ⟨hS, hOr⟩ ↦ hOr.elim (fun hSa ↦ absurd (hSa ▸ hS) ha) id⟩⟩
      · refine ⟨0, by
          ext S; dsimp only [pickPair4]
          simp only [Finset.notMem_empty, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton, false_iff, not_and]
          intro hS hOr
          exact hOr.elim (fun hSa ↦ ha (hSa ▸ hS)) (fun hSb ↦ hb (hSb ▸ hS))⟩
  obtain ⟨c₁, hc₁⟩ := hpick {0, 1} {2, 3} (by decide)
  obtain ⟨c₂, hc₂⟩ := hpick {0, 2} {1, 3} (by decide)
  obtain ⟨c₃, hc₃⟩ := hpick {0, 3} {1, 2} (by decide)
  refine ⟨(c₁, c₂, c₃), ?_⟩
  rw [famOfTriple, hc₁, hc₂, hc₃]
  ext S; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun hS ↦ ?_⟩
  rcases mem_L2_four_iff.mp (hA hS) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hS]

private lemma sum_validL2Four_eq (f : Finset (Finset (Fin 4)) → ℕ) :
    ∑ A ∈ (intFam 4).filter (fun A ↦ A ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2), f A =
      ∑ c : Fin 3 × Fin 3 × Fin 3, f (famOfTriple c) := by
  symm
  refine Finset.sum_bij (fun c _ ↦ famOfTriple c)
    (fun c _ ↦ famOfTriple_bij c (Finset.mem_univ c))
    (fun c₁ _ c₂ _ h ↦ famOfTriple_inj c₁ c₂ h)
    (fun A hA ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hA_int, hA_sub⟩ := Finset.mem_filter.mp hA
  obtain ⟨c, hc⟩ := exists_triple_of_mem_L2_intersecting hA_sub
    (mem_intFam_iff_intersecting.mp hA_int)
  exact ⟨c, Finset.mem_univ c, hc⟩

private lemma card_powersetCard_three_four :
    #((Finset.univ : Finset (Fin 4)).powersetCard 3) = 4 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

private lemma inter_layers_four {L2 L3 L4 A B C : Finset (Finset (Fin 4))}
    (hd23 : Disjoint L2 L3) (hd24 : Disjoint L2 L4) (hd34 : Disjoint L3 L4)
    (hA : A ⊆ L2) (hB : B ⊆ L3) (hC : C ⊆ L4) :
    (A ∪ B ∪ C) ∩ L2 = A ∧ (A ∪ B ∪ C) ∩ L3 = B ∧ (A ∪ B ∪ C) ∩ L4 = C := by
  refine ⟨?_, ?_, ?_⟩ <;> ext S <;> simp only [Finset.mem_inter, Finset.mem_union]
  · refine ⟨fun ⟨h, hL⟩ ↦ ?_, fun h ↦ ⟨Or.inl (Or.inl h), hA h⟩⟩
    rcases h with (h | h) | h
    · exact h
    · exact absurd (hB h) (Finset.disjoint_left.mp hd23 hL)
    · exact absurd (hC h) (Finset.disjoint_left.mp hd24 hL)
  · refine ⟨fun ⟨h, hL⟩ ↦ ?_, fun h ↦ ⟨Or.inl (Or.inr h), hB h⟩⟩
    rcases h with (h | h) | h
    · exact absurd hL (Finset.disjoint_left.mp hd23 (hA h))
    · exact h
    · exact absurd (hC h) (Finset.disjoint_left.mp hd34 hL)
  · refine ⟨fun ⟨h, hL⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, hC h⟩⟩
    rcases h with (h | h) | h
    · exact absurd hL (Finset.disjoint_left.mp hd24 (hA h))
    · exact absurd hL (Finset.disjoint_left.mp hd34 (hB h))
    · exact h

private lemma kernelFreeIntFam_four_decomposition :
    let L2 := (Finset.univ : Finset (Fin 4)).powersetCard 2;
    let L3 := (Finset.univ : Finset (Fin 4)).powersetCard 3;
    let L4 : Finset (Finset (Fin 4)) := {Finset.univ};
    let validA := (intFam 4).filter (fun A ↦ A ⊆ L2);
    #(kernelFreeIntFam 4) =
        ∑ A ∈ validA,
          #((L3 \ (ker 4 A).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)).powerset) *
            #(L4.powerset) ∧
      R 4 = ∑ A ∈ validA,
        ((∏ S ∈ A, w 4 S) *
          3 ^ #((ker 4 A).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)) *
          4 ^ #(L3 \ (ker 4 A).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)) * 2) := by
  intro L2 L3 L4 validA
  let req : Finset (Finset (Fin 4)) → Finset (Finset (Fin 4)) :=
    fun A ↦ (ker 4 A).image fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ
  have hreq_sub : ∀ A, req A ⊆ L3 := fun _ S hS ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.mem_powersetCard_univ, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hd23 : Disjoint L2 L3 := Finset.disjoint_left.mpr fun S h2 h3 ↦ by
    rw [Finset.mem_powersetCard_univ] at h2 h3; omega
  have hd24 : Disjoint L2 L4 := Finset.disjoint_left.mpr fun S h2 h4 ↦ by
    rw [Finset.mem_powersetCard_univ] at h2
    rw [Finset.mem_singleton.mp h4, Finset.card_univ, Fintype.card_fin] at h2; omega
  have hd34 : Disjoint L3 L4 := Finset.disjoint_left.mpr fun S h3 h4 ↦ by
    rw [Finset.mem_powersetCard_univ] at h3
    rw [Finset.mem_singleton.mp h4, Finset.card_univ, Fintype.card_fin] at h3; omega
  let fibers : Finset (Finset (Fin 4)) → Finset (Finset (Finset (Fin 4))) :=
    fun A ↦ ((L3 \ req A).powerset ×ˢ L4.powerset).image fun p ↦ A ∪ (req A ∪ p.1) ∪ p.2
  have hsub_fib : ∀ ℱ ∈ kernelFreeIntFam 4, ∃ A ∈ validA, ℱ ∈ fibers A := fun ℱ hℱ ↦ by
    rw [mem_kernelFreeIntFam_iff] at hℱ; obtain ⟨hℱ_int, hkf⟩ := hℱ
    have hge2 : ∀ S ∈ ℱ, 2 ≤ #S := fun S hS ↦ by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #S ≤ 1) with h0 | h1
      · exact (mem_intFam_iff.mp hℱ_int).1 ((Finset.card_eq_zero.mp h0) ▸ hS)
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact hkf (isKernelBearing_iff.mpr ⟨i, fun T hT ↦ by
          simpa [Finset.disjoint_singleton_left] using (mem_intFam_iff.mp hℱ_int).2 hS hT⟩)
    let A := ℱ ∩ L2; let B := ℱ ∩ L3; let C := ℱ ∩ L4
    have hreq_B : req A ⊆ B := fun S hS ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨T, hT, hiT⟩ := isKernelFree_iff_forall.mp hkf i
      have hge := hge2 T hT; have hT_le : #T ≤ 4 := by simpa using T.card_le_univ
      have hT_ne4 : #T ≠ 4 := fun h4 ↦ hiT (Finset.eq_univ_of_card T (by simpa using h4) ▸
        Finset.mem_univ i)
      have hT_ne2 : #T ≠ 2 := fun h2 ↦ hiT (mem_ker_iff.mp hi T
        (Finset.mem_inter.mpr ⟨hT, Finset.mem_powersetCard_univ.mpr h2⟩))
      have hTc : T = {i}ᶜ := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_compl.mpr fun hEq ↦ hiT (Finset.mem_singleton.mp hEq ▸ hx))
        (by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega)
      refine Finset.mem_inter.mpr ⟨hTc ▸ hT, ?_⟩
      rw [Finset.mem_powersetCard_univ, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    have hℱ_eq : A ∪ (req A ∪ (B \ req A)) ∪ C = ℱ := by
      rw [Finset.union_sdiff_of_subset hreq_B]; ext S
      simp only [Finset.mem_union, Finset.mem_inter, A, B, C, L2, L3, L4,
        Finset.mem_powersetCard_univ, Finset.mem_singleton]
      refine ⟨fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h, fun hS ↦ ?_⟩
      have h1 := hge2 S hS; have h2 : #S ≤ 4 := by simpa using S.card_le_univ
      rcases (by omega : #S = 2 ∨ #S = 3 ∨ #S = 4) with hs | hs | hs
      · exact Or.inl (Or.inl ⟨hS, hs⟩)
      · exact Or.inl (Or.inr ⟨hS, hs⟩)
      · exact Or.inr ⟨hS, Finset.eq_univ_of_card S (by simpa using hs)⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨mem_intFam_iff_intersecting.mpr
        ((mem_intFam_iff.mp hℱ_int).2.mono Finset.inter_subset_left), Finset.inter_subset_right⟩,
      Finset.mem_image.mpr ⟨(B \ req A, C), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Finset.inter_subset_right
            Finset.Subset.rfl),
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hℱ_eq⟩⟩
  have hfib_sub : ∀ A ∈ validA, fibers A ⊆ kernelFreeIntFam 4 := fun A hA ℱ hℱ ↦ by
    obtain ⟨hA_int, hA_sub⟩ := Finset.mem_filter.mp hA
    obtain ⟨⟨B', C⟩, hBC, rfl⟩ := Finset.mem_image.mp hℱ
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBC
    have hB_sub : req A ∪ B' ⊆ L3 :=
      Finset.union_subset (hreq_sub A) (hBC.1.trans Finset.sdiff_subset)
    rw [mem_kernelFreeIntFam_iff, mem_intFam_iff]
    refine ⟨⟨?_, fun S hS T hT hdisj ↦ ?_⟩, isKernelFree_iff_forall.mpr fun i ↦ ?_⟩
    · simp only [Finset.mem_union]
      rintro ((h | h) | h)
      · exact absurd (Finset.mem_powersetCard_univ.mp (hA_sub h)) (by decide)
      · exact absurd (Finset.mem_powersetCard_univ.mp (hB_sub (Finset.mem_union.mpr h))) (by decide)
      · exact absurd (congrArg Finset.card (Finset.mem_singleton.mp (hBC.2 h))) (by decide)
    · have hge3_inter : ∀ X ∈ L3 ∪ L4, ∀ Y ∈ L2 ∪ L3 ∪ L4, ¬ Disjoint X Y := fun X hX Y hY hXY ↦ by
        have hx3 : 3 ≤ #X := by
          rcases Finset.mem_union.mp hX with hx | hx
          · rw [Finset.mem_powersetCard_univ.mp hx]
          · rw [Finset.mem_singleton.mp hx, Finset.card_univ, Fintype.card_fin]; decide
        have hy2 : 2 ≤ #Y := by
          rcases Finset.mem_union.mp hY with hy | hy
          · rcases Finset.mem_union.mp hy with hy | hy
            · rw [Finset.mem_powersetCard_univ.mp hy]
            · rw [Finset.mem_powersetCard_univ.mp hy]; decide
          · rw [Finset.mem_singleton.mp hy, Finset.card_univ, Fintype.card_fin]; decide
        have hun : #(X ∪ Y) ≤ 4 := by simpa using (X ∪ Y).card_le_univ
        rw [Finset.card_union_of_disjoint hXY] at hun; omega
      have hcls : ∀ X ∈ A ∪ (req A ∪ B') ∪ C, X ∈ A ∨ X ∈ L3 ∪ L4 := fun X hX ↦ by
        rcases Finset.mem_union.mp hX with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_union_left _ (hB_sub h))
        · exact Or.inr (Finset.mem_union_right _ (hBC.2 h))
      rcases hcls S hS with hSA | hSL <;> rcases hcls T hT with hTA | hTL
      · exact (mem_intFam_iff.mp hA_int).2 hSA hTA hdisj
      · exact hge3_inter T hTL S (Finset.mem_union_left _ (Finset.mem_union_left _ (hA_sub hSA)))
          hdisj.symm
      · exact hge3_inter S hSL T (Finset.mem_union_left _ (Finset.mem_union_left _ (hA_sub hTA)))
          hdisj
      · exact hge3_inter S hSL T ((Finset.mem_union.mp hTL).elim
          (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h))
          (fun h ↦ Finset.mem_union_right _ h)) hdisj
    · by_cases hi : i ∈ ker 4 A
      · exact ⟨{i}ᶜ, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))), by simp⟩
      · rw [mem_ker_iff] at hi; push Not at hi; obtain ⟨S, hSA, hiS⟩ := hi
        exact ⟨S, Finset.mem_union_left _ (Finset.mem_union_left _ hSA), hiS⟩
  have hkf_eq : kernelFreeIntFam 4 = validA.biUnion fibers := by
    ext ℱ; rw [Finset.mem_biUnion]; exact ⟨hsub_fib ℱ, fun ⟨A, hA, hℱ⟩ ↦ hfib_sub A hA hℱ⟩
  have hdisj_fib : (validA : Set (Finset (Finset (Fin 4)))).PairwiseDisjoint fibers := by
    intro A₁ hA₁ A₂ hA₂ hne; change Disjoint (fibers A₁) (fibers A₂)
    rw [Finset.disjoint_left]; intro ℱ h1 h2
    obtain ⟨⟨B₁, C₁⟩, hBC₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨B₂, C₂⟩, hBC₂, hEq⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBC₁ hBC₂
    have hL₁ := (inter_layers_four hd23 hd24 hd34 (Finset.mem_filter.mp hA₁).2
      (Finset.union_subset (hreq_sub A₁) (hBC₁.1.trans Finset.sdiff_subset)) hBC₁.2).1
    have hL₂ := (inter_layers_four hd23 hd24 hd34 (Finset.mem_filter.mp hA₂).2
      (Finset.union_subset (hreq_sub A₂) (hBC₂.1.trans Finset.sdiff_subset)) hBC₂.2).1
    exact hne (hL₁.symm.trans ((congrArg (· ∩ L2) hEq.symm).trans hL₂))
  have hinj_fib : ∀ A ∈ validA, Set.InjOn (fun p : Finset (Finset (Fin 4)) ×
      Finset (Finset (Fin 4)) ↦ A ∪ (req A ∪ p.1) ∪ p.2)
      (((L3 \ req A).powerset ×ˢ L4.powerset : Finset _)) := by
    intro A hA p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₁ hp₂
    have hA_sub : A ⊆ L2 := (Finset.mem_filter.mp hA).2
    have hL₁ := inter_layers_four hd23 hd24 hd34 hA_sub
      (Finset.union_subset (hreq_sub A) (hp₁.1.trans Finset.sdiff_subset)) hp₁.2
    have hL₂ := inter_layers_four hd23 hd24 hd34 hA_sub
      (Finset.union_subset (hreq_sub A) (hp₂.1.trans Finset.sdiff_subset)) hp₂.2
    have hB_eq := hL₁.2.1.symm.trans ((congrArg (· ∩ L3) hEq).trans hL₂.2.1)
    have hB₁_eq := (Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (hp₁.1 h2)).2 h1)).symm
    have hB₂_eq := (Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (hp₂.1 h2)).2 h1)).symm
    exact Prod.ext (hB₁_eq.trans ((congrArg (· \ req A) hB_eq).trans hB₂_eq.symm))
      (hL₁.2.2.symm.trans ((congrArg (· ∩ L4) hEq).trans hL₂.2.2))
  refine ⟨?_, ?_⟩
  · rw [hkf_eq, Finset.card_biUnion hdisj_fib]
    exact Finset.sum_congr rfl fun A hA ↦ by
      rw [Finset.card_image_of_injOn (hinj_fib A hA), Finset.card_product]
  · rw [R_def, R_B_def, hkf_eq, Finset.sum_biUnion hdisj_fib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.sum_image (hinj_fib A hA), Finset.sum_product]
    have hA_sub : A ⊆ L2 := (Finset.mem_filter.mp hA).2
    have hrewrite : ∑ x ∈ (L3 \ req A).powerset, ∑ y ∈ L4.powerset,
        ∏ S ∈ A ∪ (req A ∪ x) ∪ y, w 4 S =
        (∏ S ∈ A, w 4 S) * (∏ S ∈ req A, w 4 S) *
          ((∑ x ∈ (L3 \ req A).powerset, ∏ S ∈ x, w 4 S) *
            (∑ y ∈ L4.powerset, ∏ S ∈ y, w 4 S)) := by
      have hsum_A : ∀ B' ∈ (L3 \ req A).powerset, ∀ C ∈ L4.powerset,
          ∏ S ∈ A ∪ (req A ∪ B') ∪ C, w 4 S =
            (∏ S ∈ A, w 4 S) * (∏ S ∈ req A, w 4 S) * (∏ S ∈ B', w 4 S) * (∏ S ∈ C, w 4 S) :=
        fun B' hB' C hC ↦ by
          have hB'_sub := Finset.mem_powerset.mp hB'
          have hB_sub := Finset.union_subset (hreq_sub A) (hB'_sub.trans Finset.sdiff_subset)
          rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd24.mono hA_sub
              (Finset.mem_powerset.mp hC), hd34.mono hB_sub (Finset.mem_powerset.mp hC)⟩),
            Finset.prod_union (hd23.mono hA_sub hB_sub), Finset.prod_union
              (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp (hB'_sub h2)).2 h1)]
          ring
      calc ∑ x ∈ (L3 \ req A).powerset, ∑ y ∈ L4.powerset, ∏ S ∈ A ∪ (req A ∪ x) ∪ y, w 4 S
          = ∑ x ∈ (L3 \ req A).powerset, ∑ y ∈ L4.powerset,
              ((∏ S ∈ A, w 4 S) * (∏ S ∈ req A, w 4 S) * (∏ S ∈ x, w 4 S) * (∏ S ∈ y, w 4 S)) :=
              Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hsum_A x hx y hy
        _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
    change ∑ p ∈ (L3 \ req A).powerset, ∑ q ∈ L4.powerset, ∏ S ∈ A ∪ (req A ∪ p) ∪ q, w 4 S = _
    have hreq_prod : ∏ S ∈ req A, w 4 S = 3 ^ #(req A) := by
      rw [Finset.prod_congr rfl fun S hS ↦ by
        rw [w_def, w_B_def, Finset.mem_powersetCard_univ.mp (hreq_sub A hS)],
        Finset.prod_const]; rfl
    have hB'_sum : ∑ x ∈ (L3 \ req A).powerset, ∏ S ∈ x, w 4 S = 4 ^ #(L3 \ req A) := by
      have hprod := (Finset.prod_one_add (s := L3 \ req A) (f := w 4)).symm
      rw [hprod, Finset.prod_congr rfl fun S hS ↦ by
        rw [w_def, w_B_def, Finset.mem_powersetCard_univ.mp (Finset.sdiff_subset hS)],
        Finset.prod_const]; rfl
    have hC_sum : ∑ y ∈ L4.powerset, ∏ S ∈ y, w 4 S = 2 := by
      have hprod := (Finset.prod_one_add (s := L4) (f := w 4)).symm
      rw [hprod, Finset.prod_singleton, w_def, w_B_def, Finset.card_univ, Fintype.card_fin]; rfl
    rw [hrewrite, hreq_prod, hB'_sum, hC_sum]; ring

private lemma card_ker_four_eq_card_req (A : Finset (Finset (Fin 4))) :
    #((ker 4 A).image fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ) = #(ker 4 A) :=
  Finset.card_image_of_injective _ fun _ _ hEq ↦
    Finset.singleton_injective
      (by simpa using congrArg (compl : Finset (Fin 4) → Finset (Fin 4)) hEq)

private lemma image_compl_singleton_subset_L3 (A : Finset (Finset (Fin 4))) :
    (ker 4 A).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ) ⊆
      (Finset.univ : Finset (Fin 4)).powersetCard 3 :=
  fun _ hS ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.mem_powersetCard_univ, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- $|\mathrm{Int}_4| = 1376$. -/
theorem card_intFam_four : #(intFam 4) = 1376 := by
  let L3 := (Finset.univ : Finset (Fin 4)).powersetCard 3
  let L4 : Finset (Finset (Fin 4)) := {Finset.univ}
  have hsum : ∑ A ∈ (intFam 4).filter
      (fun A ↦ A ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2),
      #((L3 \ (ker 4 A).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)).powerset) *
        #(L4.powerset) = 434 := by
    rw [sum_validL2Four_eq]
    have hterm : ∀ c : Fin 3 × Fin 3 × Fin 3,
        #((L3 \ (ker 4 (famOfTriple c)).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)).powerset) *
          #(L4.powerset) = 2 ^ (5 - kerCountOfTriple c) := fun c ↦ by
      dsimp only [L3, L4]
      rw [Finset.card_powerset, Finset.card_powerset,
        Finset.card_sdiff_of_subset (image_compl_singleton_subset_L3 _),
        card_powersetCard_three_four, card_ker_four_eq_card_req, famOfTriple_ker_card_eq,
        Finset.card_singleton, pow_one, ← pow_succ]
      have hle : kerCountOfTriple c ≤ 4 := by
        rw [← famOfTriple_ker_card_eq]; simpa using (ker 4 (famOfTriple c)).card_le_univ
      congr 1; omega
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]; decide
  rw [card_intFam_eq_kernelBearing_add_kernelFree, card_kb_four]
  change 942 + #(kernelFreeIntFam 4) = 1376
  rw [kernelFreeIntFam_four_decomposition.1, hsum]

/-- $R(4) = 13158882$. -/
theorem R_four_eq : R 4 = 13158882 := by
  let L3 := (Finset.univ : Finset (Fin 4)).powersetCard 3
  rw [kernelFreeIntFam_four_decomposition.2, sum_validL2Four_eq]
  have hterm : ∀ c : Fin 3 × Fin 3 × Fin 3,
      ((∏ S ∈ famOfTriple c, w 4 S) *
        3 ^ #((ker 4 (famOfTriple c)).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)) *
        4 ^ #(L3 \ (ker 4 (famOfTriple c)).image (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)) * 2) =
      15 ^ szOfTriple c * 3 ^ kerCountOfTriple c * 4 ^ (4 - kerCountOfTriple c) * 2 := fun c ↦ by
    have hA_sub : famOfTriple c ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
      (Finset.mem_filter.mp (famOfTriple_bij c (Finset.mem_univ c))).2
    have hprod : ∏ S ∈ famOfTriple c, w 4 S = 15 ^ szOfTriple c := by
      rw [Finset.prod_congr rfl fun S hS ↦ by
        rw [w_def, w_B_def, Finset.mem_powersetCard_univ.mp (hA_sub hS)],
        Finset.prod_const, famOfTriple_card_eq]; rfl
    dsimp only [L3]
    rw [hprod, Finset.card_sdiff_of_subset (image_compl_singleton_subset_L3 _),
      card_powersetCard_three_four, card_ker_four_eq_card_req, famOfTriple_ker_card_eq]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]; decide

/-- $\lambda(3) = 1$: there is a unique kernel-free MLS on `Fin 3`. -/
theorem lambda_three_eq : lambda 3 = 1 := by
  have hEq : kernelFreeMLSFinset 3 = {akBall 3 Finset.univ 2} := by
    ext M; rw [mem_kernelFreeMLSFinset_iff, isMLS_three_isKernelFree_iff, Finset.mem_singleton]
  rw [lambda_def, hEq, Finset.card_singleton]

/-- $\lambda(4) = 8$: the kernel-free MLS on `Fin 4` are the $4$ one-flip stars and the $4$
triangle systems. -/
theorem lambda_four_eq : lambda 4 = 8 := by
  let stars : Finset (Finset (Finset (Fin 4))) := Finset.univ.image (oneFlipStar 4)
  let tris : Finset (Finset (Finset (Fin 4))) := (Finset.univ.powersetCard 3).image triangleSystem
  have hEq : kernelFreeMLSFinset 4 = stars ∪ tris := by
    ext M; simp only [mem_kernelFreeMLSFinset_iff, isMLS_four_isKernelFree_iff, Finset.mem_union,
      stars, tris, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]; simp only [eq_comm]
  have hdisj : Disjoint stars tris := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨B, hB, hEqB⟩ := Finset.mem_image.mp h2
    exact oneFlipStar_four_ne_triangleSystem a (Finset.mem_powersetCard.mp hB).2 hEqB.symm
  have hstars : #stars = 4 := by
    rw [Finset.card_image_of_injective _ (oneFlipStar_injective (by decide)), Finset.card_univ,
      Fintype.card_fin]
  have htris : #tris = 4 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    · exact fun _ hB₁ _ hB₂ hEqB ↦ triangleSystem_injOn (Finset.mem_powersetCard.mp hB₁).2
        (Finset.mem_powersetCard.mp hB₂).2 hEqB
  rw [lambda_def, hEq, Finset.card_union_of_disjoint hdisj, hstars, htris]

/-- Every kernel-free MLS on `Fin 4` has $\Lambda(M) = 21$. -/
theorem Lambda_eq_21_of_mem_kernelFreeMLSFinset_four :
    ∀ M ∈ kernelFreeMLSFinset 4, Lambda 4 M = 21 := by
  intro M hM; rw [mem_kernelFreeMLSFinset_iff] at hM
  rw [(Lambda_eq_M_star_iff_of_four hM.1.mem_intFam hM.2).mpr (isMLS_four_isKernelFree_iff.mp hM),
    M_star_eq]
  decide

/-- On `Fin 4`, the intersection of two distinct one-flip stars satisfies
$\Lambda(\mathcal{F}_a^* \cap \mathcal{F}_b^*) = 13$. -/
theorem Lambda_four_inter_oneFlipStar {a b : Fin 4} (hab : a ≠ b) :
    Lambda 4 (oneFlipStar 4 a ∩ oneFlipStar 4 b) = 13 := by
  have hEq : oneFlipStar 4 a ∩ oneFlipStar 4 b =
      insert ({a}ᶜ) (insert ({b}ᶜ) (Star 4 a ∩ Star 4 b)) := by
    ext S; simp only [Finset.mem_inter, mem_oneFlipStar_iff, Finset.mem_insert, mem_star_iff]
    refine ⟨?_, fun h ↦ by
      rcases h with rfl | rfl | ⟨haS, hbS⟩
      · exact ⟨Or.inl rfl, Or.inr ⟨by simp [hab.symm], fun h ↦ by
          have hc := congrArg Finset.card h
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
            Finset.card_singleton] at hc; omega⟩⟩
      · exact ⟨Or.inr ⟨by simp [hab], fun h ↦ by
          have hc := congrArg Finset.card h
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
            Finset.card_singleton] at hc; omega⟩, Or.inl rfl⟩
      · exact ⟨Or.inr ⟨haS, fun h ↦ hab (Finset.mem_singleton.mp (h ▸ hbS)).symm⟩,
          Or.inr ⟨hbS, fun h ↦ hab (Finset.mem_singleton.mp (h ▸ haS))⟩⟩⟩
    rintro ⟨h1 | ⟨haS, _⟩, h2 | ⟨hbS, _⟩⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨haS, hbS⟩)
  have hac_not : ({a}ᶜ : Finset (Fin 4)) ∉ insert ({b}ᶜ) (Star 4 a ∩ Star 4 b) := by
    simp only [Finset.mem_insert, Finset.mem_inter, mem_star_iff, Finset.mem_compl,
      Finset.mem_singleton, not_true_eq_false, false_and, or_false]
    exact fun h ↦ hab (Finset.singleton_injective
      (by simpa using congrArg (compl : Finset (Fin 4) → Finset (Fin 4)) h))
  have hbc_not : ({b}ᶜ : Finset (Fin 4)) ∉ Star 4 a ∩ Star 4 b := by simp [mem_star_iff]
  have hstar_inter : Lambda 4 (Star 4 a ∩ Star 4 b) = 9 := by
    rw [show Star 4 a ∩ Star 4 b = Finset.univ.filter fun S : Finset (Fin 4) ↦ {a, b} ⊆ S by
      ext S; simp only [Finset.mem_inter, mem_star_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ha, hb⟩ x hx ↦ hx.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb),
        fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩⟩]
    refine Nat.pow_right_injective (by decide : 2 ≤ 2)
      ((sum_powerset_prod_w_eq_pow_Lambda (n := 4) _).symm.trans
        ((sum_powerset_filter_subset_w 4 {a, b}).trans ?_))
    rw [Finset.card_pair hab]; simp only [Nat.reduceSub, Nat.reducePow]
  rw [hEq, Lambda_insert 4 hac_not, Lambda_insert 4 hbc_not, hstar_inter,
    Finset.card_compl, Finset.card_compl, Finset.card_singleton, Finset.card_singleton,
    Fintype.card_fin]; norm_num

end SmallNData


end Papers.arxiv_2607_16040
