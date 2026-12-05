module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2606_23735.Polyadic

import Mathlib.Tactic.Ring

/-!
# Post Coset Construction, Post Associate and Cover, and Normal-Coset Strict Arity

This module formalizes the Post coset construction (`\label{PostConv}`), the Post cover $\langle C
\rangle$ and Post associate $C^{N - 1}$ (`\label{PostCover}`), arity step-up on $N$-ary subgroups,
and the quotient-order strict arity formula $N = \mathrm{ord}_{\widetilde{H}/H}(C) + 1$ from
Section 3 (`\label{N-ary}`) of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic
permutations from the Post coset theorem* (`arXiv:2606.23735`).

## Main declarations

- **Post coset construction**:
  - `Papers.«arxiv-2606.23735».leftCoset_mul_leftCoset`,
    `Papers.«arxiv-2606.23735».leftCoset_pow_eq_pow_smul`: pointwise multiplication and powers of
    left cosets of a normal subgroup.
  - `Papers.«arxiv-2606.23735».isNarySubgroup_leftCoset_of_pow_mem`,
    `Papers.«arxiv-2606.23735».isNarySubgroup_leftCoset_of_quotient_mulEquiv_zmod`: Post coset
    theorem (`\label{PostConv}`).
- **Post cover and Post associate**:
  - `Papers.«arxiv-2606.23735».postCover`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.postAssociate`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.smul_postAssociate_eq_self`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.instNormalPostAssociateSubgroupOfPostCover`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.isCyclic_postCover_quotient_postAssociate`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.add_mul_pred`: Post cover $\langle C \rangle$, Post
    associate $C^{N - 1}$, normality in the cover, cyclic quotient, and $N$-ary subgroup step-up.
- **Strict arity of normal cosets**:
  - `Papers.«arxiv-2606.23735».isMulNaryClosed_leftCoset_iff_orderOf_dvd`,
    `Papers.«arxiv-2606.23735».isStrictlyNarySubgroup_leftCoset_orderOf_succ`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.postAssociate_leftCoset_of_pow_mem`,
    `Papers.«arxiv-2606.23735».postAssociate_leftCoset_orderOf_succ`,
    `Papers.«arxiv-2606.23735».postCover_leftCoset`,
    `Papers.«arxiv-2606.23735».postCover_leftCoset_eq_zpowers_sup`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 3 (`\label{N-ary}`):
  - `\label{PostConv}` (lines 241–253): `isNarySubgroup_leftCoset_of_pow_mem`,
    `isNarySubgroup_leftCoset_of_quotient_mulEquiv_zmod`.
  - `\label{PostCover}` (lines 257–260): `postCover`, `IsNarySubgroup.postAssociate`,
    `IsNarySubgroup.smul_postAssociate_eq_self`,
    `IsNarySubgroup.instNormalPostAssociateSubgroupOfPostCover`,
    `IsNarySubgroup.isCyclic_postCover_quotient_postAssociate`.
  - Strict arity of normal cosets (lines 262–266): `IsNarySubgroup.add_mul_pred`,
    `isMulNaryClosed_leftCoset_iff_orderOf_dvd`, `isStrictlyNarySubgroup_leftCoset_orderOf_succ`,
    `postAssociate_leftCoset_orderOf_succ`, `postCover_leftCoset`.
-/

public section

namespace Papers.arxiv_2606_23735

open Subgroup
open scoped Pointwise

section PostCoset

variable {G : Type*} [Group G] {C : Set G}

/-! ### Normal coset powers and the Post coset construction -/

/-- When `H ≤ K` and `H.subgroupOf K` is normal in `K`, left cosets of `H` by elements of `K`
multiply via `((x : G) • H) * ((y : G) • H) = ((x * y : K) : G) • H`. -/
theorem leftCoset_mul_leftCoset {H K : Subgroup G} (hLE : H ≤ K)
    [hNorm : (H.subgroupOf K).Normal] (x y : K) :
    ((x : G) • (H : Set G)) * ((y : G) • (H : Set G)) =
      (((x * y : K) : G) • (H : Set G)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨h₁, hh₁, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, rfl⟩
    simp only [smul_eq_mul, coe_mul]
    have hconj_sub : y⁻¹ * ⟨h₁, hLE hh₁⟩ * y ∈ H.subgroupOf K :=
      hNorm.conj_mem' ⟨h₁, hLE hh₁⟩ (mem_subgroupOf.mpr hh₁) y
    have hconj : (y : G)⁻¹ * h₁ * (y : G) ∈ H := mem_subgroupOf.mp hconj_sub
    refine ⟨(y : G)⁻¹ * h₁ * (y : G) * h₂, H.mul_mem hconj hh₂, ?_⟩
    simp [smul_eq_mul, mul_assoc]
  · rintro _ ⟨h, hh, rfl⟩
    refine ⟨(x : G), ⟨1, H.one_mem, mul_one (x : G)⟩, (y : G) * h, ⟨h, hh, rfl⟩, ?_⟩
    simp [smul_eq_mul, mul_assoc]

/-- When `H ≤ K` and `H.subgroupOf K` is normal in `K`, the `k`-th pointwise power (`1 ≤ k`) of
the left coset `(b : G) • H` equals `((b : G) ^ k) • H`. -/
theorem leftCoset_pow_eq_pow_smul {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] (b : K) {k : ℕ} (hk : 1 ≤ k) :
    ((b : G) • (H : Set G)) ^ k = ((b : G) ^ k) • (H : Set G) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [pow_succ, ih,
      show ((b : G) ^ m) = ((b ^ m : K) : G) from (SubmonoidClass.coe_pow b m).symm,
      leftCoset_mul_leftCoset hLE (b ^ m) b, ← pow_succ, SubmonoidClass.coe_pow]

private lemma smul_coe_eq_self_of_mem {H : Subgroup G} {g : G} (hg : g ∈ H) :
    g • (H : Set G) = (H : Set G) := by
  ext x
  rw [mem_leftCoset_iff, SetLike.mem_coe]
  exact ⟨fun hx ↦ by simpa [mul_assoc] using H.mul_mem hg hx,
    fun hx ↦ H.mul_mem (H.inv_mem hg) hx⟩

/-- If `H ≤ K` are subgroups of `G` with `H.subgroupOf K` normal in `K`, `2 ≤ N`, `b ∈ K`, and
`b ^ (N - 1) ∈ H`, then the left coset `b • (H : Set G)` is an `N`-ary subgroup of `G`. -/
theorem isNarySubgroup_leftCoset_of_pow_mem {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] {N : ℕ} (hN : 2 ≤ N) {b : G} (hb : b ∈ K)
    (hpow : b ^ (N - 1) ∈ H) :
    IsNarySubgroup N (b • (H : Set G)) := by
  let b' : K := ⟨b, hb⟩
  have hqpow : (QuotientGroup.mk b' : K ⧸ H.subgroupOf K) ^ (N - 1) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf]
    simpa [b'] using hpow
  rw [isNarySubgroup_iff]
  refine ⟨⟨b, 1, H.one_mem, mul_one b⟩, ?_, ?_⟩
  · rw [isMulNaryClosed_iff_pow_subset]
    have hpow_set : (b • (H : Set G)) ^ N = (b ^ N) • (H : Set G) :=
      leftCoset_pow_eq_pow_smul hLE b' (by omega)
    rw [hpow_set, show N = 1 + (N - 1) by omega, pow_add, pow_one, mul_smul,
      smul_coe_eq_self_of_mem hpow]
  · rintro _ ⟨h, hh, rfl⟩
    simp only [smul_eq_mul]
    let a' : K := b' * ⟨h, hLE hh⟩
    have haq : (QuotientGroup.mk a' : K ⧸ H.subgroupOf K) = QuotientGroup.mk b' := by
      dsimp only [a']
      rw [QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff (⟨h, hLE hh⟩ : K)).mpr (mem_subgroupOf.mpr hh), mul_one]
    have hzpow_q :
        (QuotientGroup.mk (a' ^ (3 - 2 * (N : ℤ))) : K ⧸ H.subgroupOf K) =
          QuotientGroup.mk b' := by
      rw [QuotientGroup.mk_zpow, haq,
        show (3 - 2 * (N : ℤ)) = 1 + ((N - 1 : ℕ) : ℤ) * (-2) by omega,
        zpow_add, zpow_one, zpow_mul, zpow_natCast, hqpow, one_zpow, mul_one]
    have hmem_sub : b'⁻¹ * a' ^ (3 - 2 * (N : ℤ)) ∈ H.subgroupOf K :=
      QuotientGroup.eq.mp hzpow_q.symm
    rw [mem_leftCoset_iff]
    exact mem_subgroupOf.mp hmem_sub

/-- Post coset construction: if `H ≤ K` are subgroups of `G` with `H.subgroupOf K` normal in `K`,
`2 ≤ N`, and `K ⧸ H.subgroupOf K` is multiplicatively isomorphic to
`Multiplicative (ZMod (N - 1))`, then every left coset `b • (H : Set G)` with `b ∈ K` is an
`N`-ary subgroup of `G`. -/
theorem isNarySubgroup_leftCoset_of_quotient_mulEquiv_zmod {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] {N : ℕ} (hN : 2 ≤ N)
    (hQuot : Nonempty ((K ⧸ H.subgroupOf K) ≃* Multiplicative (ZMod (N - 1))))
    {b : G} (hb : b ∈ K) :
    IsNarySubgroup N (b • (H : Set G)) := by
  obtain ⟨e⟩ := hQuot
  refine isNarySubgroup_leftCoset_of_pow_mem hLE hN hb ?_
  let b' : K := ⟨b, hb⟩
  suffices hq : (QuotientGroup.mk (b' ^ (N - 1)) : K ⧸ H.subgroupOf K) = 1 by
    have hmem : b' ^ (N - 1) ∈ H.subgroupOf K := (QuotientGroup.eq_one_iff _).mp hq
    simpa [b'] using mem_subgroupOf.mp hmem
  apply e.injective
  rw [map_one, QuotientGroup.mk_pow, map_pow]
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

/-! ### Post cover and Post associate -/

/-- The Post cover (covering subgroup) `⟨C⟩` generated by a subset `C ⊆ G`. -/
def postCover (C : Set G) : Subgroup G := Subgroup.closure C

lemma postCover_def (C : Set G) : postCover C = Subgroup.closure C := by rfl

/-- Every subset `C ⊆ G` is contained in its Post cover `postCover C`. -/
theorem subset_postCover (C : Set G) : C ⊆ (postCover C : Set G) := by
  rw [postCover_def]
  exact Subgroup.subset_closure

private lemma inv_mem_pow_sub_two {N : ℕ} (hN : 3 ≤ N) (hC : IsNarySubgroup N C) {a : G}
    (ha : a ∈ C) : a⁻¹ ∈ C ^ (N - 2) := by
  let l : List G := List.replicate (N - 3) a ++ [a ^ (2 - (N : ℤ))]
  refine (mem_set_pow_iff_exists_list (N - 2) C a⁻¹).mpr ⟨l, by simp [l]; omega, ?_, ?_⟩
  · intro x hx
    simp only [l, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl
    · exact ha
    · exact hC.skew_mem hN ha
  · simp only [l, List.prod_append, List.prod_replicate, List.prod_singleton]
    rw [← zpow_natCast, ← zpow_add]
    have hexp : ((N - 3 : ℕ) : ℤ) + (2 - (N : ℤ)) = -1 := by omega
    rw [hexp, zpow_neg_one]

/-- The Post associate (associated subgroup) `C ^ (N - 1)` of an `N`-ary subgroup `C ⊆ G` for
`2 ≤ N`. -/
def IsNarySubgroup.postAssociate {N : ℕ} {C : Set G} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) : Subgroup G where
  carrier := C ^ (N - 1)
  one_mem' := by
    obtain ⟨a, ha⟩ := hC.nonempty
    obtain rfl | hN3 := eq_or_lt_of_le hN
    · rcases isNarySubgroup_two_iff.mp hC with ⟨H, rfl⟩
      simp
    · have hN3' : 3 ≤ N := Nat.succ_le_of_lt hN3
      let l : List G := List.replicate (N - 2) a ++ [a ^ (2 - (N : ℤ))]
      refine (mem_set_pow_iff_exists_list (N - 1) C 1).mpr ⟨l, by simp [l]; omega, ?_, ?_⟩
      · intro x hx
        simp only [l, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ⟨_, rfl⟩ | rfl
        · exact ha
        · exact hC.skew_mem hN3' ha
      · simp only [l, List.prod_append, List.prod_replicate, List.prod_singleton]
        rw [← zpow_natCast, ← zpow_add]
        have hexp : ((N - 2 : ℕ) : ℤ) + (2 - (N : ℤ)) = 0 := by omega
        rw [hexp, zpow_zero]
  mul_mem' := by
    intro x y hx hy
    have hmul : x * y ∈ C ^ (N - 1) * C ^ (N - 1) := Set.mul_mem_mul hx hy
    rw [← pow_add, show (N - 1) + (N - 1) = (N - 2) + N by omega, pow_add] at hmul
    have hsub : C ^ (N - 2) * C ^ N ⊆ C ^ (N - 1) := by
      calc C ^ (N - 2) * C ^ N ⊆ C ^ (N - 2) * C :=
            Set.mul_subset_mul_left hC.isMulNaryClosed.pow_subset
        _ = C ^ (N - 1) := by rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
    exact hsub hmul
  inv_mem' := by
    intro y hy
    obtain rfl | hN3 := eq_or_lt_of_le hN
    · rcases isNarySubgroup_two_iff.mp hC with ⟨H, rfl⟩
      simpa using H.inv_mem (by simpa using hy)
    · have hN3' : 3 ≤ N := Nat.succ_le_of_lt hN3
      obtain ⟨b, hb⟩ := hC.nonempty
      have hby : b * y ∈ C := by
        have hmem : b * y ∈ C ^ N := by
          rw [show N = (N - 1) + 1 by omega, pow_succ']
          exact Set.mul_mem_mul hb hy
        exact hC.isMulNaryClosed.pow_subset hmem
      have hprod : (b * y)⁻¹ * b ∈ C ^ (N - 1) := by
        rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
        exact Set.mul_mem_mul (inv_mem_pow_sub_two hN3' hC hby) hb
      simpa [mul_assoc] using hprod

lemma IsNarySubgroup.postAssociate_def {N : ℕ} {C : Set G} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) : (hC.postAssociate hN).carrier = C ^ (N - 1) := by rfl

/-- The underlying set of the Post associate `hC.postAssociate hN` is `C ^ (N - 1)`. -/
@[simp, norm_cast]
theorem IsNarySubgroup.coe_postAssociate {N : ℕ} {C : Set G} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) :
    ((hC.postAssociate hN : Subgroup G) : Set G) = C ^ (N - 1) := by rfl

@[simp, grind =]
lemma IsNarySubgroup.mem_postAssociate_iff {N : ℕ} {C : Set G} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) {x : G} :
    x ∈ hC.postAssociate hN ↔ x ∈ C ^ (N - 1) := by rfl

/-- The Post associate `hC.postAssociate hN` is contained in the Post cover `postCover C`. -/
theorem IsNarySubgroup.postAssociate_le_postCover {N : ℕ} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) : hC.postAssociate hN ≤ postCover C := by
  intro x hx
  rw [mem_postAssociate_iff] at hx
  rcases (mem_set_pow_iff_exists_list (N - 1) C x).mp hx with ⟨l, _, hmem, rfl⟩
  exact (postCover C).list_prod_mem fun y hy ↦ subset_postCover C (hmem y hy)

/-- Every element `b ∈ C` of an `N`-ary subgroup (`2 ≤ N`) represents `C` as the left coset
`b • (hC.postAssociate hN : Set G) = C`. -/
theorem IsNarySubgroup.smul_postAssociate_eq_self {N : ℕ} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) {b : G} (hb : b ∈ C) :
    b • (hC.postAssociate hN : Set G) = C := by
  rw [coe_postAssociate]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hmem : b * y ∈ C ^ N := by
      rw [show N = (N - 1) + 1 by omega, pow_succ']
      exact Set.mul_mem_mul hb hy
    exact hC.isMulNaryClosed.pow_subset hmem
  · intro x hx
    rw [mem_leftCoset_iff]
    obtain rfl | hN3 := eq_or_lt_of_le hN
    · rcases isNarySubgroup_two_iff.mp hC with ⟨H, rfl⟩
      simpa using H.mul_mem (H.inv_mem hb) hx
    · have hN3' : 3 ≤ N := Nat.succ_le_of_lt hN3
      rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
      exact Set.mul_mem_mul (inv_mem_pow_sub_two hN3' hC hb) hx

/-- Every `N`-ary subgroup (`2 ≤ N`) is a left coset in `G`. -/
theorem IsNarySubgroup.isMulCoset {N : ℕ} (hN : 2 ≤ N) (hC : IsNarySubgroup N C) :
    IsMulCoset C := by
  obtain ⟨b, hb⟩ := hC.nonempty
  exact ⟨b, hC.postAssociate hN, (hC.smul_postAssociate_eq_self hN hb).symm⟩

private lemma conj_mem_postAssociate_of_mem {N : ℕ} (hN : 2 ≤ N) (hC : IsNarySubgroup N C)
    {c h : G} (hc : c ∈ C) (hh : h ∈ hC.postAssociate hN) :
    c * h * c⁻¹ ∈ hC.postAssociate hN ∧ c⁻¹ * h * c ∈ hC.postAssociate hN := by
  have hch : c * h ∈ C := by
    rw [← hC.smul_postAssociate_eq_self hN hc]
    exact ⟨h, hh, rfl⟩
  have hhc : h * c ∈ C := by
    have hmem : h * c ∈ C ^ N := by
      rw [show N = (N - 1) + 1 by omega, pow_succ]
      exact Set.mul_mem_mul ((IsNarySubgroup.mem_postAssociate_iff hN hC).mp hh) hc
    exact hC.isMulNaryClosed.pow_subset hmem
  obtain rfl | hN3 := eq_or_lt_of_le hN
  · rcases isNarySubgroup_two_iff.mp hC with ⟨H, rfl⟩
    have hc' : c ∈ H := hc
    have hh' : h ∈ H := by simpa [IsNarySubgroup.mem_postAssociate_iff] using hh
    simp only [IsNarySubgroup.mem_postAssociate_iff]
    exact ⟨by simpa using H.mul_mem (H.mul_mem hc' hh') (H.inv_mem hc'),
      by simpa [mul_assoc] using H.mul_mem (H.inv_mem hc') (H.mul_mem hh' hc')⟩
  · have hN3' : 3 ≤ N := Nat.succ_le_of_lt hN3
    have hcinv : c⁻¹ ∈ C ^ (N - 2) := inv_mem_pow_sub_two hN3' hC hc
    constructor
    · rw [IsNarySubgroup.mem_postAssociate_iff, show N - 1 = (N - 2) + 1 by omega, pow_succ']
      exact Set.mul_mem_mul hch hcinv
    · rw [IsNarySubgroup.mem_postAssociate_iff, show N - 1 = (N - 2) + 1 by omega, pow_succ,
        mul_assoc]
      exact Set.mul_mem_mul hcinv hhc

/-- The Post associate `hC.postAssociate hN` is normal inside the Post cover `postCover C`. -/
instance IsNarySubgroup.instNormalPostAssociateSubgroupOfPostCover {N : ℕ} {C : Set G}
    (hN : 2 ≤ N) (hC : IsNarySubgroup N C) :
    ((hC.postAssociate hN).subgroupOf (postCover C)).Normal := by
  let H := hC.postAssociate hN
  let N_H : Subgroup G :=
    { carrier := {g : G | ∀ h ∈ H, g * h * g⁻¹ ∈ H ∧ g⁻¹ * h * g ∈ H}
      one_mem' := fun h hh ↦ by simpa using hh
      mul_mem' := fun {x y} hx hy h hh ↦
        ⟨by simpa [mul_assoc] using (hx (y * h * y⁻¹) (hy h hh).1).1,
         by simpa [mul_assoc] using (hy (x⁻¹ * h * x) (hx h hh).2).2⟩
      inv_mem' := fun {x} hx h hh ↦ by simpa using (hx h hh).symm }
  have hle : postCover C ≤ N_H := by
    rw [postCover_def, Subgroup.closure_le]
    exact fun c hc h hh ↦ conj_mem_postAssociate_of_mem hN hC hc hh
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_subgroupOf] at hn ⊢
  exact (hle g.2 (n : G) hn).1

/-- For any `N`-ary subgroup `C ⊆ G` (`2 ≤ N`), the quotient of the Post cover `postCover C` by
the Post associate `hC.postAssociate hN` is cyclic. -/
theorem IsNarySubgroup.isCyclic_postCover_quotient_postAssociate {N : ℕ} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) :
    IsCyclic (postCover C ⧸ (hC.postAssociate hN).subgroupOf (postCover C)) := by
  let H := hC.postAssociate hN
  let M := postCover C
  obtain ⟨b, hb⟩ := hC.nonempty
  let b' : M := ⟨b, subset_postCover C hb⟩
  let π : M →* M ⧸ H.subgroupOf M := QuotientGroup.mk' (H.subgroupOf M)
  let q₀ : M ⧸ H.subgroupOf M := π b'
  let K : Subgroup G := ((Subgroup.zpowers q₀).comap π).map M.subtype
  have hC_sub : C ⊆ (K : Set G) := by
    intro c hc
    have hc_coset : c ∈ b • (H : Set G) := (hC.smul_postAssociate_eq_self hN hb) ▸ hc
    rcases hc_coset with ⟨h, hh, rfl⟩
    let h' : M := ⟨h, hC.postAssociate_le_postCover hN hh⟩
    refine ⟨b' * h', ?_, rfl⟩
    rw [SetLike.mem_coe, mem_comap, map_mul,
      show π h' = 1 from (QuotientGroup.eq_one_iff _).mpr hh, mul_one]
    exact Subgroup.mem_zpowers q₀
  have hM_le : M ≤ K := by
    dsimp [M]
    rw [postCover_def, Subgroup.closure_le]
    exact hC_sub
  refine ⟨⟨q₀, fun q ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rcases hM_le x.2 with ⟨x', hx', hval⟩
  have hxx' : x' = x := Subtype.ext hval
  rw [hxx', SetLike.mem_coe, mem_comap] at hx'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx'
  exact ⟨k, hk⟩

/-- If `C ⊆ G` is an `N'`-ary subgroup (`2 ≤ N'`), then `C` is an `(N' + k * (N' - 1))`-ary
subgroup for every `k : ℕ`. -/
theorem IsNarySubgroup.add_mul_pred {N' : ℕ} (hN' : 2 ≤ N') (hC : IsNarySubgroup N' C)
    (k : ℕ) : IsNarySubgroup (N' + k * (N' - 1)) C := by
  obtain ⟨b, hb⟩ := hC.nonempty
  let H := hC.postAssociate hN'
  have hbH : b • (H : Set G) = C := hC.smul_postAssociate_eq_self hN' hb
  have hbpow : b ^ (N' - 1) ∈ H := by
    rw [IsNarySubgroup.mem_postAssociate_iff, mem_set_pow_iff_exists_list]
    exact ⟨List.replicate (N' - 1) b, List.length_replicate,
      fun x hx ↦ List.eq_of_mem_replicate hx ▸ hb, List.prod_replicate (N' - 1) b⟩
  have hexp : N' + k * (N' - 1) - 1 = (N' - 1) * (k + 1) :=
    calc N' + k * (N' - 1) - 1 = (N' - 1) + k * (N' - 1) := by omega
      _ = (N' - 1) * (k + 1) := by ring
  have hbpow' : b ^ (N' + k * (N' - 1) - 1) ∈ H := by
    rw [hexp, pow_mul]
    exact H.pow_mem hbpow (k + 1)
  rw [← hbH]
  exact isNarySubgroup_leftCoset_of_pow_mem (hC.postAssociate_le_postCover hN') (by omega)
    (subset_postCover C hb) hbpow'

/-! ### Strict arity, Post associate, and Post cover of a normal coset -/

/-- For `H ≤ K` with `H.subgroupOf K` normal in `K`, `b : K`, and `1 ≤ N'`, the left coset
`(b : G) • (H : Set G)` is closed under `N'`-ary multiplication if and only if the quotient order
`orderOf (QuotientGroup.mk b : K ⧸ H.subgroupOf K)` divides `N' - 1`. -/
theorem isMulNaryClosed_leftCoset_iff_orderOf_dvd {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] (b : K) {N' : ℕ} (hN' : 1 ≤ N') :
    IsMulNaryClosed N' ((b : G) • (H : Set G)) ↔
      orderOf (QuotientGroup.mk b : K ⧸ H.subgroupOf K) ∣ (N' - 1) := by
  rw [isMulNaryClosed_iff_pow_subset, leftCoset_pow_eq_pow_smul hLE b hN',
    orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf,
    SubmonoidClass.coe_pow]
  constructor
  · intro hsub
    have hmem : (b : G) ^ N' ∈ (b : G) • (H : Set G) :=
      hsub ⟨1, H.one_mem, mul_one _⟩
    rw [mem_leftCoset_iff, show N' = 1 + (N' - 1) by omega, pow_add, pow_one,
      inv_mul_cancel_left] at hmem
    exact hmem
  · intro hpow
    rw [show N' = 1 + (N' - 1) by omega, pow_add, pow_one, mul_smul,
      smul_coe_eq_self_of_mem hpow]

/-- If `H ≤ K` are subgroups of `G` with `H.subgroupOf K` normal in `K` and `b : K` has finite
order `m = orderOf (QuotientGroup.mk b)` in `K ⧸ H.subgroupOf K`, then `(b : G) • (H : Set G)` is
a strictly `(m + 1)`-ary subgroup of `G`. -/
theorem isStrictlyNarySubgroup_leftCoset_orderOf_succ {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] {b : K}
    (hb : IsOfFinOrder (QuotientGroup.mk b : K ⧸ H.subgroupOf K)) :
    IsStrictlyNarySubgroup (orderOf (QuotientGroup.mk b : K ⧸ H.subgroupOf K) + 1)
      ((b : G) • (H : Set G)) := by
  set m := orderOf (QuotientGroup.mk b : K ⧸ H.subgroupOf K)
  have hm_pos : 0 < m := hb.orderOf_pos
  have hpow_H : (b : G) ^ m ∈ H := by
    have hq : (QuotientGroup.mk (b ^ m) : K ⧸ H.subgroupOf K) = 1 := by
      rw [QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one _
    simpa using mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq)
  have hsub : IsNarySubgroup (m + 1) ((b : G) • (H : Set G)) :=
    isNarySubgroup_leftCoset_of_pow_mem hLE (by omega) b.2 (by simpa using hpow_H)
  rw [isStrictlyNarySubgroup_iff, isStrictlyNary_iff]
  refine ⟨hsub, ⟨by omega, hsub.isMulNaryClosed, fun N' hN' hlt hclosed ↦ ?_⟩⟩
  have hdvd : m ∣ (N' - 1) :=
    (isMulNaryClosed_leftCoset_iff_orderOf_dvd hLE b (by omega)).mp hclosed
  have hle : m ≤ N' - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- If `H ≤ K` with `H.subgroupOf K` normal in `K` and `QuotientGroup.mk b` has finite order `m`
in `K ⧸ H.subgroupOf K`, then the `m`-th pointwise power of `(b : G) • H` equals `H`. -/
theorem leftCoset_pow_orderOf_eq {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] {b : K}
    (hb : IsOfFinOrder (QuotientGroup.mk b : K ⧸ H.subgroupOf K)) :
    ((b : G) • (H : Set G)) ^ orderOf (QuotientGroup.mk b : K ⧸ H.subgroupOf K) =
      (H : Set G) := by
  set m := orderOf (QuotientGroup.mk b : K ⧸ H.subgroupOf K)
  have hm_pos : 1 ≤ m := hb.orderOf_pos
  rw [leftCoset_pow_eq_pow_smul hLE b hm_pos]
  have hpow_H : (b : G) ^ m ∈ H := by
    have hq : (QuotientGroup.mk (b ^ m) : K ⧸ H.subgroupOf K) = 1 := by
      rw [QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one _
    simpa using mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq)
  exact smul_coe_eq_self_of_mem hpow_H

/-- Whenever `H ≤ K` with `H.subgroupOf K` normal in `K`, `2 ≤ N`, and `(b : G) ^ (N - 1) ∈ H`,
the Post associate of `(b : G) • (H : Set G)` at arity `N` equals `H`. -/
theorem IsNarySubgroup.postAssociate_leftCoset_of_pow_mem {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] {b : K} {N : ℕ} (hN : 2 ≤ N)
    (hpow : (b : G) ^ (N - 1) ∈ H)
    (hC : IsNarySubgroup N ((b : G) • (H : Set G))) :
    hC.postAssociate hN = H := by
  apply SetLike.coe_injective
  rw [coe_postAssociate, leftCoset_pow_eq_pow_smul hLE b (by omega)]
  exact smul_coe_eq_self_of_mem hpow

/-- The Post associate of `(b : G) • (H : Set G)` at its strict arity
`orderOf (QuotientGroup.mk b : K ⧸ H.subgroupOf K) + 1` equals `H`. -/
theorem postAssociate_leftCoset_orderOf_succ {H K : Subgroup G} (hLE : H ≤ K)
    [(H.subgroupOf K).Normal] {b : K}
    (hb : IsOfFinOrder (QuotientGroup.mk b : K ⧸ H.subgroupOf K)) :
    (isStrictlyNarySubgroup_leftCoset_orderOf_succ hLE hb).isNarySubgroup.postAssociate
      (Nat.succ_le_succ hb.orderOf_pos) = H := by
  apply SetLike.coe_injective
  simpa using leftCoset_pow_orderOf_eq hLE hb

/-- The Post cover of any left coset `g • (H : Set G)` equals `Subgroup.closure (insert g H)`. -/
theorem postCover_leftCoset (g : G) (H : Subgroup G) :
    postCover (g • (H : Set G)) = Subgroup.closure (insert g (H : Set G)) := by
  rw [postCover_def]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨h, hh, rfl⟩
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Set.mem_insert g _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem g hh))
  · rw [Subgroup.closure_le]
    intro x hx
    have hg : g ∈ Subgroup.closure (g • (H : Set G)) :=
      Subgroup.subset_closure ⟨1, H.one_mem, mul_one g⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxH
    · exact hg
    · have hgh : g * x ∈ Subgroup.closure (g • (H : Set G)) :=
        Subgroup.subset_closure ⟨x, hxH, rfl⟩
      simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hgh

/-- The Post cover of any left coset `g • (H : Set G)` equals `Subgroup.zpowers g ⊔ H`. -/
theorem postCover_leftCoset_eq_zpowers_sup (g : G) (H : Subgroup G) :
    postCover (g • (H : Set G)) = Subgroup.zpowers g ⊔ H := by
  have hsingle : Subgroup.closure ({g} : Set G) = Subgroup.zpowers g :=
    le_antisymm
      ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers g)))
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure rfl))
  rw [postCover_leftCoset, Set.insert_eq, Subgroup.closure_union, hsingle, Subgroup.closure_eq]

end PostCoset

end Papers.arxiv_2606_23735
