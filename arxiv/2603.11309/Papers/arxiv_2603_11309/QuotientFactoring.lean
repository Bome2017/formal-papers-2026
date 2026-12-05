module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexa Gopaulsingh, "When are Two Subgroups
   Independent?", arXiv:2603.11309 (v2), https://arxiv.org/abs/2603.11309v2. Original paper
   copyright (c) 2026 Alexa Gopaulsingh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2603_11309.Defs

/-!
# Quotient Factorizations and Element-Writing Independent Sets

Formalizes Section 3 (lines 590–710) of Alexa Gopaulsingh,
*When are Two Subgroups Independent?* (`arXiv:2603.11309v2`,
`When_are_Two_Subgroups_Independent.tex`), covering pointwise
normal-closure factorizations of subgroup joins, quotient isomorphisms onto each factor via the
second isomorphism theorem, the converse for finite subgroups, a negative resolution of the
infinite-group question on `Multiplicative (ℕ →₀ ℤ)`, and preservation of element-writing
independent sets under unions of independent subgroups.

## Main declarations

- `Papers.arxiv_2603_11309.sup_normal_eq_mul_and_comm`: for a subgroup `H` and
  normal subgroup `N`, `N ⊔ H = N * H` and `N * H = H * N`.
- `Papers.arxiv_2603_11309.join_eq_normalClosure_mul_all`:
  `A ⊔ B = ⟨Conj(A)⟩ * B = B * ⟨Conj(A)⟩ = ⟨Conj(B)⟩ * A = A * ⟨Conj(B)⟩`.
- `Papers.arxiv_2603_11309.quotientNormalClosureInJoinEquiv`,
  `Papers.arxiv_2603_11309.quotient_join_by_normalClosure_equiv`:
  if `A` is `B`-separated, then `↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A`.
- `Papers.arxiv_2603_11309.quotient_join_equivs_of_isIndependent`:
  subgroup independence yields quotient isomorphisms `↥(A ⊔ B) ⧸ ⟨Conj(B)⟩ ≃* A` and
  `↥(A ⊔ B) ⧸ ⟨Conj(A)⟩ ≃* B`.
- `Papers.arxiv_2603_11309.isSeparatedFrom_of_finite_quotient_equiv`:
  converse to quotient factorization when `A` is finite.
- `Papers.arxiv_2603_11309.exists_infinite_quotient_equiv_not_isSeparatedFrom`: negative
  resolution of the infinite-group Question following `\label{T3.2}` (line 666).
- `Papers.arxiv_2603_11309.isIndependentSet_union_of_independent`,
  `Papers.arxiv_2603_11309.isSubgroupIndependentSet_union_of_independent`: the union of
  independent subsets of independent subgroups is an independent set.

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex`, Section 3:
  - Proposition `\label{P2.5}` (lines 598–602): `sup_normal_eq_mul_and_comm`.
  - Corollary `\label{C2.5}` (lines 604–618, duplicated in source):
    `join_eq_normalClosure_mul_all`.
  - Lemma `\label{FactoringL}` (lines 624–639): `quotientNormalClosureInJoinEquiv`,
    `quotient_join_by_normalClosure_equiv`.
  - Theorem `\label{FactoringT}` (lines 641–651): `quotient_join_equivs_of_isIndependent`.
  - Theorem `\label{T3.2}` (lines 655–664): `isSeparatedFrom_of_finite_quotient_equiv`.
  - Question (line 666, resolved negatively):
    `exists_infinite_quotient_equiv_not_isSeparatedFrom`.
  - Unlabelled Proposition (lines 686–704): `isIndependentSet_union_of_independent` (and
    subgroup-word counterpart `isSubgroupIndependentSet_union_of_independent`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

section JoinProductDecompositions

/-- If `N` is a normal subgroup of `G` and `H` is any subgroup of `G`, then
`(N ⊔ H : Set G) = N * H` and `(N : Set G) * H = H * N`. -/
theorem sup_normal_eq_mul_and_comm (H N : Subgroup G) [N.Normal] :
    ((N ⊔ H : Subgroup G) : Set G) = (N : Set G) * (H : Set G) ∧
      (N : Set G) * (H : Set G) = (H : Set G) * (N : Set G) :=
  ⟨normal_mul N H, (set_mul_normal_comm (H : Set G) N).symm⟩

private theorem top_eq_normalClosureOfIn_right_mul (A B : Subgroup G) :
    (Set.univ : Set ↥(A ⊔ B)) =
      (normalClosureOfIn B (A ⊔ B) : Set ↥(A ⊔ B)) * (A.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B)) := by
  have hsup : normalClosureOfIn B (A ⊔ B) ⊔ A.subgroupOf (A ⊔ B) = ⊤ :=
    sup_comm (normalClosureOfIn B (A ⊔ B)) (A.subgroupOf (A ⊔ B)) ▸
      sup_normalClosureOfIn_right_eq_top A B
  rw [← normal_mul (normalClosureOfIn B (A ⊔ B)) (A.subgroupOf (A ⊔ B)), hsup]
  rfl

private theorem top_eq_mul_normalClosureOfIn_right (A B : Subgroup G) :
    (Set.univ : Set ↥(A ⊔ B)) =
      (A.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B)) * (normalClosureOfIn B (A ⊔ B) : Set ↥(A ⊔ B)) := by
  rw [← mul_normal (A.subgroupOf (A ⊔ B)) (normalClosureOfIn B (A ⊔ B)),
    sup_normalClosureOfIn_right_eq_top A B]
  rfl

private theorem top_eq_normalClosureOfIn_left_mul (A B : Subgroup G) :
    (Set.univ : Set ↥(A ⊔ B)) =
      (normalClosureOfIn A (A ⊔ B) : Set ↥(A ⊔ B)) * (B.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B)) := by
  rw [← normal_mul (normalClosureOfIn A (A ⊔ B)) (B.subgroupOf (A ⊔ B)),
    sup_normalClosureOfIn_left_eq_top A B]
  rfl

private theorem top_eq_mul_normalClosureOfIn_left (A B : Subgroup G) :
    (Set.univ : Set ↥(A ⊔ B)) =
      (B.subgroupOf (A ⊔ B) : Set ↥(A ⊔ B)) * (normalClosureOfIn A (A ⊔ B) : Set ↥(A ⊔ B)) := by
  have hsup : B.subgroupOf (A ⊔ B) ⊔ normalClosureOfIn A (A ⊔ B) = ⊤ :=
    sup_comm (B.subgroupOf (A ⊔ B)) (normalClosureOfIn A (A ⊔ B)) ▸
      sup_normalClosureOfIn_left_eq_top A B
  rw [← mul_normal (B.subgroupOf (A ⊔ B)) (normalClosureOfIn A (A ⊔ B)), hsup]
  rfl

/-- The join `A ⊔ B` equals the pointwise product of either subgroup with the normal closure of the
other inside `A ⊔ B`, in both multiplication orders. -/
theorem join_eq_normalClosure_mul_all (A B : Subgroup G) :
    ((A ⊔ B : Subgroup G) : Set G) =
        ((normalClosureOfIn A (A ⊔ B)).map (A ⊔ B).subtype : Set G) * (B : Set G) ∧
      ((normalClosureOfIn A (A ⊔ B)).map (A ⊔ B).subtype : Set G) * (B : Set G) =
        (B : Set G) * ((normalClosureOfIn A (A ⊔ B)).map (A ⊔ B).subtype : Set G) ∧
      ((A ⊔ B : Subgroup G) : Set G) =
        ((normalClosureOfIn B (A ⊔ B)).map (A ⊔ B).subtype : Set G) * (A : Set G) ∧
      ((normalClosureOfIn B (A ⊔ B)).map (A ⊔ B).subtype : Set G) * (A : Set G) =
        (A : Set G) * ((normalClosureOfIn B (A ⊔ B)).map (A ⊔ B).subtype : Set G) := by
  have h1 : ((A ⊔ B : Subgroup G) : Set G) =
      ((normalClosureOfIn A (A ⊔ B)).map (A ⊔ B).subtype : Set G) * (B : Set G) := by
    ext x
    constructor
    · intro hx
      have htop : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈ (Set.univ : Set ↥(A ⊔ B)) := Set.mem_univ _
      rw [top_eq_normalClosureOfIn_left_mul] at htop
      rcases htop with ⟨n, hn, b, hb, hnb⟩
      exact ⟨n.1, ⟨n, hn, rfl⟩, b.1, hb, congrArg Subtype.val hnb⟩
    · rintro ⟨n, ⟨n', _, rfl⟩, b, hb, rfl⟩
      exact mul_mem n'.2 ((le_sup_right : B ≤ A ⊔ B) hb)
  have h2 : ((A ⊔ B : Subgroup G) : Set G) =
      (B : Set G) * ((normalClosureOfIn A (A ⊔ B)).map (A ⊔ B).subtype : Set G) := by
    ext x
    constructor
    · intro hx
      have htop : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈ (Set.univ : Set ↥(A ⊔ B)) := Set.mem_univ _
      rw [top_eq_mul_normalClosureOfIn_left] at htop
      rcases htop with ⟨b, hb, n, hn, hbn⟩
      exact ⟨b.1, hb, n.1, ⟨n, hn, rfl⟩, congrArg Subtype.val hbn⟩
    · rintro ⟨b, hb, n, ⟨n', _, rfl⟩, rfl⟩
      exact mul_mem ((le_sup_right : B ≤ A ⊔ B) hb) n'.2
  have h3 : ((A ⊔ B : Subgroup G) : Set G) =
      ((normalClosureOfIn B (A ⊔ B)).map (A ⊔ B).subtype : Set G) * (A : Set G) := by
    ext x
    constructor
    · intro hx
      have htop : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈ (Set.univ : Set ↥(A ⊔ B)) := Set.mem_univ _
      rw [top_eq_normalClosureOfIn_right_mul] at htop
      rcases htop with ⟨n, hn, a, ha, hna⟩
      exact ⟨n.1, ⟨n, hn, rfl⟩, a.1, ha, congrArg Subtype.val hna⟩
    · rintro ⟨n, ⟨n', _, rfl⟩, a, ha, rfl⟩
      exact mul_mem n'.2 ((le_sup_left : A ≤ A ⊔ B) ha)
  have h4 : ((A ⊔ B : Subgroup G) : Set G) =
      (A : Set G) * ((normalClosureOfIn B (A ⊔ B)).map (A ⊔ B).subtype : Set G) := by
    ext x
    constructor
    · intro hx
      have htop : (⟨x, hx⟩ : ↥(A ⊔ B)) ∈ (Set.univ : Set ↥(A ⊔ B)) := Set.mem_univ _
      rw [top_eq_mul_normalClosureOfIn_right] at htop
      rcases htop with ⟨a, ha, n, hn, han⟩
      exact ⟨a.1, ha, n.1, ⟨n, hn, rfl⟩, congrArg Subtype.val han⟩
    · rintro ⟨a, ha, n, ⟨n', _, rfl⟩, rfl⟩
      exact mul_mem ((le_sup_left : A ≤ A ⊔ B) ha) n'.2
  exact ⟨h1, h1.symm.trans h2, h3, h3.symm.trans h4⟩

end JoinProductDecompositions

section QuotientFactorizations

/-- When `A` is `B`-separated, factoring `↥(A ⊔ B)` by `normalClosureOfIn B (A ⊔ B)` yields an
explicit multiplicative equivalence onto `A`. -/
noncomputable def quotientNormalClosureInJoinEquiv (A B : Subgroup G)
    (hsep : IsSeparatedFrom A B) :
    ↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A := by
  let N := normalClosureOfIn B (A ⊔ B)
  let q := QuotientGroup.mk' N
  let f : A →* ↥(A ⊔ B) ⧸ N := q.comp (inclusion le_sup_left)
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at ha
    have haNC : inclusion le_sup_left a ∈ N := (QuotientGroup.ker_mk' N) ▸ ha
    have hainf : inclusion le_sup_left a ∈ A.subgroupOf (A ⊔ B) ⊓ N := ⟨a.2, haNC⟩
    have hbot := (isSeparatedFrom_iff A B).mp hsep
    rw [hbot, mem_bot] at hainf
    exact Subtype.ext (congrArg (fun x : ↥(A ⊔ B) ↦ (x : G)) hainf)
  have hf_surj : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
    have hy : y ∈ (A.subgroupOf (A ⊔ B) ⊔ N : Subgroup ↥(A ⊔ B)) :=
      sup_normalClosureOfIn_right_eq_top A B ▸ trivial
    rw [← SetLike.mem_coe, mul_normal (A.subgroupOf (A ⊔ B)) N] at hy
    rcases hy with ⟨a, ha, n, hn, rfl⟩
    refine ⟨⟨a.1, ha⟩, ?_⟩
    have hq1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    have hinc : inclusion (le_sup_left : A ≤ A ⊔ B) ⟨a.1, ha⟩ = a := Subtype.ext rfl
    change (QuotientGroup.mk' N) (inclusion le_sup_left ⟨a.1, ha⟩) =
      (QuotientGroup.mk' N) (a * n)
    rw [hinc, map_mul, hq1, mul_one]
  exact (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

@[simp]
theorem quotientNormalClosureInJoinEquiv_symm_apply (A B : Subgroup G)
    (hsep : IsSeparatedFrom A B) (a : A) :
    (quotientNormalClosureInJoinEquiv A B hsep).symm a =
      ((inclusion le_sup_left a : ↥(A ⊔ B)) : ↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B)) := by
  rfl

@[simp]
theorem quotientNormalClosureInJoinEquiv_mk_left (A B : Subgroup G)
    (hsep : IsSeparatedFrom A B) (a : A) :
    quotientNormalClosureInJoinEquiv A B hsep
      ((inclusion le_sup_left a : ↥(A ⊔ B)) : ↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B)) = a := by
  rw [← quotientNormalClosureInJoinEquiv_symm_apply A B hsep a, MulEquiv.apply_symm_apply]

/-- Symmetric quotient isomorphism: when `B` is `A`-separated, factoring `↥(A ⊔ B)` by
`normalClosureOfIn A (A ⊔ B)` yields a multiplicative equivalence onto `B`. -/
noncomputable def quotientNormalClosureInJoinEquivRight (A B : Subgroup G)
    (hsep : IsSeparatedFrom B A) :
    ↥(A ⊔ B) ⧸ normalClosureOfIn A (A ⊔ B) ≃* B := by
  let N := normalClosureOfIn A (A ⊔ B)
  let q := QuotientGroup.mk' N
  let f : B →* ↥(A ⊔ B) ⧸ N := q.comp (inclusion le_sup_right)
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro b hb
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hb
    have hbNC : inclusion le_sup_right b ∈ N := (QuotientGroup.ker_mk' N) ▸ hb
    have hbinf : inclusion le_sup_right b ∈ B.subgroupOf (A ⊔ B) ⊓ N := ⟨b.2, hbNC⟩
    have hbot := (inf_normalClosureOfIn_left_eq_bot_iff A B).mpr hsep
    rw [hbot, mem_bot] at hbinf
    exact Subtype.ext (congrArg (fun x : ↥(A ⊔ B) ↦ (x : G)) hbinf)
  have hf_surj : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
    have hy : y ∈ (B.subgroupOf (A ⊔ B) ⊔ N : Subgroup ↥(A ⊔ B)) :=
      sup_comm (B.subgroupOf (A ⊔ B)) N ▸ sup_normalClosureOfIn_left_eq_top A B ▸ trivial
    rw [← SetLike.mem_coe, mul_normal (B.subgroupOf (A ⊔ B)) N] at hy
    rcases hy with ⟨b, hb, n, hn, rfl⟩
    refine ⟨⟨b.1, hb⟩, ?_⟩
    have hq1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    have hinc : inclusion (le_sup_right : B ≤ A ⊔ B) ⟨b.1, hb⟩ = b := Subtype.ext rfl
    change (QuotientGroup.mk' N) (inclusion le_sup_right ⟨b.1, hb⟩) =
      (QuotientGroup.mk' N) (b * n)
    rw [hinc, map_mul, hq1, mul_one]
  exact (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

/-- Explicit formula for the inverse of `quotientNormalClosureInJoinEquivRight`. -/
@[simp]
theorem quotientNormalClosureInJoinEquivRight_symm_apply (A B : Subgroup G)
    (hsep : IsSeparatedFrom B A) (b : B) :
    (quotientNormalClosureInJoinEquivRight A B hsep).symm b =
      ((inclusion le_sup_right b : ↥(A ⊔ B)) : ↥(A ⊔ B) ⧸ normalClosureOfIn A (A ⊔ B)) := by
  rfl

/-- `quotientNormalClosureInJoinEquivRight` sends the coset of `b ∈ B` back to `b`. -/
@[simp]
theorem quotientNormalClosureInJoinEquivRight_mk_right (A B : Subgroup G)
    (hsep : IsSeparatedFrom B A) (b : B) :
    quotientNormalClosureInJoinEquivRight A B hsep
      ((inclusion le_sup_right b : ↥(A ⊔ B)) : ↥(A ⊔ B) ⧸ normalClosureOfIn A (A ⊔ B)) = b := by
  rw [← quotientNormalClosureInJoinEquivRight_symm_apply A B hsep b, MulEquiv.apply_symm_apply]

/-- If `A` is `B`-separated, then factoring `A ⊔ B` by `normalClosureOfIn B (A ⊔ B)` yields a group
isomorphic to `A`. -/
theorem quotient_join_by_normalClosure_equiv {A B : Subgroup G} (hsep : IsSeparatedFrom A B) :
    Nonempty (↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A) :=
  ⟨quotientNormalClosureInJoinEquiv A B hsep⟩

private theorem isSeparatedFrom_of_isIndependent_aux {A B : Subgroup G}
    (h : IsIndependent A B) : IsSeparatedFrom A B := by
  rw [isIndependent_iff] at h
  obtain ⟨γ, hA, hB⟩ := (isJoinCompatible_iff A B _ _).mp (h (MonoidHom.id A) 1)
  rw [isSeparatedFrom_iff, eq_bot_iff]
  rintro x ⟨hxA, hxNC⟩
  have hNC_ker : normalClosureOfIn B (A ⊔ B) ≤ γ.ker := by
    rw [normalClosureOfIn_le_iff]
    intro b hb
    have hb' := DFunLike.congr_fun hB ⟨b.1, hb⟩
    have hinc : inclusion (le_sup_right : B ≤ A ⊔ B) ⟨b.1, hb⟩ = b := Subtype.ext rfl
    simpa [hinc] using hb'
  have hγx : γ x = 1 := hNC_ker hxNC
  have hx_id : γ x = x := by
    have ha' := DFunLike.congr_fun hA ⟨x.1, hxA⟩
    have hinc : inclusion (le_sup_left : A ≤ A ⊔ B) ⟨x.1, hxA⟩ = x := Subtype.ext rfl
    simpa [hinc] using ha'
  exact hx_id.symm.trans hγx

/-- If `A` and `B` are independent subgroups, then factoring `A ⊔ B` by
`normalClosureOfIn B (A ⊔ B)` gives `A` and factoring `A ⊔ B` by `normalClosureOfIn A (A ⊔ B)`
gives `B`. -/
theorem quotient_join_equivs_of_isIndependent {A B : Subgroup G} (h : IsIndependent A B) :
    Nonempty (↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A) ∧
      Nonempty (↥(A ⊔ B) ⧸ normalClosureOfIn A (A ⊔ B) ≃* B) :=
  ⟨⟨quotientNormalClosureInJoinEquiv A B (isSeparatedFrom_of_isIndependent_aux h)⟩,
   ⟨quotientNormalClosureInJoinEquivRight A B
     (isSeparatedFrom_of_isIndependent_aux ((isIndependent_comm A B).mp h))⟩⟩

/-- Converse to quotient factorization for finite subgroups: if `A` is finite and
`(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A`, then `A` is `B`-separated (finiteness of `B` is not
required). -/
theorem isSeparatedFrom_of_finite_quotient_equiv (A B : Subgroup G) [Finite A]
    (h : Nonempty (↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A)) :
    IsSeparatedFrom A B := by
  classical
  rcases h with ⟨e⟩
  let N := normalClosureOfIn B (A ⊔ B)
  let H := A.subgroupOf (A ⊔ B)
  have hsup : H ⊔ N = ⊤ := sup_normalClosureOfIn_right_eq_top A B
  let f : A →* ↥(A ⊔ B) ⧸ N := (QuotientGroup.mk' N).comp (inclusion le_sup_left)
  have hf_surj : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
    have hy : y ∈ (H ⊔ N : Subgroup ↥(A ⊔ B)) := hsup ▸ trivial
    rw [← SetLike.mem_coe, mul_normal H N] at hy
    rcases hy with ⟨a, ha, n, hn, rfl⟩
    refine ⟨⟨a.1, ha⟩, ?_⟩
    have hq1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    have hinc : inclusion (le_sup_left : A ≤ A ⊔ B) ⟨a.1, ha⟩ = a := Subtype.ext rfl
    change QuotientGroup.mk' N (inclusion le_sup_left ⟨a.1, ha⟩) = QuotientGroup.mk' N (a * n)
    rw [hinc, map_mul, hq1, mul_one]
  let eker : ↥A ⧸ f.ker ≃* ↥(A ⊔ B) ⧸ N := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
  have hcard : Nat.card (↥A ⧸ f.ker) = Nat.card A :=
    Nat.card_congr (eker.trans e).toEquiv
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hcard_ker : Nat.card f.ker = 1 := by
    rw [hcard] at hlag
    have hmul : Nat.card A * Nat.card f.ker = Nat.card A * 1 := by
      simpa using hlag.symm
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have hker_bot : f.ker = ⊥ := by
    have : Finite f.ker := Subtype.finite
    rw [eq_bot_iff]
    intro x hx
    have hsub : Subsingleton f.ker := (Nat.card_eq_one_iff_unique.mp hcard_ker).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : f.ker) 1)
  rw [isSeparatedFrom_iff, eq_bot_iff]
  rintro x ⟨hxH, hxN⟩
  have hmem_ker : (⟨x.1, hxH⟩ : A) ∈ f.ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have hinc : inclusion (le_sup_left : A ≤ A ⊔ B) ⟨x.1, hxH⟩ = x := Subtype.ext rfl
    rw [hinc]
    exact (QuotientGroup.eq_one_iff x).mpr hxN
  rw [hker_bot, mem_bot] at hmem_ker
  exact Subtype.ext (congrArg (fun a : A ↦ (a : G)) hmem_ker)

/-- In the infinite free abelian group `Multiplicative (ℕ →₀ ℤ)`, taking `A = ⊤` and
`B = zpowers e₀` yields `(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A` even though `A` is not
`B`-separated, resolving negatively the infinite-group converse question. -/
theorem exists_infinite_quotient_equiv_not_isSeparatedFrom :
    ∃ (A B : Subgroup (Multiplicative (ℕ →₀ ℤ))),
      Nonempty (↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B) ≃* A) ∧ ¬ IsSeparatedFrom A B := by
  let e₀ : Multiplicative (ℕ →₀ ℤ) := Multiplicative.ofAdd (Finsupp.single 0 1)
  let A : Subgroup (Multiplicative (ℕ →₀ ℤ)) := ⊤
  let B : Subgroup (Multiplicative (ℕ →₀ ℤ)) := zpowers e₀
  refine ⟨A, B, ?_, ?_⟩
  · let shiftAdd : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) :=
      Finsupp.liftAddHom (fun n : ℕ ↦ match n with
        | 0 => 0
        | k + 1 =>
          { toFun := fun c ↦ Finsupp.single k c
            map_zero' := Finsupp.single_zero k
            map_add' := fun c₁ c₂ ↦ Finsupp.single_add k c₁ c₂ })
    let shift : Multiplicative (ℕ →₀ ℤ) →* Multiplicative (ℕ →₀ ℤ) :=
      AddMonoidHom.toMultiplicative shiftAdd
    have hshift_eval : ∀ (g : ℕ →₀ ℤ) (k : ℕ), shiftAdd g k = g (k + 1) := by
      intro g k
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | single m c =>
        cases m with
        | zero => simp [shiftAdd]
        | succ m => simp [shiftAdd, Finsupp.single_apply]
    have hshift_single_zero : shift e₀ = 1 := by
      change Multiplicative.ofAdd (shiftAdd (Finsupp.single 0 1)) = 1
      simp [shiftAdd]
    have hshift_surj : Function.Surjective shift := by
      intro y
      induction y using Multiplicative.rec with | ofAdd f =>
      refine ⟨Multiplicative.ofAdd (f.mapDomain Nat.succ), ?_⟩
      change Multiplicative.ofAdd (shiftAdd (f.mapDomain Nat.succ)) = Multiplicative.ofAdd f
      congr 1
      ext k
      rw [hshift_eval]
      exact Finsupp.mapDomain_apply_of_injective Nat.succ_injective f k
    have hshift_ker : shift.ker = B := by
      ext x
      induction x using Multiplicative.rec with | ofAdd f =>
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (shiftAdd f) = 1 ↔ Multiplicative.ofAdd f ∈ zpowers e₀
      constructor
      · intro h0
        have hf0 : shiftAdd f = 0 := Multiplicative.ofAdd.injective h0
        have hzero : ∀ k : ℕ, f (k + 1) = 0 := by
          intro k
          have := congrArg (fun g : ℕ →₀ ℤ ↦ g k) hf0
          simpa [hshift_eval] using this
        have hsmul : ∀ c : ℤ, c • Finsupp.single (0 : ℕ) (1 : ℤ) = Finsupp.single 0 c := by
          intro c
          induction c using Int.induction_on with
          | zero => simp
          | succ n ih => rw [add_smul, ih, one_smul, Finsupp.single_add]
          | pred n ih =>
            rw [sub_smul, ih, one_smul]
            ext k
            simp [Finsupp.single_apply]
        refine ⟨f 0, ?_⟩
        change Multiplicative.ofAdd (f 0 • Finsupp.single 0 (1 : ℤ)) = Multiplicative.ofAdd f
        rw [hsmul]
        congr 1
        ext n
        cases n with
        | zero => simp
        | succ k => simp [hzero k]
      · rintro ⟨m, hm⟩
        have hmx : Multiplicative.ofAdd f = e₀ ^ m := hm.symm
        change shift (Multiplicative.ofAdd f) = 1
        rw [hmx, map_zpow, hshift_single_zero, one_zpow]
    let eTop : ↥(A ⊔ B) ≃* Multiplicative (ℕ →₀ ℤ) :=
      (MulEquiv.subgroupCongr (top_sup_eq B)).trans Subgroup.topEquiv
    let φ : ↥(A ⊔ B) →* ↥A :=
      Subgroup.topEquiv.symm.toMonoidHom.comp (shift.comp eTop.toMonoidHom)
    have hφ_surj : Function.Surjective φ :=
      Subgroup.topEquiv.symm.surjective.comp (hshift_surj.comp eTop.surjective)
    have hφ_ker : φ.ker = normalClosureOfIn B (A ⊔ B) := by
      have hB_norm : (B.subgroupOf (A ⊔ B)).Normal := ⟨fun n hn g ↦ by
        rw [mem_subgroupOf] at hn ⊢
        simpa [mul_comm, mul_assoc] using hn⟩
      rw [normalClosureOfIn_eq_subgroupOf B (A ⊔ B) hB_norm]
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.map_eq_one_iff, mem_subgroupOf]
      change x ∈ shift.ker ↔ x ∈ B
      rw [hshift_ker]
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)⟩
  · intro hsep
    have he₀ : (⟨e₀, (le_sup_right : B ≤ A ⊔ B) (mem_zpowers e₀)⟩ : ↥(A ⊔ B)) ∈
        A.subgroupOf (A ⊔ B) ⊓ normalClosureOfIn B (A ⊔ B) :=
      ⟨trivial, subset_normalClosureOfIn (mem_zpowers e₀)⟩
    have hbot := (isSeparatedFrom_iff A B).mp hsep
    rw [hbot, mem_bot] at he₀
    have hval : e₀ = 1 := congrArg (fun z : ↥(A ⊔ B) ↦ (z : Multiplicative (ℕ →₀ ℤ))) he₀
    have h0 : (Finsupp.single (0 : ℕ) (1 : ℤ)) 0 = (0 : ℕ →₀ ℤ) 0 :=
      congrArg (fun g : ℕ →₀ ℤ ↦ g 0) (Multiplicative.ofAdd.injective hval)
    simp at h0

end QuotientFactorizations

section IndependentSetUnions

private theorem isJoinCompatible_id_one_of_isSeparatedFrom_aux {A B : Subgroup G}
    (hsep : IsSeparatedFrom A B) : IsJoinCompatible A B (MonoidHom.id A) 1 := by
  rw [isJoinCompatible_iff]
  let q := QuotientGroup.mk' (normalClosureOfIn B (A ⊔ B))
  let e := quotientNormalClosureInJoinEquiv A B hsep
  refine ⟨(inclusion le_sup_left).comp (e.toMonoidHom.comp q), ?_, ?_⟩
  · ext a
    change ((inclusion le_sup_left) (e ((inclusion le_sup_left a : ↥(A ⊔ B)) :
      ↥(A ⊔ B) ⧸ normalClosureOfIn B (A ⊔ B))) : G) = (a : G)
    rw [quotientNormalClosureInJoinEquiv_mk_left A B hsep a]
    rfl
  · ext b
    have hb : q (inclusion le_sup_right b) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosureOfIn b.2)
    simp [MonoidHom.comp_apply, q, hb]

/-- If `A` and `B` are mutually separated, then the union of independent subsets `A' ⊆ A` and
`B' ⊆ B` is an independent set. -/
theorem isIndependentSet_union_of_isSeparatedFrom {A B : Subgroup G}
    (hAB : IsSeparatedFrom A B) (hBA : IsSeparatedFrom B A)
    {A' B' : Set G} (hA'sub : A' ⊆ A) (hB'sub : B' ⊆ B)
    (hA' : IsIndependentSet A') (hB' : IsIndependentSet B') :
    IsIndependentSet (A' ∪ B') := by
  have push_one_side : ∀ {X Y : Subgroup G} {X' Y' : Set G},
      IsSeparatedFrom X Y → X' ⊆ X → Y' ⊆ Y → IsIndependentSet X' →
      ∀ g ∈ X', g ∉ Submonoid.closure ((X' ∪ Y') \ {g}) := by
    intro X Y X' Y' hsep hXsub hYsub hX' g hg hmem
    obtain ⟨γ, hX, hY⟩ :=
      (isJoinCompatible_iff X Y _ _).mp (isJoinCompatible_id_one_of_isSeparatedFrom_aux hsep)
    let S₁ : Set ↥(X ⊔ Y) := { z : ↥(X ⊔ Y) | (z : G) ∈ (X' ∪ Y') \ {g} }
    let S₂ : Set ↥(X ⊔ Y) := { z : ↥(X ⊔ Y) | (z : G) ∈ X' \ {g} }
    have hmem_sub : (⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ : ↥(X ⊔ Y)) ∈
        Submonoid.closure S₁ := by
      have hmap : ((X' ∪ Y') \ {g}) ⊆ (Submonoid.closure S₁).map (X ⊔ Y).subtype := by
        intro u ⟨hu, hne⟩
        have huJ : u ∈ X ⊔ Y := by
          rcases hu with huX | huY
          · exact (le_sup_left : X ≤ X ⊔ Y) (hXsub huX)
          · exact (le_sup_right : Y ≤ X ⊔ Y) (hYsub huY)
        exact ⟨⟨u, huJ⟩, Submonoid.subset_closure ⟨hu, hne⟩, rfl⟩
      rcases Submonoid.closure_le.mpr hmap hmem with ⟨z, hz, hzg⟩
      have hz' : z = ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ := Subtype.ext hzg
      exact hz' ▸ hz
    have himg : γ '' S₁ ⊆ (Submonoid.closure S₂ : Set ↥(X ⊔ Y)) := by
      rintro _ ⟨z, hz, rfl⟩
      rcases hz.1 with hzX | hzY
      · have hzg : z = inclusion le_sup_left ⟨z.1, hXsub hzX⟩ := Subtype.ext rfl
        rw [hzg]
        have hγz := DFunLike.congr_fun hX ⟨z.1, hXsub hzX⟩
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hγz
        rw [hγz]
        exact Submonoid.subset_closure ⟨hzX, hz.2⟩
      · have hzg : z = inclusion le_sup_right ⟨z.1, hYsub hzY⟩ := Subtype.ext rfl
        rw [hzg]
        have hγz := DFunLike.congr_fun hY ⟨z.1, hYsub hzY⟩
        simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at hγz
        rw [hγz]
        exact Submonoid.one_mem _
    have hγmem : γ ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ ∈ Submonoid.closure S₂ := by
      have hle : Submonoid.closure S₁ ≤ (Submonoid.closure S₂).comap γ := by
        rw [Submonoid.closure_le]
        exact fun z hz ↦ himg ⟨z, hz, rfl⟩
      exact hle hmem_sub
    have hγg : γ ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ =
        ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ := by
      have hinc : (⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ : ↥(X ⊔ Y)) =
          inclusion le_sup_left ⟨g, hXsub hg⟩ := Subtype.ext rfl
      rw [hinc]
      simpa using DFunLike.congr_fun hX ⟨g, hXsub hg⟩
    rw [hγg] at hγmem
    have hGmem : g ∈ Submonoid.closure (X' \ {g}) := by
      have hsub : Submonoid.closure S₂ ≤
          (Submonoid.closure (X' \ {g})).comap (X ⊔ Y).subtype := by
        rw [Submonoid.closure_le]
        exact fun z hz ↦ Submonoid.subset_closure hz
      exact hsub hγmem
    exact (isIndependentSet_iff X').mp hX' g hg hGmem
  rw [isIndependentSet_iff]
  intro g hg
  rcases hg with hgA | hgB
  · exact push_one_side hAB hA'sub hB'sub hA' g hgA
  · rw [Set.union_comm]
    exact push_one_side hBA hB'sub hA'sub hB' g hgB

/-- If `A` and `B` are independent subgroups, then the union of independent subsets `A' ⊆ A` and
`B' ⊆ B` is an independent set. -/
theorem isIndependentSet_union_of_independent {A B : Subgroup G} (h : IsIndependent A B)
    {A' B' : Set G} (hA'sub : A' ⊆ A) (hB'sub : B' ⊆ B)
    (hA' : IsIndependentSet A') (hB' : IsIndependentSet B') :
    IsIndependentSet (A' ∪ B') :=
  isIndependentSet_union_of_isSeparatedFrom
    (isSeparatedFrom_of_isIndependent_aux h)
    (isSeparatedFrom_of_isIndependent_aux ((isIndependent_comm A B).mp h))
    hA'sub hB'sub hA' hB'

/-- Subgroup-generation counterpart: if `A` and `B` are independent subgroups, then the union of
subgroup-independent subsets `A' ⊆ A` and `B' ⊆ B` is subgroup-independent. -/
theorem isSubgroupIndependentSet_union_of_independent {A B : Subgroup G} (h : IsIndependent A B)
    {A' B' : Set G} (hA'sub : A' ⊆ A) (hB'sub : B' ⊆ B)
    (hA' : IsSubgroupIndependentSet A') (hB' : IsSubgroupIndependentSet B') :
    IsSubgroupIndependentSet (A' ∪ B') := by
  have push_one_side : ∀ {X Y : Subgroup G} {X' Y' : Set G},
      IsIndependent X Y → X' ⊆ X → Y' ⊆ Y → IsSubgroupIndependentSet X' →
      ∀ g ∈ X', g ∉ Subgroup.closure ((X' ∪ Y') \ {g}) := by
    intro X Y X' Y' hind hXsub hYsub hX' g hg hmem
    obtain ⟨γ, hX, hY⟩ := (isJoinCompatible_iff X Y _ _).mp
      ((isIndependent_iff X Y).mp hind (MonoidHom.id X) 1)
    let S₁ : Set ↥(X ⊔ Y) := { z : ↥(X ⊔ Y) | (z : G) ∈ (X' ∪ Y') \ {g} }
    let S₂ : Set ↥(X ⊔ Y) := { z : ↥(X ⊔ Y) | (z : G) ∈ X' \ {g} }
    have hmem_sub : (⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ : ↥(X ⊔ Y)) ∈
        Subgroup.closure S₁ := by
      have hmap : ((X' ∪ Y') \ {g}) ⊆ (Subgroup.closure S₁).map (X ⊔ Y).subtype := by
        intro u ⟨hu, hne⟩
        have huJ : u ∈ X ⊔ Y := by
          rcases hu with huX | huY
          · exact (le_sup_left : X ≤ X ⊔ Y) (hXsub huX)
          · exact (le_sup_right : Y ≤ X ⊔ Y) (hYsub huY)
        exact ⟨⟨u, huJ⟩, Subgroup.subset_closure ⟨hu, hne⟩, rfl⟩
      have hle :
          Subgroup.closure ((X' ∪ Y') \ {g}) ≤ (Subgroup.closure S₁).map (X ⊔ Y).subtype := by
        rw [Subgroup.closure_le]
        exact hmap
      rcases hle hmem with ⟨z, hz, hzg⟩
      have hz' : z = ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ := Subtype.ext hzg
      exact hz' ▸ hz
    have hle : Subgroup.closure S₁ ≤ (Subgroup.closure S₂).comap γ := by
      rw [Subgroup.closure_le]
      intro z hz
      rcases hz.1 with hzX | hzY
      · have hzg : z = inclusion le_sup_left ⟨z.1, hXsub hzX⟩ := Subtype.ext rfl
        change γ z ∈ Subgroup.closure S₂
        rw [hzg]
        have hγz := DFunLike.congr_fun hX ⟨z.1, hXsub hzX⟩
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hγz
        rw [hγz]
        exact Subgroup.subset_closure ⟨hzX, hz.2⟩
      · have hzg : z = inclusion le_sup_right ⟨z.1, hYsub hzY⟩ := Subtype.ext rfl
        change γ z ∈ Subgroup.closure S₂
        rw [hzg]
        have hγz := DFunLike.congr_fun hY ⟨z.1, hYsub hzY⟩
        simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at hγz
        rw [hγz]
        exact Subgroup.one_mem _
    have hγmem : γ ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ ∈ Subgroup.closure S₂ :=
      hle hmem_sub
    have hγg : γ ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ =
        ⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ := by
      have hinc : (⟨g, (le_sup_left : X ≤ X ⊔ Y) (hXsub hg)⟩ : ↥(X ⊔ Y)) =
          inclusion le_sup_left ⟨g, hXsub hg⟩ := Subtype.ext rfl
      rw [hinc]
      simpa using DFunLike.congr_fun hX ⟨g, hXsub hg⟩
    rw [hγg] at hγmem
    have hGmem : g ∈ Subgroup.closure (X' \ {g}) := by
      have hsub : Subgroup.closure S₂ ≤
          (Subgroup.closure (X' \ {g})).comap (X ⊔ Y).subtype := by
        rw [Subgroup.closure_le]
        exact fun z hz ↦ Subgroup.subset_closure hz
      exact hsub hγmem
    exact (isSubgroupIndependentSet_iff X').mp hX' g hg hGmem
  rw [isSubgroupIndependentSet_iff]
  intro g hg
  rcases hg with hgA | hgB
  · exact push_one_side h hA'sub hB'sub hA' g hgA
  · rw [Set.union_comm]
    exact push_one_side ((isIndependent_comm A B).mp h) hB'sub hA'sub hB' g hgB

end IndependentSetUnions

end Papers.arxiv_2603_11309
