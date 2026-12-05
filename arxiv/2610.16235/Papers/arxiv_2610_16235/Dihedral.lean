module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Nasrin Soltankhah,
and Mohsen Ghasemi, "Subgroup Perfect Codes in Bi-Cayley Graphs", arXiv:2610.16235 (v1),
https://arxiv.org/abs/2610.16235. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_16235.Preliminaries
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.GroupTheory.Coset.Transversal
import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup

/-!
# Subgroup Perfect Codes of Dihedral Groups

Presentation relations, subgroup classification, regular diagonal subgroup perfect codes, and two
infinite non-abelian families of distinct-subgroup perfect codes $H_0 \cup K_1$ ($H \ne K$) in
bi-Cayley graphs over finite dihedral groups $D_{2n}$ (`DihedralGroup n`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2610_16235`.

- **Dihedral presentation, reflection subgroups, and subgroup classification**:
  `dihedral_sr_sq`, `dihedral_r_mul_sr_sq`, `dihedral_coe_zpowers_sr`,
  `dihedral_presentation_relations`, `dihedral_r_one_pow_div_two_mul_sr_zero`,
  `dihedral_coe_zpowers_sr_div_two`, `dihedral_inv_r_div_two`,
  `dihedral_eq_zpowers_r_or_eq_closure_r_sr`,
  `dihedral_eq_zpowers_r_one_pow_or_eq_closure`,
  `dihedral_zpowers_sr_zero_ne_zpowers_sr_div_two`.
- **Diagonal subgroup perfect codes in regular bi-Cayley graphs**:
  `exists_isPerfectCode_and_isRegularOfDegree_biCayley_empty`,
  `isBiCayleyPerfectCode_diag_of_finiteIndex`,
  `exists_isPerfectCode_and_isRegularOfDegree_biCayley_dihedral`,
  `isBiCayleyPerfectCode_dihedral_diag`.
- **Reflection-and-trivial subgroup family $\{1, b\}_0 \cup \{1\}_1$**:
  `isPerfectCode_biCayley_dihedral_zpowers_sr_bot`,
  `isBiCayleyPerfectCode_dihedral_zpowers_sr_bot`,
  `isBiCayleyPerfectCode_dihedral_pair_sr_singleton_one`,
  `exists_nonempty_cross_isPerfectCode_biCayley_bot_left_dihedral`.
- **Antipodal-reflection subgroup family $\{1, b\}_0 \cup \{1, a^{n/2} b\}_1$ for even $n$**
 :
  `isPerfectCode_biCayley_dihedral_even_reflections_of_two_le`,
  `isPerfectCode_biCayley_dihedral_even_reflections`,
  `isBiCayleyPerfectCode_dihedral_even_reflections`,
  `isBiCayleyPerfectCode_dihedral_even_pair_sr`.
- **Concrete intended-domain benchmarks on $D_{10}$, $D_8$, and $D_{12}$**:
  `isPerfectCode_and_connected_biCayley_dihedral_five`,
  `isPerfectCode_biCayley_dihedral_four_reflections`,
  `isPerfectCode_and_connected_biCayley_dihedral_six`.

## Source correspondence

Formalizes Subsection 3.2 (`\label{Dihedral}`, lines 442–462) and Example 3.3 (lines 200–205) of
`arXiv:2610.16235v1`
(`subgroupPerfectCodesBi-CayleyGraphs.tex`):
- Presentation $D_{2n} = \langle a, b \mid a^n = b^2 = (ab)^2 = e \rangle$ and reflection carrier
  identities (lines 444–445, 450, 457):
  `dihedral_sr_sq`, `dihedral_r_mul_sr_sq`, `dihedral_coe_zpowers_sr`,
  `dihedral_presentation_relations`, `dihedral_r_one_pow_div_two_mul_sr_zero`,
  `dihedral_coe_zpowers_sr_div_two`.
- Subgroup classification of $D_{2n}$ into $\langle a^t \rangle$ ($t \mid n$) and
  $\langle a^t, a^s b \rangle$ ($t \mid n$, $0 \le s \le t - 1$) (lines 446–448):
  `dihedral_eq_zpowers_r_or_eq_closure_r_sr`,
  `dihedral_eq_zpowers_r_one_pow_or_eq_closure`.
- Regular bi-Cayley perfect code realization of $H_0 \cup H_1$ for every $H \le D_{2n}$
  (`\cite[Corollary 5.3]{Wang-2026}`, line 448):
  `exists_isPerfectCode_and_isRegularOfDegree_biCayley_empty`,
  `isBiCayleyPerfectCode_diag_of_finiteIndex`,
  `exists_isPerfectCode_and_isRegularOfDegree_biCayley_dihedral`,
  `isBiCayleyPerfectCode_dihedral_diag`.
- Proposition 3.20 (`\label{Di-Pro1}`, lines 449–454):
  `isPerfectCode_biCayley_dihedral_zpowers_sr_bot`,
  `isBiCayleyPerfectCode_dihedral_zpowers_sr_bot`,
  `isBiCayleyPerfectCode_dihedral_pair_sr_singleton_one`.
- Non-abelian failure remark for Proposition 3.7 (`\label{AbeliSEmpty}`, line 455):
  `exists_nonempty_cross_isPerfectCode_biCayley_bot_left_dihedral`.
- Proposition 3.21 (unlabelled, lines 456–461) and Example 3.3 ($D_{12}$, lines 200–205):
  `dihedral_zpowers_sr_zero_ne_zpowers_sr_div_two`,
  `isPerfectCode_biCayley_dihedral_even_reflections_of_two_le`,
  `isPerfectCode_biCayley_dihedral_even_reflections`,
  `isBiCayleyPerfectCode_dihedral_even_reflections`,
  `isBiCayleyPerfectCode_dihedral_even_pair_sr`,
  `isPerfectCode_biCayley_dihedral_four_reflections`,
  `isPerfectCode_and_connected_biCayley_dihedral_six`.
- Concrete $D_{10}$ instantiation of Proposition 3.20:
  `isPerfectCode_and_connected_biCayley_dihedral_five`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Dihedral Presentation, Reflection Subgroups, and Subgroup Classification -/

namespace Papers.arxiv_2610_16235

open SimpleGraph

section PresentationAndSubgroups

open DihedralGroup

/-- Every reflection `sr i` in `DihedralGroup n` has square `1`. -/
@[local simp]
theorem dihedral_sr_sq {n : ℕ} (i : ZMod n) : (sr i : DihedralGroup n) ^ 2 = 1 := by
  rw [sq, sr_mul_self]

/-- For every rotation `r i` and reflection `sr j` in `DihedralGroup n`, `(r i * sr j) ^ 2 = 1`. -/
theorem dihedral_r_mul_sr_sq {n : ℕ} (i j : ZMod n) : (r i * sr j : DihedralGroup n) ^ 2 = 1 := by
  rw [r_mul_sr, dihedral_sr_sq]

/-- The cyclic subgroup generated by a reflection `sr i` has carrier `{1, sr i}`. -/
@[local simp]
theorem dihedral_coe_zpowers_sr {n : ℕ} (i : ZMod n) :
    (Subgroup.zpowers (sr i) : Set (DihedralGroup n)) = {1, sr i} := by
  ext g
  simp [TauCeti.mem_zpowers_dihedralSr_iff]

/-- Standard dihedral presentation relations $a^n = 1$, $b^2 = 1$, $(ab)^2 = 1$ and reflection
subgroup carrier $\langle b \rangle = \{1, b\}$ for $a = \mathrm{r}\ 1$ and $b = \mathrm{sr}\ 0$ in
`DihedralGroup n`. -/
theorem dihedral_presentation_relations (n : ℕ) :
    (r 1 : DihedralGroup n) ^ n = 1 ∧
      (sr 0 : DihedralGroup n) ^ 2 = 1 ∧
      (r 1 * sr 0 : DihedralGroup n) ^ 2 = 1 ∧
      (Subgroup.zpowers (sr 0 : DihedralGroup n) : Set (DihedralGroup n)) = {1, sr 0} :=
  ⟨r_one_pow_n, dihedral_sr_sq 0, dihedral_r_mul_sr_sq 1 0, dihedral_coe_zpowers_sr 0⟩

private lemma neg_natCast_div_two_eq_self {n : ℕ} (heven : Even n) :
    -(((n / 2 : ℕ) : ZMod n)) = ((n / 2 : ℕ) : ZMod n) := by
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, neg_eq_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_self]

/-- When `n` is even, `(r 1) ^ (n / 2) * sr 0 = sr ((n / 2 : ℕ) : ZMod n)` in `DihedralGroup n`. -/
theorem dihedral_r_one_pow_div_two_mul_sr_zero {n : ℕ} (heven : Even n) :
    (r 1 : DihedralGroup n) ^ (n / 2) * sr 0 = sr ((n / 2 : ℕ) : ZMod n) := by
  rw [r_one_pow, r_mul_sr, zero_sub, neg_natCast_div_two_eq_self heven]

/-- When `n` is even, the reflection subgroup `Subgroup.zpowers (sr ((n / 2 : ℕ) : ZMod n))` has
carrier `{1, (r 1) ^ (n / 2) * sr 0}`. -/
theorem dihedral_coe_zpowers_sr_div_two {n : ℕ} (heven : Even n) :
    (Subgroup.zpowers (sr ((n / 2 : ℕ) : ZMod n)) : Set (DihedralGroup n)) =
      {1, (r 1 : DihedralGroup n) ^ (n / 2) * sr 0} := by
  rw [dihedral_coe_zpowers_sr, dihedral_r_one_pow_div_two_mul_sr_zero heven]

/-- When `n` is even, the half-turn rotation `r ((n / 2 : ℕ) : ZMod n)` equals its own inverse. -/
theorem dihedral_inv_r_div_two {n : ℕ} (heven : Even n) :
    (r ((n / 2 : ℕ) : ZMod n))⁻¹ = r ((n / 2 : ℕ) : ZMod n) := by
  rw [inv_r, neg_natCast_div_two_eq_self heven]

private lemma natCast_div_two_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    ((n / 2 : ℕ) : ZMod n) ≠ 0 := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hlt : n / 2 < n := Nat.div_lt_self hn_pos (by decide)
  have hpos : 0 < n / 2 := by omega
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

/-- For `2 ≤ n`, the reflection subgroups `Subgroup.zpowers (sr 0)` and
`Subgroup.zpowers (sr ((n / 2 : ℕ) : ZMod n))` of `DihedralGroup n` are distinct. -/
theorem dihedral_zpowers_sr_zero_ne_zpowers_sr_div_two {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.zpowers (sr 0 : DihedralGroup n) ≠
      Subgroup.zpowers (sr ((n / 2 : ℕ) : ZMod n)) := by
  intro heq
  have hmem : sr ((n / 2 : ℕ) : ZMod n) ∈ Subgroup.zpowers (sr 0 : DihedralGroup n) := by
    rw [heq]
    exact Subgroup.mem_zpowers _
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hmem with h1 | hsr
  · exact TauCeti.dihedralSr_ne_one _ h1
  · exact natCast_div_two_ne_zero hn (sr.inj hsr)

/-- **Subgroup classification of finite dihedral groups**: for `0 < n`, every subgroup `H` of
`DihedralGroup n` is either `Subgroup.zpowers (r (t : ZMod n))` for a divisor `t ∣ n`, or
`Subgroup.closure {r (t : ZMod n), sr (s : ZMod n)}` for a divisor `t ∣ n` and `s < t`. -/
theorem dihedral_eq_zpowers_r_or_eq_closure_r_sr {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    (∃ t, t ∣ n ∧ H = Subgroup.zpowers (r (t : ZMod n))) ∨
      ∃ t s, t ∣ n ∧ s < t ∧ H = Subgroup.closure {r (t : ZMod n), sr (s : ZMod n)} := by
  by_cases hH : H ≤ TauCeti.dihedralRotations n
  · obtain ⟨hd, hHeq⟩ := subgroup_eq_zpowers_r_of_le_rotations hn hH
    exact Or.inl ⟨n / Nat.card H, Nat.div_dvd_of_dvd hd, hHeq⟩
  · let p := nonRotationSubgroupEquiv hn ⟨H, hH⟩
    have hp : ((nonRotationSubgroupEquiv hn).symm p : Subgroup (DihedralGroup n)) = H :=
      congrArg Subtype.val ((nonRotationSubgroupEquiv hn).symm_apply_apply ⟨H, hH⟩)
    rw [nonRotationSubgroupEquiv_symm_apply, dihedralSubgroup_def] at hp
    have hd : p.1.1 ∣ n := (Nat.mem_divisors.mp p.1.2).1
    let t := n / p.1.1
    have ht_dvd : t ∣ n := Nat.div_dvd_of_dvd hd
    have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero t := ⟨ht_pos.ne'⟩
    exact Or.inr ⟨t, p.2.val, ht_dvd, p.2.val_lt, hp.symm⟩

/-- Presentation-generator form of the subgroup classification of `DihedralGroup n` (`0 < n`):
writing $a = \mathrm{r}\ 1$ and $b = \mathrm{sr}\ 0$, every subgroup of `DihedralGroup n` is either
`Subgroup.zpowers (a ^ t)` for `t ∣ n`, or `Subgroup.closure {a ^ t, a ^ s * b}` for `t ∣ n` and
`s < t`. -/
theorem dihedral_eq_zpowers_r_one_pow_or_eq_closure {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    (∃ t, t ∣ n ∧ H = Subgroup.zpowers ((r 1 : DihedralGroup n) ^ t)) ∨
      ∃ t s, t ∣ n ∧ s < t ∧
        H = Subgroup.closure {(r 1 : DihedralGroup n) ^ t, (r 1 : DihedralGroup n) ^ s * sr 0} := by
  by_cases hH : H ≤ TauCeti.dihedralRotations n
  · obtain ⟨hd, hHeq⟩ := subgroup_eq_zpowers_r_of_le_rotations hn hH
    refine Or.inl ⟨n / Nat.card H, Nat.div_dvd_of_dvd hd, ?_⟩
    rwa [r_one_pow]
  · let p := nonRotationSubgroupEquiv hn ⟨H, hH⟩
    have hp : dihedralSubgroup n p.1.1 (p.2.val : ZMod n) = H := by
      have h := congrArg Subtype.val ((nonRotationSubgroupEquiv hn).symm_apply_apply ⟨H, hH⟩)
      rwa [nonRotationSubgroupEquiv_symm_apply] at h
    have hd : p.1.1 ∣ n := (Nat.mem_divisors.mp p.1.2).1
    let t := n / p.1.1
    have ht_dvd : t ∣ n := Nat.div_dvd_of_dvd hd
    have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero t := ⟨ht_pos.ne'⟩
    let s := (-p.2).val
    refine Or.inr ⟨t, s, ht_dvd, (-p.2).val_lt, ?_⟩
    rw [r_one_pow, r_one_pow, r_mul_sr, zero_sub, ← dihedralSubgroup_def, ← hp]
    ext g
    rcases g with i | k
    · simp [mem_dihedralSubgroup_r_iff hn hd]
    · rw [mem_dihedralSubgroup_sr_iff hn hd, mem_dihedralSubgroup_sr_iff hn hd,
        map_natCast, ZMod.natCast_zmod_val, map_neg, map_natCast]
      have hs_eq : p.2 = -(s : ZMod t) := by
        change p.2 = -((-p.2).val : ZMod t)
        rw [ZMod.natCast_zmod_val, neg_neg]
      rw [hs_eq]

end PresentationAndSubgroups

/-! ### 2. Diagonal Subgroup Perfect Codes in Regular Bi-Cayley Graphs -/

section RegularDiagonalBiCayley

private noncomputable def biCayleyEmptyNeighborEquiv {G : Type*} [Group G] (S : Set G) :
    ∀ u : G ⊕ G, S ≃ (biCayleySum (∅ : Set G) (∅ : Set G) S).neighborSet u
  | Sum.inl x =>
    Equiv.ofBijective
      (fun s : S ↦ ⟨Sum.inr (s.1 * x), by
        rw [mem_neighborSet, biCayleySum_adj_inl_inr, mul_inv_cancel_right]
        exact s.2⟩)
      ⟨fun s₁ s₂ heq ↦ Subtype.ext (mul_right_cancel (Sum.inr.inj (Subtype.ext_iff.mp heq))),
       fun ⟨v, hv⟩ ↦ by
        rw [neighborSet_biCayleySum_inl (∅ : Set G) S Set.inv_empty (Set.notMem_empty 1) x,
          Set.empty_mul, Set.image_empty, Set.empty_union] at hv
        obtain ⟨y, ⟨s, hs, _, rfl, rfl⟩, rfl⟩ := hv
        exact ⟨⟨s, hs⟩, rfl⟩⟩
  | Sum.inr x =>
    Equiv.ofBijective
      (fun s : S ↦ ⟨Sum.inl (s.1⁻¹ * x), by
        rw [mem_neighborSet, biCayleySum_adj_inr_inl_iff_mem_inv, mul_inv_cancel_right, Set.mem_inv,
          inv_inv]
        exact s.2⟩)
      ⟨fun s₁ s₂ heq ↦ Subtype.ext (inv_injective
        (mul_right_cancel (Sum.inl.inj (Subtype.ext_iff.mp heq)))),
       fun ⟨v, hv⟩ ↦ by
        rw [neighborSet_biCayleySum_inr (∅ : Set G) S Set.inv_empty (Set.notMem_empty 1) x,
          Set.empty_mul, Set.image_empty, Set.empty_union] at hv
        obtain ⟨y, ⟨t, ht, _, rfl, rfl⟩, rfl⟩ := hv
        exact ⟨⟨t⁻¹, Set.mem_inv.mp ht⟩, Subtype.ext (by simp)⟩⟩

@[instance_reducible]
private noncomputable def locallyFiniteBiCayleyEmpty {G : Type*} [Group G] {S : Set G}
    (hS : S.Finite) : (biCayleySum (∅ : Set G) (∅ : Set G) S).LocallyFinite :=
  let _ : Fintype S := hS.fintype
  fun u ↦ Fintype.ofEquiv S (biCayleyEmptyNeighborEquiv S u)

private lemma isRegularOfDegree_biCayley_empty {G : Type*} [Group G] {S : Set G} (hS : S.Finite) :
    @IsRegularOfDegree _ (biCayleySum (∅ : Set G) (∅ : Set G) S) (locallyFiniteBiCayleyEmpty hS)
      (Nat.card S) := by
  let _ : Fintype S := hS.fintype
  let _ : (biCayleySum (∅ : Set G) (∅ : Set G) S).LocallyFinite := locallyFiniteBiCayleyEmpty hS
  intro u
  rw [← (biCayleySum (∅ : Set G) (∅ : Set G) S).card_neighborSet_eq_degree u,
    ← Fintype.card_congr (biCayleyEmptyNeighborEquiv S u), Nat.card_eq_fintype_card]

/-- Every finite-index subgroup `H ≤ G` of a group `G` occurs as a diagonal perfect code `H_0 ∪ H_1`
in an `(H.index - 1)`-regular bi-Cayley graph `biCayleySum ∅ ∅ S` over `G`. -/
theorem exists_isPerfectCode_and_isRegularOfDegree_biCayley_empty {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ (S : Set G) (_ : (biCayleySum (∅ : Set G) (∅ : Set G) S).LocallyFinite),
      (biCayleySum (∅ : Set G) (∅ : Set G) S).IsPerfectCode
        (biCayleyCode (H : Set G) (H : Set G)) ∧
      (biCayleySum (∅ : Set G) (∅ : Set G) S).IsRegularOfDegree (H.index - 1) := by
  obtain ⟨T, hTfin, hTcard, hTtrans, h1T⟩ := Subgroup.exists_isTwoSidedTransversal H
  let S : Set G := T \ {1}
  have hSfin : S.Finite := hTfin.sdiff
  have hperf : (biCayleySum (∅ : Set G) (∅ : Set G) S).IsPerfectCode
      (biCayleyCode (H : Set G) (H : Set G)) := by
    have hRL : (1 : G) ∉ (∅ : Set G) ∪ ∅ := by simp
    rw [isPerfectCode_biCayley_diag_iff Set.inv_empty Set.inv_empty hRL H]
    have h1S : (1 : G) ∉ S := fun h ↦ h.2 rfl
    have hLS : (∅ : Set G) ∪ S ∪ {1} = T := by
      rw [Set.empty_union, Set.union_comm, ← Set.insert_eq, Set.insert_sdiff_self_of_mem h1T]
    have h1Tinv : (1 : G) ∈ T⁻¹ := by simpa using Set.inv_mem_inv.mpr h1T
    have hSinv : S⁻¹ = T⁻¹ \ {1} := by
      ext x
      simp [S]
    have hRS : (∅ : Set G) ∪ S⁻¹ ∪ {1} = T⁻¹ := by
      rw [Set.empty_union, hSinv, Set.union_comm, ← Set.insert_eq,
        Set.insert_sdiff_self_of_mem h1Tinv]
    refine ⟨h1S, by simp, by simp, ?_, ?_⟩
    · rw [hRS]
      exact hTtrans.inv.isComplement_left
    · rw [hLS]
      exact hTtrans.isComplement_left
  have hScard : Nat.card S = H.index - 1 := by
    classical
    let _ : Fintype S := hSfin.fintype
    let _ : Fintype T := hTfin.fintype
    let e : Option S ≃ T :=
      { toFun := fun o ↦ o.elim ⟨1, h1T⟩ fun s ↦ ⟨s.1, s.2.1⟩
        invFun := fun t ↦ if h : t.1 = 1 then none else some ⟨t.1, t.2, h⟩
        left_inv := by
          rintro (_ | ⟨s, hsT, hs1⟩)
          · simp
          · simp [Set.mem_singleton_iff.not.mp hs1]
        right_inv := by
          rintro ⟨t, ht⟩
          by_cases h : t = 1 <;> simp [h] }
    have hcard_eq : Fintype.card S + 1 = Nat.card T := by
      rw [← Fintype.card_option, Fintype.card_congr e, ← Nat.card_eq_fintype_card]
    rw [hTcard] at hcard_eq
    rw [Nat.card_eq_fintype_card]
    omega
  refine ⟨S, locallyFiniteBiCayleyEmpty hSfin, hperf, ?_⟩
  rw [← hScard]
  exact isRegularOfDegree_biCayley_empty hSfin

/-- Every finite-index subgroup `H ≤ G` forms a diagonal bi-Cayley perfect code `H_0 ∪ H_1` of
`G`. -/
theorem isBiCayleyPerfectCode_diag_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : IsBiCayleyPerfectCode (H : Set G) (H : Set G) := by
  obtain ⟨S, -, hperf, -⟩ := exists_isPerfectCode_and_isRegularOfDegree_biCayley_empty H
  exact ⟨∅, ∅, S, Set.inv_empty, Set.inv_empty, by simp, hperf⟩

/-- For `n ≠ 0`, every subgroup `H ≤ DihedralGroup n` occurs as a diagonal perfect code `H_0 ∪ H_1`
in an `(H.index - 1)`-regular bi-Cayley graph `biCayleySum ∅ ∅ S` over `DihedralGroup n`. -/
theorem exists_isPerfectCode_and_isRegularOfDegree_biCayley_dihedral {n : ℕ} (hn : n ≠ 0)
    (H : Subgroup (DihedralGroup n)) :
    ∃ (S : Set (DihedralGroup n))
      (_ : (biCayleySum (∅ : Set (DihedralGroup n)) (∅ : Set (DihedralGroup n)) S).LocallyFinite),
      (biCayleySum (∅ : Set (DihedralGroup n)) (∅ : Set (DihedralGroup n)) S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup n)) (H : Set (DihedralGroup n))) ∧
      (biCayleySum (∅ : Set (DihedralGroup n)) (∅ : Set (DihedralGroup n)) S).IsRegularOfDegree
        (H.index - 1) := by
  have : NeZero n := ⟨hn⟩
  exact exists_isPerfectCode_and_isRegularOfDegree_biCayley_empty H

/-- For `n ≠ 0`, every subgroup `H ≤ DihedralGroup n` forms a diagonal bi-Cayley subgroup perfect
code `H_0 ∪ H_1` of `DihedralGroup n`. -/
theorem isBiCayleyPerfectCode_dihedral_diag {n : ℕ} (hn : n ≠ 0)
    (H : Subgroup (DihedralGroup n)) :
    IsBiCayleyPerfectCode (H : Set (DihedralGroup n)) (H : Set (DihedralGroup n)) := by
  have : NeZero n := ⟨hn⟩
  exact isBiCayleyPerfectCode_diag_of_finiteIndex H

end RegularDiagonalBiCayley

/-! ### 3. Reflection-and-Trivial Subgroup Perfect Codes in $D_{2n}$ ($n \ge 3$) -/

section ReflectionAndBot

private lemma isLeftTransversalIn_bot {G : Type*} [Group G] (U : Set G) :
    IsLeftTransversalIn (⊥ : Subgroup G) U U := by
  rw [isLeftTransversalIn_iff_injOn_mul, Subgroup.coe_bot]
  refine ⟨?_, by simp⟩
  rintro ⟨u₁, k₁⟩ ⟨-, hk₁⟩ ⟨u₂, k₂⟩ ⟨-, hk₂⟩ (hmul : u₁ * k₁ = u₂ * k₂)
  rw [Set.mem_singleton_iff] at hk₁ hk₂
  subst hk₁ hk₂
  simp only [mul_one] at hmul
  exact Prod.ext hmul rfl

private lemma natCast_pred_eq_neg_one {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ZMod n) = -1 := by
  have h : (((n - 1) + 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.sub_add_cancel hn, ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_one] at h
  exact eq_neg_iff_add_eq_zero.mpr h

private lemma one_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
  omega

private lemma one_ne_neg_one_zmod {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro h
  have h11 : (1 : ZMod n) + 1 = 0 := eq_neg_iff_add_eq_zero.mp h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have hcast : ((2 : ℕ) : ZMod n) = 1 + 1 := by norm_num
    rw [hcast, h11]
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma mem_dihedral_pro1_R_iff {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    g ∈ (fun i : ℕ ↦ (DihedralGroup.r 1 : DihedralGroup n) ^ i * DihedralGroup.sr 0) ''
        Set.Icc 1 (n - 2) ↔
      ∃ k : ZMod n, k ≠ 0 ∧ k ≠ 1 ∧ g = DihedralGroup.sr k := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
    dsimp only
    rw [DihedralGroup.r_one_pow, DihedralGroup.r_mul_sr, zero_sub]
    refine ⟨-(i : ZMod n), ?_, ?_, rfl⟩
    · rw [neg_ne_zero]
      intro hi0
      have hval := congrArg ZMod.val hi0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
    · intro hi_one
      have hi_eq : (i : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        rw [natCast_pred_eq_neg_one (by omega), ← hi_one, neg_neg]
      have hval := congrArg ZMod.val hi_eq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
  · rintro ⟨k, hk0, hk1, rfl⟩
    let i := (-k).val
    have hi_lt : i < n := (-k).val_lt
    have hi1 : 1 ≤ i := by
      have hne : i ≠ 0 := by
        intro h0
        apply hk0
        rw [← neg_eq_zero, ← ZMod.val_eq_zero]
        exact h0
      omega
    have hi2 : i ≤ n - 2 := by
      have hne : i ≠ n - 1 := by
        intro hpred
        apply hk1
        have hcast : ((-k).val : ZMod n) = ((n - 1 : ℕ) : ZMod n) := congrArg Nat.cast hpred
        rw [ZMod.natCast_zmod_val, natCast_pred_eq_neg_one (by omega), neg_inj] at hcast
        exact hcast
      omega
    refine ⟨i, ⟨hi1, hi2⟩, ?_⟩
    dsimp only
    rw [DihedralGroup.r_one_pow, DihedralGroup.r_mul_sr, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private lemma injOn_mul_sr_union_one_zpowers_sr_zero {n : ℕ} {U : Set (DihedralGroup n)}
    (hU : ∀ u ∈ U, ∃ k : ZMod n, k ≠ 0 ∧ u = DihedralGroup.sr k) :
    Set.InjOn (fun p : DihedralGroup n × DihedralGroup n ↦ p.1 * p.2)
      ((U ∪ {1}) ×ˢ
        (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod n)) : Set (DihedralGroup n))) := by
  let invMap : DihedralGroup n → DihedralGroup n × DihedralGroup n
    | DihedralGroup.r j => if j = 0 then (1, 1) else (DihedralGroup.sr (-j), DihedralGroup.sr 0)
    | DihedralGroup.sr j => if j = 0 then (1, DihedralGroup.sr 0) else (DihedralGroup.sr j, 1)
  have hleft : ∀ {u h : DihedralGroup n}, u ∈ U ∪ {1} →
      h ∈ Subgroup.zpowers (DihedralGroup.sr (0 : ZMod n)) → invMap (u * h) = (u, h) := by
    intro u h hu hh
    have hu' : (∃ k : ZMod n, k ≠ 0 ∧ u = DihedralGroup.sr k) ∨ u = 1 :=
      ((Set.mem_union _ _ _).mp hu).imp_left (hU u)
    rcases hu' with ⟨k, hk0, rfl⟩ | rfl <;>
      rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hh with rfl | rfl
    · simp [invMap, hk0]
    · simp [invMap, hk0]
    · rw [mul_one]; nth_rw 1 [DihedralGroup.one_def]; simp only [invMap, ↓reduceIte]
    · simp [invMap]
  rintro ⟨u₁, h₁⟩ ⟨hu₁, hh₁⟩ ⟨u₂, h₂⟩ ⟨hu₂, hh₂⟩ (hmul : u₁ * h₁ = u₂ * h₂)
  exact (hleft hu₁ hh₁).symm.trans ((congrArg invMap hmul).trans (hleft hu₂ hh₂))

private lemma isLeftTransversalIn_pro1_R_union_one {n : ℕ} (hn : 3 ≤ n) :
    let a : DihedralGroup n := DihedralGroup.r 1
    let b : DihedralGroup n := DihedralGroup.sr 0
    let R : Set (DihedralGroup n) := (fun i : ℕ ↦ a ^ i * b) '' Set.Icc 1 (n - 2)
    IsLeftTransversalIn (Subgroup.zpowers b) (R ∪ {1})
      (Set.univ \ {DihedralGroup.r (-1), DihedralGroup.sr 1}) := by
  dsimp only
  let R : Set (DihedralGroup n) :=
    (fun i : ℕ ↦ (DihedralGroup.r 1 : DihedralGroup n) ^ i * DihedralGroup.sr 0) ''
      Set.Icc 1 (n - 2)
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := one_ne_zero_zmod (by omega)
  rw [isLeftTransversalIn_iff_injOn_mul]
  refine ⟨injOn_mul_sr_union_one_zpowers_sr_zero fun u hu ↦ ?_, ?_⟩
  · obtain ⟨k, hk0, -, rfl⟩ := (mem_dihedral_pro1_R_iff hn u).mp hu
    exact ⟨k, hk0, rfl⟩
  · ext g
    rw [Set.mem_mul, dihedral_coe_zpowers_sr, Set.mem_sdiff]
    simp only [Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, h, rfl | rfl, rfl⟩
      · rw [mul_one]
        rcases (Set.mem_union _ _ _).mp hu with huR | rfl
        · obtain ⟨k, -, hk1, rfl⟩ := (mem_dihedral_pro1_R_iff hn u).mp huR; simp [hk1]
        · rintro (h1r | h1sr)
          · rw [DihedralGroup.one_def] at h1r
            exact h1_ne_0 (neg_eq_zero.mp (DihedralGroup.r.inj h1r.symm))
          · exact TauCeti.dihedralSr_ne_one 1 h1sr.symm
      · rcases (Set.mem_union _ _ _).mp hu with huR | rfl
        · obtain ⟨k, -, hk1, rfl⟩ := (mem_dihedral_pro1_R_iff hn u).mp huR
          rw [DihedralGroup.sr_mul_sr, zero_sub]; simp [neg_inj.not.mpr hk1]
        · rw [one_mul]; simp [h1_ne_0.symm]
    · rcases g with j | j <;> intro hj
      · have hjn1 : j ≠ -1 := fun h ↦ hj (Or.inl (congrArg DihedralGroup.r h))
        by_cases hj0 : j = 0
        · subst hj0; exact ⟨1, Set.mem_union_right _ rfl, 1, Or.inl rfl, mul_one 1⟩
        · refine ⟨DihedralGroup.sr (-j), Set.mem_union_left _ ((mem_dihedral_pro1_R_iff hn _).mpr
            ⟨-j, neg_ne_zero.mpr hj0, fun h ↦ hjn1 (neg_eq_iff_eq_neg.mp h), rfl⟩),
            DihedralGroup.sr 0, Or.inr rfl, ?_⟩
          rw [DihedralGroup.sr_mul_sr, zero_sub, neg_neg]
      · have hj1 : j ≠ 1 := fun h ↦ hj (Or.inr (congrArg DihedralGroup.sr h))
        by_cases hj0 : j = 0
        · subst hj0
          exact ⟨1, Set.mem_union_right _ rfl, DihedralGroup.sr 0, Or.inr rfl, one_mul _⟩
        · exact ⟨DihedralGroup.sr j, Set.mem_union_left _
            ((mem_dihedral_pro1_R_iff hn _).mpr ⟨j, hj0, hj1, rfl⟩), 1, Or.inl rfl, mul_one _⟩

/-- Explicit bi-Cayley construction for `H = Subgroup.zpowers (sr 0)` and `K = ⊥` in
`DihedralGroup n` (`3 ≤ n`): with `a = r 1`, `b = sr 0`, `S = {a, a ^ (n - 1) * b}`,
`R = {a ^ i * b | 1 ≤ i ≤ n - 2}`, and `L = univ \ {1, a, a ^ (n - 1), a * b, a ^ (n - 1) * b}`,
`R` and `L` are inverse-closed with `1 ∉ R ∪ L`, `S` is nonempty, and `H_0 ∪ K_1` is a perfect code
in `biCayleySum R L S`. -/
theorem isPerfectCode_biCayley_dihedral_zpowers_sr_bot {n : ℕ} (hn : 3 ≤ n) :
    let a : DihedralGroup n := DihedralGroup.r 1
    let b : DihedralGroup n := DihedralGroup.sr 0
    let S : Set (DihedralGroup n) := {a, a ^ (n - 1) * b}
    let R : Set (DihedralGroup n) := (fun i : ℕ ↦ a ^ i * b) '' Set.Icc 1 (n - 2)
    let L : Set (DihedralGroup n) := Set.univ \ {1, a, a ^ (n - 1), a * b, a ^ (n - 1) * b}
    let H : Subgroup (DihedralGroup n) := Subgroup.zpowers b
    let K : Subgroup (DihedralGroup n) := ⊥
    R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : DihedralGroup n) ∉ R ∪ L ∧ S.Nonempty ∧
      (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup n)) (K : Set (DihedralGroup n))) := by
  dsimp only
  let a : DihedralGroup n := DihedralGroup.r 1
  let b : DihedralGroup n := DihedralGroup.sr 0
  let S : Set (DihedralGroup n) := {a, a ^ (n - 1) * b}
  let R : Set (DihedralGroup n) := (fun i : ℕ ↦ a ^ i * b) '' Set.Icc 1 (n - 2)
  let L : Set (DihedralGroup n) := Set.univ \ {1, a, a ^ (n - 1), a * b, a ^ (n - 1) * b}
  let H : Subgroup (DihedralGroup n) := Subgroup.zpowers b
  let K : Subgroup (DihedralGroup n) := ⊥
  have ha_pred : a ^ (n - 1) = DihedralGroup.r (-1) := by
    rw [DihedralGroup.r_one_pow, natCast_pred_eq_neg_one (by omega)]
  have hab : a * b = DihedralGroup.sr (-1) := by
    change DihedralGroup.r 1 * DihedralGroup.sr 0 = _; rw [DihedralGroup.r_mul_sr, zero_sub]
  have ha_pred_b : a ^ (n - 1) * b = DihedralGroup.sr 1 := by
    rw [ha_pred]; change DihedralGroup.r (-1) * DihedralGroup.sr 0 = _
    rw [DihedralGroup.r_mul_sr, zero_sub, neg_neg]
  have hS_eq : S = {DihedralGroup.r 1, DihedralGroup.sr 1} := by
    change {a, a ^ (n - 1) * b} = _; rw [ha_pred_b]
  have hSinv_eq : S⁻¹ = {DihedralGroup.r (-1), DihedralGroup.sr 1} := by
    ext g
    rw [Set.mem_inv, hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases g with j | j <;> simp [neg_eq_iff_eq_neg]
  have hR_inv : R⁻¹ = R := by
    ext g
    rw [Set.mem_inv, mem_dihedral_pro1_R_iff hn, mem_dihedral_pro1_R_iff hn]
    rcases g with j | j <;> simp
  have hL_eq : L = Set.univ \
      {DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r (-1),
       DihedralGroup.sr (-1), DihedralGroup.sr 1} := by
    change Set.univ \ {1, a, a ^ (n - 1), a * b, a ^ (n - 1) * b} = _
    rw [DihedralGroup.one_def, ha_pred_b, ha_pred, hab]
  have hL_inv : L⁻¹ = L := by
    ext (j | j)
    · simp only [Set.mem_inv, hL_eq, DihedralGroup.inv_r, Set.mem_sdiff, Set.mem_univ,
        Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.r.injEq, reduceCtorEq, or_false,
        true_and]
      rw [neg_eq_zero, neg_eq_iff_eq_neg, neg_inj]; tauto
    · simp [Set.mem_inv, hL_eq]
  have h1_not_RL : (1 : DihedralGroup n) ∉ R ∪ L := by
    rintro (hR1 | hL1)
    · obtain ⟨k, -, -, hk⟩ := (mem_dihedral_pro1_R_iff hn 1).mp hR1; cases hk
    · exact hL1.2 (Set.mem_insert 1 _)
  refine ⟨hR_inv, hL_inv, h1_not_RL, ⟨a, Set.mem_insert a _⟩, ?_⟩
  rw [isPerfectCode_biCayley_biCayleyCode_iff hR_inv hL_inv h1_not_RL H K]
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := one_ne_zero_zmod (by omega)
  have h1_ne_neg1 : (1 : ZMod n) ≠ -1 := one_ne_neg_one_zmod hn
  have hSH_tr : IsLeftTransversalIn H S (S * (H : Set (DihedralGroup n))) := by
    rw [isLeftTransversalIn_iff_injOn_mul]
    refine ⟨?_, rfl⟩
    rintro ⟨s₁, h₁⟩ ⟨hs₁, hh₁⟩ ⟨s₂, h₂⟩ ⟨hs₂, hh₂⟩ (hmul : s₁ * h₁ = s₂ * h₂)
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁ hs₂
    rw [SetLike.mem_coe, TauCeti.mem_zpowers_dihedralSr_iff] at hh₁ hh₂
    rcases hs₁ with rfl | rfl <;> rcases hh₁ with rfl | rfl <;>
      rcases hs₂ with rfl | rfl <;> rcases hh₂ with rfl | rfl
    all_goals simp only [mul_one, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr, zero_sub,
      DihedralGroup.r.injEq, DihedralGroup.sr.injEq, reduceCtorEq] at hmul
    all_goals first | rfl | exact False.elim (h1_ne_neg1 hmul) |
      exact False.elim (h1_ne_neg1 hmul.symm)
  have hSH_eq : S * (H : Set (DihedralGroup n)) =
      {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr (-1), DihedralGroup.sr 1} := by
    ext g
    simp only [Set.mem_mul, hS_eq, H, b, dihedral_coe_zpowers_sr, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, mul_one, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_sr, zero_sub]
    tauto
  have hSK : IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set (DihedralGroup n))) := by
    rw [show S⁻¹ * (K : Set (DihedralGroup n)) = S⁻¹ by simp [K]]
    exact isLeftTransversalIn_bot S⁻¹
  have hLK : IsLeftTransversalIn K (L ∪ {1}) (Set.univ \ (S * (H : Set (DihedralGroup n)))) := by
    have hLU : L ∪ {1} = Set.univ \ (S * (H : Set (DihedralGroup n))) := by
      ext g
      rw [Set.mem_union, Set.mem_singleton_iff, hL_eq, hSH_eq, Set.mem_sdiff, Set.mem_sdiff,
        DihedralGroup.one_def]
      rcases g with j | j
      · simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.r.injEq,
          reduceCtorEq, or_false, true_and]
        refine ⟨fun h ↦ h.elim (fun hn h' ↦ hn (Or.inr h')) ?_, fun hn ↦ ?_⟩
        · rintro rfl (h01 | h0n1)
          · exact h1_ne_0 h01.symm
          · exact h1_ne_0 (neg_eq_zero.mp h0n1.symm)
        · exact if hj : j = 0 then Or.inr hj else Or.inl (fun h ↦ h.elim hj hn)
      · simp
    rw [hLU]
    exact isLeftTransversalIn_bot _
  have hRH : IsLeftTransversalIn H (R ∪ {1})
      (Set.univ \ (S⁻¹ * (K : Set (DihedralGroup n)))) := by
    rw [show S⁻¹ * (K : Set (DihedralGroup n)) = {DihedralGroup.r (-1), DihedralGroup.sr 1} by
      simp [K, hSinv_eq]]
    exact isLeftTransversalIn_pro1_R_union_one hn
  exact ⟨hSK, hSH_tr, hRH, hLK⟩

/-- For `3 ≤ n`, the reflection subgroup `H = Subgroup.zpowers (sr 0)` and the trivial subgroup
`K = ⊥` form a subgroup perfect code `H_0 ∪ K_1` of `DihedralGroup n`. -/
theorem isBiCayleyPerfectCode_dihedral_zpowers_sr_bot {n : ℕ} (hn : 3 ≤ n) :
    IsBiCayleyPerfectCode
      (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup n) : Set (DihedralGroup n))
      ((⊥ : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)) := by
  obtain ⟨hR, hL, hRL, -, hperf⟩ := isPerfectCode_biCayley_dihedral_zpowers_sr_bot hn
  exact ⟨_, _, _, hR, hL, hRL, hperf⟩

/-- Set-pair presentation of the `{1, sr 0}_0 ∪ {1}_1` perfect code in `DihedralGroup n`
(`3 ≤ n`). -/
theorem isBiCayleyPerfectCode_dihedral_pair_sr_singleton_one {n : ℕ} (hn : 3 ≤ n) :
    IsBiCayleyPerfectCode
      ({1, DihedralGroup.sr 0} : Set (DihedralGroup n))
      ({1} : Set (DihedralGroup n)) := by
  rw [← dihedral_coe_zpowers_sr 0, ← Subgroup.coe_bot]
  exact isBiCayleyPerfectCode_dihedral_zpowers_sr_bot hn

/-- Constructive non-abelian witness for `{1}_0 ∪ H_1` with nonempty cross-connection set `S`: for
every `3 ≤ n`, `DihedralGroup n` is non-abelian, `H = Subgroup.zpowers (sr 0)` is nontrivial, and
`biCayleyCode ⊥ H` is a perfect code in a bi-Cayley graph `biCayleySum R L S` with `S.Nonempty`. -/
theorem exists_nonempty_cross_isPerfectCode_biCayley_bot_left_dihedral {n : ℕ} (hn : 3 ≤ n) :
    let H : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr 0)
    ¬ IsMulCommutative (DihedralGroup n) ∧ H ≠ ⊥ ∧
      ∃ R L S : Set (DihedralGroup n),
        R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : DihedralGroup n) ∉ R ∪ L ∧ S.Nonempty ∧
        (biCayleySum R L S).IsPerfectCode
          (biCayleyCode ((⊥ : Subgroup (DihedralGroup n)) : Set (DihedralGroup n))
            (H : Set (DihedralGroup n))) := by
  dsimp only
  let a : DihedralGroup n := DihedralGroup.r 1
  let b : DihedralGroup n := DihedralGroup.sr 0
  let S : Set (DihedralGroup n) := {a, a ^ (n - 1) * b}
  let R : Set (DihedralGroup n) := (fun i : ℕ ↦ a ^ i * b) '' Set.Icc 1 (n - 2)
  let L : Set (DihedralGroup n) := Set.univ \ {1, a, a ^ (n - 1), a * b, a ^ (n - 1) * b}
  let H : Subgroup (DihedralGroup n) := Subgroup.zpowers b
  let K : Subgroup (DihedralGroup n) := ⊥
  have hnoncomm : ¬ IsMulCommutative (DihedralGroup n) :=
    DihedralGroup.not_commutative (by omega) (by omega)
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    have hmem : b ∈ (⊥ : Subgroup (DihedralGroup n)) := hbot ▸ Subgroup.mem_zpowers b
    exact TauCeti.dihedralSr_ne_one 0 (Subgroup.mem_bot.mp hmem)
  obtain ⟨hR, hL, hRL, hS_ne, hperf⟩ := isPerfectCode_biCayley_dihedral_zpowers_sr_bot hn
  refine ⟨hnoncomm, hH_ne_bot, L, R, S⁻¹, hL, hR, by rwa [Set.union_comm], hS_ne.inv, ?_⟩
  exact (isPerfectCode_biCayley_swap_iff R L S (H : Set _) (K : Set _)).mpr hperf

end ReflectionAndBot

/-! ### 4. Antipodal-Reflection Subgroup Perfect Codes in $D_{2n}$ for Even $n$ -/

section EvenReflections

private lemma isLeftTransversalIn_subset_rotations {n : ℕ} (j : ZMod n)
    {U : Set (DihedralGroup n)} (hU : U ⊆ (TauCeti.dihedralRotations n : Set (DihedralGroup n))) :
    IsLeftTransversalIn (Subgroup.zpowers (DihedralGroup.sr j)) U
      (U * (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n))) := by
  rw [isLeftTransversalIn_iff_injOn_mul]
  refine ⟨?_, rfl⟩
  have hcomp : Subgroup.IsComplement (TauCeti.dihedralRotations n : Set (DihedralGroup n))
      (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n)) :=
    TauCeti.isComplement'_dihedralRotations_zpowers_sr j
  rintro ⟨u₁, k₁⟩ ⟨hu₁, hk₁⟩ ⟨u₂, k₂⟩ ⟨hu₂, hk₂⟩ (hmul : u₁ * k₁ = u₂ * k₂)
  have hp := @hcomp.1 (⟨u₁, hU hu₁⟩, ⟨k₁, hk₁⟩) (⟨u₂, hU hu₂⟩, ⟨k₂, hk₂⟩) hmul
  exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hp))
    (congrArg Subtype.val (congrArg Prod.snd hp))

private lemma sdiff_mul_zpowers_sr_of_rotations_sdiff {n : ℕ} (j : ZMod n)
    {F : Set (DihedralGroup n)} (hF : F ⊆ (TauCeti.dihedralRotations n : Set (DihedralGroup n))) :
    Set.univ \
      (((TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ F) *
        (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n))) =
      F * (Subgroup.zpowers (DihedralGroup.sr j) : Set (DihedralGroup n)) := by
  let Z : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr j)
  let Rrot : Set (DihedralGroup n) := (TauCeti.dihedralRotations n : Set (DihedralGroup n))
  have hcomp : Subgroup.IsComplement Rrot (Z : Set (DihedralGroup n)) :=
    TauCeti.isComplement'_dihedralRotations_zpowers_sr j
  have htot : IsLeftTransversalIn Z ((Rrot \ F) ∪ F) Set.univ := by
    rw [Set.sdiff_union_of_subset hF]
    exact (isLeftTransversalIn_univ_iff_isComplement Z Rrot).mpr hcomp
  obtain ⟨-, -, hd, hcov⟩ :=
    (isLeftTransversalIn_union_iff Set.disjoint_sdiff_left Set.univ).mp htot
  ext g
  refine ⟨fun ⟨_, hgnot⟩ ↦ ?_, fun hg ↦ ⟨Set.mem_univ g, Set.disjoint_right.mp hd hg⟩⟩
  exact ((Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ g)).resolve_left hgnot

private lemma isLeftTransversalIn_sr_div_two_union_one {n : ℕ} {c : ZMod n}
    (hc_neg : -c = c) (hc_ne_zero : c ≠ 0) :
    IsLeftTransversalIn (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod n)))
      ({DihedralGroup.sr c} ∪ {1})
      {DihedralGroup.r 0, DihedralGroup.sr 0, DihedralGroup.r c, DihedralGroup.sr c} := by
  rw [isLeftTransversalIn_iff_injOn_mul]
  refine ⟨injOn_mul_sr_union_one_zpowers_sr_zero fun u hu ↦
    ⟨c, hc_ne_zero, Set.mem_singleton_iff.mp hu⟩, ?_⟩
  ext g
  simp only [Set.mem_mul, dihedral_coe_zpowers_sr, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, mul_one, one_mul,
    DihedralGroup.sr_mul_sr, zero_sub, hc_neg, DihedralGroup.r_zero]
  tauto

/-- Explicit bi-Cayley construction for `H = Subgroup.zpowers (sr 0)` and
`K = Subgroup.zpowers (sr ((n / 2 : ℕ) : ZMod n))` in `DihedralGroup n` for even `n ≥ 2`: with
`S = dihedralRotations n \ {1, r (n / 2)}`, `R = {sr (n / 2)}`, and `L = {r (n / 2)}`, `R` and `L`
are inverse-closed with `1 ∉ R ∪ L`, `H ≠ K`, and `H_0 ∪ K_1` is a perfect code in
`biCayleySum R L S`. -/
theorem isPerfectCode_biCayley_dihedral_even_reflections_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    let c : ZMod n := ((n / 2 : ℕ) : ZMod n)
    let S : Set (DihedralGroup n) :=
      (TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ {1, DihedralGroup.r c}
    let R : Set (DihedralGroup n) := {DihedralGroup.sr c}
    let L : Set (DihedralGroup n) := {DihedralGroup.r c}
    let H : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr 0)
    let K : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr c)
    R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : DihedralGroup n) ∉ R ∪ L ∧ H ≠ K ∧
      (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup n)) (K : Set (DihedralGroup n))) := by
  dsimp only
  let c : ZMod n := ((n / 2 : ℕ) : ZMod n)
  let S : Set (DihedralGroup n) :=
    (TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ {1, DihedralGroup.r c}
  let R : Set (DihedralGroup n) := {DihedralGroup.sr c}
  let L : Set (DihedralGroup n) := {DihedralGroup.r c}
  let H : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr 0)
  let K : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr c)
  have hc_neg : -c = c := by
    have h := dihedral_inv_r_div_two heven
    rw [DihedralGroup.inv_r] at h; exact DihedralGroup.r.inj h
  have hc_ne_zero : c ≠ 0 := fun hc0 ↦
    dihedral_zpowers_sr_zero_ne_zpowers_sr_div_two hn (by
      change Subgroup.zpowers (DihedralGroup.sr 0) = Subgroup.zpowers (DihedralGroup.sr c)
      rw [hc0])
  have hR_inv : R⁻¹ = R := by rw [Set.inv_singleton, DihedralGroup.inv_sr]
  have hL_inv : L⁻¹ = L := by rw [Set.inv_singleton, DihedralGroup.inv_r, hc_neg]
  have h1_not_RL : (1 : DihedralGroup n) ∉ R ∪ L := by
    rintro (h1R | h1L)
    · exact TauCeti.dihedralSr_ne_one c (Set.mem_singleton_iff.mp h1R).symm
    · rw [Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq] at h1L
      exact hc_ne_zero h1L.symm
  have hS_inv : S⁻¹ = S := by
    ext g
    simp only [S, Set.mem_inv, Set.mem_sdiff, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, inv_mem_iff, inv_eq_one]
    refine and_congr_right fun _ ↦ not_congr (or_congr_right ?_)
    rw [inv_eq_iff_eq_inv, DihedralGroup.inv_r, hc_neg]
  have hF_sub : ({1, DihedralGroup.r c} : Set (DihedralGroup n)) ⊆
      (TauCeti.dihedralRotations n : Set (DihedralGroup n)) := by
    rintro g (rfl | rfl)
    · exact (TauCeti.dihedralRotations n).one_mem
    · exact TauCeti.r_mem_dihedralRotations c
  have hfour_eq : ({1, DihedralGroup.r c} : Set (DihedralGroup n)) * (H : Set (DihedralGroup n)) =
      {DihedralGroup.r 0, DihedralGroup.sr 0, DihedralGroup.r c, DihedralGroup.sr c} := by
    ext g
    simp only [Set.mem_mul, H, dihedral_coe_zpowers_sr, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, one_mul, mul_one,
      DihedralGroup.r_mul_sr, zero_sub, hc_neg, DihedralGroup.r_zero]
    tauto
  have hfour_K : ({1, DihedralGroup.r c} : Set (DihedralGroup n)) * (K : Set (DihedralGroup n)) =
      {DihedralGroup.r 0, DihedralGroup.sr 0, DihedralGroup.r c, DihedralGroup.sr c} := by
    ext g
    simp only [Set.mem_mul, K, dihedral_coe_zpowers_sr, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, one_mul, mul_one,
      DihedralGroup.r_mul_sr, sub_self, DihedralGroup.r_zero]
    tauto
  refine ⟨hR_inv, hL_inv, h1_not_RL,
    dihedral_zpowers_sr_zero_ne_zpowers_sr_div_two hn, ?_⟩
  rw [isPerfectCode_biCayley_biCayleyCode_iff hR_inv hL_inv h1_not_RL H K]
  have hSK : IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set (DihedralGroup n))) := by
    rw [hS_inv]; exact isLeftTransversalIn_subset_rotations c Set.sdiff_subset
  have hSH : IsLeftTransversalIn H S (S * (H : Set (DihedralGroup n))) :=
    isLeftTransversalIn_subset_rotations 0 Set.sdiff_subset
  have hLK : IsLeftTransversalIn K (L ∪ {1}) (Set.univ \ (S * (H : Set (DihedralGroup n)))) := by
    rw [show L ∪ {1} = {1, DihedralGroup.r c} from Set.union_comm _ _,
      sdiff_mul_zpowers_sr_of_rotations_sdiff 0 hF_sub, hfour_eq, ← hfour_K]
    exact isLeftTransversalIn_subset_rotations c hF_sub
  have hRH : IsLeftTransversalIn H (R ∪ {1})
      (Set.univ \ (S⁻¹ * (K : Set (DihedralGroup n)))) := by
    rw [hS_inv, sdiff_mul_zpowers_sr_of_rotations_sdiff c hF_sub, hfour_K]
    exact isLeftTransversalIn_sr_div_two_union_one hc_neg hc_ne_zero
  exact ⟨hSK, hSH, hRH, hLK⟩

/-- Explicit bi-Cayley construction for `H = Subgroup.zpowers (sr 0)` and
`K = Subgroup.zpowers (sr ((n / 2 : ℕ) : ZMod n))` in `DihedralGroup n` for even `n ≥ 3`: in
addition to `R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`, `H ≠ K`, and the perfect code property, the
cross-connection set `S` is nonempty. -/
theorem isPerfectCode_biCayley_dihedral_even_reflections {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) :
    let c : ZMod n := ((n / 2 : ℕ) : ZMod n)
    let S : Set (DihedralGroup n) :=
      (TauCeti.dihedralRotations n : Set (DihedralGroup n)) \ {1, DihedralGroup.r c}
    let R : Set (DihedralGroup n) := {DihedralGroup.sr c}
    let L : Set (DihedralGroup n) := {DihedralGroup.r c}
    let H : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr 0)
    let K : Subgroup (DihedralGroup n) := Subgroup.zpowers (DihedralGroup.sr c)
    R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : DihedralGroup n) ∉ R ∪ L ∧ S.Nonempty ∧ H ≠ K ∧
      (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup n)) (K : Set (DihedralGroup n))) := by
  dsimp only
  obtain ⟨hR, hL, hRL, hHK, hperf⟩ :=
    isPerfectCode_biCayley_dihedral_even_reflections_of_two_le (by omega) heven
  have hS_ne : ((TauCeti.dihedralRotations n : Set (DihedralGroup n)) \
      {1, DihedralGroup.r ((n / 2 : ℕ) : ZMod n)}).Nonempty := by
    have hn4 : 4 ≤ n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    have hn_pos : 0 < n := by omega
    have : NeZero n := ⟨hn_pos.ne'⟩
    refine ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1, ?_⟩
    rintro (h1 | hc)
    · rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at h1
      exact one_ne_zero_zmod (by omega) h1
    · rw [Set.mem_singleton_iff, DihedralGroup.r.injEq] at hc
      have hval := congrArg ZMod.val hc
      rw [ZMod.val_one'' (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
  exact ⟨hR, hL, hRL, hS_ne, hHK, hperf⟩

/-- For `3 ≤ n` and `Even n`, the distinct reflection subgroups `H = Subgroup.zpowers (sr 0)` and
`K = Subgroup.zpowers (sr ((n / 2 : ℕ) : ZMod n))` form a subgroup perfect code `H_0 ∪ K_1` of
`DihedralGroup n`. -/
theorem isBiCayleyPerfectCode_dihedral_even_reflections {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    IsBiCayleyPerfectCode
      (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup n) : Set (DihedralGroup n))
      (Subgroup.zpowers (DihedralGroup.sr ((n / 2 : ℕ) : ZMod n)) : Set (DihedralGroup n)) := by
  obtain ⟨hR, hL, hRL, -, -, hperf⟩ :=
    isPerfectCode_biCayley_dihedral_even_reflections hn heven
  exact ⟨_, _, _, hR, hL, hRL, hperf⟩

/-- Set-pair presentation of the `{1, b}_0 ∪ {1, a ^ (n / 2) * b}_1` perfect code in
`DihedralGroup n` for `3 ≤ n` and `Even n` (`a = r 1`, `b = sr 0`). -/
theorem isBiCayleyPerfectCode_dihedral_even_pair_sr {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    IsBiCayleyPerfectCode
      ({1, DihedralGroup.sr 0} : Set (DihedralGroup n))
      ({1, (DihedralGroup.r 1 : DihedralGroup n) ^ (n / 2) * DihedralGroup.sr 0} :
        Set (DihedralGroup n)) := by
  rw [← dihedral_coe_zpowers_sr 0, ← dihedral_coe_zpowers_sr_div_two heven]
  exact isBiCayleyPerfectCode_dihedral_even_reflections hn heven

end EvenReflections

/-! ### 5. Concrete Intended-Domain Sanity Checks on $D_{10}$, $D_8$, and $D_{12}$ -/

section ConcreteBenchmarks

/-- Concrete $D_{10}$ (`DihedralGroup 5`) instantiation of the `{1, b}_0 ∪ {1}_1` construction:
`H = Subgroup.zpowers (sr 0)` and `K = ⊥` are distinct subgroups, `biCayleySum R L S` is connected,
and `H_0 ∪ K_1` is a perfect code in `biCayleySum R L S`. -/
theorem isPerfectCode_and_connected_biCayley_dihedral_five :
    let a : DihedralGroup 5 := DihedralGroup.r 1
    let b : DihedralGroup 5 := DihedralGroup.sr 0
    let S : Set (DihedralGroup 5) := {a, a ^ 4 * b}
    let R : Set (DihedralGroup 5) := (fun i : ℕ ↦ a ^ i * b) '' Set.Icc 1 3
    let L : Set (DihedralGroup 5) := Set.univ \ {1, a, a ^ 4, a * b, a ^ 4 * b}
    let H : Subgroup (DihedralGroup 5) := Subgroup.zpowers b
    let K : Subgroup (DihedralGroup 5) := ⊥
    H ≠ K ∧ (biCayleySum R L S).Connected ∧
      (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup 5)) (K : Set (DihedralGroup 5))) := by
  dsimp only
  let a : DihedralGroup 5 := DihedralGroup.r 1
  let b : DihedralGroup 5 := DihedralGroup.sr 0
  let S : Set (DihedralGroup 5) := {a, a ^ 4 * b}
  let R : Set (DihedralGroup 5) := (fun i : ℕ ↦ a ^ i * b) '' Set.Icc 1 3
  let L : Set (DihedralGroup 5) := Set.univ \ {1, a, a ^ 4, a * b, a ^ 4 * b}
  let H : Subgroup (DihedralGroup 5) := Subgroup.zpowers b
  let K : Subgroup (DihedralGroup 5) := ⊥
  obtain ⟨-, hL_inv, hRL, -, hperf⟩ :=
    isPerfectCode_biCayley_dihedral_zpowers_sr_bot (n := 5) (by decide)
  have hHK : H ≠ K := by
    intro heq
    have hmem : b ∈ K := heq ▸ Subgroup.mem_zpowers b
    exact TauCeti.dihedralSr_ne_one 0 (Subgroup.mem_bot.mp hmem)
  have h1L : (1 : DihedralGroup 5) ∉ L := fun h ↦ hRL (Set.mem_union_right R h)
  have hadj_inr : ∀ g h : DihedralGroup 5, h * g⁻¹ ∈ L →
      (biCayleySum R L S).Adj (Sum.inr g) (Sum.inr h) :=
    fun g h hh ↦ (biCayleySum_adj_inr_inr R S hL_inv h1L g h).mpr hh
  have hr2_L : DihedralGroup.r 2 ∈ L := by
    simp only [L, a, b, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hsr0_L : DihedralGroup.sr 0 ∈ L := by
    simp only [L, a, b, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hconn : (biCayleySum R L S).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inr (DihedralGroup.r 0), ?_⟩
    have hr0 : (biCayleySum R L S).Reachable (Sum.inr (.r 0)) (Sum.inr (.r 0)) := Reachable.refl _
    have hr2 : (biCayleySum R L S).Reachable (Sum.inr (.r 0)) (Sum.inr (.r 2)) :=
      (hadj_inr (.r 0) (.r 2) (by
        rw [show DihedralGroup.r (2 : ZMod 5) * (DihedralGroup.r 0)⁻¹ = .r 2 by decide]
        exact hr2_L)).reachable
    have hr4 : (biCayleySum R L S).Reachable (Sum.inr (.r 0)) (Sum.inr (.r 4)) :=
      hr2.trans (hadj_inr (.r 2) (.r 4) (by
        rw [show DihedralGroup.r (4 : ZMod 5) * (DihedralGroup.r 2)⁻¹ = .r 2 by decide]
        exact hr2_L)).reachable
    have hr1 : (biCayleySum R L S).Reachable (Sum.inr (.r 0)) (Sum.inr (.r 1)) :=
      hr4.trans (hadj_inr (.r 4) (.r 1) (by
        rw [show DihedralGroup.r (1 : ZMod 5) * (DihedralGroup.r 4)⁻¹ = .r 2 by decide]
        exact hr2_L)).reachable
    have hr3 : (biCayleySum R L S).Reachable (Sum.inr (.r 0)) (Sum.inr (.r 3)) :=
      hr1.trans (hadj_inr (.r 1) (.r 3) (by
        rw [show DihedralGroup.r (3 : ZMod 5) * (DihedralGroup.r 1)⁻¹ = .r 2 by decide]
        exact hr2_L)).reachable
    have hinr_r : ∀ i : ZMod 5,
        (biCayleySum R L S).Reachable (Sum.inr (.r 0)) (Sum.inr (.r i)) := by
      intro i
      fin_cases i
      exacts [hr0, hr1, hr2, hr3, hr4]
    have hinr_all : ∀ x : DihedralGroup 5,
        (biCayleySum R L S).Reachable (Sum.inr (.r 0)) (Sum.inr x) := by
      rintro (i | i)
      · exact hinr_r i
      · refine (hinr_r i).trans (hadj_inr (.r i) (.sr i) ?_).reachable
        rw [DihedralGroup.inv_r, DihedralGroup.sr_mul_r, add_neg_cancel]
        exact hsr0_L
    rintro (x | x)
    · refine (hinr_all (a * x)).trans ?_
      exact ((biCayleySum_adj_inl_inr R L S x (a * x)).mpr
        (by rw [mul_inv_cancel_right]; exact Set.mem_insert a _)).symm.reachable
    · exact hinr_all x
  exact ⟨hHK, hconn, hperf⟩

/-- Concrete $D_8$ (`DihedralGroup 4`) instantiation of the even-dihedral reflection subgroup
construction: `H = Subgroup.zpowers (sr 0)` and `K = Subgroup.zpowers (sr 2)` are distinct and
`H_0 ∪ K_1` is a perfect code in `biCayleySum {sr 2} {r 2} (dihedralRotations 4 \ {1, r 2})`. -/
theorem isPerfectCode_biCayley_dihedral_four_reflections :
    let S : Set (DihedralGroup 4) :=
      (TauCeti.dihedralRotations 4 : Set (DihedralGroup 4)) \ {1, DihedralGroup.r 2}
    let R : Set (DihedralGroup 4) := {DihedralGroup.sr 2}
    let L : Set (DihedralGroup 4) := {DihedralGroup.r 2}
    let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 0)
    let K : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 2)
    H ≠ K ∧ S.Nonempty ∧
      (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup 4)) (K : Set (DihedralGroup 4))) := by
  dsimp only
  obtain ⟨-, -, -, hS_ne, hHK, hperf⟩ :=
    isPerfectCode_biCayley_dihedral_even_reflections (n := 4) (by decide) ⟨2, rfl⟩
  exact ⟨hHK, hS_ne, hperf⟩

/-- Concrete $D_{12}$ (`DihedralGroup 6`) instantiation of the even-dihedral reflection subgroup
construction: with `a = r 1` and `b = sr 0`, `S = {a, a ^ 2, a ^ 4, a ^ 5}` equals
`dihedralRotations 6 \ {1, r 3}`, `H = Subgroup.zpowers b` and `K = Subgroup.zpowers (a ^ 3 * b)`
are distinct, `biCayleySum {a ^ 3 * b} {a ^ 3} S` is connected, and `H_0 ∪ K_1` is a perfect
code. -/
theorem isPerfectCode_and_connected_biCayley_dihedral_six :
    let a : DihedralGroup 6 := DihedralGroup.r 1
    let b : DihedralGroup 6 := DihedralGroup.sr 0
    let S : Set (DihedralGroup 6) := {a, a ^ 2, a ^ 4, a ^ 5}
    let R : Set (DihedralGroup 6) := {a ^ 3 * b}
    let L : Set (DihedralGroup 6) := {a ^ 3}
    let H : Subgroup (DihedralGroup 6) := Subgroup.zpowers b
    let K : Subgroup (DihedralGroup 6) := Subgroup.zpowers (a ^ 3 * b)
    S = (TauCeti.dihedralRotations 6 : Set (DihedralGroup 6)) \ {1, DihedralGroup.r 3} ∧
      H ≠ K ∧ (biCayleySum R L S).Connected ∧
      (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup 6)) (K : Set (DihedralGroup 6))) := by
  dsimp only
  let a : DihedralGroup 6 := DihedralGroup.r 1
  let b : DihedralGroup 6 := DihedralGroup.sr 0
  let S : Set (DihedralGroup 6) := {a, a ^ 2, a ^ 4, a ^ 5}
  let S₀ : Set (DihedralGroup 6) :=
    (TauCeti.dihedralRotations 6 : Set (DihedralGroup 6)) \ {1, DihedralGroup.r 3}
  have hS_eq : S = S₀ := by
    ext g
    simp only [S, S₀, a, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, SetLike.mem_coe,
      TauCeti.mem_dihedralRotations_iff]
    rcases g with i | i
    · fin_cases i <;> decide
    · simp
  have ha3 : (DihedralGroup.r 1 : DihedralGroup 6) ^ 3 = DihedralGroup.r 3 := by decide
  have ha3b : (DihedralGroup.r 1 : DihedralGroup 6) ^ 3 * DihedralGroup.sr 0 =
      DihedralGroup.sr 3 := by decide
  obtain ⟨hR_inv, -, hRL, -, hHK, hperf⟩ :=
    isPerfectCode_biCayley_dihedral_even_reflections (n := 6) (by decide) ⟨3, rfl⟩
  change ({DihedralGroup.sr 3} : Set (DihedralGroup 6))⁻¹ = _ at hR_inv
  have h1R : (1 : DihedralGroup 6) ∉ ({DihedralGroup.sr 3} : Set (DihedralGroup 6)) :=
    fun h ↦ hRL (Set.mem_union_left _ h)
  have hconn : (biCayleySum {DihedralGroup.sr 3} {DihedralGroup.r 3} S).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl (DihedralGroup.r 0), ?_⟩
    let Γ := biCayleySum ({DihedralGroup.sr 3} : Set (DihedralGroup 6)) {DihedralGroup.r 3} S
    have hadj_cross : ∀ g h : DihedralGroup 6, h * g⁻¹ ∈ S → Γ.Adj (Sum.inl g) (Sum.inr h) :=
      fun g h hh ↦ (biCayleySum_adj_inl_inr _ _ S g h).mpr hh
    have hadj_inl : ∀ g h : DihedralGroup 6, h * g⁻¹ = DihedralGroup.sr 3 →
        Γ.Adj (Sum.inl g) (Sum.inl h) :=
      fun g h hh ↦ (biCayleySum_adj_inl_inl {DihedralGroup.r 3} S hR_inv h1R g h).mpr hh
    have hr1_S : DihedralGroup.r 1 ∈ S := Or.inl rfl
    have hr2_S : DihedralGroup.r 2 ∈ S := Or.inr (Or.inl (by decide))
    have hr5_S : DihedralGroup.r 5 ∈ S := Or.inr (Or.inr (Or.inr (by decide)))
    have hinr_r1 : Γ.Reachable (Sum.inl (.r 0)) (Sum.inr (.r 1)) :=
      (hadj_cross (.r 0) (.r 1) (by simpa using hr1_S)).reachable
    have hinr_r2 : Γ.Reachable (Sum.inl (.r 0)) (Sum.inr (.r 2)) :=
      (hadj_cross (.r 0) (.r 2) (by simpa using hr2_S)).reachable
    have hinl_r : ∀ i : ZMod 6, Γ.Reachable (Sum.inl (.r 0)) (Sum.inl (.r i)) := by
      intro i; fin_cases i
      exacts [Reachable.refl _,
        hinr_r2.trans (hadj_cross (.r 1) (.r 2) (by decide)).symm.reachable,
        hinr_r1.trans (hadj_cross (.r 2) (.r 1) (by decide)).symm.reachable,
        hinr_r1.trans (hadj_cross (.r 3) (.r 1) (by decide)).symm.reachable,
        hinr_r2.trans (hadj_cross (.r 4) (.r 2) (by decide)).symm.reachable,
        hinr_r1.trans (hadj_cross (.r 5) (.r 1) (by decide)).symm.reachable]
    have hinl_sr : ∀ i : ZMod 6, Γ.Reachable (Sum.inl (.r 0)) (Sum.inl (.sr i)) := fun i ↦
      (hinl_r (i - 3)).trans (hadj_inl (.r (i - 3)) (.sr i) (by
        rw [DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
        exact congrArg DihedralGroup.sr (by ring))).reachable
    rintro ((i | i) | (i | i))
    · exact hinl_r i
    · exact hinl_sr i
    · refine (hinl_r (i - 1)).trans (hadj_cross (.r (i - 1)) (.r i) ?_).reachable
      rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, show i + -(i - 1) = 1 by ring]
      exact hr1_S
    · refine (hinl_sr (i - 1)).trans (hadj_cross (.sr (i - 1)) (.sr i) ?_).reachable
      rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, show i - 1 - i = (-1 : ZMod 6) by ring,
        show (-1 : ZMod 6) = 5 by decide]
      exact hr5_S
  rw [ha3b, ha3]
  refine ⟨hS_eq, hHK, hconn, ?_⟩
  change (biCayleySum {DihedralGroup.sr 3} {DihedralGroup.r 3} S).IsPerfectCode _
  rwa [hS_eq]

end ConcreteBenchmarks

end Papers.arxiv_2610_16235
