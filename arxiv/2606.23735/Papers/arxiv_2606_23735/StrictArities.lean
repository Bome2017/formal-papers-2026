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

public import Papers.arxiv_2606_23735.SlopeQuotients

import Mathlib.Tactic.Ring

/-!
# Strictly $N$-ary Panmagic Subgroups and Achievable Strict Arities

This module formalizes individual Post covers and strict arities of panmagic dihedral cosets, the
strictly ternary quadratic-residue criterion, the complete prime-factorization characterization of
achievable strict panmagic arities, prime-power arity invariance, and concrete composite and prime
witnesses from Section 7 (`\label{StrictNary}`, `\label{StrictLDnarity}`, `\label{compstrictarity}`,
`\label{PanTerComp}`, `\label{CompStrictArities}`, `\label{primeallstrictarity}`) of Sergiy Koshkin
and Jaeho Lee, *$N$-ary groups of panmagic permutations from the Post coset theorem*
(`arXiv:2606.23735`):

1. **Coset-adapted Post covers and strict arities**: strict
   $(\mathrm{ord}_{\mathrm{rad}(n)}(a^2) + 1)$-arity of $\pi_a D_n^\#$ and strict
   $(\mathrm{ord}_n(a^2) + 1)$-arity of $\pi_a \overline{D}_n$ with Post associates $D_n^\#$ and
   $\overline{D}_n$ and Post covers $\langle \pi_a, D_n^\# \rangle$ and
   $\langle \pi_a, \overline{D}_n \rangle$ (`\label{compstrictarity}`, `\label{StrictLDnarity}`).
2. **Strictly ternary panmagic cosets**: equivalence with $-1 \in QR_{\mathrm{rad}(n)}$ and with all
   prime factors of $n$ having the form $4k + 1$ (`\label{PanTerComp}`).
3. **Complete characterization of strict panmagic arities**: divisibility / non-coprimality and
   prime-factorization criteria in arbitrary Pólya dimensions (`\label{CompStrictArities}`),
   prime-power characterization $p = 2(N - 1)k + 1$ (`\label{primeallstrictarity}`), and concrete
   witnesses at $n = 65$ ($N = 3$) and $n = 119, 73$ ($N = 13$).

## Main declarations

- `Papers.«arxiv-2606.23735».isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».postAssociate_linearPerm_smul_liftedDihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».postCover_linearPerm_smul_liftedDihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».postAssociate_linearPerm_smul_multidihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».postCover_linearPerm_smul_multidihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».strictlyNary_panmagic_liftedDihedral_coset`,
  `Papers.«arxiv-2606.23735».strictlyNary_panmagic_multidihedral_coset`.
- `Papers.«arxiv-2606.23735».isPanmagicUnit_and_strictlyNary_three_of_unitsMap_sq_eq_neg_one`,
  `Papers.«arxiv-2606.23735».isPanmagicUnit_and_strictlyNary_three_of_sq_eq_neg_one`,
  `Papers.«arxiv-2606.23735».exists_panmagic_strictlyNary_three_iff_neg_one_mem_quadraticResidues`,
  `Papers.«arxiv-2606.23735».exists_panmagic_strictlyNary_three_iff_primeFactors_four_mul_add_one`.
- `Papers.«arxiv-2606.23735».exists_affine_panmagic_strictlyNary_liftedDihedral_iff`,
  `Papers.«arxiv-2606.23735».exists_panmagic_strictlyNary_liftedDihedral_iff_dvd_lcm`,
  `Papers.«arxiv-2606.23735».exists_panmagic_strictlyNary_liftedDihedral_iff_primeFactors`,
  `Papers.«arxiv-2606.23735».exists_panmagic_strictlyNary_liftedDihedral_prime_pow_iff`.
- `Papers.«arxiv-2606.23735».isPanmagicUnit_and_strictlyNary_three_mod_65`,
  `Papers.«arxiv-2606.23735».exists_panmagic_strictlyNary_13_mod_119`,
  `Papers.«arxiv-2606.23735».exists_panmagic_strictlyNary_13_mod_73`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 7
  (`\label{StrictNary}`, lines 423–486):
  - `\label{StrictLDnarity}`, `\label{compstrictarity}` (lines 428–434):
    `strictlyNary_panmagic_liftedDihedral_coset`, `strictlyNary_panmagic_multidihedral_coset`, and
    the underlying strict-arity, Post-associate, and Post-cover theorems.
  - `\label{PanTerComp}` and composite witness $n = 65$ (lines 436–446):
    `isPanmagicUnit_and_strictlyNary_three_of_unitsMap_sq_eq_neg_one`,
    `isPanmagicUnit_and_strictlyNary_three_of_sq_eq_neg_one`,
    `exists_panmagic_strictlyNary_three_iff_neg_one_mem_quadraticResidues`,
    `exists_panmagic_strictlyNary_three_iff_primeFactors_four_mul_add_one`,
    `isPanmagicUnit_and_strictlyNary_three_mod_65`.
  - `\label{CompStrictArities}`, `\label{primeallstrictarity}`, and $13$-ary witnesses at
    $n = 119, 73$ (lines 474–486):
    `exists_affine_panmagic_strictlyNary_liftedDihedral_iff`,
    `exists_panmagic_strictlyNary_liftedDihedral_iff_dvd_lcm`,
    `exists_panmagic_strictlyNary_liftedDihedral_iff_primeFactors`,
    `exists_panmagic_strictlyNary_liftedDihedral_prime_pow_iff`,
    `exists_panmagic_strictlyNary_13_mod_119`, `exists_panmagic_strictlyNary_13_mod_73`.
-/

public section

namespace Papers.arxiv_2606_23735

open Subgroup
open scoped Pointwise

/-! ### Strictly $N$-ary panmagic subgroups -/

private lemma orderOf_mk_linearPerm_liftedDihedral {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    orderOf (QuotientGroup.mk ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩ :
      affinePermSubgroup n ⧸
        (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)) =
      orderOf ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2) := by
  let e := affineQuotientLiftedDihedralEquivRadicalQuadraticResidues n
  let q : affinePermSubgroup n ⧸ (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) :=
    QuotientGroup.mk ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩
  rw [← orderOf_injective e.toMonoidHom e.injective q]
  change orderOf (e q) = _
  rw [← Subgroup.orderOf_coe (e q)]
  dsimp [e, q]
  rw [coe_affineQuotientLiftedDihedralEquivRadicalQuadraticResidues_mk,
    reducedSlopeSqHom_linearPerm]

private lemma orderOf_mk_linearPerm_multidihedral {n : ℕ} (a : (ZMod n)ˣ) :
    orderOf (QuotientGroup.mk ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩ :
      affinePermSubgroup n ⧸
        (multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)) = orderOf (a ^ 2) := by
  let e := affineQuotientMultidihedralEquivQuadraticResidues n
  let q : affinePermSubgroup n ⧸ (multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) :=
    QuotientGroup.mk ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩
  rw [← orderOf_injective e.toMonoidHom e.injective q]
  change orderOf (e q) = _
  rw [← Subgroup.orderOf_coe (e q)]
  dsimp [e, q]
  rw [coe_affineQuotientMultidihedralEquivQuadraticResidues_mk, slopeSqHom_linearPerm]

private lemma isOfFinOrder_mk_linearPerm_liftedDihedral {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    IsOfFinOrder (QuotientGroup.mk ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩ :
      affinePermSubgroup n ⧸
        (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)) := by
  have : NeZero (UniqueFactorizationMonoid.radical n) := ⟨UniqueFactorizationMonoid.radical_ne_zero⟩
  refine isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2), orderOf_pos _, ?_⟩
  rw [← orderOf_mk_linearPerm_liftedDihedral a]
  exact pow_orderOf_eq_one _

private lemma isOfFinOrder_mk_linearPerm_multidihedral {n : ℕ} (a : (ZMod n)ˣ) :
    IsOfFinOrder (QuotientGroup.mk ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩ :
      affinePermSubgroup n ⧸
        (multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)) := by
  have : Finite (ZMod n)ˣ := inferInstance
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf (a ^ 2), orderOf_pos _, ?_⟩
  rw [← orderOf_mk_linearPerm_multidihedral a]
  exact pow_orderOf_eq_one _

/-- For $n \neq 0$, $\pi_a D_n^\#$ is a strictly $(\mathrm{ord}_{\mathrm{rad}(n)}(a^2) + 1)$-ary
subgroup of `Equiv.Perm (ZMod n)`. -/
theorem isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup {n : ℕ} [NeZero n]
    (a : (ZMod n)ˣ) :
    IsStrictlyNarySubgroup
      (orderOf ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2) + 1)
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  have h := isStrictlyNarySubgroup_leftCoset_orderOf_succ
    (liftedDihedralPermSubgroup_le_affinePermSubgroup n)
    (isOfFinOrder_mk_linearPerm_liftedDihedral a)
  rwa [orderOf_mk_linearPerm_liftedDihedral] at h

/-- For $n \neq 0$, the Post associate of any strictly $N$-ary structure on $\pi_a D_n^\#$ is
$D_n^\#$. -/
theorem postAssociate_linearPerm_smul_liftedDihedralPermSubgroup {n N : ℕ} [NeZero n]
    {a : (ZMod n)ˣ}
    (hstrict : IsStrictlyNarySubgroup N
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) :
    hstrict.isNarySubgroup.postAssociate hstrict.two_le = liftedDihedralPermSubgroup n := by
  have hcanon := isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup a
  obtain rfl := hstrict.isStrictlyNary.eq_of_isStrictlyNary hcanon.isStrictlyNary
  apply SetLike.coe_injective
  rw [IsNarySubgroup.coe_postAssociate, Nat.add_sub_cancel,
    ← orderOf_mk_linearPerm_liftedDihedral a]
  exact leftCoset_pow_orderOf_eq (liftedDihedralPermSubgroup_le_affinePermSubgroup n)
    (isOfFinOrder_mk_linearPerm_liftedDihedral a)

/-- The Post cover of $\pi_a D_n^\#$ is $\langle \pi_a, D_n^\# \rangle$. -/
theorem postCover_linearPerm_smul_liftedDihedralPermSubgroup {n : ℕ} (a : (ZMod n)ˣ) :
    postCover (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      Subgroup.closure
        (insert (linearPerm a) (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :=
  postCover_leftCoset _ _

/-- For every $n \in \mathbb{N}$ and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$,
$\pi_a \overline{D}_n$ is a strictly $(\mathrm{ord}_n(a^2) + 1)$-ary subgroup of
`Equiv.Perm (ZMod n)`. -/
theorem isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup {n : ℕ}
    (a : (ZMod n)ˣ) :
    IsStrictlyNarySubgroup (orderOf (a ^ 2) + 1)
      (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  have h := isStrictlyNarySubgroup_leftCoset_orderOf_succ
    (multidihedralPermSubgroup_le_affinePermSubgroup n)
    (isOfFinOrder_mk_linearPerm_multidihedral a)
  rwa [orderOf_mk_linearPerm_multidihedral] at h

/-- The Post associate of any strictly $N$-ary structure on $\pi_a \overline{D}_n$ is
$\overline{D}_n$. -/
theorem postAssociate_linearPerm_smul_multidihedralPermSubgroup {n N : ℕ}
    {a : (ZMod n)ˣ}
    (hstrict : IsStrictlyNarySubgroup N
      (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) :
    hstrict.isNarySubgroup.postAssociate hstrict.two_le = multidihedralPermSubgroup n := by
  have hcanon := isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a
  obtain rfl := hstrict.isStrictlyNary.eq_of_isStrictlyNary hcanon.isStrictlyNary
  apply SetLike.coe_injective
  rw [IsNarySubgroup.coe_postAssociate, Nat.add_sub_cancel,
    ← orderOf_mk_linearPerm_multidihedral a]
  exact leftCoset_pow_orderOf_eq (multidihedralPermSubgroup_le_affinePermSubgroup n)
    (isOfFinOrder_mk_linearPerm_multidihedral a)

/-- The Post cover of $\pi_a \overline{D}_n$ is $\langle \pi_a, \overline{D}_n \rangle$. -/
theorem postCover_linearPerm_smul_multidihedralPermSubgroup {n : ℕ} (a : (ZMod n)ˣ) :
    postCover (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      Subgroup.closure
        (insert (linearPerm a) (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :=
  postCover_leftCoset _ _

/-- For $n \neq 0$ and panmagic $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, $\pi_a D_n^\#$ is a
strictly $(\mathrm{ord}_{\mathrm{rad}(n)}(a^2) + 1)$-ary panmagic subgroup with Post associate
$D_n^\#$ and Post cover $\langle \pi_a, D_n^\# \rangle$. -/
theorem strictlyNary_panmagic_liftedDihedral_coset {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) :
    let N := orderOf ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2) + 1
    let C := linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))
    ∃ hstrict : IsStrictlyNarySubgroup N C, (∀ σ ∈ C, IsPanmagicPerm σ) ∧
      hstrict.isNarySubgroup.postAssociate hstrict.two_le = liftedDihedralPermSubgroup n ∧
      postCover C = Subgroup.closure
        (insert (linearPerm a) (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :=
  ⟨isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup a,
    forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mpr ha,
    postAssociate_linearPerm_smul_liftedDihedralPermSubgroup
      (isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup a),
    postCover_linearPerm_smul_liftedDihedralPermSubgroup a⟩

/-- For $n \neq 0$ and panmagic $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, $\pi_a \overline{D}_n$ is a
strictly $(\mathrm{ord}_n(a^2) + 1)$-ary panmagic subgroup with Post associate $\overline{D}_n$ and
Post cover $\langle \pi_a, \overline{D}_n \rangle$. -/
theorem strictlyNary_panmagic_multidihedral_coset {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) :
    let N := orderOf (a ^ 2) + 1
    let C := linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))
    ∃ hstrict : IsStrictlyNarySubgroup N C, (∀ σ ∈ C, IsPanmagicPerm σ) ∧
      hstrict.isNarySubgroup.postAssociate hstrict.two_le = multidihedralPermSubgroup n ∧
      postCover C = Subgroup.closure
        (insert (linearPerm a) (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :=
  ⟨isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a,
    forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha,
    postAssociate_linearPerm_smul_multidihedralPermSubgroup
      (isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a),
    postCover_linearPerm_smul_multidihedralPermSubgroup a⟩

/-! ### Strictly ternary panmagic cosets and $-1 \in QR_{\mathrm{rad}(n)}$ -/

private lemma val_cast_eq_castHom {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    (x.val : ZMod d) = ZMod.castHom hd (ZMod d) x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  simp

private lemma five_le_primeFactor_of_isPolyaDim {n p : ℕ} (hn : IsPolyaDim n)
    (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  obtain ⟨_, h2, h3⟩ := isPolyaDim_iff.mp hn
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  rcases eq_or_ne p 2 with rfl | _
  · exact (h2 hdvd).elim
  rcases eq_or_ne p 3 with rfl | _
  · exact (h3 hdvd).elim
  rcases eq_or_ne p 4 with rfl | _
  · exact absurd hprime (by decide)
  omega

private lemma five_le_radical_of_isPolyaDim {n : ℕ} (hn : IsPolyaDim n) :
    5 ≤ UniqueFactorizationMonoid.radical n := by
  have h5 : 5 ≤ n := hn.five_le
  obtain ⟨p, hprime, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn.odd.pos.ne'⟩
  have hpR : p ∣ UniqueFactorizationMonoid.radical n := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact Finset.dvd_prod_of_mem _ hp_mem
  exact le_trans (five_le_primeFactor_of_isPolyaDim hn hp_mem)
    (Nat.le_of_dvd (Nat.radical_pos n) hpR)

private lemma neg_one_ne_one_of_three_le {m : ℕ} (hm : 3 ≤ m) : (-1 : (ZMod m)ˣ) ≠ 1 := fun h ↦ by
  have hval : (-1 : ZMod m) = 1 := congrArg Units.val h
  have h20 : ((2 : ℕ) : ZMod m) = 0 := by
    calc ((2 : ℕ) : ZMod m) = 1 + 1 := by push_cast; ring
      _ = -1 + 1 := by nth_rw 1 [← hval]
      _ = 0 := neg_add_cancel 1
  have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 m).mp h20)
  omega

/-- In any Pólya dimension $n$, if $a^2 \equiv -1 \pmod{\mathrm{rad}(n)}$, then $a$ is panmagic and
$\pi_a D_n^\#$ is strictly `3`-ary. -/
theorem isPanmagicUnit_and_strictlyNary_three_of_unitsMap_sq_eq_neg_one {n : ℕ}
    (hn : IsPolyaDim n) {a : (ZMod n)ˣ}
    (ha : (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2 = -1) :
    IsPanmagicUnit a ∧ IsStrictlyNarySubgroup 3
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  have : NeZero n := hn.neZero
  set R := UniqueFactorizationMonoid.radical n
  have : NeZero R := ⟨UniqueFactorizationMonoid.radical_ne_zero⟩
  have h5R : 5 ≤ R := five_le_radical_of_isPolyaDim hn
  refine ⟨?_, ?_⟩
  · rw [isPanmagicUnit_iff_forall_primeFactors]
    intro p hp
    have hp5 : 5 ≤ p := five_le_primeFactor_of_isPolyaDim hn hp
    have hpR : p ∣ R := by
      dsimp [R]
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem _ hp
    have hmap := congrArg (ZMod.unitsMap hpR) ha
    rw [← map_pow, ← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_pow,
      show ZMod.unitsMap hpR (-1 : (ZMod R)ˣ) = -1 by ext; simp [ZMod.unitsMap_def]] at hmap
    intro hsq1
    have h1 : (ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hp) a) ^ 2 = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.unitsMap_def, Units.coe_map,
        MonoidHom.coe_ofClass, ← val_cast_eq_castHom, hsq1]
    exact neg_one_ne_one_of_three_le (by omega : 3 ≤ p) (hmap.symm.trans h1)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hord : orderOf (-1 : (ZMod R)ˣ) = 2 :=
      orderOf_eq_prime (by rw [sq, neg_mul_neg, one_mul]) (neg_one_ne_one_of_three_le (by omega))
    have hstrict := isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup a
    rwa [ha, hord] at hstrict

/-- In any Pólya dimension $n$, if $a^2 = -1$ in $(\mathbb{Z}/n\mathbb{Z})^\times$, then $a$ is
panmagic and $\pi_a D_n^\#$ is strictly `3`-ary. -/
theorem isPanmagicUnit_and_strictlyNary_three_of_sq_eq_neg_one {n : ℕ} (hn : IsPolyaDim n)
    {a : (ZMod n)ˣ} (ha : a ^ 2 = -1) :
    IsPanmagicUnit a ∧ IsStrictlyNarySubgroup 3
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  refine isPanmagicUnit_and_strictlyNary_three_of_unitsMap_sq_eq_neg_one hn ?_
  rw [← map_pow, ha]
  ext
  simp [ZMod.unitsMap_def]

/-- In any Pólya dimension $n$, strictly ternary panmagic cosets $\pi_a D_n^\#$ exist iff
$-1 \in QR_{\mathrm{rad}(n)}$. -/
theorem exists_panmagic_strictlyNary_three_iff_neg_one_mem_quadraticResidues {n : ℕ}
    (hn : IsPolyaDim n) :
    (∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup 3
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      (-1 : (ZMod (UniqueFactorizationMonoid.radical n))ˣ) ∈
        quadraticResidues (UniqueFactorizationMonoid.radical n) := by
  have : NeZero n := hn.neZero
  set R := UniqueFactorizationMonoid.radical n
  have : NeZero R := ⟨UniqueFactorizationMonoid.radical_ne_zero⟩
  refine ⟨fun ⟨a, ha, hstrict⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · set b : (ZMod R)ˣ := ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a
    have hcanon := isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup a
    have hord_add : 3 = orderOf (b ^ 2) + 1 :=
      hstrict.isStrictlyNary.eq_of_isStrictlyNary hcanon.isStrictlyNary
    have hord : orderOf (b ^ 2) = 2 := by omega
    have hb4 : (b ^ 2) ^ 2 = 1 := by
      nth_rw 2 [← hord]
      exact pow_orderOf_eq_one (b ^ 2)
    have hb_unit : IsUnit ((b : ZMod R) ^ 2 - 1) := by
      rw [isUnit_sq_sub_one_iff_forall_primeFactors, Nat.primeFactors_radical]
      intro p hp
      have hpR : p ∣ R := by
        dsimp [R]
        rw [Nat.radical_eq_prod_primeFactors]
        exact Finset.dvd_prod_of_mem _ hp
      have hb_eq : (b : ZMod R) = ZMod.castHom UniqueFactorizationMonoid.radical_dvd_self
          (ZMod R) (a : ZMod n) := by simp [b, ZMod.unitsMap_def]
      rw [val_cast_eq_castHom hpR, hb_eq, ← RingHom.comp_apply, ZMod.castHom_comp,
        ← val_cast_eq_castHom (Nat.dvd_of_mem_primeFactors hp)]
      exact (isPanmagicUnit_iff_forall_primeFactors a).mp ha p hp
    have hprod_zero : ((b : ZMod R) ^ 2 - 1) * ((b : ZMod R) ^ 2 + 1) = 0 := by
      have hval := congrArg Units.val hb4
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at hval
      calc ((b : ZMod R) ^ 2 - 1) * ((b : ZMod R) ^ 2 + 1)
          = ((b : ZMod R) ^ 2) ^ 2 - 1 := by ring
        _ = 0 := by rw [hval, sub_self]
    have hadd_zero : (b : ZMod R) ^ 2 + 1 = 0 := hb_unit.mul_right_eq_zero.mp hprod_zero
    exact mem_quadraticResidues_iff.mpr ⟨b, Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      exact eq_neg_of_add_eq_zero_left hadd_zero)⟩
  · obtain ⟨b, hb⟩ := mem_quadraticResidues_iff.mp hmem
    obtain ⟨a, rfl⟩ := ZMod.unitsMap_surjective UniqueFactorizationMonoid.radical_dvd_self b
    exact ⟨a, isPanmagicUnit_and_strictlyNary_three_of_unitsMap_sq_eq_neg_one hn hb⟩

/-- In any Pólya dimension $n$, strictly ternary panmagic cosets $\pi_a D_n^\#$ exist iff every
prime factor $p$ of $n$ satisfies $p = 4k + 1$. -/
theorem exists_panmagic_strictlyNary_three_iff_primeFactors_four_mul_add_one {n : ℕ}
    (hn : IsPolyaDim n) :
    (∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup 3
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      ∀ p ∈ n.primeFactors, ∃ k : ℕ, p = 4 * k + 1 :=
  (exists_panmagic_strictlyNary_three_iff_neg_one_mem_quadraticResidues hn).trans
    (neg_one_mem_quadraticResidues_radical_iff_exists_four_mul_add_one hn.odd)

/-! ### Complete characterization of achievable strict panmagic arities -/

/-- For $n \neq 0$, an affine coset $\sigma D_n^\#$ ($\sigma \in \mathrm{Aff}(\mathbb{Z}_n)$) is
strictly $N$-ary and panmagic iff some panmagic unit $a$ gives a strictly $N$-ary coset
$\pi_a D_n^\#$. -/
theorem exists_affine_panmagic_strictlyNary_liftedDihedral_iff {n : ℕ} [NeZero n] (N : ℕ) :
    (∃ σ ∈ affinePermSubgroup n,
      (∀ τ ∈ σ • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))), IsPanmagicPerm τ) ∧
        IsStrictlyNarySubgroup N
          (σ • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      ∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup N
        (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  refine ⟨?_, fun ⟨a, ha, hstrict⟩ ↦ ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a,
    forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mpr ha, hstrict⟩⟩
  rintro ⟨σ, hσ, hpan, hstrict⟩
  rcases mem_affinePermSubgroup_iff.mp hσ with ⟨a, b, rfl⟩
  rw [affinePerm_smul_liftedDihedralPermSubgroup_eq_linearPerm_smul] at hpan hstrict
  exact ⟨a, forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mp hpan, hstrict⟩

private lemma lcm_half_primeFactors_ne_zero {n : ℕ} (hn : IsPolyaDim n) :
    n.primeFactors.lcm (fun p ↦ (p - 1) / 2) ≠ 0 := by
  rw [Finset.lcm_ne_zero_iff]
  intro p hp
  have hp5 := five_le_primeFactor_of_isPolyaDim hn hp
  omega

/-- In any Pólya dimension $n$, $N$ is the strict arity of some panmagic coset $\pi_a D_n^\#$ iff
$N - 1 \mid \mathrm{lcm}_{p \mid n}((p - 1) / 2)$ and $\gcd(N - 1, (p - 1) / 2) \neq 1$ for all
prime factors $p$ of $n$. -/
theorem exists_panmagic_strictlyNary_liftedDihedral_iff_dvd_lcm {n : ℕ} (hn : IsPolyaDim n)
    (N : ℕ) :
    (∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup N
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      (N - 1) ∣ n.primeFactors.lcm (fun p ↦ (p - 1) / 2) ∧
        ∀ p ∈ n.primeFactors, ¬ (N - 1).Coprime ((p - 1) / 2) := by
  have : NeZero n := hn.neZero
  have h5 : 5 ≤ n := hn.five_le
  obtain ⟨_, h2, h3⟩ := isPolyaDim_iff.mp hn
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp₀_mem : p₀ ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, hn.odd.pos.ne'⟩
  rcases le_or_gt N 2 with hN2 | hN3
  · refine ⟨fun ⟨a, ha, hstrict⟩ ↦ ?_, fun ⟨hdvd, hnotcop⟩ ↦ ?_⟩
    · have hN_ge : 2 ≤ N := hstrict.two_le
      obtain rfl : N = 2 := by omega
      have hcanon := isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup a
      have hord_add := hstrict.isStrictlyNary.eq_of_isStrictlyNary hcanon.isStrictlyNary
      have hmem : a ∈ liftedUnitSqrtOne n :=
        mem_liftedUnitSqrtOne_iff.mpr (orderOf_eq_one_iff.mp (by omega))
      exact False.elim ((isPanmagicUnit_iff_forall_primeFactors a).mp ha p₀ hp₀_mem
        ((mem_liftedUnitSqrtOne_iff_forall_primeFactors a).mp hmem p₀ hp₀_mem))
    · rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2) with rfl | rfl | rfl
      · exact False.elim (lcm_half_primeFactors_ne_zero hn (zero_dvd_iff.mp hdvd))
      · exact False.elim (lcm_half_primeFactors_ne_zero hn (zero_dvd_iff.mp hdvd))
      · exact False.elim (hnotcop p₀ hp₀_mem (Nat.coprime_one_left _))
  · rw [← exists_isUnit_sq_sub_one_orderOf_sq_radical_iff h2 h3 (N - 1)]
    refine exists_congr fun a ↦ and_congr isPanmagicUnit_iff_isUnit_sq_sub_one ?_
    have hcanon := isStrictlyNarySubgroup_linearPerm_smul_liftedDihedralPermSubgroup a
    refine ⟨fun hstrict ↦ ?_, fun hord ↦ ?_⟩
    · have heq := hstrict.isStrictlyNary.eq_of_isStrictlyNary hcanon.isStrictlyNary
      omega
    · exact (by omega : N = orderOf
        ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2) + 1) ▸ hcanon

private lemma prime_pow_dvd_nat_lcm_iff {q β x y : ℕ} (hq : q.Prime) :
    q ^ β ∣ Nat.lcm x y ↔ q ^ β ∣ x ∨ q ^ β ∣ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hlcm : Nat.lcm x y ≠ 0 := Nat.lcm_ne_zero hx hy
  rw [hq.pow_dvd_iff_le_factorization hlcm, hq.pow_dvd_iff_le_factorization hx,
    hq.pow_dvd_iff_le_factorization hy, Nat.factorization_lcm hx hy, Finsupp.sup_apply, le_max_iff]

private lemma prime_pow_dvd_finset_lcm_iff {α : Type*} {q β : ℕ} (hq : q.Prime) (hβ : β ≠ 0)
    (s : Finset α) (f : α → ℕ) : q ^ β ∣ s.lcm f ↔ ∃ a ∈ s, q ^ β ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one, Finset.notMem_empty, false_and, exists_false,
      iff_false]
    have hge : 2 ≤ q ^ β := le_trans hq.two_le (Nat.le_self_pow hβ q)
    omega
  | @insert a t _ ih =>
    rw [Finset.lcm_insert]
    change q ^ β ∣ Nat.lcm (f a) (t.lcm f) ↔ _
    rw [prime_pow_dvd_nat_lcm_iff hq, ih, Finset.exists_mem_insert]

/-- Prime-factorization characterization of achievable strict panmagic arities $N$ in any Pólya
dimension $n$. -/
theorem exists_panmagic_strictlyNary_liftedDihedral_iff_primeFactors {n : ℕ} (hn : IsPolyaDim n)
    (N : ℕ) :
    (∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup N
      (linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      (∀ p ∈ n.primeFactors, ∃ q ∈ (N - 1).primeFactors, ∃ k : ℕ, p = 2 * q * k + 1) ∧
        (∀ q ∈ (N - 1).primeFactors, ∃ p ∈ n.primeFactors, ∃ l : ℕ,
          p = 2 * q ^ ((N - 1).factorization q) * l + 1) := by
  rw [exists_panmagic_strictlyNary_liftedDihedral_iff_dvd_lcm hn N]
  have h5 : 5 ≤ n := hn.five_le
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp₀_mem : p₀ ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, hn.odd.pos.ne'⟩
  set h := N - 1
  rcases le_or_gt h 1 with hh1 | hh2
  · refine iff_of_false (fun ⟨hdvd, hnotcop⟩ ↦ ?_) (fun ⟨hall, _⟩ ↦ ?_)
    · rcases (by omega : h = 0 ∨ h = 1) with hh0 | hh_one
      · exact lcm_half_primeFactors_ne_zero hn (zero_dvd_iff.mp (hh0 ▸ hdvd))
      · exact hnotcop p₀ hp₀_mem (hh_one ▸ Nat.coprime_one_left _)
    · obtain ⟨q, hq, _⟩ := hall p₀ hp₀_mem
      rcases (by omega : h = 0 ∨ h = 1) with hh0 | hh_one
      · simp [hh0] at hq
      · simp [hh_one] at hq
  · have hh0 : h ≠ 0 := by omega
    have hp_odd_div : ∀ {p m : ℕ}, p ∈ n.primeFactors →
        (m ∣ (p - 1) / 2 ↔ ∃ k : ℕ, p = 2 * m * k + 1) := fun {p m} hp ↦ by
      obtain ⟨t, ht⟩ : Odd p := hn.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have hpt : (p - 1) / 2 = t := by omega
      rw [hpt]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [ht, hk]; ring⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
      have hmul : 2 * t + 1 = 2 * (m * k) + 1 := by rw [← ht, hk]; ring
      omega
    have hcop_iff : (∀ p ∈ n.primeFactors, ¬ h.Coprime ((p - 1) / 2)) ↔
        (∀ p ∈ n.primeFactors, ∃ q ∈ h.primeFactors, ∃ k : ℕ, p = 2 * q * k + 1) :=
      forall₂_congr fun p hp ↦ by
        rw [Nat.Prime.not_coprime_iff_dvd]
        exact ⟨fun ⟨q, hqp, hqh, hqd⟩ ↦
          ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqh, hh0⟩, (hp_odd_div hp).mp hqd⟩,
          fun ⟨q, hq, hk⟩ ↦ ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq,
            (hp_odd_div hp).mpr hk⟩⟩
    have hdvd_iff : h ∣ n.primeFactors.lcm (fun p ↦ (p - 1) / 2) ↔
        (∀ q ∈ h.primeFactors, ∃ p ∈ n.primeFactors, ∃ l : ℕ,
          p = 2 * q ^ (h.factorization q) * l + 1) := by
      set L := n.primeFactors.lcm (fun p ↦ (p - 1) / 2)
      have hL0 : L ≠ 0 := lcm_half_primeFactors_ne_zero hn
      have hfac_dvd : h ∣ L ↔ ∀ q ∈ h.primeFactors, q ^ (h.factorization q) ∣ L :=
        ⟨fun hdvd q _ ↦ dvd_trans (Nat.ordProj_dvd h q) hdvd, fun hall ↦ by
          rw [← Nat.factorization_le_iff_dvd hh0 hL0]
          intro q
          by_cases hq : q ∈ h.primeFactors
          · exact ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hL0).mp
              (hall q hq)
          · have hz : h.factorization q = 0 :=
              Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            omega⟩
      rw [hfac_dvd]
      refine forall₂_congr fun q hq ↦ ?_
      have hβ_ne : h.factorization q ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [prime_pow_dvd_finset_lcm_iff (Nat.prime_of_mem_primeFactors hq) hβ_ne]
      exact exists_congr fun p ↦ and_congr_right fun hp ↦ hp_odd_div hp
    rw [and_comm, hdvd_iff, hcop_iff]

private lemma isPolyaDim_prime_pow {p α : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hα : α ≠ 0) :
    IsPolyaDim (p ^ α) := by
  rw [isPolyaDim_iff]
  have hp_le : p ≤ p ^ α := Nat.le_self_pow hα p
  refine ⟨by omega, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
    omega
  · have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega

/-- For prime $p \ge 5$, $\alpha \neq 0$, and $N \ge 3$, $N$ is the strict arity of some panmagic
coset $\pi_a D_{p^\alpha}^\#$ iff $p = 2 (N - 1) k + 1$ for some $k \in \mathbb{N}$. -/
theorem exists_panmagic_strictlyNary_liftedDihedral_prime_pow_iff {p α N : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hα : α ≠ 0) (hN : 3 ≤ N) :
    (∃ a : (ZMod (p ^ α))ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup N
      (linearPerm a • (liftedDihedralPermSubgroup (p ^ α) : Set (Equiv.Perm (ZMod (p ^ α)))))) ↔
      ∃ k : ℕ, p = 2 * (N - 1) * k + 1 := by
  have hpolya : IsPolyaDim (p ^ α) := isPolyaDim_prime_pow hp hp5 hα
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα
  have hpf : (p ^ (m + 1)).primeFactors = {p} := by rw [Nat.primeFactors_pow_succ, hp.primeFactors]
  rw [exists_panmagic_strictlyNary_liftedDihedral_iff_dvd_lcm hpolya N, hpf]
  simp only [Finset.lcm_singleton, normalize_eq, Finset.mem_singleton, forall_eq]
  obtain ⟨t, ht⟩ : Odd p := hp.odd_of_ne_two (by omega)
  have hpt : (p - 1) / 2 = t := by omega
  rw [hpt]
  refine ⟨fun ⟨⟨k, hk⟩, _⟩ ↦ ⟨k, by rw [ht, hk]; ring⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have htk : 2 * t + 1 = 2 * ((N - 1) * k) + 1 := by rw [← ht, hk]; ring
  have hdvd : (N - 1) ∣ t := ⟨k, by omega⟩
  refine ⟨hdvd, fun hcop ↦ ?_⟩
  have hg : (N - 1) ∣ Nat.gcd (N - 1) t := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop.gcd_eq_one] at hg
  have h1 := Nat.dvd_one.mp hg
  omega

/-! ### Concrete composite and prime witnesses ($n = 65$, $n = 119$, $n = 73$) -/

/-- In dimension $n = 65 = 5 \cdot 13$, $a = 8 \in (\mathbb{Z}/65\mathbb{Z})^\times$ is panmagic
and $\pi_8 D_{65}^\#$ is strictly `3`-ary. -/
theorem isPanmagicUnit_and_strictlyNary_three_mod_65 :
    IsPanmagicUnit (ZMod.unitOfCoprime 8 (by decide : Nat.Coprime 8 65) : (ZMod 65)ˣ) ∧
      IsStrictlyNarySubgroup 3
        (linearPerm (ZMod.unitOfCoprime 8 (by decide : Nat.Coprime 8 65) : (ZMod 65)ˣ) •
          (liftedDihedralPermSubgroup 65 : Set (Equiv.Perm (ZMod 65)))) :=
  isPanmagicUnit_and_strictlyNary_three_of_sq_eq_neg_one
    (by rw [isPolyaDim_iff]; decide) (by decide)

/-- The composite Pólya dimension $n = 119 = 7 \cdot 17$ admits a strictly `13`-ary panmagic coset
$\pi_a D_{119}^\#$. -/
theorem exists_panmagic_strictlyNary_13_mod_119 :
    ∃ a : (ZMod 119)ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup 13
      (linearPerm a • (liftedDihedralPermSubgroup 119 : Set (Equiv.Perm (ZMod 119)))) := by
  have hpolya : IsPolyaDim 119 := by
    rw [isPolyaDim_iff]
    decide
  have hpf : (119 : ℕ).primeFactors = {7, 17} := by
    rw [show (119 : ℕ) = 7 * 17 by rfl, Nat.Coprime.primeFactors_mul (by decide),
      (by decide : Nat.Prime 7).primeFactors, (by decide : Nat.Prime 17).primeFactors]
    rfl
  rw [exists_panmagic_strictlyNary_liftedDihedral_iff_dvd_lcm hpolya 13, hpf]
  simp only [Finset.lcm_insert, Finset.lcm_singleton, normalize_eq, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  decide

/-- The prime Pólya dimension $n = 73$ admits a strictly `13`-ary panmagic coset $\pi_a D_{73}^\#$.
-/
theorem exists_panmagic_strictlyNary_13_mod_73 :
    ∃ a : (ZMod 73)ˣ, IsPanmagicUnit a ∧ IsStrictlyNarySubgroup 13
      (linearPerm a • (liftedDihedralPermSubgroup 73 : Set (Equiv.Perm (ZMod 73)))) := by
  simpa using (exists_panmagic_strictlyNary_liftedDihedral_prime_pow_iff
    (p := 73) (α := 1) (N := 13) (by decide) (by decide) (by decide) (by decide)).mpr ⟨3, rfl⟩

end Papers.arxiv_2606_23735
