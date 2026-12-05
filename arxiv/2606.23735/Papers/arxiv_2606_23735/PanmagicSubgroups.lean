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

public import Papers.arxiv_2606_23735.AffinePerm
public import Papers.arxiv_2606_23735.PostCoset
public import Papers.arxiv_2606_23735.SquareRoots

import Mathlib.Tactic.Ring

/-!
# Thompson's Ternary Panmagic Coset and Panmagic-Preserving Dihedral Subgroups

This module formalizes Thompson's strictly ternary panmagic subgroup $\psi D_5$ on `ZMod 5` together
with the panmagic-preserving unit and subgroup theory from Section 5 (`\label{PMagPres}`) and
Section 6 (`\eqref{a^2k-1}`) of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic
permutations from the Post coset theorem* (`arXiv:2606.23735`):

1. **Thompson's ternary panmagic coset**: strict `3`-arity, elementwise panmagicity, Post associate
   $D_5$, and Post cover $\mathrm{Aff}(\mathbb{Z}_5)$ of $\psi D_5$.
2. **Panmagic-preserving units**: prime-factor characterization of `IsPanmagicUnit`, CRT stabilizer
   characterizations (`\label{PmagStab}`, `\label{PanRad}`), and power descent (`\eqref{a^2k-1}`).
3. **Multidihedral and lifted dihedral subgroups**: `multidihedralPermSubgroup` ($\overline{D}_n$)
   and `liftedDihedralPermSubgroup` ($D_n^\#$), subgroup inclusions, prime-power and squarefree
   collapses, prime-power lifted-dihedral/panmagic dichotomy, exact cardinalities, maximality of
   $D_n^\#$ among subgroups of $\mathrm{Perm}(\mathbb{Z}/n\mathbb{Z})$ preserving affine panmagic
   permutations, and canonical left-coset representatives $\pi_{a, b} H = \pi_a H$.

## Main declarations

- `Papers.«arxiv-2606.23735».isStrictlyNarySubgroup_thompsonPerm_smul_dihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».isPanmagicPerm_of_mem_thompsonPerm_smul_dihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».postAssociate_thompsonPerm_smul_dihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».postCover_thompsonPerm_smul_dihedralPermSubgroup`.
- `Papers.«arxiv-2606.23735».isPanmagicUnit_iff_forall_primeFactors`,
  `Papers.«arxiv-2606.23735».forall_isPanmagicUnit_mul_iff`,
  `Papers.«arxiv-2606.23735».forall_isPanmagicUnit_mul_iff_mem_liftedUnitSqrtOne`,
  `Papers.«arxiv-2606.23735».isPanmagicUnit_of_pow`.
- `Papers.«arxiv-2606.23735».multidihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».liftedDihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».multidihedralPermSubgroup_prime_pow_eq_dihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».liftedDihedralPermSubgroup_eq_multidihedralPermSubgroup_of_squarefree`,
  `Papers.«arxiv-2606.23735».liftedDihedralPermSubgroup_prime_eq_dihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».mem_liftedUnitSqrtOne_prime_pow_iff_not_isPanmagicUnit`,
  `Papers.«arxiv-2606.23735».mem_liftedDihedralPermSubgroup_prime_pow_iff_not_isPanmagicPerm`,
  `Papers.«arxiv-2606.23735».natCard_multidihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».natCard_liftedDihedralPermSubgroup`.
- Panmagic stabilizer and coset criteria:
  `Papers.«arxiv-2606.23735».forall_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup_of_affine`
  ($2, 3 \nmid n$),
  `Papers.«arxiv-2606.23735».forall_affine_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup`,
  `Papers.«arxiv-2606.23735».subgroup_le_liftedDihedralPermSubgroup_iff`,
  `Papers.«arxiv-2606.23735».forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff`,
  `Papers.«arxiv-2606.23735».forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`):
  - Sections 3–4 (`\eqref{psiD5}`, lines 235–240, 254, 288): Thompson's coset $\psi D_5$.
  - Section 5 (`\label{PMagPres}`, `\label{PmagStab}`, `\label{PanRad}`, lines 313–353):
    `isPanmagicUnit_iff_forall_primeFactors`, `forall_isPanmagicUnit_mul_iff`,
    `forall_isPanmagicUnit_mul_iff_mem_liftedUnitSqrtOne`, `multidihedralPermSubgroup`,
    `liftedDihedralPermSubgroup`, dichotomy, cardinalities, and panmagic-stabilizer maximality.
  - Section 6 (`\eqref{a^2k-1}`, lines 417–421): `isPanmagicUnit_of_pow`.
-/

public section

namespace Papers.arxiv_2606_23735

open Subgroup
open scoped Pointwise

/-! ### Thompson's ternary panmagic subgroup on `ZMod 5` -/

private lemma normal_dihedralSubgroupOfAffine_five :
    ((dihedralPermSubgroup 5).subgroupOf (affinePermSubgroup 5)).Normal := by
  have hker : (dihedralPermSubgroup 5).subgroupOf (affinePermSubgroup 5) =
      ((sqHom 5).comp (slopeHom 5)).ker := by
    ext σ
    obtain ⟨a, b, hσ⟩ := mem_affinePermSubgroup_iff.mp σ.2
    rw [show σ = ⟨affinePerm a b, affinePerm_mem_affinePermSubgroup a b⟩ from Subtype.ext hσ,
      Subgroup.mem_subgroupOf, affinePerm_mem_dihedralPermSubgroup_iff, MonoidHom.mem_ker,
      MonoidHom.comp_apply, slopeHom_affinePerm, sqHom_apply, isDihedralUnit_iff, Units.ext_iff,
      Units.val_pow_eq_pow_val, Units.val_one]
    generalize (a : ZMod 5) = x
    revert x
    decide
  exact hker ▸ inferInstance

private lemma thompsonPerm_mem_affinePermSubgroup : thompsonPerm ∈ affinePermSubgroup 5 :=
  thompsonPerm_def ▸ affinePerm_mem_affinePermSubgroup _ _

private lemma thompsonPerm_sq_mem_dihedralPermSubgroup :
    thompsonPerm ^ 2 ∈ dihedralPermSubgroup 5 :=
  thompsonPerm_sq ▸ mul_mem (flipPerm_mem_dihedralPermSubgroup 5)
    (pow_mem (shiftPerm_mem_dihedralPermSubgroup 5) 4)

/-- Thompson's left coset $\psi D_5$ in `Equiv.Perm (ZMod 5)` is a strictly `3`-ary subgroup. -/
theorem isStrictlyNarySubgroup_thompsonPerm_smul_dihedralPermSubgroup :
    IsStrictlyNarySubgroup 3
      (thompsonPerm • (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))) := by
  have : ((dihedralPermSubgroup 5).subgroupOf (affinePermSubgroup 5)).Normal :=
    normal_dihedralSubgroupOfAffine_five
  have hsub := isNarySubgroup_leftCoset_of_pow_mem
    (dihedralPermSubgroup_le_affinePermSubgroup 5) (by decide : 2 ≤ 3)
    thompsonPerm_mem_affinePermSubgroup thompsonPerm_sq_mem_dihedralPermSubgroup
  rw [isStrictlyNarySubgroup_iff, isStrictlyNary_iff]
  refine ⟨hsub, ⟨by decide, hsub.isMulNaryClosed, fun N' hN' hlt hclosed ↦ ?_⟩⟩
  obtain rfl : N' = 2 := by omega
  have hsq := hclosed.pow_mem (⟨1, one_mem _, mul_one _⟩ :
    thompsonPerm ∈ thompsonPerm • (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))))
  rw [mem_leftCoset_iff, SetLike.mem_coe, sq, inv_mul_cancel_left, thompsonPerm_def,
    affinePerm_mem_dihedralPermSubgroup_iff, isDihedralUnit_iff] at hsq
  exact absurd hsq (by decide)

/-- Every permutation in Thompson's coset $\psi D_5$ is panmagic on `ZMod 5`. -/
theorem isPanmagicPerm_of_mem_thompsonPerm_smul_dihedralPermSubgroup {σ : Equiv.Perm (ZMod 5)}
    (hσ : σ ∈ thompsonPerm • (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))) :
    IsPanmagicPerm σ := by
  rcases hσ with ⟨δ, hδ, rfl⟩
  obtain ⟨u, b, rfl⟩ :=
    mem_affinePermSubgroup_iff.mp (dihedralPermSubgroup_le_affinePermSubgroup 5 hδ)
  have hu : IsDihedralUnit u := affinePerm_mem_dihedralPermSubgroup_iff.mp hδ
  change IsPanmagicPerm (thompsonPerm * affinePerm u b)
  rw [thompsonPerm_def, affinePerm_mul_affinePerm, isPanmagicPerm_affinePerm_iff]
  rcases isDihedralUnit_iff.mp hu with hu1 | huneg1
  · obtain rfl : u = 1 := Units.ext hu1
    rw [isPanmagicUnit_iff]
    decide
  · obtain rfl : u = -1 := Units.ext huneg1
    rw [isPanmagicUnit_iff]
    decide

/-- The Post associate of Thompson's strictly ternary coset $\psi D_5$ is $D_5$. -/
theorem postAssociate_thompsonPerm_smul_dihedralPermSubgroup :
    isStrictlyNarySubgroup_thompsonPerm_smul_dihedralPermSubgroup.isNarySubgroup.postAssociate
      (by decide : 2 ≤ 3) = dihedralPermSubgroup 5 := by
  have : ((dihedralPermSubgroup 5).subgroupOf (affinePermSubgroup 5)).Normal :=
    normal_dihedralSubgroupOfAffine_five
  exact IsNarySubgroup.postAssociate_leftCoset_of_pow_mem
    (dihedralPermSubgroup_le_affinePermSubgroup 5)
    (b := ⟨thompsonPerm, thompsonPerm_mem_affinePermSubgroup⟩) (by decide : 2 ≤ 3)
    thompsonPerm_sq_mem_dihedralPermSubgroup
    isStrictlyNarySubgroup_thompsonPerm_smul_dihedralPermSubgroup.isNarySubgroup

/-- The Post cover $\langle \psi D_5 \rangle$ of $\psi D_5$ is $\mathrm{Aff}(\mathbb{Z}_5)$. -/
theorem postCover_thompsonPerm_smul_dihedralPermSubgroup :
    postCover (thompsonPerm • (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))) =
      affinePermSubgroup 5 := by
  rw [postCover_leftCoset]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro σ (rfl | hσ)
    · exact thompsonPerm_mem_affinePermSubgroup
    · exact dihedralPermSubgroup_le_affinePermSubgroup 5 hσ
  · rw [← closure_thompsonPerm_flipPerm_shiftPerm]
    refine Subgroup.closure_mono ?_
    rintro σ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (flipPerm_mem_dihedralPermSubgroup 5)
    · exact Set.mem_insert_of_mem _ (shiftPerm_mem_dihedralPermSubgroup 5)

/-! ### Panmagic-preserving units and dihedral subgroup extensions -/

/-- For $n \neq 0$, $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ is panmagic iff $a^2 \not\equiv 1$
modulo every prime factor of $n$. -/
theorem isPanmagicUnit_iff_forall_primeFactors {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    IsPanmagicUnit a ↔ ∀ p ∈ n.primeFactors, ((a : ZMod n).val : ZMod p) ^ 2 ≠ 1 := by
  rw [isPanmagicUnit_iff_isUnit_sq_sub_one, isUnit_sq_sub_one_iff_forall_primeFactors]

/-- When $2, 3 \nmid n$, $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ preserves panmagic units under
multiplication iff $u^2 \equiv 1 \pmod p$ for every prime factor $p$ of $n$. -/
theorem forall_isPanmagicUnit_mul_iff {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (u : (ZMod n)ˣ) :
    (∀ a : (ZMod n)ˣ, IsPanmagicUnit a → IsPanmagicUnit (u * a)) ↔
      ∀ p ∈ n.primeFactors, ((u : ZMod n).val : ZMod p) ^ 2 = 1 := by
  simp_rw [isPanmagicUnit_iff_isUnit_sq_sub_one]
  exact forall_isUnit_mul_sq_sub_one_iff h2 h3 u

/-- When $2, 3 \nmid n$, $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ preserves panmagic units under
multiplication iff $u \in \sqrt{1}_n^\#$. -/
theorem forall_isPanmagicUnit_mul_iff_mem_liftedUnitSqrtOne {n : ℕ} (h2 : ¬ 2 ∣ n)
    (h3 : ¬ 3 ∣ n) (u : (ZMod n)ˣ) :
    (∀ a : (ZMod n)ˣ, IsPanmagicUnit a → IsPanmagicUnit (u * a)) ↔ u ∈ liftedUnitSqrtOne n := by
  simp_rw [isPanmagicUnit_iff_isUnit_sq_sub_one]
  exact forall_isUnit_mul_sq_sub_one_iff_mem_liftedUnitSqrtOne h2 h3 u

/-- If $a^i$ is a panmagic unit in $(\mathbb{Z}/n\mathbb{Z})^\times$, then so is $a$. -/
theorem isPanmagicUnit_of_pow {n : ℕ} {a : (ZMod n)ˣ} {i : ℕ} (h : IsPanmagicUnit (a ^ i)) :
    IsPanmagicUnit a :=
  isPanmagicUnit_iff_isUnit_sq_sub_one.mpr
    (isUnit_sq_sub_one_of_pow (isPanmagicUnit_iff_isUnit_sq_sub_one.mp h))

private lemma val_cast_eq_castHom {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    (x.val : ZMod d) = ZMod.castHom hd (ZMod d) x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  simp

private lemma isPanmagicUnit_mul_of_mem_liftedUnitSqrtOne {n : ℕ} [NeZero n] {a u : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) (hu : u ∈ liftedUnitSqrtOne n) : IsPanmagicUnit (a * u) := by
  rw [isPanmagicUnit_iff_forall_primeFactors] at ha ⊢
  have hu' := (mem_liftedUnitSqrtOne_iff_forall_primeFactors u).mp hu
  intro p hp
  have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  rw [val_cast_eq_castHom hd ((a * u : (ZMod n)ˣ) : ZMod n), Units.val_mul, map_mul,
    ← val_cast_eq_castHom hd, ← val_cast_eq_castHom hd, mul_pow, hu' p hp, mul_one]
  exact ha p hp

private lemma mem_map_comap_slopeHom_iff {n : ℕ} {U : Subgroup (ZMod n)ˣ}
    {σ : Equiv.Perm (ZMod n)} :
    σ ∈ (U.comap (slopeHom n)).map (affinePermSubgroup n).subtype ↔
      ∃ u ∈ U, ∃ b : ZMod n, σ = affinePerm u b := by
  rw [Subgroup.mem_map]
  refine ⟨fun ⟨x, hu, hEq⟩ ↦ ?_, fun ⟨u, hu, b, hEq⟩ ↦ ?_⟩
  · obtain ⟨u, b, hx⟩ := mem_affinePermSubgroup_iff.mp x.2
    rw [show x = ⟨affinePerm u b, affinePerm_mem_affinePermSubgroup u b⟩ from Subtype.ext hx,
      Subgroup.mem_comap, slopeHom_affinePerm] at hu
    exact ⟨u, hu, b, hEq.symm.trans hx⟩
  · refine ⟨⟨affinePerm u b, affinePerm_mem_affinePermSubgroup u b⟩, ?_, hEq.symm⟩
    rwa [Subgroup.mem_comap, slopeHom_affinePerm]

/-- The multidihedral subgroup $\overline{D}_n \le \mathrm{Perm}(\mathbb{Z}/n\mathbb{Z})$ of affine
permutations $x \mapsto u x + b$ with $u \in \sqrt{1}_n$. -/
def multidihedralPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) :=
  ((unitSqrtOne n).comap (slopeHom n)).map (affinePermSubgroup n).subtype

theorem multidihedralPermSubgroup_def (n : ℕ) :
    multidihedralPermSubgroup n =
      ((unitSqrtOne n).comap (slopeHom n)).map (affinePermSubgroup n).subtype := by rfl

/-- Explicit element characterization of `multidihedralPermSubgroup n`. -/
theorem mem_multidihedralPermSubgroup_iff {n : ℕ} {σ : Equiv.Perm (ZMod n)} :
    σ ∈ multidihedralPermSubgroup n ↔ ∃ u ∈ unitSqrtOne n, ∃ b : ZMod n, σ = affinePerm u b := by
  exact mem_map_comap_slopeHom_iff

@[simp, grind =]
theorem affinePerm_mem_multidihedralPermSubgroup_iff {n : ℕ} {a : (ZMod n)ˣ} {b : ZMod n} :
    affinePerm a b ∈ multidihedralPermSubgroup n ↔ a ∈ unitSqrtOne n := by
  rw [mem_multidihedralPermSubgroup_iff]
  exact ⟨fun ⟨u, hu, _, h⟩ ↦ (affinePerm_eq_affinePerm_iff.mp h).1 ▸ hu, fun ha ↦ ⟨a, ha, b, rfl⟩⟩

@[simp, grind =]
theorem linearPerm_mem_multidihedralPermSubgroup_iff {n : ℕ} {a : (ZMod n)ˣ} :
    linearPerm a ∈ multidihedralPermSubgroup n ↔ a ∈ unitSqrtOne n := by
  rw [linearPerm_def, affinePerm_mem_multidihedralPermSubgroup_iff]

/-- The lifted dihedral subgroup $D_n^\# \le \mathrm{Perm}(\mathbb{Z}/n\mathbb{Z})$ of affine
permutations $x \mapsto u x + b$ with $u \in \sqrt{1}_n^\#$. -/
noncomputable def liftedDihedralPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (ZMod n)) :=
  ((liftedUnitSqrtOne n).comap (slopeHom n)).map (affinePermSubgroup n).subtype

theorem liftedDihedralPermSubgroup_def (n : ℕ) :
    liftedDihedralPermSubgroup n =
      ((liftedUnitSqrtOne n).comap (slopeHom n)).map (affinePermSubgroup n).subtype := by rfl

/-- Explicit element characterization of `liftedDihedralPermSubgroup n`. -/
theorem mem_liftedDihedralPermSubgroup_iff {n : ℕ} {σ : Equiv.Perm (ZMod n)} :
    σ ∈ liftedDihedralPermSubgroup n ↔
      ∃ u ∈ liftedUnitSqrtOne n, ∃ b : ZMod n, σ = affinePerm u b := by
  exact mem_map_comap_slopeHom_iff

@[simp, grind =]
theorem affinePerm_mem_liftedDihedralPermSubgroup_iff {n : ℕ} {a : (ZMod n)ˣ} {b : ZMod n} :
    affinePerm a b ∈ liftedDihedralPermSubgroup n ↔ a ∈ liftedUnitSqrtOne n := by
  rw [mem_liftedDihedralPermSubgroup_iff]
  exact ⟨fun ⟨u, hu, _, h⟩ ↦ (affinePerm_eq_affinePerm_iff.mp h).1 ▸ hu, fun ha ↦ ⟨a, ha, b, rfl⟩⟩

@[simp, grind =]
theorem linearPerm_mem_liftedDihedralPermSubgroup_iff {n : ℕ} {a : (ZMod n)ˣ} :
    linearPerm a ∈ liftedDihedralPermSubgroup n ↔ a ∈ liftedUnitSqrtOne n := by
  rw [linearPerm_def, affinePerm_mem_liftedDihedralPermSubgroup_iff]

/-- Every dihedral permutation belongs to $\overline{D}_n$: $D_n \le \overline{D}_n$. -/
theorem dihedralPermSubgroup_le_multidihedralPermSubgroup (n : ℕ) :
    dihedralPermSubgroup n ≤ multidihedralPermSubgroup n := by
  rw [dihedralPermSubgroup_def, Subgroup.closure_le]
  rintro σ (rfl | rfl)
  · rw [flipPerm_eq_affinePerm, SetLike.mem_coe, affinePerm_mem_multidihedralPermSubgroup_iff,
      mem_unitSqrtOne_iff]
    simp
  · rw [shiftPerm_eq_affinePerm, SetLike.mem_coe, affinePerm_mem_multidihedralPermSubgroup_iff,
      mem_unitSqrtOne_iff, one_pow]

/-- Every multidihedral permutation is lifted dihedral: $\overline{D}_n \le D_n^\#$. -/
theorem multidihedralPermSubgroup_le_liftedDihedralPermSubgroup (n : ℕ) :
    multidihedralPermSubgroup n ≤ liftedDihedralPermSubgroup n := fun _ hσ ↦
  let ⟨_, hu, _, h⟩ := mem_multidihedralPermSubgroup_iff.mp hσ
  h ▸ affinePerm_mem_liftedDihedralPermSubgroup_iff.mpr (unitSqrtOne_le_liftedUnitSqrtOne n hu)

/-- Every lifted dihedral permutation is affine: $D_n^\# \le \mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem liftedDihedralPermSubgroup_le_affinePermSubgroup (n : ℕ) :
    liftedDihedralPermSubgroup n ≤ affinePermSubgroup n := by
  rw [liftedDihedralPermSubgroup_def]
  exact Subgroup.map_subtype_le _

/-- Every multidihedral permutation is affine: $\overline{D}_n \le \mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem multidihedralPermSubgroup_le_affinePermSubgroup (n : ℕ) :
    multidihedralPermSubgroup n ≤ affinePermSubgroup n := by
  rw [multidihedralPermSubgroup_def]
  exact Subgroup.map_subtype_le _

/-- For any power $p^\alpha$ of an odd prime $p$, $\overline{D}_{p^\alpha} = D_{p^\alpha}$. -/
theorem multidihedralPermSubgroup_prime_pow_eq_dihedralPermSubgroup {p α : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : multidihedralPermSubgroup (p ^ α) = dihedralPermSubgroup (p ^ α) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  refine le_antisymm (fun σ hσ ↦ ?_) (dihedralPermSubgroup_le_multidihedralPermSubgroup (p ^ α))
  rcases mem_multidihedralPermSubgroup_iff.mp hσ with ⟨u, hu, b, rfl⟩
  rw [affinePerm_mem_dihedralPermSubgroup_iff, isDihedralUnit_iff]
  rcases (mem_unitSqrtOne_prime_pow_iff hp hp2).mp hu with rfl | rfl <;> simp

/-- When $n$ is squarefree, $D_n^\# = \overline{D}_n$. -/
theorem liftedDihedralPermSubgroup_eq_multidihedralPermSubgroup_of_squarefree {n : ℕ}
    (hn : Squarefree n) : liftedDihedralPermSubgroup n = multidihedralPermSubgroup n := by
  rw [liftedDihedralPermSubgroup_def, multidihedralPermSubgroup_def,
    liftedUnitSqrtOne_eq_unitSqrtOne_of_squarefree hn]

/-- For every odd prime $p$, $D_p^\# = D_p$. -/
theorem liftedDihedralPermSubgroup_prime_eq_dihedralPermSubgroup {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : liftedDihedralPermSubgroup p = dihedralPermSubgroup p := by
  rw [liftedDihedralPermSubgroup_eq_multidihedralPermSubgroup_of_squarefree hp.squarefree]
  have h1 := multidihedralPermSubgroup_prime_pow_eq_dihedralPermSubgroup hp hp2 (α := 1)
  rwa [pow_one] at h1

/-- Prime-power dichotomy for units: for prime $p$ and $\alpha \neq 0$, a unit
$a \in (\mathbb{Z}/p^\alpha\mathbb{Z})^\times$ lies in $\sqrt{1}_{p^\alpha}^\#$ iff $a$ is not
panmagic. -/
theorem mem_liftedUnitSqrtOne_prime_pow_iff_not_isPanmagicUnit {p α : ℕ} (hp : p.Prime)
    (hα : α ≠ 0) {a : (ZMod (p ^ α))ˣ} :
    a ∈ liftedUnitSqrtOne (p ^ α) ↔ ¬ IsPanmagicUnit a := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα
  have hpf : (p ^ (k + 1)).primeFactors = {p} := by rw [Nat.primeFactors_pow_succ, hp.primeFactors]
  rw [mem_liftedUnitSqrtOne_iff_forall_primeFactors, isPanmagicUnit_iff_forall_primeFactors, hpf]
  simp

/-- Prime-power dichotomy for affine permutations: for prime $p$ and $\alpha \neq 0$,
$\sigma \in \mathrm{Aff}(\mathbb{Z}_{p^\alpha})$ lies in $D_{p^\alpha}^\#$ iff $\sigma$ is not
panmagic. -/
theorem mem_liftedDihedralPermSubgroup_prime_pow_iff_not_isPanmagicPerm {p α : ℕ} (hp : p.Prime)
    (hα : α ≠ 0) {σ : Equiv.Perm (ZMod (p ^ α))} (hσ : σ ∈ affinePermSubgroup (p ^ α)) :
    have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
    σ ∈ liftedDihedralPermSubgroup (p ^ α) ↔ ¬ IsPanmagicPerm σ := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  dsimp only
  rcases mem_affinePermSubgroup_iff.mp hσ with ⟨a, b, rfl⟩
  rw [affinePerm_mem_liftedDihedralPermSubgroup_iff, isPanmagicPerm_affinePerm_iff,
    mem_liftedUnitSqrtOne_prime_pow_iff_not_isPanmagicUnit hp hα]

private noncomputable def unitSubgroupProdZModEquiv {n : ℕ} (U : Subgroup (ZMod n)ˣ) :
    U × ZMod n ≃ ((U.comap (slopeHom n)).map (affinePermSubgroup n).subtype) :=
  Equiv.ofBijective
    (fun p ↦ ⟨affinePerm p.1.1 p.2, mem_map_comap_slopeHom_iff.mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩)
    ⟨fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
      let ⟨hu, hb⟩ := affinePerm_eq_affinePerm_iff.mp (congrArg Subtype.val h)
      Prod.ext (Subtype.ext hu) hb,
     fun ⟨_, hσ⟩ ↦
      let ⟨u, hu, b, hx⟩ := mem_map_comap_slopeHom_iff.mp hσ
      ⟨(⟨u, hu⟩, b), Subtype.ext hx.symm⟩⟩

/-- For odd $n$, $|\overline{D}_n| = 2^{\omega(n)} n$. -/
theorem natCard_multidihedralPermSubgroup {n : ℕ} (hn : Odd n) :
    Nat.card (multidihedralPermSubgroup n) = 2 ^ n.primeFactors.card * n := by
  rw [multidihedralPermSubgroup_def, ← Nat.card_congr (unitSubgroupProdZModEquiv (unitSqrtOne n)),
    Nat.card_prod, natCard_unitSqrtOne hn, Nat.card_zmod]

/-- For odd $n$, $|D_n^\#| = (n / \mathrm{rad}(n)) \cdot 2^{\omega(n)} \cdot n$. -/
theorem natCard_liftedDihedralPermSubgroup {n : ℕ} (hn : Odd n) :
    Nat.card (liftedDihedralPermSubgroup n) =
      (n / UniqueFactorizationMonoid.radical n) * 2 ^ n.primeFactors.card * n := by
  rw [liftedDihedralPermSubgroup_def,
    ← Nat.card_congr (unitSubgroupProdZModEquiv (liftedUnitSqrtOne n)),
    Nat.card_prod, natCard_liftedUnitSqrtOne hn, Nat.card_zmod]

/-- For odd $n$, $|D_n^\#| = (n / \mathrm{rad}(n)) \cdot |\overline{D}_n|$. -/
theorem natCard_liftedDihedralPermSubgroup_eq_mul_multidihedralPermSubgroup {n : ℕ} (hn : Odd n) :
    Nat.card (liftedDihedralPermSubgroup n) =
      (n / UniqueFactorizationMonoid.radical n) * Nat.card (multidihedralPermSubgroup n) := by
  rw [natCard_liftedDihedralPermSubgroup hn, natCard_multidihedralPermSubgroup hn, mul_assoc]

private lemma exists_isPanmagicUnit_of_not_dvd {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ a : (ZMod n)ˣ, IsPanmagicUnit a := by
  let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2)
  let u3 : (ZMod n)ˣ := ZMod.unitOfCoprime 3 (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
  refine ⟨u2, isPanmagicUnit_iff.mpr ⟨?_, ?_⟩⟩
  · have hsub : (u2 : ZMod n) - 1 = 1 := by
      change ((2 : ℕ) : ZMod n) - 1 = 1
      push_cast
      ring
    rw [hsub]
    exact isUnit_one
  · have hadd : (u2 : ZMod n) + 1 = u3 := by
      change ((2 : ℕ) : ZMod n) + 1 = ((3 : ℕ) : ZMod n)
      push_cast
      ring
    rw [hadd]
    exact u3.isUnit

/-- When $2, 3 \nmid n$, an affine permutation $\tau \in \mathrm{Aff}(\mathbb{Z}_n)$ preserves
panmagicity on affine panmagic permutations under left multiplication iff $\tau \in D_n^\#$. -/
theorem forall_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup_of_affine {n : ℕ}
    (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) {τ : Equiv.Perm (ZMod n)} (hτ : τ ∈ affinePermSubgroup n) :
    have : NeZero n := ⟨(Nat.not_even_iff_odd.mp (mt Even.two_dvd h2)).pos.ne'⟩
    (∀ σ ∈ affinePermSubgroup n, IsPanmagicPerm σ → IsPanmagicPerm (τ * σ)) ↔
      τ ∈ liftedDihedralPermSubgroup n := by
  have : NeZero n := ⟨(Nat.not_even_iff_odd.mp (mt Even.two_dvd h2)).pos.ne'⟩
  rcases mem_affinePermSubgroup_iff.mp hτ with ⟨u, b, rfl⟩
  rw [affinePerm_mem_liftedDihedralPermSubgroup_iff,
    ← forall_isPanmagicUnit_mul_iff_mem_liftedUnitSqrtOne h2 h3 u]
  constructor
  · intro h a ha
    have hpan := h (linearPerm a) (linearPerm_mem_affinePermSubgroup a)
      (by rwa [linearPerm_def, isPanmagicPerm_affinePerm_iff])
    rwa [linearPerm_def, affinePerm_mul_affinePerm, isPanmagicPerm_affinePerm_iff] at hpan
  · rintro hu σ hσ hpan
    rcases mem_affinePermSubgroup_iff.mp hσ with ⟨a, b', rfl⟩
    rw [affinePerm_mul_affinePerm, isPanmagicPerm_affinePerm_iff]
    exact hu a (isPanmagicPerm_affinePerm_iff.mp hpan)

/-- In any Pólya dimension $n$, $\tau \in \mathrm{Perm}(\mathbb{Z}/n\mathbb{Z})$ maps all affine
panmagic permutations under left multiplication into affine panmagic permutations iff
$\tau \in D_n^\#$. -/
theorem forall_affine_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup {n : ℕ}
    (hn : IsPolyaDim n) (τ : Equiv.Perm (ZMod n)) :
    have : NeZero n := hn.neZero
    (∀ σ ∈ affinePermSubgroup n, IsPanmagicPerm σ →
      τ * σ ∈ affinePermSubgroup n ∧ IsPanmagicPerm (τ * σ)) ↔
      τ ∈ liftedDihedralPermSubgroup n := by
  have : NeZero n := hn.neZero
  obtain ⟨_, h2, h3⟩ := isPolyaDim_iff.mp hn
  refine ⟨fun h ↦ ?_, fun hτ σ hσ hpan ↦ ?_⟩
  · obtain ⟨a₀, ha₀⟩ := exists_isPanmagicUnit_of_not_dvd h2 h3
    have hσ₀_aff : linearPerm a₀ ∈ affinePermSubgroup n := linearPerm_mem_affinePermSubgroup a₀
    have hσ₀_pan : IsPanmagicPerm (linearPerm a₀) := by
      rwa [linearPerm_def, isPanmagicPerm_affinePerm_iff]
    have hτ_aff : τ ∈ affinePermSubgroup n := by
      simpa [mul_assoc] using (affinePermSubgroup n).mul_mem (h _ hσ₀_aff hσ₀_pan).1
        ((affinePermSubgroup n).inv_mem hσ₀_aff)
    exact (forall_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup_of_affine
      h2 h3 hτ_aff).mp fun σ hσ hpan ↦ (h σ hσ hpan).2
  · have hτ_aff := liftedDihedralPermSubgroup_le_affinePermSubgroup n hτ
    exact ⟨(affinePermSubgroup n).mul_mem hτ_aff hσ,
      (forall_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup_of_affine h2 h3
        hτ_aff).mpr hτ σ hσ hpan⟩

/-- In any Pólya dimension $n$, $D_n^\#$ is the largest subgroup of
$\mathrm{Perm}(\mathbb{Z}/n\mathbb{Z})$ preserving affine panmagic permutations under left
multiplication. -/
theorem subgroup_le_liftedDihedralPermSubgroup_iff {n : ℕ} (hn : IsPolyaDim n)
    (H : Subgroup (Equiv.Perm (ZMod n))) :
    have : NeZero n := hn.neZero
    (∀ τ ∈ H, ∀ σ ∈ affinePermSubgroup n, IsPanmagicPerm σ →
      τ * σ ∈ affinePermSubgroup n ∧ IsPanmagicPerm (τ * σ)) ↔
      H ≤ liftedDihedralPermSubgroup n :=
  ⟨fun h τ hτ ↦
    (forall_affine_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup hn τ).mp (h τ hτ),
   fun hle τ hτ ↦
    (forall_affine_isPanmagicPerm_mul_iff_mem_liftedDihedralPermSubgroup hn τ).mpr (hle hτ)⟩

/-- Left cosets of $\overline{D}_n$ by affine permutations depend only on slope:
$\pi_{a, b} \overline{D}_n = \pi_a \overline{D}_n$. -/
theorem affinePerm_smul_multidihedralPermSubgroup_eq_linearPerm_smul {n : ℕ} (a : (ZMod n)ˣ)
    (b : ZMod n) :
    affinePerm a b • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
      linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  rw [leftCoset_eq_iff, linearPerm_def, affinePerm_inv, affinePerm_mul_affinePerm, inv_mul_cancel,
    affinePerm_mem_multidihedralPermSubgroup_iff, mem_unitSqrtOne_iff, one_pow]

/-- Left cosets of $D_n^\#$ by affine permutations depend only on slope:
$\pi_{a, b} D_n^\# = \pi_a D_n^\#$. -/
theorem affinePerm_smul_liftedDihedralPermSubgroup_eq_linearPerm_smul {n : ℕ} (a : (ZMod n)ˣ)
    (b : ZMod n) :
    affinePerm a b • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
      linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  rw [leftCoset_eq_iff, linearPerm_def, affinePerm_inv, affinePerm_mul_affinePerm, inv_mul_cancel,
    affinePerm_mem_liftedDihedralPermSubgroup_iff, mem_liftedUnitSqrtOne_iff, map_one, one_pow]

/-- For $n \neq 0$, every permutation in $\pi_a D_n^\#$ is panmagic iff $a$ is panmagic. -/
theorem forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff {n : ℕ} [NeZero n]
    {a : (ZMod n)ˣ} :
    (∀ σ ∈ linearPerm a • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))),
      IsPanmagicPerm σ) ↔ IsPanmagicUnit a := by
  constructor
  · intro h
    have hpan := h (linearPerm a) ⟨1, one_mem _, mul_one _⟩
    rwa [linearPerm_def, isPanmagicPerm_affinePerm_iff] at hpan
  · rintro ha _ ⟨δ, hδ, rfl⟩
    rcases mem_liftedDihedralPermSubgroup_iff.mp hδ with ⟨u, hu, b, rfl⟩
    change IsPanmagicPerm (linearPerm a * affinePerm u b)
    rw [linearPerm_def, affinePerm_mul_affinePerm, isPanmagicPerm_affinePerm_iff]
    exact isPanmagicUnit_mul_of_mem_liftedUnitSqrtOne ha hu

/-- For $n \neq 0$, every permutation in $\pi_a \overline{D}_n$ is panmagic iff $a$ is panmagic. -/
theorem forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff {n : ℕ} [NeZero n]
    {a : (ZMod n)ˣ} :
    (∀ σ ∈ linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))),
      IsPanmagicPerm σ) ↔ IsPanmagicUnit a := by
  refine ⟨fun h ↦ ?_, fun ha _ hmem ↦
    forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mpr ha _
      (Set.smul_set_mono (multidihedralPermSubgroup_le_liftedDihedralPermSubgroup n) hmem)⟩
  have hpan := h (linearPerm a) ⟨1, one_mem _, mul_one _⟩
  rwa [linearPerm_def, isPanmagicPerm_affinePerm_iff] at hpan

end Papers.arxiv_2606_23735
