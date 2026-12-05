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

public import Papers.arxiv_2606_23735.PanmagicSubgroups
public import Papers.arxiv_2606_23735.QuadraticResidues
public import Papers.arxiv_2606_23735.SchemmelTotient

import Mathlib.Tactic.Ring

/-!
# Slope-Squaring Homomorphisms, Quotient Isomorphisms, and Square-Cyclic Post Covers

This module formalizes the slope-squaring homomorphisms, affine quotient isomorphism chains, the
strictly ternary panmagic unit coset $2 \sqrt{1}_{25}^\#$, and the $N$-ary panmagic coset power
theory over Pólya dimensions with square-cyclic radical from Section 6 (`\label{SlopeSq}`,
`\eqref{GAhomomorphism}`, `\label{SqCyc}`, `\label{comptheory}`, `\eqref{a^2k-1}`) of Sergiy
Koshkin and Jaeho Lee, *$N$-ary groups of panmagic permutations from the Post coset theorem*
(`arXiv:2606.23735`):

1. **Slope-squaring homomorphisms and quotient isomorphisms**: `slopeSqHom` and `reducedSlopeSqHom`,
   their kernels $\overline{D}_n$ and $D_n^\#$ and ranges $QR_n$ and $QR_{\mathrm{rad}(n)}$,
   normality of $\overline{D}_n$ and $D_n^\#$ in $\mathrm{Aff}(\mathbb{Z}_n)$, and the full chain of
   canonical quotient isomorphisms (`\eqref{GAhomomorphism}`).
2. **Panmagic unit ternary coset modulo $25$**: strict `3`-arity, equality with the panmagic units
   modulo $25$, and cardinality $10$ of $2 \sqrt{1}_{25}^\#$.
3. **Square-cyclic radicals and $N$-ary panmagic coset powers**: well-definedness and lifting of
   square-primitive roots modulo $\mathrm{rad}(n)$, cyclic quotient $\mathrm{Aff}(\mathbb{Z}_n) /
   D_n^\# \simeq \mathbb{Z}/(N - 1)\mathbb{Z}$, $N$-ary subgroup structure of $(\pi_r D_n^\#)^i$,
   exhaustion $\langle \pi_r, D_n^\# \rangle = \bigcup_{i=1}^{N-1} (\pi_r D_n^\#)^i =
   \mathrm{Aff}(\mathbb{Z}_n)$, automatic panmagicity of $\pi_r D_n^\#$ in Pólya dimensions, and
   panmagicity of all coset powers $1 \le i \le N - 2$ for prime powers $p^\alpha$ with $p \ge 5$
   (`\label{comptheory}`).

## Main declarations

- `Papers.«arxiv-2606.23735».slopeSqHom`, `Papers.«arxiv-2606.23735».reducedSlopeSqHom`,
  `Papers.«arxiv-2606.23735».ker_slopeSqHom`, `Papers.«arxiv-2606.23735».range_slopeSqHom`,
  `Papers.«arxiv-2606.23735».ker_reducedSlopeSqHom`,
  `Papers.«arxiv-2606.23735».range_reducedSlopeSqHom`,
  `Papers.«arxiv-2606.23735».instNormalMultidihedralSubgroupOfAffine`,
  `Papers.«arxiv-2606.23735».instNormalLiftedDihedralSubgroupOfAffine`.
- `Papers.«arxiv-2606.23735».affineQuotientMultidihedralEquivUnitsQuotient`,
  `Papers.«arxiv-2606.23735».affineQuotientMultidihedralEquivQuadraticResidues`,
  `Papers.«arxiv-2606.23735».affineQuotientLiftedDihedralEquivUnitsQuotient`,
  `Papers.«arxiv-2606.23735».unitsQuotientLiftedEquivRadicalUnitsQuotient`,
  `Papers.«arxiv-2606.23735».affineQuotientLiftedDihedralEquivRadicalQuadraticResidues`.
- `Papers.«arxiv-2606.23735».isStrictlyNarySubgroup_two_smul_liftedUnitSqrtOne_25`,
  `Papers.«arxiv-2606.23735».two_smul_liftedUnitSqrtOne_25_eq_isPanmagicUnit`,
  `Papers.«arxiv-2606.23735».natCard_two_smul_liftedUnitSqrtOne_25`.
- `Papers.«arxiv-2606.23735».linearPerm_smul_liftedDihedralPermSubgroup_eq_of_unitsMap_eq`,
  `Papers.«arxiv-2606.23735».exists_lift_isSquarePrimitiveRoot_of_isSquareCyclic_radical`,
  `Papers.«arxiv-2606.23735».linearPerm_smul_liftedDihedralPermSubgroup_pow`,
  `Papers.«arxiv-2606.23735».linearPerm_smul_multidihedralPermSubgroup_pow`,
  `Papers.«arxiv-2606.23735».nonempty_affineQuotientLiftedDihedral_mulEquiv_zmod`,
  `Papers.«arxiv-2606.23735».isNarySubgroup_coset_pow_of_isSquarePrimitiveRoot`,
  `Papers.«arxiv-2606.23735».iUnion_coset_pow_eq_affinePermSubgroup_of_isSquarePrimitiveRoot`,
  `Papers.«arxiv-2606.23735».postCover_coset_eq_affinePermSubgroup_of_isSquarePrimitiveRoot`,
  `Papers.«arxiv-2606.23735».closure_insert_linearPerm_liftedDihedral_eq_affinePermSubgroup`,
  `Papers.«arxiv-2606.23735».isPanmagicUnit_of_isSquarePrimitiveRoot_radical`,
  `Papers.«arxiv-2606.23735».forall_isPanmagicPerm_coset_of_isSquarePrimitiveRoot_radical`,
  `Papers.«arxiv-2606.23735».forall_isPanmagicPerm_coset_pow_prime_pow_of_isSquarePrimitiveRoot`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 6:
  - Section 6.1 (`\label{SlopeSq}`, `\eqref{GAhomomorphism}`, lines 358–387): `slopeSqHom`,
    `reducedSlopeSqHom`, kernels and ranges, normality instances, quotient isomorphism chains, and
    the modulo-$25$ ternary unit coset $2 \sqrt{1}_{25}^\#$.
  - Section 6.2 (`\label{SqCyc}`, `\label{comptheory}`, `\eqref{a^2k-1}`, lines 410–421):
    `nonempty_affineQuotientLiftedDihedral_mulEquiv_zmod`,
    `isNarySubgroup_coset_pow_of_isSquarePrimitiveRoot`,
    `iUnion_coset_pow_eq_affinePermSubgroup_of_isSquarePrimitiveRoot`,
    `postCover_coset_eq_affinePermSubgroup_of_isSquarePrimitiveRoot`,
    `closure_insert_linearPerm_liftedDihedral_eq_affinePermSubgroup`,
    `isPanmagicUnit_of_isSquarePrimitiveRoot_radical`,
    `forall_isPanmagicPerm_coset_of_isSquarePrimitiveRoot_radical`,
    `forall_isPanmagicPerm_coset_pow_prime_pow_of_isSquarePrimitiveRoot`.
-/

public section

namespace Papers.arxiv_2606_23735

open Subgroup
open scoped Pointwise

/-! ### Slope-squaring homomorphisms and quotient isomorphisms -/

/-- The slope-squaring homomorphism $\mathrm{Aff}(\mathbb{Z}_n) \to (\mathbb{Z}/n\mathbb{Z})^\times$
sending $\pi_{a, b}$ to $a^2$. -/
def slopeSqHom (n : ℕ) : affinePermSubgroup n →* (ZMod n)ˣ := (sqHom n).comp (slopeHom n)

theorem slopeSqHom_def (n : ℕ) : slopeSqHom n = (sqHom n).comp (slopeHom n) := by rfl

theorem slopeSqHom_apply {n : ℕ} (σ : affinePermSubgroup n) :
    slopeSqHom n σ = (slopeHom n σ) ^ 2 := by
  rw [slopeSqHom_def, MonoidHom.comp_apply, sqHom_apply]

@[simp, grind =]
theorem slopeSqHom_affinePerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n)
    (h : affinePerm a b ∈ affinePermSubgroup n) :
    slopeSqHom n ⟨affinePerm a b, h⟩ = a ^ 2 := by
  rw [slopeSqHom_apply, slopeHom_affinePerm]

@[simp, grind =]
theorem slopeSqHom_linearPerm {n : ℕ} (a : (ZMod n)ˣ)
    (h : linearPerm a ∈ affinePermSubgroup n) :
    slopeSqHom n ⟨linearPerm a, h⟩ = a ^ 2 := by
  rw [slopeSqHom_apply, slopeHom_linearPerm]

/-- The reduced slope-squaring homomorphism
$\mathrm{Aff}(\mathbb{Z}_n) \to (\mathbb{Z}/\mathrm{rad}(n)\mathbb{Z})^\times$ sending $\pi_{a, b}$
to $a^2 \bmod \mathrm{rad}(n)$. -/
noncomputable def reducedSlopeSqHom (n : ℕ) :
    affinePermSubgroup n →* (ZMod (UniqueFactorizationMonoid.radical n))ˣ :=
  (sqHom (UniqueFactorizationMonoid.radical n)).comp
    ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self).comp (slopeHom n))

theorem reducedSlopeSqHom_def (n : ℕ) :
    reducedSlopeSqHom n =
      (sqHom (UniqueFactorizationMonoid.radical n)).comp
        ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self).comp (slopeHom n)) := by rfl

theorem reducedSlopeSqHom_apply {n : ℕ} (σ : affinePermSubgroup n) :
    reducedSlopeSqHom n σ =
      (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self (slopeHom n σ)) ^ 2 := by
  rw [reducedSlopeSqHom_def, MonoidHom.comp_apply, MonoidHom.comp_apply, sqHom_apply]

@[simp, grind =]
theorem reducedSlopeSqHom_affinePerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n)
    (h : affinePerm a b ∈ affinePermSubgroup n) :
    reducedSlopeSqHom n ⟨affinePerm a b, h⟩ =
      (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2 := by
  rw [reducedSlopeSqHom_apply, slopeHom_affinePerm]

@[simp, grind =]
theorem reducedSlopeSqHom_linearPerm {n : ℕ} (a : (ZMod n)ˣ)
    (h : linearPerm a ∈ affinePermSubgroup n) :
    reducedSlopeSqHom n ⟨linearPerm a, h⟩ =
      (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2 := by
  rw [reducedSlopeSqHom_apply, slopeHom_linearPerm]

/-- The kernel of `slopeSqHom n` is $\overline{D}_n$ inside $\mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem ker_slopeSqHom (n : ℕ) :
    (slopeSqHom n).ker = (multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) := by
  ext σ
  obtain ⟨a, b, hσ⟩ := mem_affinePermSubgroup_iff.mp σ.2
  rw [show σ = ⟨affinePerm a b, affinePerm_mem_affinePermSubgroup a b⟩ from Subtype.ext hσ,
    MonoidHom.mem_ker, slopeSqHom_affinePerm, Subgroup.mem_subgroupOf,
    affinePerm_mem_multidihedralPermSubgroup_iff, mem_unitSqrtOne_iff]

/-- The range of `slopeSqHom n` is $QR_n$. -/
theorem range_slopeSqHom (n : ℕ) : (slopeSqHom n).range = quadraticResidues n := by
  ext x
  rw [MonoidHom.mem_range, mem_quadraticResidues_iff]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨slopeHom n σ, slopeSqHom_apply σ ▸ hσ⟩,
    fun ⟨a, ha⟩ ↦ ⟨⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩, by simpa using ha⟩⟩

/-- The kernel of `reducedSlopeSqHom n` is $D_n^\#$ inside $\mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem ker_reducedSlopeSqHom (n : ℕ) :
    (reducedSlopeSqHom n).ker =
      (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) := by
  ext σ
  obtain ⟨a, b, hσ⟩ := mem_affinePermSubgroup_iff.mp σ.2
  rw [show σ = ⟨affinePerm a b, affinePerm_mem_affinePermSubgroup a b⟩ from Subtype.ext hσ,
    MonoidHom.mem_ker, reducedSlopeSqHom_affinePerm, Subgroup.mem_subgroupOf,
    affinePerm_mem_liftedDihedralPermSubgroup_iff, mem_liftedUnitSqrtOne_iff]

/-- For $n \neq 0$, the range of `reducedSlopeSqHom n` is $QR_{\mathrm{rad}(n)}$. -/
theorem range_reducedSlopeSqHom (n : ℕ) [NeZero n] :
    (reducedSlopeSqHom n).range = quadraticResidues (UniqueFactorizationMonoid.radical n) := by
  ext x
  rw [MonoidHom.mem_range, mem_quadraticResidues_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self (slopeHom n σ),
    reducedSlopeSqHom_apply σ ▸ hσ⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ZMod.unitsMap_surjective UniqueFactorizationMonoid.radical_dvd_self b
  exact ⟨⟨linearPerm a, linearPerm_mem_affinePermSubgroup a⟩, by simpa using hb⟩

/-- $\overline{D}_n$ is normal in $\mathrm{Aff}(\mathbb{Z}_n)$. -/
instance instNormalMultidihedralSubgroupOfAffine (n : ℕ) :
    ((multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)).Normal :=
  ker_slopeSqHom n ▸ inferInstance

/-- $D_n^\#$ is normal in $\mathrm{Aff}(\mathbb{Z}_n)$. -/
instance instNormalLiftedDihedralSubgroupOfAffine (n : ℕ) :
    ((liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)).Normal :=
  ker_reducedSlopeSqHom n ▸ inferInstance

/-- Canonical isomorphism
$\mathrm{Aff}(\mathbb{Z}_n) / \overline{D}_n \simeq^* (\mathbb{Z}/n\mathbb{Z})^\times / \sqrt{1}_n$
induced by `slopeHom n`. -/
noncomputable def affineQuotientMultidihedralEquivUnitsQuotient (n : ℕ) :
    affinePermSubgroup n ⧸ (multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) ≃*
      (ZMod n)ˣ ⧸ unitSqrtOne n := by
  let φ := (QuotientGroup.mk' (unitSqrtOne n)).comp (slopeHom n)
  have hker : (multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) = φ.ker := by
    rw [← ker_slopeSqHom]
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, mem_unitSqrtOne_iff, slopeSqHom_apply]
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivOfSurjective
    φ (QuotientGroup.mk_surjective.comp (slopeHom_surjective n)))

@[simp]
theorem affineQuotientMultidihedralEquivUnitsQuotient_mk {n : ℕ} (σ : affinePermSubgroup n) :
    affineQuotientMultidihedralEquivUnitsQuotient n (QuotientGroup.mk σ) =
      QuotientGroup.mk (slopeHom n σ) := by rfl

/-- Canonical isomorphism $\mathrm{Aff}(\mathbb{Z}_n) / \overline{D}_n \simeq^* QR_n$. -/
noncomputable def affineQuotientMultidihedralEquivQuadraticResidues (n : ℕ) :
    affinePermSubgroup n ⧸ (multidihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) ≃*
      quadraticResidues n :=
  (affineQuotientMultidihedralEquivUnitsQuotient n).trans (unitsQuotientUnitSqrtOneEquiv n)

@[simp]
theorem coe_affineQuotientMultidihedralEquivQuadraticResidues_mk {n : ℕ}
    (σ : affinePermSubgroup n) :
    (affineQuotientMultidihedralEquivQuadraticResidues n (QuotientGroup.mk σ) : (ZMod n)ˣ) =
      slopeSqHom n σ := by
  change (unitsQuotientUnitSqrtOneEquiv n
    (affineQuotientMultidihedralEquivUnitsQuotient n (QuotientGroup.mk σ)) : (ZMod n)ˣ) = _
  rw [affineQuotientMultidihedralEquivUnitsQuotient_mk, coe_unitsQuotientUnitSqrtOneEquiv_mk,
    slopeSqHom_apply]

/-- Canonical isomorphism
$\mathrm{Aff}(\mathbb{Z}_n) / D_n^\# \simeq^* (\mathbb{Z}/n\mathbb{Z})^\times / \sqrt{1}_n^\#$
induced by `slopeHom n`. -/
noncomputable def affineQuotientLiftedDihedralEquivUnitsQuotient (n : ℕ) :
    affinePermSubgroup n ⧸ (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) ≃*
      (ZMod n)ˣ ⧸ liftedUnitSqrtOne n := by
  let φ := (QuotientGroup.mk' (liftedUnitSqrtOne n)).comp (slopeHom n)
  have hker : (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) = φ.ker := by
    rw [← ker_reducedSlopeSqHom]
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, mem_liftedUnitSqrtOne_iff, reducedSlopeSqHom_apply]
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivOfSurjective
    φ (QuotientGroup.mk_surjective.comp (slopeHom_surjective n)))

@[simp]
theorem affineQuotientLiftedDihedralEquivUnitsQuotient_mk {n : ℕ} (σ : affinePermSubgroup n) :
    affineQuotientLiftedDihedralEquivUnitsQuotient n (QuotientGroup.mk σ) =
      QuotientGroup.mk (slopeHom n σ) := by rfl

/-- For $n \neq 0$, canonical isomorphism $(\mathbb{Z}/n\mathbb{Z})^\times / \sqrt{1}_n^\# \simeq^*
(\mathbb{Z}/\mathrm{rad}(n)\mathbb{Z})^\times / \sqrt{1}_{\mathrm{rad}(n)}$. -/
noncomputable def unitsQuotientLiftedEquivRadicalUnitsQuotient (n : ℕ) [NeZero n] :
    (ZMod n)ˣ ⧸ liftedUnitSqrtOne n ≃*
      (ZMod (UniqueFactorizationMonoid.radical n))ˣ ⧸
        unitSqrtOne (UniqueFactorizationMonoid.radical n) := by
  let ψ := (QuotientGroup.mk' (unitSqrtOne (UniqueFactorizationMonoid.radical n))).comp
    (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self)
  have hker : liftedUnitSqrtOne n = ψ.ker := by
    ext a
    rw [mem_liftedUnitSqrtOne_iff, MonoidHom.mem_ker, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_unitSqrtOne_iff]
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivOfSurjective
    ψ (QuotientGroup.mk_surjective.comp
      (ZMod.unitsMap_surjective UniqueFactorizationMonoid.radical_dvd_self)))

@[simp]
theorem unitsQuotientLiftedEquivRadicalUnitsQuotient_mk {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    unitsQuotientLiftedEquivRadicalUnitsQuotient n (QuotientGroup.mk a) =
      QuotientGroup.mk (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) := by rfl

/-- For $n \neq 0$, canonical isomorphism
$\mathrm{Aff}(\mathbb{Z}_n) / D_n^\# \simeq^* QR_{\mathrm{rad}(n)}$. -/
noncomputable def affineQuotientLiftedDihedralEquivRadicalQuadraticResidues (n : ℕ) [NeZero n] :
    affinePermSubgroup n ⧸ (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n) ≃*
      quadraticResidues (UniqueFactorizationMonoid.radical n) :=
  (affineQuotientLiftedDihedralEquivUnitsQuotient n).trans (unitsQuotientLiftedUnitSqrtOneEquiv n)

@[simp]
theorem coe_affineQuotientLiftedDihedralEquivRadicalQuadraticResidues_mk {n : ℕ} [NeZero n]
    (σ : affinePermSubgroup n) :
    (affineQuotientLiftedDihedralEquivRadicalQuadraticResidues n (QuotientGroup.mk σ) :
      (ZMod (UniqueFactorizationMonoid.radical n))ˣ) = reducedSlopeSqHom n σ := by
  change (unitsQuotientLiftedUnitSqrtOneEquiv n
    (affineQuotientLiftedDihedralEquivUnitsQuotient n (QuotientGroup.mk σ)) :
      (ZMod (UniqueFactorizationMonoid.radical n))ˣ) = _
  rw [affineQuotientLiftedDihedralEquivUnitsQuotient_mk,
    coe_unitsQuotientLiftedUnitSqrtOneEquiv_mk, reducedSlopeSqHom_apply]

/-! ### Strictly ternary panmagic unit coset modulo $25$ -/

private lemma val_cast_eq_castHom {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    (x.val : ZMod d) = ZMod.castHom hd (ZMod d) x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  simp

private lemma primeFactors_25 : (25 : ℕ).primeFactors = {5} := by
  rw [show (25 : ℕ) = 5 ^ 2 by rfl, Nat.primeFactors_pow_succ,
    (by decide : Nat.Prime 5).primeFactors]

private lemma mem_liftedUnitSqrtOne_25_iff (a : (ZMod 25)ˣ) :
    a ∈ liftedUnitSqrtOne 25 ↔ ((a : ZMod 25).val : ZMod 5) ^ 2 = 1 := by
  rw [mem_liftedUnitSqrtOne_iff_forall_primeFactors, primeFactors_25]
  simp only [Finset.mem_singleton, forall_eq]

/-- The unit coset $2 \sqrt{1}_{25}^\#$ in $(\mathbb{Z}/25\mathbb{Z})^\times$ is strictly `3`-ary.
-/
theorem isStrictlyNarySubgroup_two_smul_liftedUnitSqrtOne_25 :
    IsStrictlyNarySubgroup 3 (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 25) •
      (liftedUnitSqrtOne 25 : Set (ZMod 25)ˣ)) := by
  let u2 : (ZMod 25)ˣ := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 25)
  have hu2_sq : u2 ^ 2 ∈ liftedUnitSqrtOne 25 := by
    rw [mem_liftedUnitSqrtOne_25_iff]
    decide
  have hu2_not : u2 ∉ liftedUnitSqrtOne 25 := by
    rw [mem_liftedUnitSqrtOne_25_iff]
    decide
  have hsub := isNarySubgroup_leftCoset_of_pow_mem (le_top : liftedUnitSqrtOne 25 ≤ ⊤)
    (by decide : 2 ≤ 3) (Subgroup.mem_top u2) hu2_sq
  rw [isStrictlyNarySubgroup_iff, isStrictlyNary_iff]
  refine ⟨hsub, ⟨by decide, hsub.isMulNaryClosed, fun N' hN' hlt hclosed ↦ ?_⟩⟩
  obtain rfl : N' = 2 := by omega
  have hsq := hclosed.pow_mem (⟨1, one_mem _, mul_one _⟩ :
    u2 ∈ u2 • (liftedUnitSqrtOne 25 : Set (ZMod 25)ˣ))
  rw [mem_leftCoset_iff, sq, inv_mul_cancel_left] at hsq
  exact hu2_not hsq

/-- The strictly ternary unit coset $2 \sqrt{1}_{25}^\#$ equals the set of panmagic units mod $25$.
-/
theorem two_smul_liftedUnitSqrtOne_25_eq_isPanmagicUnit :
    ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 25) •
      (liftedUnitSqrtOne 25 : Set (ZMod 25)ˣ) = {a : (ZMod 25)ˣ | IsPanmagicUnit a} := by
  ext a
  let u2 : (ZMod 25)ˣ := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 25)
  change a ∈ u2 • (liftedUnitSqrtOne 25 : Set (ZMod 25)ˣ) ↔ _
  rw [mem_leftCoset_iff, SetLike.mem_coe, Set.mem_ofPred, mem_liftedUnitSqrtOne_25_iff,
    isPanmagicUnit_iff_forall_primeFactors, primeFactors_25]
  simp only [Finset.mem_singleton, forall_eq]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : 5 ∣ 25 := by decide
  rw [val_cast_eq_castHom hd (((u2⁻¹ * a : (ZMod 25)ˣ) : ZMod 25)),
    val_cast_eq_castHom hd (a : ZMod 25), Units.val_mul, map_mul]
  have hy1 : 2 * ZMod.castHom hd (ZMod 5) ((u2⁻¹ : (ZMod 25)ˣ) : ZMod 25) = 1 := by
    have h2 : (2 : ZMod 5) = ZMod.castHom hd (ZMod 5) (u2 : ZMod 25) := by
      change ((2 : ℕ) : ZMod 5) = ZMod.castHom hd (ZMod 5) ((2 : ℕ) : ZMod 25)
      rw [map_natCast]
    rw [h2, ← map_mul, Units.mul_inv, map_one]
  have hx0 : ZMod.castHom hd (ZMod 5) (a : ZMod 25) ≠ 0 :=
    ((ZMod.castHom hd (ZMod 5)).isUnit_map a.isUnit).ne_zero
  generalize ZMod.castHom hd (ZMod 5) ((u2⁻¹ : (ZMod 25)ˣ) : ZMod 25) = y at hy1 ⊢
  generalize ZMod.castHom hd (ZMod 5) (a : ZMod 25) = x at hx0 ⊢
  revert x y hy1 hx0
  decide

/-- The strictly ternary panmagic unit coset $2 \sqrt{1}_{25}^\#$ has cardinality $10$. -/
theorem natCard_two_smul_liftedUnitSqrtOne_25 :
    Nat.card ((ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 25) •
      (liftedUnitSqrtOne 25 : Set (ZMod 25)ˣ) : Set (ZMod 25)ˣ)) = 10 := by
  rw [two_smul_liftedUnitSqrtOne_25_eq_isPanmagicUnit]
  change Nat.card {a : (ZMod 25)ˣ // IsPanmagicUnit a} = 10
  rw [natCard_isPanmagicUnit, schemmelTotient_eq_div_radical_mul_prod
    (by rw [primeFactors_25]; simp), Nat.radical_eq_prod_primeFactors, primeFactors_25]
  decide

/-! ### Square-cyclic radicals and $N$-ary panmagic coset powers -/

/-- Units $r, r' \in (\mathbb{Z}/n\mathbb{Z})^\times$ agreeing modulo $\mathrm{rad}(n)$ define the
same left coset $\pi_r D_n^\# = \pi_{r'} D_n^\#$. -/
theorem linearPerm_smul_liftedDihedralPermSubgroup_eq_of_unitsMap_eq {n : ℕ} {r r' : (ZMod n)ˣ}
    (h : ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r =
      ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r') :
    linearPerm r • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
      linearPerm r' • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  rw [leftCoset_eq_iff, linearPerm_inv, linearPerm_mul,
    linearPerm_mem_liftedDihedralPermSubgroup_iff, mem_liftedUnitSqrtOne_iff, map_mul, map_inv, h,
    inv_mul_cancel, one_pow]

/-- Every square-primitive root modulo $\mathrm{rad}(n)$ ($n \neq 0$) lifts to a unit in
$(\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem exists_lift_isSquarePrimitiveRoot_of_isSquareCyclic_radical {n : ℕ} [NeZero n]
    (hcyc : IsSquareCyclic (UniqueFactorizationMonoid.radical n)) :
    ∃ r : (ZMod n)ˣ,
      IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r) := by
  obtain ⟨r₀, hr₀⟩ := (exists_isSquarePrimitiveRoot_iff_isSquareCyclic (Nat.radical_pos n)).mpr hcyc
  obtain ⟨r, rfl⟩ := ZMod.unitsMap_surjective UniqueFactorizationMonoid.radical_dvd_self r₀
  exact ⟨r, hr₀⟩

/-- For $1 \le i$, $(\pi_r D_n^\#)^i = \pi_{r^i} D_n^\#$. -/
theorem linearPerm_smul_liftedDihedralPermSubgroup_pow {n : ℕ} (r : (ZMod n)ˣ) {i : ℕ}
    (hi : 1 ≤ i) :
    (linearPerm r • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ^ i =
      linearPerm (r ^ i) • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  rw [leftCoset_pow_eq_pow_smul (liftedDihedralPermSubgroup_le_affinePermSubgroup n)
    ⟨linearPerm r, linearPerm_mem_affinePermSubgroup r⟩ hi, linearPerm_pow]

/-- For $1 \le i$, $(\pi_r \overline{D}_n)^i = \pi_{r^i} \overline{D}_n$. -/
theorem linearPerm_smul_multidihedralPermSubgroup_pow {n : ℕ} (r : (ZMod n)ˣ) {i : ℕ}
    (hi : 1 ≤ i) :
    (linearPerm r • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ^ i =
      linearPerm (r ^ i) • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  rw [leftCoset_pow_eq_pow_smul (multidihedralPermSubgroup_le_affinePermSubgroup n)
    ⟨linearPerm r, linearPerm_mem_affinePermSubgroup r⟩ hi, linearPerm_pow]

/-- For odd $n$ with square-cyclic radical, $\mathrm{Aff}(\mathbb{Z}_n) / D_n^\#$ is isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/(N - 1)\mathbb{Z})$ where
$N = (\mathrm{rad}(n) \cdot \varphi(n)) / (n \cdot 2^{\omega(n)}) + 1$. -/
theorem nonempty_affineQuotientLiftedDihedral_mulEquiv_zmod {n : ℕ} (hn : Odd n)
    (hcyc : IsSquareCyclic (UniqueFactorizationMonoid.radical n)) :
    let N := (UniqueFactorizationMonoid.radical n * n.totient) / (n * 2 ^ n.primeFactors.card) + 1
    Nonempty ((affinePermSubgroup n ⧸
      (liftedDihedralPermSubgroup n).subgroupOf (affinePermSubgroup n)) ≃*
      Multiplicative (ZMod (N - 1))) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  intro N
  have hcard : Nat.card (quadraticResidues (UniqueFactorizationMonoid.radical n)) = N - 1 :=
    natCard_quadraticResidues_radical hn
  exact ⟨(affineQuotientLiftedDihedralEquivRadicalQuadraticResidues n).trans
    (hcard ▸ (zmodCyclicMulEquiv (isSquareCyclic_iff.mp hcyc).2).symm)⟩

private lemma orderOf_sq_eq_card_of_isSquarePrimitiveRoot_radical {n : ℕ} (hn : Odd n)
    {r : (ZMod n)ˣ}
    (hr : IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r)) :
    orderOf ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r) ^ 2) =
      (UniqueFactorizationMonoid.radical n * n.totient) / (n * 2 ^ n.primeFactors.card) := by
  rw [← Nat.card_zpowers, isSquarePrimitiveRoot_iff.mp hr, natCard_quadraticResidues_radical hn]

private lemma one_le_quadraticResidues_radical_card {n : ℕ} (hn : Odd n) :
    1 ≤ (UniqueFactorizationMonoid.radical n * n.totient) / (n * 2 ^ n.primeFactors.card) := by
  have : NeZero (UniqueFactorizationMonoid.radical n) := ⟨UniqueFactorizationMonoid.radical_ne_zero⟩
  rw [← natCard_quadraticResidues_radical hn]
  exact Nat.card_pos

/-- For odd $n$ and any lift $r \in (\mathbb{Z}/n\mathbb{Z})^\times$ of a square-primitive root of
$\mathrm{rad}(n)$, every coset power $(\pi_r D_n^\#)^i$ ($1 \le i$) is an $N$-ary subgroup for
$N = (\mathrm{rad}(n) \cdot \varphi(n)) / (n \cdot 2^{\omega(n)}) + 1$. -/
theorem isNarySubgroup_coset_pow_of_isSquarePrimitiveRoot {n : ℕ} (hn : Odd n) {r : (ZMod n)ˣ}
    (hr : IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r))
    {i : ℕ} (hi : 1 ≤ i) :
    IsNarySubgroup
      ((UniqueFactorizationMonoid.radical n * n.totient) / (n * 2 ^ n.primeFactors.card) + 1)
      ((linearPerm r • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ^ i) := by
  have hcyc := (exists_isSquarePrimitiveRoot_iff_isSquareCyclic (Nat.radical_pos n)).mp ⟨_, hr⟩
  have h1 := one_le_quadraticResidues_radical_card hn
  rw [linearPerm_smul_liftedDihedralPermSubgroup_pow r hi]
  exact isNarySubgroup_leftCoset_of_quotient_mulEquiv_zmod
    (liftedDihedralPermSubgroup_le_affinePermSubgroup n) (by omega)
    (nonempty_affineQuotientLiftedDihedral_mulEquiv_zmod hn hcyc)
    (linearPerm_mem_affinePermSubgroup (r ^ i))

/-- For odd $n$ and any lift $r \in (\mathbb{Z}/n\mathbb{Z})^\times$ of a square-primitive root of
$\mathrm{rad}(n)$, $\bigcup_{i=1}^{N-1} (\pi_r D_n^\#)^i = \mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem iUnion_coset_pow_eq_affinePermSubgroup_of_isSquarePrimitiveRoot {n : ℕ} (hn : Odd n)
    {r : (ZMod n)ˣ}
    (hr : IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r)) :
    let N := (UniqueFactorizationMonoid.radical n * n.totient) / (n * 2 ^ n.primeFactors.card) + 1
    (⋃ i ∈ Finset.Icc 1 (N - 1),
      (linearPerm r • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ^ i) =
      (affinePermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  intro N
  set M := N - 1
  have hM_pos : 1 ≤ M := one_le_quadraticResidues_radical_card hn
  set rR := ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r
  have hord : orderOf (rR ^ 2) = M := orderOf_sq_eq_card_of_isSquarePrimitiveRoot_radical hn hr
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun i hi σ hσ ↦ ?_) fun σ hσ ↦ ?_
  · rw [linearPerm_smul_liftedDihedralPermSubgroup_pow r (Finset.mem_Icc.mp hi).1] at hσ
    rcases hσ with ⟨δ, hδ, rfl⟩
    exact (affinePermSubgroup n).mul_mem (linearPerm_mem_affinePermSubgroup _)
      (liftedDihedralPermSubgroup_le_affinePermSubgroup n hδ)
  · let σ' : affinePermSubgroup n := ⟨σ, hσ⟩
    have hmem_zpow : reducedSlopeSqHom n σ' ∈ Subgroup.zpowers (rR ^ 2) := by
      rw [isSquarePrimitiveRoot_iff.mp hr, ← range_reducedSlopeSqHom n]
      exact MonoidHom.mem_range.mpr ⟨σ', rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem_zpow
    have hnonneg : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k (by omega)
    let j : ℕ := (k % (M : ℤ)).toNat
    have hj_lt : j < M := by omega
    have hj_pow : (rR ^ 2) ^ j = (rR ^ 2) ^ k := by
      rw [← zpow_mod_orderOf (rR ^ 2) k, hord, ← Int.toNat_of_nonneg hnonneg, zpow_natCast]
    let i : ℕ := if j = 0 then M else j
    have hi_mem : i ∈ Finset.Icc 1 M := by
      dsimp [i]
      split_ifs with hj0 <;> rw [Finset.mem_Icc] <;> omega
    have hi_pow : (rR ^ 2) ^ i = reducedSlopeSqHom n σ' := by
      dsimp [i]
      split_ifs with hj0
      · rw [← hk, ← hj_pow, hj0, pow_zero, ← hord, pow_orderOf_eq_one]
      · rw [← hk, ← hj_pow]
    refine Set.mem_biUnion hi_mem ?_
    rw [linearPerm_smul_liftedDihedralPermSubgroup_pow r (Finset.mem_Icc.mp hi_mem).1,
      mem_leftCoset_iff, SetLike.mem_coe]
    let τ' : affinePermSubgroup n := ⟨linearPerm (r ^ i), linearPerm_mem_affinePermSubgroup _⟩
    have hker : τ'⁻¹ * σ' ∈ (reducedSlopeSqHom n).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      dsimp [τ']
      rw [reducedSlopeSqHom_linearPerm, map_pow, ← pow_mul, mul_comm i 2, pow_mul, hi_pow]
    rwa [ker_reducedSlopeSqHom, Subgroup.mem_subgroupOf] at hker

/-- For odd $n$ and any lift $r \in (\mathbb{Z}/n\mathbb{Z})^\times$ of a square-primitive root of
$\mathrm{rad}(n)$, the Post cover of $\pi_r D_n^\#$ is $\mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem postCover_coset_eq_affinePermSubgroup_of_isSquarePrimitiveRoot {n : ℕ} (hn : Odd n)
    {r : (ZMod n)ˣ}
    (hr : IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r)) :
    postCover (linearPerm r • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      affinePermSubgroup n := by
  set C := linearPerm r • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))
  refine le_antisymm ?_ fun σ hσ ↦ ?_
  · rw [postCover_def, Subgroup.closure_le]
    rintro _ ⟨δ, hδ, rfl⟩
    exact (affinePermSubgroup n).mul_mem (linearPerm_mem_affinePermSubgroup r)
      (liftedDihedralPermSubgroup_le_affinePermSubgroup n hδ)
  · have hσ' : σ ∈ (affinePermSubgroup n : Set (Equiv.Perm (ZMod n))) := hσ
    rw [← iUnion_coset_pow_eq_affinePermSubgroup_of_isSquarePrimitiveRoot hn hr] at hσ'
    rcases Set.mem_iUnion₂.mp hσ' with ⟨i, _, hσi⟩
    have hpow : ∀ k : ℕ, C ^ k ⊆ (postCover C : Set (Equiv.Perm (ZMod n))) := fun k ↦ by
      induction k with
      | zero =>
        rintro _ rfl
        exact one_mem _
      | succ _ ih =>
        rw [pow_succ']
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact mul_mem (subset_postCover C hx) (ih hy)
    exact hpow i hσi

/-- For odd $n$ and any lift $r \in (\mathbb{Z}/n\mathbb{Z})^\times$ of a square-primitive root of
$\mathrm{rad}(n)$, $\langle \pi_r, D_n^\# \rangle = \mathrm{Aff}(\mathbb{Z}_n)$. -/
theorem closure_insert_linearPerm_liftedDihedral_eq_affinePermSubgroup {n : ℕ} (hn : Odd n)
    {r : (ZMod n)ˣ}
    (hr : IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r)) :
    Subgroup.closure
      (insert (linearPerm r) (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      affinePermSubgroup n := by
  rw [← postCover_leftCoset]
  exact postCover_coset_eq_affinePermSubgroup_of_isSquarePrimitiveRoot hn hr

private lemma isPanmagicUnit_mul_of_mem_liftedUnitSqrtOne {n : ℕ} [NeZero n] {a u : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) (hu : u ∈ liftedUnitSqrtOne n) : IsPanmagicUnit (a * u) := by
  rw [isPanmagicUnit_iff_forall_primeFactors] at ha ⊢
  have hu' := (mem_liftedUnitSqrtOne_iff_forall_primeFactors u).mp hu
  intro p hp
  have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  rw [val_cast_eq_castHom hd ((a * u : (ZMod n)ˣ) : ZMod n), Units.val_mul, map_mul,
    ← val_cast_eq_castHom hd, ← val_cast_eq_castHom hd, mul_pow, hu' p hp, mul_one]
  exact ha p hp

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

/-- In any Pólya dimension $n$, every lift $r \in (\mathbb{Z}/n\mathbb{Z})^\times$ of a
square-primitive root of $\mathrm{rad}(n)$ is automatically a panmagic unit. -/
theorem isPanmagicUnit_of_isSquarePrimitiveRoot_radical {n : ℕ} (hn : IsPolyaDim n)
    {r : (ZMod n)ˣ}
    (hr : IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r)) :
    IsPanmagicUnit r := by
  have : NeZero n := hn.neZero
  obtain ⟨_, h2, h3⟩ := isPolyaDim_iff.mp hn
  obtain ⟨a₀, ha₀⟩ := exists_isPanmagicUnit_of_not_dvd h2 h3
  have hmem : (linearPerm a₀ : Equiv.Perm (ZMod n)) ∈
      (affinePermSubgroup n : Set (Equiv.Perm (ZMod n))) := linearPerm_mem_affinePermSubgroup a₀
  rw [← iUnion_coset_pow_eq_affinePermSubgroup_of_isSquarePrimitiveRoot hn.odd hr] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, hmem_i⟩
  rw [linearPerm_smul_liftedDihedralPermSubgroup_pow r (Finset.mem_Icc.mp hi).1] at hmem_i
  rcases hmem_i with ⟨δ, hδ, heq⟩
  rcases mem_liftedDihedralPermSubgroup_iff.mp hδ with ⟨u, hu, b, rfl⟩
  change linearPerm (r ^ i) * affinePerm u b = linearPerm a₀ at heq
  rw [linearPerm_def, affinePerm_mul_affinePerm, linearPerm_def, affinePerm_eq_affinePerm_iff]
    at heq
  have hri : r ^ i = a₀ * u⁻¹ := by
    calc r ^ i = (r ^ i * u) * u⁻¹ := (mul_inv_cancel_right (r ^ i) u).symm
      _ = a₀ * u⁻¹ := by rw [heq.1]
  exact isPanmagicUnit_of_pow (hri ▸
    isPanmagicUnit_mul_of_mem_liftedUnitSqrtOne ha₀ ((liftedUnitSqrtOne n).inv_mem hu))

/-- In any Pólya dimension $n$, if $r \in (\mathbb{Z}/n\mathbb{Z})^\times$ reduces to a
square-primitive root mod $\mathrm{rad}(n)$, then every element of $\pi_r D_n^\#$ is panmagic. -/
theorem forall_isPanmagicPerm_coset_of_isSquarePrimitiveRoot_radical {n : ℕ} (hn : IsPolyaDim n)
    {r : (ZMod n)ˣ}
    (hr : IsSquarePrimitiveRoot (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self r)) :
    have : NeZero n := hn.neZero
    ∀ σ ∈ linearPerm r • (liftedDihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))),
      IsPanmagicPerm σ := by
  have : NeZero n := hn.neZero
  exact forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mpr
    (isPanmagicUnit_of_isSquarePrimitiveRoot_radical hn hr)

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

/-- For prime $p \ge 5$, $\alpha \neq 0$, and any lift $r$ of a square-primitive root modulo
$\mathrm{rad}(p^\alpha)$, every coset power $(\pi_r D_{p^\alpha}^\#)^i$ ($1 \le i \le N - 2$)
consists entirely of panmagic permutations. -/
theorem forall_isPanmagicPerm_coset_pow_prime_pow_of_isSquarePrimitiveRoot {p α : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hα : α ≠ 0) {r : (ZMod (p ^ α))ˣ}
    (hr : IsSquarePrimitiveRoot
      (ZMod.unitsMap (UniqueFactorizationMonoid.radical_dvd_self (a := p ^ α)) r))
    {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ ((UniqueFactorizationMonoid.radical (p ^ α) * (p ^ α).totient) /
      (p ^ α * 2 ^ (p ^ α).primeFactors.card) + 1) - 2) :
    have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
    ∀ σ ∈ (linearPerm r •
      (liftedDihedralPermSubgroup (p ^ α) : Set (Equiv.Perm (ZMod (p ^ α))))) ^ i,
      IsPanmagicPerm σ := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hpolya : IsPolyaDim (p ^ α) := isPolyaDim_prime_pow hp hp5 hα
  rw [linearPerm_smul_liftedDihedralPermSubgroup_pow r hi1]
  refine forall_isPanmagicPerm_linearPerm_smul_liftedDihedralPermSubgroup_iff.mpr ?_
  by_contra hnot
  have hmem := (mem_liftedUnitSqrtOne_prime_pow_iff_not_isPanmagicUnit hp hα).mpr hnot
  rw [mem_liftedUnitSqrtOne_iff, map_pow, ← pow_mul, mul_comm i 2, pow_mul] at hmem
  have hdvd := orderOf_dvd_of_pow_eq_one hmem
  rw [orderOf_sq_eq_card_of_isSquarePrimitiveRoot_radical hpolya.odd hr] at hdvd
  have hle := Nat.le_of_dvd hi1 hdvd
  omega

end Papers.arxiv_2606_23735
