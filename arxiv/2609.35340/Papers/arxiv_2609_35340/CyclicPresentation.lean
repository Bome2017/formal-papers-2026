module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Lambropoulou, Lucrezia Beatrice
   Lorenzi, "On pure braids and bonded braids", arXiv:2609.35340 (v1),
   https://arxiv.org/abs/2609.35340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2609_35340.PureBraid

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Artin, Cyclic, and Redundant Presentations of Pure and Full Braid Groups

Formalizes first-strand pure braid combing and Artin's classical presentation of `P_n` (Section 1.2)
together with the cyclic presentation of `P_n` and the redundant presentation of `B_n` (Section 2)
from Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and bonded braids*
(`arXiv:2609.35340v1`), under standard Lean axioms:

1. **First-strand combing**: transports `pureBraidCombingEquiv` across
   `pureStrandRevAut` to construct `firstStrandCombingEquiv : FreeGroup (Fin m) ⋊[firstStrandAction
   m] pureSubgroup m ≃* pureSubgroup (m + 1)` multiplying `firstStrandHom m` and `shiftSuccPureHom`.
2. **Artin's presentation of `P_n`**: defines `ArtinPureRel`, `artinPureRelSet`,
   and `ArtinPureGroup n := PresentedGroup (artinPureRelSet n)` with `artinPureOf`, universal lift,
   and `@[ext]`, and proves `artinPureGroupEquiv : ArtinPureGroup n ≃* pureSubgroup n`.
3. **Cyclic presentation of `P_n`**: defines `CyclicPureRel`,
   `cyclicPureRelSet`, and `CyclicPureGroup n := PresentedGroup (cyclicPureRelSet n)` on `P₁–P₄`,
   proves the three-way cyclic and alternative slide identities inside `CyclicPureGroup n`, proves
   purely group-theoretically that `normalClosure (artinPureRelSet n)` equals
   `normalClosure (cyclicPureRelSet n)`, and deduces `artinPureEquivCyclicPure` and
   `cyclicPureGroupEquiv`.
4. **Redundant presentation of `B_n`**: defines `RedundantBraidGen`,
   `RedundantBraidRel`, `redundantBraidRelSet`, and `RedundantBraidGroup n` on `Σ₁–Σ₃`, `P₁–P₄`,
   `M₁–M₅`, derives `M₆` from `Σ₃`, proves `redundantBraidGroupEquiv : RedundantBraidGroup n ≃*
   BraidGroup n`, and establishes `cyclicPureEquivRedundantPureSubgroup`.

## Main declarations

- `firstStrandHom`, `shiftSuccPureHom`, `firstStrandAction`, `firstStrandCombingEquiv`,
  `firstStrandHom_injective`, `shiftSuccPureHom_injective`.
- `ArtinPureRel`, `artinPureRelSet`, `ArtinPureGroup`, `artinPureOf`, `ArtinPureGroup.lift`,
  `ArtinPureGroup.hom_ext`, `artinPureGroupEquiv`.
- `CyclicPureRel`, `cyclicPureRelSet`, `CyclicPureGroup`, `cyclicPureOf`, `CyclicPureGroup.lift`,
  `CyclicPureGroup.hom_ext`, `cyclicPureOf_cyclic_rels`, `cyclicPureOf_slide_conj`,
  `normalClosure_artinPureRelSet_eq_cyclicPureRelSet`, `artinPureEquivCyclicPure`,
  `cyclicPureGroupEquiv`.
- `RedundantBraidGen`, `RedundantBraidRel`, `redundantBraidRelSet`, `RedundantBraidGroup`,
  `redundantSigma`, `redundantPure`, `RedundantBraidGroup.lift`, `RedundantBraidGroup.hom_ext`,
  `redundantPure_conj_sigma_m6`, `redundantBraidGroupEquiv`, `cyclicToRedundant`,
  `redundantPureSubgroup`, `cyclicPureEquivRedundantPureSubgroup`.

## Source correspondence (`newmain.tex`)

- `\label{combing}`: `firstStrandHom`, `shiftSuccPureHom`, `firstStrandAction`,
  `firstStrandCombingEquiv`, `firstStrandCombingEquiv_apply`, `firstStrandHom_injective`,
  `shiftSuccPureHom_injective`, `firstStrandHom_firstStrandAction`.
- `\label{thm:Ar}`: `ArtinPureRel`, `artinPureRelSet`, `ArtinPureGroup`, `artinPureOf`,
  `artinPureOf_artin1`..`4`, `ArtinPureGroup.lift`, `ArtinPureGroup.hom_ext`, `artinPureGroupEquiv`.
- `\label{sectionalternative}`,
  `\label{alternativeslideartin}`: `CyclicPureRel`, `cyclicPureRelSet`, `CyclicPureGroup`,
  `cyclicPureOf`, `cyclicPureOf_p1`..`p4`, `CyclicPureGroup.lift`, `CyclicPureGroup.hom_ext`,
  `cyclicPureOf_cyclic_rels`, `cyclicPureOf_conj_eq_left_underpass`, `cyclicPureOf_slide_conj`,
  `normalClosure_artinPureRelSet_eq_cyclicPureRelSet`, `artinPureEquivCyclicPure`,
  `cyclicPureGroupEquiv`.
- `\label{redBn}`: `RedundantBraidGen`, `RedundantBraidRel`, `redundantBraidRelSet`,
  `RedundantBraidGroup`, `redundantSigma`, `redundantPure`, `redundantPure_conj_sigma_m6`,
  `RedundantBraidGroup.lift`, `RedundantBraidGroup.hom_ext`, `redundantPure_eq_conj_descSweep`,
  `redundantBraidGroupEquiv`, `cyclicToRedundant`, `redundantPermHom`, `redundantPureSubgroup`,
  `cyclicPureEquivRedundantPureSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-- Constructor abbreviation for an ordered strand pair `⟨(i, j), hij⟩ : StrandPair n`. -/
abbrev strandPair {n : ℕ} (i j : Fin n) (hij : i < j) : StrandPair n := ⟨(i, j), hij⟩

/-- Adjacent ordered strand pair `(i, i + 1)` in `StrandPair n` associated to `i : Fin (n - 1)`. -/
abbrev adjStrandPair {n : ℕ} (i : Fin (n - 1)) : StrandPair n :=
  ⟨(⟨i.1, by have := i.2; omega⟩, ⟨i.1 + 1, by have := i.2; omega⟩),
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)⟩

/-- Free-group basis generator associated to an ordered pair `(i, j)` in `StrandPair n`. -/
abbrev ofStrandPair {n : ℕ} (i j : Fin n) (hij : i < j) : FreeGroup (StrandPair n) :=
  FreeGroup.of ⟨(i, j), hij⟩

/-! ### 1. First-Strand Pure Braid Combing Semidirect Product -/

section FirstStrandCombing

private def revInvFreeAut (m : ℕ) : MulAut (FreeGroup (Fin m)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun k : Fin m ↦ (FreeGroup.of k.rev)⁻¹)
    (FreeGroup.lift fun k : Fin m ↦ (FreeGroup.of k.rev)⁻¹)
    (FreeGroup.ext_hom _ _ fun k ↦ by simp [Fin.rev_rev])
    (FreeGroup.ext_hom _ _ fun k ↦ by simp [Fin.rev_rev])

@[simp] private lemma revInvFreeAut_of {m : ℕ} (k : Fin m) :
    revInvFreeAut m (FreeGroup.of k) = (FreeGroup.of k.rev)⁻¹ := by simp [revInvFreeAut]

/-- First-strand pure braid homomorphism `FreeGroup (Fin m) →* pureSubgroup (m + 1)` sending each
basis generator `of k` to `rightPureSubgen ⟨(0, k.succ), Fin.succ_pos k⟩` (`A_{0, k+1}`). -/
def firstStrandHom (m : ℕ) : FreeGroup (Fin m) →* pureSubgroup (m + 1) :=
  FreeGroup.lift fun k : Fin m ↦ rightPureSubgen ⟨(0, k.succ), Fin.succ_pos k⟩

/-- Defining equation for `firstStrandHom m`. -/
theorem firstStrandHom_def (m : ℕ) :
    firstStrandHom m =
      FreeGroup.lift fun k : Fin m ↦ rightPureSubgen ⟨(0, k.succ), Fin.succ_pos k⟩ := (rfl)

/-- `firstStrandHom m` sends `FreeGroup.of k` to `rightPureSubgen ⟨(0, k.succ), Fin.succ_pos k⟩`. -/
@[simp, grind =] theorem firstStrandHom_of {m : ℕ} (k : Fin m) :
    firstStrandHom m (FreeGroup.of k) = rightPureSubgen ⟨(0, k.succ), Fin.succ_pos k⟩ := by
  rw [firstStrandHom_def, FreeGroup.lift_apply_of]

private def castSuccPureHom (m : ℕ) : pureSubgroup m →* pureSubgroup (m + 1) where
  toFun p := ⟨castSuccHom m p.1, (mem_pureSubgroup_castSuccHom_iff p.1).mpr p.2⟩
  map_one' := Subtype.ext (map_one (castSuccHom m))
  map_mul' p q := Subtype.ext (map_mul (castSuccHom m) p.1 q.1)

/-- Strand-index `+1` shift homomorphism `pureSubgroup m →* pureSubgroup (m + 1)`, conjugating
`castSuccHom m` by `pureStrandRevAut` so strand `0` stays uncrossed and `0, …, m - 1` shift to
`1, …, m`. -/
def shiftSuccPureHom (m : ℕ) : pureSubgroup m →* pureSubgroup (m + 1) :=
  (pureStrandRevAut (m + 1)).toMonoidHom.comp
    ((castSuccPureHom m).comp (pureStrandRevAut m).toMonoidHom)

/-- Coercing `shiftSuccPureHom m p` to `BraidGroup (m + 1)` equals
`strandRev (m + 1) (castSuccHom m (strandRev m p.1))`. -/
theorem coe_shiftSuccPureHom {m : ℕ} (p : pureSubgroup m) :
    (shiftSuccPureHom m p : BraidGroup (m + 1)) =
      strandRev (m + 1) (castSuccHom m (strandRev m p.1)) := by
  simp only [shiftSuccPureHom, castSuccPureHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.coe_mk, OneHom.coe_mk, pureStrandRevAut_def]

/-- `shiftSuccPureHom m` shifts every bundled right pure braid generator `A_{i, j}` on `m` strands
to `A_{i+1, j+1}` on `m + 1` strands. -/
@[simp, grind =] theorem shiftSuccPureHom_rightPureSubgen {m : ℕ} (i j : Fin m) (hij : i < j) :
    shiftSuccPureHom m (rightPureSubgen ⟨(i, j), hij⟩) =
      rightPureSubgen ⟨(i.succ, j.succ), Fin.succ_lt_succ_iff.mpr hij⟩ := by
  apply Subtype.ext
  rw [coe_shiftSuccPureHom, coe_rightPureSubgen, coe_rightPureSubgen, strandRev_rightPureGen,
    castSuccHom_pureBraidGen, strandRev_pureBraidGen]
  congr 1 <;> exact Fin.ext (by simp; have := j.2; omega)

/-- Conjugation action of `pureSubgroup m` on the first-strand free factor `FreeGroup (Fin m)`,
transported from `pureArtinRep m` via `pureStrandRevAut m`. -/
def firstStrandAction (m : ℕ) : pureSubgroup m →* MulAut (FreeGroup (Fin m)) :=
  (MulAut.conj (revInvFreeAut m)⁻¹).toMonoidHom.comp
    ((pureArtinRep m).comp (pureStrandRevAut m).toMonoidHom)

private lemma revInvFreeAut_firstStrandAction {m : ℕ} (p : pureSubgroup m) (u : FreeGroup (Fin m)) :
    revInvFreeAut m (firstStrandAction m p u) =
      pureArtinRep m (pureStrandRevAut m p) (revInvFreeAut m u) := by
  simp only [firstStrandAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv, MulAut.mul_apply, MulAut.apply_inv_self]

private lemma pureStrandRevAut_pureLastHom_revInvFreeAut {m : ℕ} (u : FreeGroup (Fin m)) :
    pureStrandRevAut (m + 1)
        ⟨pureLastHom m (revInvFreeAut m u), pureLastHom_mem_pureSubgroup _⟩ =
      firstStrandHom m u := by
  let lhs : FreeGroup (Fin m) →* pureSubgroup (m + 1) :=
    (pureStrandRevAut (m + 1)).toMonoidHom.comp
      ({ toFun := fun v ↦ ⟨pureLastHom m v, pureLastHom_mem_pureSubgroup v⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y) } :
        FreeGroup (Fin m) →* pureSubgroup (m + 1)) |>.comp (revInvFreeAut m).toMonoidHom
  suffices lhs = firstStrandHom m from DFunLike.congr_fun this u
  refine FreeGroup.ext_hom _ _ fun k ↦ Subtype.ext ?_
  change (pureStrandRevAut (m + 1)
    ⟨pureLastHom m (revInvFreeAut m (FreeGroup.of k)), _⟩ : BraidGroup (m + 1)) =
    (firstStrandHom m (FreeGroup.of k) : BraidGroup (m + 1))
  rw [pureStrandRevAut_def]; dsimp only
  rw [revInvFreeAut_of, map_inv, pureLastHom_of, pureLastGen_def, inv_inv, strandRev_pureBraidGen,
    firstStrandHom_of, coe_rightPureSubgen]
  congr 1
  · exact Fin.ext (by simp)
  · exact Fin.ext (by simp; have := k.2; omega)

/-- First-strand pure braid combing isomorphism
`FreeGroup (Fin m) ⋊[firstStrandAction m] pureSubgroup m ≃* pureSubgroup (m + 1)` sending
`⟨u, p⟩` to `firstStrandHom m u * shiftSuccPureHom m p`. -/
noncomputable def firstStrandCombingEquiv (m : ℕ) :
    FreeGroup (Fin m) ⋊[firstStrandAction m] pureSubgroup m ≃* pureSubgroup (m + 1) :=
  (SemidirectProduct.congr (revInvFreeAut m) (pureStrandRevAut m) fun p ↦ by
      ext u; exact revInvFreeAut_firstStrandAction p u).trans
    ((pureBraidCombingEquiv m).trans (pureStrandRevAut (m + 1)))

/-- Evaluating `firstStrandCombingEquiv m` on `⟨u, p⟩` multiplies `firstStrandHom m u` and
`shiftSuccPureHom m p` in `pureSubgroup (m + 1)`. -/
@[simp, grind =] theorem firstStrandCombingEquiv_apply {m : ℕ}
    (x : FreeGroup (Fin m) ⋊[firstStrandAction m] pureSubgroup m) :
    firstStrandCombingEquiv m x = firstStrandHom m x.left * shiftSuccPureHom m x.right := by
  have hsplit : pureBraidCombingEquiv m ⟨revInvFreeAut m x.left, pureStrandRevAut m x.right⟩ =
      ⟨pureLastHom m (revInvFreeAut m x.left), pureLastHom_mem_pureSubgroup _⟩ *
        castSuccPureHom m (pureStrandRevAut m x.right) :=
    Subtype.ext (coe_pureBraidCombingEquiv_apply _)
  change pureStrandRevAut (m + 1)
    (pureBraidCombingEquiv m ⟨revInvFreeAut m x.left, pureStrandRevAut m x.right⟩) = _
  rw [hsplit, map_mul, pureStrandRevAut_pureLastHom_revInvFreeAut]; rfl

/-- Evaluating `firstStrandCombingEquiv m` on `SemidirectProduct.inl u` gives `firstStrandHom m u`.
-/
@[grind =] theorem firstStrandCombingEquiv_inl {m : ℕ} (u : FreeGroup (Fin m)) :
    firstStrandCombingEquiv m (SemidirectProduct.inl u) = firstStrandHom m u := by
  simp [firstStrandCombingEquiv_apply]

/-- Evaluating `firstStrandCombingEquiv m` on `SemidirectProduct.inr p` gives
`shiftSuccPureHom m p`. -/
@[grind =] theorem firstStrandCombingEquiv_inr {m : ℕ} (p : pureSubgroup m) :
    firstStrandCombingEquiv m (SemidirectProduct.inr p) = shiftSuccPureHom m p := by
  simp [firstStrandCombingEquiv_apply]

/-- Inverse evaluation of `(firstStrandCombingEquiv m).symm` on a combed product. -/
@[simp, grind =] theorem firstStrandCombingEquiv_symm_mul {m : ℕ} (u : FreeGroup (Fin m))
    (p : pureSubgroup m) :
    (firstStrandCombingEquiv m).symm (firstStrandHom m u * shiftSuccPureHom m p) = ⟨u, p⟩ :=
  (firstStrandCombingEquiv m).symm_apply_eq.mpr (firstStrandCombingEquiv_apply ⟨u, p⟩).symm

/-- Inverse evaluation of `(firstStrandCombingEquiv m).symm` on `firstStrandHom m u`. -/
@[simp, grind =] theorem firstStrandCombingEquiv_symm_firstStrandHom {m : ℕ}
    (u : FreeGroup (Fin m)) :
    (firstStrandCombingEquiv m).symm (firstStrandHom m u) = SemidirectProduct.inl u :=
  (firstStrandCombingEquiv m).symm_apply_eq.mpr (firstStrandCombingEquiv_inl u).symm

/-- Inverse evaluation of `(firstStrandCombingEquiv m).symm` on `shiftSuccPureHom m p`. -/
@[simp, grind =] theorem firstStrandCombingEquiv_symm_shiftSuccPureHom {m : ℕ}
    (p : pureSubgroup m) :
    (firstStrandCombingEquiv m).symm (shiftSuccPureHom m p) = SemidirectProduct.inr p :=
  (firstStrandCombingEquiv m).symm_apply_eq.mpr (firstStrandCombingEquiv_inr p).symm

/-- The first-strand pure braid homomorphism `firstStrandHom m` is injective for every `m : ℕ`. -/
theorem firstStrandHom_injective (m : ℕ) : Function.Injective (firstStrandHom m) := fun _ _ h ↦
  SemidirectProduct.inl_injective
    ((firstStrandCombingEquiv m).injective (by simpa only [firstStrandCombingEquiv_inl] using h))

/-- The shifted pure braid inclusion `shiftSuccPureHom m` is injective for every `m : ℕ`. -/
theorem shiftSuccPureHom_injective (m : ℕ) : Function.Injective (shiftSuccPureHom m) := fun _ _ h ↦
  SemidirectProduct.inr_injective
    ((firstStrandCombingEquiv m).injective (by simpa only [firstStrandCombingEquiv_inr] using h))

/-- Equivariance of `firstStrandHom m`: `firstStrandAction m p` corresponds to conjugation by
`shiftSuccPureHom m p` in `pureSubgroup (m + 1)`. -/
theorem firstStrandHom_firstStrandAction {m : ℕ} (p : pureSubgroup m) (u : FreeGroup (Fin m)) :
    firstStrandHom m (firstStrandAction m p u) =
      shiftSuccPureHom m p * firstStrandHom m u * (shiftSuccPureHom m p)⁻¹ := by
  simpa only [map_mul, map_inv, firstStrandCombingEquiv_inl, firstStrandCombingEquiv_inr] using
    congrArg (firstStrandCombingEquiv m) (SemidirectProduct.inl_aut (φ := firstStrandAction m) p u)

end FirstStrandCombing

/-! ### 2. Artin's Pure Braid Group Presentation -/

section ArtinPurePresentation

/-- Defining relator predicate on `FreeGroup (StrandPair n)` for Artin's classical presentation of
the pure braid group on `n` strands, encoding the four conjugation relation families. -/
inductive ArtinPureRel (n : ℕ) : FreeGroup (StrandPair n) → Prop
  | artin1 {i j r s : Fin n} (hij : i < j) (hrs : r < s) (h : (i < r ∧ s < j) ∨ j < r) :
      ArtinPureRel n ((ofStrandPair r s hrs * ofStrandPair i j hij * (ofStrandPair r s hrs)⁻¹) *
        (ofStrandPair i j hij)⁻¹)
  | artin2 {i r s : Fin n} (hir : i < r) (hrs : r < s) :
      ArtinPureRel n ((ofStrandPair r s hrs * ofStrandPair i r hir * (ofStrandPair r s hrs)⁻¹) *
        ((ofStrandPair i s (hir.trans hrs))⁻¹ * ofStrandPair i r hir *
          ofStrandPair i s (hir.trans hrs))⁻¹)
  | artin3 {i r s : Fin n} (hir : i < r) (hrs : r < s) :
      ArtinPureRel n ((ofStrandPair r s hrs * ofStrandPair i s (hir.trans hrs) *
        (ofStrandPair r s hrs)⁻¹) * ((ofStrandPair i s (hir.trans hrs))⁻¹ *
          (ofStrandPair i r hir)⁻¹ * ofStrandPair i s (hir.trans hrs) * ofStrandPair i r hir *
          ofStrandPair i s (hir.trans hrs))⁻¹)
  | artin4 {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s) :
      ArtinPureRel n ((ofStrandPair r s (hrj.trans hjs) * ofStrandPair i j (hir.trans hrj) *
        (ofStrandPair r s (hrj.trans hjs))⁻¹) *
        ((ofStrandPair i s (hir.trans (hrj.trans hjs)))⁻¹ * (ofStrandPair i r hir)⁻¹ *
          ofStrandPair i s (hir.trans (hrj.trans hjs)) * ofStrandPair i r hir *
          ofStrandPair i j (hir.trans hrj) * (ofStrandPair i r hir)⁻¹ *
          (ofStrandPair i s (hir.trans (hrj.trans hjs)))⁻¹ * ofStrandPair i r hir *
          ofStrandPair i s (hir.trans (hrj.trans hjs)))⁻¹)

/-- Set of defining relators on `FreeGroup (StrandPair n)` for Artin's presentation of `P_n`. -/
def artinPureRelSet (n : ℕ) : Set (FreeGroup (StrandPair n)) := {w | ArtinPureRel n w}

/-- Membership in `artinPureRelSet n` unfolds to `ArtinPureRel n`. -/
@[simp, grind =] theorem mem_artinPureRelSet_iff {n : ℕ} {w : FreeGroup (StrandPair n)} :
    w ∈ artinPureRelSet n ↔ ArtinPureRel n w := Iff.rfl

/-- Artin's presented pure braid group on `n` strands, `PresentedGroup (artinPureRelSet n)`. -/
abbrev ArtinPureGroup (n : ℕ) : Type := PresentedGroup (artinPureRelSet n)

/-- Canonical pure braid generator `A_{i, j}` in `ArtinPureGroup n` for `p : StrandPair n`. -/
def artinPureOf {n : ℕ} (p : StrandPair n) : ArtinPureGroup n := PresentedGroup.of p

/-- Defining equation for `artinPureOf`. -/
theorem artinPureOf_def {n : ℕ} (p : StrandPair n) :
    artinPureOf p = PresentedGroup.of (rels := artinPureRelSet n) p := (rfl)

/-- First Artin relation in `ArtinPureGroup n` (`i < r < s < j` or `i < j < r < s`). -/
theorem artinPureOf_artin1 {n : ℕ} {i j r s : Fin n} (hij : i < j) (hrs : r < s)
    (h : (i < r ∧ s < j) ∨ j < r) :
    artinPureOf (strandPair r s hrs) * artinPureOf (strandPair i j hij) *
        (artinPureOf (strandPair r s hrs))⁻¹ = artinPureOf (strandPair i j hij) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ArtinPureRel.artin1 hij hrs h)

/-- Second Artin relation in `ArtinPureGroup n` (`i < r < s`). -/
theorem artinPureOf_artin2 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    artinPureOf (strandPair r s hrs) * artinPureOf (strandPair i r hir) *
        (artinPureOf (strandPair r s hrs))⁻¹ =
      (artinPureOf (strandPair i s (hir.trans hrs)))⁻¹ * artinPureOf (strandPair i r hir) *
        artinPureOf (strandPair i s (hir.trans hrs)) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ArtinPureRel.artin2 hir hrs)

/-- Third Artin relation in `ArtinPureGroup n` (`i < r < s`). -/
theorem artinPureOf_artin3 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    artinPureOf (strandPair r s hrs) * artinPureOf (strandPair i s (hir.trans hrs)) *
        (artinPureOf (strandPair r s hrs))⁻¹ =
      (artinPureOf (strandPair i s (hir.trans hrs)))⁻¹ * (artinPureOf (strandPair i r hir))⁻¹ *
        artinPureOf (strandPair i s (hir.trans hrs)) * artinPureOf (strandPair i r hir) *
        artinPureOf (strandPair i s (hir.trans hrs)) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ArtinPureRel.artin3 hir hrs)

/-- Fourth Artin relation in `ArtinPureGroup n` (`i < r < j < s`). -/
theorem artinPureOf_artin4 {n : ℕ} {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s) :
    artinPureOf (strandPair r s (hrj.trans hjs)) * artinPureOf (strandPair i j (hir.trans hrj)) *
        (artinPureOf (strandPair r s (hrj.trans hjs)))⁻¹ =
      (artinPureOf (strandPair i s (hir.trans (hrj.trans hjs))))⁻¹ *
        (artinPureOf (strandPair i r hir))⁻¹ *
        artinPureOf (strandPair i s (hir.trans (hrj.trans hjs))) *
        artinPureOf (strandPair i r hir) * artinPureOf (strandPair i j (hir.trans hrj)) *
        (artinPureOf (strandPair i r hir))⁻¹ *
        (artinPureOf (strandPair i s (hir.trans (hrj.trans hjs))))⁻¹ *
        artinPureOf (strandPair i r hir) *
        artinPureOf (strandPair i s (hir.trans (hrj.trans hjs))) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ArtinPureRel.artin4 hir hrj hjs)

/-- Universal lift out of `ArtinPureGroup n` for any family `f : StrandPair n → G` satisfying the
four Artin conjugation relations. -/
def ArtinPureGroup.lift {n : ℕ} {G : Type*} [Group G] (f : StrandPair n → G)
    (h1 : ∀ {i j r s : Fin n} (hij : i < j) (hrs : r < s), (i < r ∧ s < j) ∨ j < r →
      f (strandPair r s hrs) * f (strandPair i j hij) * (f (strandPair r s hrs))⁻¹ =
        f (strandPair i j hij))
    (h2 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      f (strandPair r s hrs) * f (strandPair i r hir) * (f (strandPair r s hrs))⁻¹ =
        (f (strandPair i s (hir.trans hrs)))⁻¹ * f (strandPair i r hir) *
          f (strandPair i s (hir.trans hrs)))
    (h3 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      f (strandPair r s hrs) * f (strandPair i s (hir.trans hrs)) * (f (strandPair r s hrs))⁻¹ =
        (f (strandPair i s (hir.trans hrs)))⁻¹ * (f (strandPair i r hir))⁻¹ *
          f (strandPair i s (hir.trans hrs)) * f (strandPair i r hir) *
          f (strandPair i s (hir.trans hrs)))
    (h4 : ∀ {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s),
      f (strandPair r s (hrj.trans hjs)) * f (strandPair i j (hir.trans hrj)) *
          (f (strandPair r s (hrj.trans hjs)))⁻¹ =
        (f (strandPair i s (hir.trans (hrj.trans hjs))))⁻¹ * (f (strandPair i r hir))⁻¹ *
          f (strandPair i s (hir.trans (hrj.trans hjs))) * f (strandPair i r hir) *
          f (strandPair i j (hir.trans hrj)) * (f (strandPair i r hir))⁻¹ *
          (f (strandPair i s (hir.trans (hrj.trans hjs))))⁻¹ * f (strandPair i r hir) *
          f (strandPair i s (hir.trans (hrj.trans hjs)))) :
    ArtinPureGroup n →* G :=
  PresentedGroup.toGroup fun w hw ↦ by
    rcases hw with ⟨hij, hrs, h⟩ | ⟨hir, hrs⟩ | ⟨hir, hrs⟩ | ⟨hir, hrj, hjs⟩ <;>
      simp only [ofStrandPair, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    · exact h1 hij hrs h
    · exact h2 hir hrs
    · exact h3 hir hrs
    · exact h4 hir hrj hjs

/-- `ArtinPureGroup.lift` evaluates to `f p` on each generator `artinPureOf p`. -/
@[simp, grind =] theorem ArtinPureGroup.lift_of {n : ℕ} {G : Type*} [Group G]
    (f : StrandPair n → G) (h1) (h2) (h3) (h4) (p : StrandPair n) :
    ArtinPureGroup.lift f h1 h2 h3 h4 (artinPureOf p) = f p :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `ArtinPureGroup n` are equal if they agree on all `artinPureOf p`. -/
@[ext] theorem ArtinPureGroup.hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : ArtinPureGroup n →* G}
    (h : ∀ p : StrandPair n, φ (artinPureOf p) = ψ (artinPureOf p)) : φ = ψ :=
  PresentedGroup.ext h

/-- Forward homomorphism `ArtinPureGroup n →* pureSubgroup n` sending `artinPureOf p` to
`rightPureSubgen p`. -/
def artinPureToSubgroup (n : ℕ) : ArtinPureGroup n →* pureSubgroup n :=
  ArtinPureGroup.lift rightPureSubgen
    (fun hij hrs h ↦ by apply Subtype.ext; simpa using rightPureGen_artin1 hij hrs h)
    (fun hir hrs ↦ by apply Subtype.ext; simpa using rightPureGen_artin2 hir hrs)
    (fun hir hrs ↦ by apply Subtype.ext; simpa using rightPureGen_artin3 hir hrs)
    (fun hir hrj hjs ↦ by apply Subtype.ext; simpa using rightPureGen_artin4 hir hrj hjs)

/-- `artinPureToSubgroup n` sends `artinPureOf p` to `rightPureSubgen p`. -/
@[simp, grind =] theorem artinPureToSubgroup_of {n : ℕ} (p : StrandPair n) :
    artinPureToSubgroup n (artinPureOf p) = rightPureSubgen p :=
  ArtinPureGroup.lift_of _ _ _ _ _ p

private def firstStrandArtinHom (m : ℕ) : FreeGroup (Fin m) →* ArtinPureGroup (m + 1) :=
  FreeGroup.lift fun k : Fin m ↦ artinPureOf ⟨(0, k.succ), Fin.succ_pos k⟩

private def shiftSuccArtinHom (m : ℕ) : ArtinPureGroup m →* ArtinPureGroup (m + 1) :=
  ArtinPureGroup.lift
    (fun p : StrandPair m ↦ artinPureOf ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩)
    (fun hij hrs h ↦ artinPureOf_artin1 (Fin.succ_lt_succ_iff.mpr hij)
      (Fin.succ_lt_succ_iff.mpr hrs) (h.imp
        (fun ⟨h1, h2⟩ ↦ ⟨Fin.succ_lt_succ_iff.mpr h1, Fin.succ_lt_succ_iff.mpr h2⟩)
        Fin.succ_lt_succ_iff.mpr))
    (fun hir hrs ↦ artinPureOf_artin2 (Fin.succ_lt_succ_iff.mpr hir)
      (Fin.succ_lt_succ_iff.mpr hrs))
    (fun hir hrs ↦ artinPureOf_artin3 (Fin.succ_lt_succ_iff.mpr hir)
      (Fin.succ_lt_succ_iff.mpr hrs))
    (fun hir hrj hjs ↦ artinPureOf_artin4 (Fin.succ_lt_succ_iff.mpr hir)
      (Fin.succ_lt_succ_iff.mpr hrj) (Fin.succ_lt_succ_iff.mpr hjs))

private lemma artinPureToSubgroup_firstStrandArtinHom {m : ℕ} (u : FreeGroup (Fin m)) :
    artinPureToSubgroup (m + 1) (firstStrandArtinHom m u) = firstStrandHom m u := by
  suffices (artinPureToSubgroup (m + 1)).comp (firstStrandArtinHom m) = firstStrandHom m from
    DFunLike.congr_fun this u
  exact FreeGroup.ext_hom _ _ fun k ↦ by simp [firstStrandArtinHom]

private lemma exists_firstStrandArtinHom_conj {m : ℕ} {r s : Fin m} (hrs : r < s) (k : Fin m) :
    ∃ w : FreeGroup (Fin m),
      artinPureOf ⟨(r.succ, s.succ), Fin.succ_lt_succ_iff.mpr hrs⟩ *
          firstStrandArtinHom m (FreeGroup.of k) *
          (artinPureOf ⟨(r.succ, s.succ), Fin.succ_lt_succ_iff.mpr hrs⟩)⁻¹ =
        firstStrandArtinHom m w := by
  have hzr : (0 : Fin (m + 1)) < r.succ := Fin.succ_pos r
  have hrs' : r.succ < s.succ := Fin.succ_lt_succ_iff.mpr hrs
  rcases lt_trichotomy k r with hkr | rfl | hrk
  · refine ⟨FreeGroup.of k, ?_⟩
    simpa only [firstStrandArtinHom, FreeGroup.lift_apply_of] using
      artinPureOf_artin1 (Fin.succ_pos k) hrs' (Or.inr (Fin.succ_lt_succ_iff.mpr hkr))
  · refine ⟨(FreeGroup.of s)⁻¹ * FreeGroup.of k * FreeGroup.of s, ?_⟩
    simpa only [firstStrandArtinHom, FreeGroup.lift_apply_of, map_mul, map_inv] using
      artinPureOf_artin2 hzr hrs'
  · rcases lt_trichotomy k s with hks | rfl | hsk
    · refine ⟨(FreeGroup.of s)⁻¹ * (FreeGroup.of r)⁻¹ * FreeGroup.of s * FreeGroup.of r *
          FreeGroup.of k * (FreeGroup.of r)⁻¹ * (FreeGroup.of s)⁻¹ * FreeGroup.of r *
          FreeGroup.of s, ?_⟩
      simpa only [firstStrandArtinHom, FreeGroup.lift_apply_of, map_mul, map_inv] using
        artinPureOf_artin4 hzr (Fin.succ_lt_succ_iff.mpr hrk) (Fin.succ_lt_succ_iff.mpr hks)
    · refine ⟨(FreeGroup.of k)⁻¹ * (FreeGroup.of r)⁻¹ * FreeGroup.of k * FreeGroup.of r *
          FreeGroup.of k, ?_⟩
      simpa only [firstStrandArtinHom, FreeGroup.lift_apply_of, map_mul, map_inv] using
        artinPureOf_artin3 hzr hrs'
    · refine ⟨FreeGroup.of k, ?_⟩
      simpa only [firstStrandArtinHom, FreeGroup.lift_apply_of] using
        artinPureOf_artin1 (Fin.succ_pos k) hrs' (Or.inl ⟨hzr, Fin.succ_lt_succ_iff.mpr hsk⟩)

private noncomputable def subgroupToArtinPureAux :
    (n : ℕ) → { ψ : pureSubgroup n →* ArtinPureGroup n //
      ∀ q : StrandPair n, ψ (rightPureSubgen q) = artinPureOf q }
  | 0 => ⟨1, fun q ↦ q.1.1.elim0⟩
  | m + 1 =>
    let ⟨ψ, hψ⟩ := subgroupToArtinPureAux m
    let f₁ := firstStrandArtinHom m
    let f₂ := (shiftSuccArtinHom m).comp ψ
    have hcompat : ∀ p : pureSubgroup m,
        f₁.comp (firstStrandAction m p).toMonoidHom =
          (MulAut.conj (f₂ p)).toMonoidHom.comp f₁ := by
      let S : Subgroup (pureSubgroup m) :=
        { carrier := {p | ∀ u, f₁ (firstStrandAction m p u) = f₂ p * f₁ u * (f₂ p)⁻¹}
          one_mem' := fun u ↦ by simp
          mul_mem' := fun {p₁ p₂} hp₁ hp₂ u ↦ by
            simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
            rw [map_mul, MulAut.mul_apply, hp₁, hp₂, map_mul]; group
          inv_mem' := fun {p} hp u ↦ by
            simp only [Set.mem_ofPred_eq] at hp ⊢
            have h0 := hp ((firstStrandAction m p)⁻¹ u)
            rw [MulAut.apply_inv_self] at h0
            rw [map_inv, map_inv, h0]; group }
      have htop : S = ⊤ := by
        rw [eq_top_iff, ← pureSubgroup_eq_closure_rightPureSubgen m, Subgroup.closure_le]
        rintro _ ⟨⟨⟨r, s⟩, hrs⟩, rfl⟩
        change ∀ u, f₁ (firstStrandAction m (rightPureSubgen ⟨(r, s), hrs⟩) u) = _
        intro u
        suffices f₁.comp (firstStrandAction m (rightPureSubgen ⟨(r, s), hrs⟩)).toMonoidHom =
            (MulAut.conj (f₂ (rightPureSubgen ⟨(r, s), hrs⟩))).toMonoidHom.comp f₁ from
          DFunLike.congr_fun this u
        refine FreeGroup.ext_hom _ _ fun k ↦ ?_
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        have hf₂ : f₂ (rightPureSubgen ⟨(r, s), hrs⟩) =
            artinPureOf ⟨(r.succ, s.succ), Fin.succ_lt_succ_iff.mpr hrs⟩ := by
          simp [f₂, hψ, shiftSuccArtinHom]
        obtain ⟨w, hw⟩ := exists_firstStrandArtinHom_conj hrs k
        have himg := congrArg (artinPureToSubgroup (m + 1)) hw
        simp only [map_mul, map_inv, artinPureToSubgroup_of,
          artinPureToSubgroup_firstStrandArtinHom,
          ← shiftSuccPureHom_rightPureSubgen r s hrs, ← firstStrandHom_firstStrandAction] at himg
        rw [firstStrandHom_injective m himg, hf₂]; exact hw.symm
      intro p; ext u
      have hp : p ∈ S := htop ▸ Subgroup.mem_top p
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
        hp (FreeGroup.of u)
    ⟨(SemidirectProduct.lift f₁ f₂ hcompat).comp (firstStrandCombingEquiv m).symm.toMonoidHom,
      fun ⟨⟨i, j⟩, hij⟩ ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        revert hij
        refine Fin.cases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.cases ?_ (fun j₀ hij ↦ ?_) j
        · exact fun h0 ↦ absurd h0 (lt_irrefl _)
        · have hpair : (⟨(0, j₀.succ), hij⟩ : StrandPair (m + 1)) =
              ⟨(0, j₀.succ), Fin.succ_pos j₀⟩ := rfl
          rw [hpair, ← firstStrandHom_of, firstStrandCombingEquiv_symm_firstStrandHom,
            SemidirectProduct.lift_inl]
          simp [f₁, firstStrandArtinHom]
        · exact fun h0 ↦ absurd h0 (Nat.not_lt_zero _)
        · have hij₀ : i₀ < j₀ := Fin.succ_lt_succ_iff.mp hij
          have hpair : (⟨(i₀.succ, j₀.succ), hij⟩ : StrandPair (m + 1)) =
              ⟨(i₀.succ, j₀.succ), Fin.succ_lt_succ_iff.mpr hij₀⟩ := rfl
          rw [hpair, ← shiftSuccPureHom_rightPureSubgen i₀ j₀ hij₀,
            firstStrandCombingEquiv_symm_shiftSuccPureHom, SemidirectProduct.lift_inr]
          simp [f₂, hψ, shiftSuccArtinHom]⟩

/-- Artin's pure braid group presentation isomorphism `ArtinPureGroup n ≃* pureSubgroup n` sending
each generator `artinPureOf p` to `rightPureSubgen p`. -/
noncomputable def artinPureGroupEquiv (n : ℕ) : ArtinPureGroup n ≃* pureSubgroup n :=
  MonoidHom.toMulEquiv
    (artinPureToSubgroup n)
    (subgroupToArtinPureAux n).1
    (ArtinPureGroup.hom_ext fun q ↦ by simp [(subgroupToArtinPureAux n).2])
    (MonoidHom.ext fun p ↦ by
      suffices ∀ x : pureSubgroup n, artinPureToSubgroup n ((subgroupToArtinPureAux n).1 x) = x from
        this p
      intro x
      have hx : x ∈ Subgroup.closure (Set.range (rightPureSubgen (n := n))) := by
        rw [pureSubgroup_eq_closure_rightPureSubgen]; trivial
      induction hx using Subgroup.closure_induction with
      | mem _ hq => rcases hq with ⟨q, rfl⟩; simp [(subgroupToArtinPureAux n).2]
      | one => simp
      | mul _ _ _ _ ih1 ih2 => simp [ih1, ih2]
      | inv _ _ ih => simp [ih])

/-- `artinPureGroupEquiv n` maps `artinPureOf p` to `rightPureSubgen p`. -/
@[simp, grind =] theorem artinPureGroupEquiv_of {n : ℕ} (p : StrandPair n) :
    artinPureGroupEquiv n (artinPureOf p) = rightPureSubgen p :=
  artinPureToSubgroup_of p

/-- `(artinPureGroupEquiv n).symm` maps `rightPureSubgen p` to `artinPureOf p`. -/
@[simp, grind =] theorem artinPureGroupEquiv_symm_rightPureSubgen {n : ℕ} (p : StrandPair n) :
    (artinPureGroupEquiv n).symm (rightPureSubgen p) = artinPureOf p :=
  (artinPureGroupEquiv n).symm_apply_eq.mpr (artinPureGroupEquiv_of p).symm

end ArtinPurePresentation

/-! ### 3. Cyclic Presentation of the Pure Braid Group -/

section CyclicPurePresentation

/-- Defining relator predicate on `FreeGroup (StrandPair n)` for the cyclic presentation of the
pure braid group on `n` strands, encoding `P₁, P₂, P₃, P₄`. -/
inductive CyclicPureRel (n : ℕ) : FreeGroup (StrandPair n) → Prop
  | p1 {i j r s : Fin n} (hij : i < j) (hrs : r < s) (h : (i < r ∧ s < j) ∨ j < r) :
      CyclicPureRel n ((ofStrandPair i j hij * ofStrandPair r s hrs) *
        (ofStrandPair r s hrs * ofStrandPair i j hij)⁻¹)
  | p2 {i r s : Fin n} (hir : i < r) (hrs : r < s) :
      CyclicPureRel n ((ofStrandPair i r hir *
        (ofStrandPair i s (hir.trans hrs) * ofStrandPair r s hrs)) *
        ((ofStrandPair i s (hir.trans hrs) * ofStrandPair r s hrs) * ofStrandPair i r hir)⁻¹)
  | p3 {i r s : Fin n} (hir : i < r) (hrs : r < s) :
      CyclicPureRel n ((ofStrandPair r s hrs *
        (ofStrandPair i r hir * ofStrandPair i s (hir.trans hrs))) *
        ((ofStrandPair i r hir * ofStrandPair i s (hir.trans hrs)) * ofStrandPair r s hrs)⁻¹)
  | p4 {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s) :
      CyclicPureRel n (((ofStrandPair r j hrj * ofStrandPair r s (hrj.trans hjs) *
        (ofStrandPair r j hrj)⁻¹) * ofStrandPair i j (hir.trans hrj)) *
        (ofStrandPair i j (hir.trans hrj) * (ofStrandPair r j hrj *
          ofStrandPair r s (hrj.trans hjs) * (ofStrandPair r j hrj)⁻¹))⁻¹)

/-- Set of defining relators on `FreeGroup (StrandPair n)` for the cyclic presentation of `P_n`. -/
def cyclicPureRelSet (n : ℕ) : Set (FreeGroup (StrandPair n)) := {w | CyclicPureRel n w}

/-- Membership in `cyclicPureRelSet n` unfolds to `CyclicPureRel n`. -/
@[simp, grind =] theorem mem_cyclicPureRelSet_iff {n : ℕ} {w : FreeGroup (StrandPair n)} :
    w ∈ cyclicPureRelSet n ↔ CyclicPureRel n w := Iff.rfl

/-- Pure braid group on `n` strands given by `PresentedGroup (cyclicPureRelSet n)`. -/
abbrev CyclicPureGroup (n : ℕ) : Type := PresentedGroup (cyclicPureRelSet n)

/-- Canonical pure braid generator `A_{i, j}` in `CyclicPureGroup n` for `p : StrandPair n`. -/
def cyclicPureOf {n : ℕ} (p : StrandPair n) : CyclicPureGroup n := PresentedGroup.of p

/-- Defining equation for `cyclicPureOf`. -/
theorem cyclicPureOf_def {n : ℕ} (p : StrandPair n) :
    cyclicPureOf p = PresentedGroup.of (rels := cyclicPureRelSet n) p := (rfl)

/-- Cyclic relation `P₁` in `CyclicPureGroup n` (`i < r < s < j` or `i < j < r < s`). -/
theorem cyclicPureOf_p1 {n : ℕ} {i j r s : Fin n} (hij : i < j) (hrs : r < s)
    (h : (i < r ∧ s < j) ∨ j < r) :
    cyclicPureOf (strandPair i j hij) * cyclicPureOf (strandPair r s hrs) =
      cyclicPureOf (strandPair r s hrs) * cyclicPureOf (strandPair i j hij) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (CyclicPureRel.p1 hij hrs h)

/-- Cyclic relation `P₂` in `CyclicPureGroup n` (`i < r < s`). -/
theorem cyclicPureOf_p2 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    cyclicPureOf (strandPair i r hir) *
        (cyclicPureOf (strandPair i s (hir.trans hrs)) * cyclicPureOf (strandPair r s hrs)) =
      (cyclicPureOf (strandPair i s (hir.trans hrs)) * cyclicPureOf (strandPair r s hrs)) *
        cyclicPureOf (strandPair i r hir) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (CyclicPureRel.p2 hir hrs)

/-- Cyclic relation `P₃` in `CyclicPureGroup n` (`i < r < s`). -/
theorem cyclicPureOf_p3 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    cyclicPureOf (strandPair r s hrs) *
        (cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i s (hir.trans hrs))) =
      (cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i s (hir.trans hrs))) *
        cyclicPureOf (strandPair r s hrs) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (CyclicPureRel.p3 hir hrs)

/-- Cyclic sliding relation `P₄` in `CyclicPureGroup n` (`i < r < j < s`). -/
theorem cyclicPureOf_p4 {n : ℕ} {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s) :
    (cyclicPureOf (strandPair r j hrj) * cyclicPureOf (strandPair r s (hrj.trans hjs)) *
          (cyclicPureOf (strandPair r j hrj))⁻¹) * cyclicPureOf (strandPair i j (hir.trans hrj)) =
      cyclicPureOf (strandPair i j (hir.trans hrj)) *
        (cyclicPureOf (strandPair r j hrj) * cyclicPureOf (strandPair r s (hrj.trans hjs)) *
          (cyclicPureOf (strandPair r j hrj))⁻¹) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (CyclicPureRel.p4 hir hrj hjs)

/-- Universal lift out of `CyclicPureGroup n` for any family `f : StrandPair n → G` satisfying
`P₁–P₄`. -/
def CyclicPureGroup.lift {n : ℕ} {G : Type*} [Group G] (f : StrandPair n → G)
    (hp1 : ∀ {i j r s : Fin n} (hij : i < j) (hrs : r < s), (i < r ∧ s < j) ∨ j < r →
      f (strandPair i j hij) * f (strandPair r s hrs) =
        f (strandPair r s hrs) * f (strandPair i j hij))
    (hp2 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      f (strandPair i r hir) * (f (strandPair i s (hir.trans hrs)) * f (strandPair r s hrs)) =
        (f (strandPair i s (hir.trans hrs)) * f (strandPair r s hrs)) * f (strandPair i r hir))
    (hp3 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      f (strandPair r s hrs) * (f (strandPair i r hir) * f (strandPair i s (hir.trans hrs))) =
        (f (strandPair i r hir) * f (strandPair i s (hir.trans hrs))) * f (strandPair r s hrs))
    (hp4 : ∀ {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s),
      (f (strandPair r j hrj) * f (strandPair r s (hrj.trans hjs)) * (f (strandPair r j hrj))⁻¹) *
          f (strandPair i j (hir.trans hrj)) =
        f (strandPair i j (hir.trans hrj)) *
          (f (strandPair r j hrj) * f (strandPair r s (hrj.trans hjs)) *
            (f (strandPair r j hrj))⁻¹)) :
    CyclicPureGroup n →* G :=
  PresentedGroup.toGroup fun w hw ↦ by
    rcases hw with ⟨hij, hrs, h⟩ | ⟨hir, hrs⟩ | ⟨hir, hrs⟩ | ⟨hir, hrj, hjs⟩ <;>
      simp only [ofStrandPair, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    · exact hp1 hij hrs h
    · exact hp2 hir hrs
    · exact hp3 hir hrs
    · exact hp4 hir hrj hjs

/-- `CyclicPureGroup.lift` evaluates to `f p` on each generator `cyclicPureOf p`. -/
@[simp, grind =] theorem CyclicPureGroup.lift_of {n : ℕ} {G : Type*} [Group G]
    (f : StrandPair n → G) (hp1) (hp2) (hp3) (hp4) (p : StrandPair n) :
    CyclicPureGroup.lift f hp1 hp2 hp3 hp4 (cyclicPureOf p) = f p :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `CyclicPureGroup n` are equal if they agree on all `cyclicPureOf p`. -/
@[ext] theorem CyclicPureGroup.hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : CyclicPureGroup n →* G}
    (h : ∀ p : StrandPair n, φ (cyclicPureOf p) = ψ (cyclicPureOf p)) : φ = ψ :=
  PresentedGroup.ext h

/-- Combined three-way cyclic permutation identity in `CyclicPureGroup n` (`i < r < s`):
`A_{is} * A_{rs} * A_{ir} = A_{rs} * (A_{ir} * A_{is}) = (A_{ir} * A_{is}) * A_{rs}`. -/
theorem cyclicPureOf_cyclic_rels {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    cyclicPureOf (strandPair i s (hir.trans hrs)) * cyclicPureOf (strandPair r s hrs) *
          cyclicPureOf (strandPair i r hir) =
        cyclicPureOf (strandPair r s hrs) *
          (cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i s (hir.trans hrs))) ∧
      cyclicPureOf (strandPair r s hrs) *
          (cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i s (hir.trans hrs))) =
        (cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i s (hir.trans hrs))) *
          cyclicPureOf (strandPair r s hrs) := by
  refine ⟨?_, cyclicPureOf_p3 hir hrs⟩
  rw [← cyclicPureOf_p2 hir hrs, ← mul_assoc, ← cyclicPureOf_p3 hir hrs]

/-- Left-underpass conjugation identity in `CyclicPureGroup n` (`i < r < j`):
`A_{ir} * A_{ij} * A_{ir}⁻¹ = A_{rj}⁻¹ * A_{ij} * A_{rj}`. -/
theorem cyclicPureOf_conj_eq_left_underpass {n : ℕ} {i r j : Fin n} (hir : i < r) (hrj : r < j) :
    cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i j (hir.trans hrj)) *
        (cyclicPureOf (strandPair i r hir))⁻¹ =
      (cyclicPureOf (strandPair r j hrj))⁻¹ * cyclicPureOf (strandPair i j (hir.trans hrj)) *
        cyclicPureOf (strandPair r j hrj) := by
  have hcyc := (cyclicPureOf_cyclic_rels hir hrj).1
  set a := cyclicPureOf (strandPair i r hir)
  set d := cyclicPureOf (strandPair i j (hir.trans hrj))
  set x := cyclicPureOf (strandPair r j hrj)
  calc a * d * a⁻¹ = x⁻¹ * (x * (a * d)) * a⁻¹ := by group
    _ = x⁻¹ * (d * x * a) * a⁻¹ := by rw [← hcyc]
    _ = x⁻¹ * d * x := by group

/-- Alternative sliding relation in `CyclicPureGroup n` (`i < r < j < s`):
`A_{rs} * (A_{ir} * A_{ij} * A_{ir}⁻¹) = (A_{ir} * A_{ij} * A_{ir}⁻¹) * A_{rs}`. -/
theorem cyclicPureOf_slide_conj {n : ℕ} {i r j s : Fin n}
    (hir : i < r) (hrj : r < j) (hjs : j < s) :
    cyclicPureOf (strandPair r s (hrj.trans hjs)) *
        (cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i j (hir.trans hrj)) *
          (cyclicPureOf (strandPair i r hir))⁻¹) =
      (cyclicPureOf (strandPair i r hir) * cyclicPureOf (strandPair i j (hir.trans hrj)) *
          (cyclicPureOf (strandPair i r hir))⁻¹) * cyclicPureOf (strandPair r s (hrj.trans hjs)) :=
  by
  rw [cyclicPureOf_conj_eq_left_underpass hir hrj]
  have hp4 := cyclicPureOf_p4 hir hrj hjs
  set x := cyclicPureOf (strandPair r j hrj)
  set c := cyclicPureOf (strandPair r s (hrj.trans hjs))
  set d := cyclicPureOf (strandPair i j (hir.trans hrj))
  calc c * (x⁻¹ * d * x) = x⁻¹ * ((x * c * x⁻¹) * d) * x := by group
    _ = x⁻¹ * (d * (x * c * x⁻¹)) * x := by rw [hp4]
    _ = (x⁻¹ * d * x) * c := by group

private def artinToCyclic (n : ℕ) : ArtinPureGroup n →* CyclicPureGroup n :=
  have ha2 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      cyclicPureOf (strandPair r s hrs) * cyclicPureOf (strandPair i r hir) *
          (cyclicPureOf (strandPair r s hrs))⁻¹ =
        (cyclicPureOf (strandPair i s (hir.trans hrs)))⁻¹ * cyclicPureOf (strandPair i r hir) *
          cyclicPureOf (strandPair i s (hir.trans hrs)) := fun {i r s} hir hrs ↦ by
    have hp2 := cyclicPureOf_p2 hir hrs
    set a := cyclicPureOf (strandPair i r hir); set b := cyclicPureOf (strandPair i s _)
    set c := cyclicPureOf (strandPair r s hrs)
    calc c * a * c⁻¹ = b⁻¹ * ((b * c) * a) * c⁻¹ := by group
      _ = b⁻¹ * (a * (b * c)) * c⁻¹ := by rw [← hp2]
      _ = b⁻¹ * a * b := by group
  ArtinPureGroup.lift cyclicPureOf
    (fun hij hrs h ↦ by rw [← cyclicPureOf_p1 hij hrs h]; group)
    (fun hir hrs ↦ ha2 hir hrs)
    (fun {i r s} hir hrs ↦ by
      have hp3 := cyclicPureOf_p3 hir hrs
      set a := cyclicPureOf (strandPair i r hir); set b := cyclicPureOf (strandPair i s _)
      set c := cyclicPureOf (strandPair r s hrs)
      calc c * b * c⁻¹ = (c * a * c⁻¹)⁻¹ * (c * (a * b)) * c⁻¹ := by group
        _ = (b⁻¹ * a * b)⁻¹ * ((a * b) * c) * c⁻¹ := by rw [ha2 hir hrs, hp3]
        _ = b⁻¹ * a⁻¹ * b * a * b := by group)
    (fun {i r j s} hir hrj hjs ↦ by
      have hsl := cyclicPureOf_slide_conj hir hrj hjs
      set a := cyclicPureOf (strandPair i r hir); set b := cyclicPureOf (strandPair i s _)
      set c := cyclicPureOf (strandPair r s (hrj.trans hjs))
      set d := cyclicPureOf (strandPair i j (hir.trans hrj))
      have hconj : c * (a * d * a⁻¹) * c⁻¹ = a * d * a⁻¹ := by rw [hsl]; group
      calc c * d * c⁻¹ = (c * a * c⁻¹)⁻¹ * (c * (a * d * a⁻¹) * c⁻¹) * (c * a * c⁻¹) := by group
        _ = (b⁻¹ * a * b)⁻¹ * (a * d * a⁻¹) * (b⁻¹ * a * b) := by
            rw [ha2 hir (hrj.trans hjs), hconj]
        _ = b⁻¹ * a⁻¹ * b * a * d * a⁻¹ * b⁻¹ * a * b := by group)

private def cyclicToArtin (n : ℕ) : CyclicPureGroup n →* ArtinPureGroup n :=
  have hp2 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      artinPureOf (strandPair i r hir) *
          (artinPureOf (strandPair i s (hir.trans hrs)) * artinPureOf (strandPair r s hrs)) =
        (artinPureOf (strandPair i s (hir.trans hrs)) * artinPureOf (strandPair r s hrs)) *
          artinPureOf (strandPair i r hir) := fun {i r s} hir hrs ↦ by
    set a := artinPureOf (strandPair i r hir); set b := artinPureOf (strandPair i s _)
    set c := artinPureOf (strandPair r s hrs)
    calc a * (b * c) = b * (b⁻¹ * a * b) * c := by group
      _ = b * (c * a * c⁻¹) * c := by rw [← artinPureOf_artin2 hir hrs]
      _ = (b * c) * a := by group
  have hp3 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      artinPureOf (strandPair r s hrs) *
          (artinPureOf (strandPair i r hir) * artinPureOf (strandPair i s (hir.trans hrs))) =
        (artinPureOf (strandPair i r hir) * artinPureOf (strandPair i s (hir.trans hrs))) *
          artinPureOf (strandPair r s hrs) := fun {i r s} hir hrs ↦ by
    set a := artinPureOf (strandPair i r hir); set b := artinPureOf (strandPair i s _)
    set c := artinPureOf (strandPair r s hrs)
    calc c * (a * b) = (c * a * c⁻¹) * (c * b * c⁻¹) * c := by group
      _ = (b⁻¹ * a * b) * (b⁻¹ * a⁻¹ * b * a * b) * c := by
          rw [artinPureOf_artin2 hir hrs, artinPureOf_artin3 hir hrs]
      _ = (a * b) * c := by group
  CyclicPureGroup.lift artinPureOf
    (fun {i j r s} hij hrs h ↦ by
      calc artinPureOf (strandPair i j hij) * artinPureOf (strandPair r s hrs)
          = (artinPureOf (strandPair r s hrs) * artinPureOf (strandPair i j hij) *
              (artinPureOf (strandPair r s hrs))⁻¹) * artinPureOf (strandPair r s hrs) := by
            rw [artinPureOf_artin1 hij hrs h]
        _ = artinPureOf (strandPair r s hrs) * artinPureOf (strandPair i j hij) := by group)
    (fun hir hrs ↦ hp2 hir hrs)
    (fun hir hrs ↦ hp3 hir hrs)
    (fun {i r j s} hir hrj hjs ↦ by
      set a := artinPureOf (strandPair i r hir); set b := artinPureOf (strandPair i s _)
      set c := artinPureOf (strandPair r s (hrj.trans hjs))
      set d := artinPureOf (strandPair i j (hir.trans hrj))
      set x := artinPureOf (strandPair r j hrj)
      have hund : a * d * a⁻¹ = x⁻¹ * d * x := by
        calc a * d * a⁻¹ = x⁻¹ * (x * (a * d)) * a⁻¹ := by group
          _ = x⁻¹ * ((a * d) * x) * a⁻¹ := by rw [hp3 hir hrj]
          _ = x⁻¹ * (a * (d * x)) * a⁻¹ := by group
          _ = x⁻¹ * ((d * x) * a) * a⁻¹ := by rw [hp2 hir hrj]
          _ = x⁻¹ * d * x := by group
      have hslide : c * (a * d * a⁻¹) * c⁻¹ = a * d * a⁻¹ := by
        calc c * (a * d * a⁻¹) * c⁻¹ = (c * a * c⁻¹) * (c * d * c⁻¹) * (c * a * c⁻¹)⁻¹ := by group
          _ = (b⁻¹ * a * b) * (b⁻¹ * a⁻¹ * b * a * d * a⁻¹ * b⁻¹ * a * b) * (b⁻¹ * a * b)⁻¹ := by
              rw [artinPureOf_artin2 hir (hrj.trans hjs), artinPureOf_artin4 hir hrj hjs]
          _ = a * d * a⁻¹ := by group
      rw [hund] at hslide
      calc (x * c * x⁻¹) * d = x * ((c * (x⁻¹ * d * x) * c⁻¹) * c) * x⁻¹ := by group
        _ = x * ((x⁻¹ * d * x) * c) * x⁻¹ := by rw [hslide]
        _ = d * (x * c * x⁻¹) := by group)

/-- Artin's four pure braid relation families and the four cyclic pure braid relation families
generate identical normal closures in `FreeGroup (StrandPair n)`. -/
theorem normalClosure_artinPureRelSet_eq_cyclicPureRelSet (n : ℕ) :
    Subgroup.normalClosure (artinPureRelSet n) = Subgroup.normalClosure (cyclicPureRelSet n) := by
  have h1 : (artinToCyclic n).comp (PresentedGroup.mk (artinPureRelSet n)) =
      PresentedGroup.mk (cyclicPureRelSet n) :=
    FreeGroup.ext_hom _ _ fun p ↦ by
      change artinToCyclic n (artinPureOf p) = cyclicPureOf p; simp [artinToCyclic]
  have h2 : (cyclicToArtin n).comp (PresentedGroup.mk (cyclicPureRelSet n)) =
      PresentedGroup.mk (artinPureRelSet n) :=
    FreeGroup.ext_hom _ _ fun p ↦ by
      change cyclicToArtin n (cyclicPureOf p) = artinPureOf p; simp [cyclicToArtin]
  ext w; simp only [← PresentedGroup.mk_eq_one_iff]
  exact ⟨fun hw ↦ by rw [← h1, MonoidHom.comp_apply, hw, map_one],
    fun hw ↦ by rw [← h2, MonoidHom.comp_apply, hw, map_one]⟩

/-- Canonical group isomorphism `ArtinPureGroup n ≃* CyclicPureGroup n` identifying matching
pure braid generators `artinPureOf p` and `cyclicPureOf p`. -/
def artinPureEquivCyclicPure (n : ℕ) : ArtinPureGroup n ≃* CyclicPureGroup n :=
  MonoidHom.toMulEquiv (artinToCyclic n) (cyclicToArtin n)
    (ArtinPureGroup.hom_ext fun p ↦ by simp [artinToCyclic, cyclicToArtin])
    (CyclicPureGroup.hom_ext fun p ↦ by simp [artinToCyclic, cyclicToArtin])

/-- `artinPureEquivCyclicPure n` maps `artinPureOf p` to `cyclicPureOf p`. -/
@[simp, grind =] theorem artinPureEquivCyclicPure_of {n : ℕ} (p : StrandPair n) :
    artinPureEquivCyclicPure n (artinPureOf p) = cyclicPureOf p := by
  simp [artinPureEquivCyclicPure, artinToCyclic]

/-- `(artinPureEquivCyclicPure n).symm` maps `cyclicPureOf p` to `artinPureOf p`. -/
@[simp, grind =] theorem artinPureEquivCyclicPure_symm_of {n : ℕ} (p : StrandPair n) :
    (artinPureEquivCyclicPure n).symm (cyclicPureOf p) = artinPureOf p := by
  simp [artinPureEquivCyclicPure, cyclicToArtin]

/-- Cyclic presentation isomorphism `CyclicPureGroup n ≃* pureSubgroup n` sending each generator
`cyclicPureOf p` to `rightPureSubgen p`. -/
noncomputable def cyclicPureGroupEquiv (n : ℕ) : CyclicPureGroup n ≃* pureSubgroup n :=
  (artinPureEquivCyclicPure n).symm.trans (artinPureGroupEquiv n)

/-- `cyclicPureGroupEquiv n` maps `cyclicPureOf p` to `rightPureSubgen p`. -/
@[simp, grind =] theorem cyclicPureGroupEquiv_of {n : ℕ} (p : StrandPair n) :
    cyclicPureGroupEquiv n (cyclicPureOf p) = rightPureSubgen p := by simp [cyclicPureGroupEquiv]

/-- `(cyclicPureGroupEquiv n).symm` maps `rightPureSubgen p` to `cyclicPureOf p`. -/
@[simp, grind =] theorem cyclicPureGroupEquiv_symm_rightPureSubgen {n : ℕ} (p : StrandPair n) :
    (cyclicPureGroupEquiv n).symm (rightPureSubgen p) = cyclicPureOf p := by
  simp [cyclicPureGroupEquiv]

end CyclicPurePresentation

/-! ### 4. Redundant Presentation of the Braid Group -/

section RedundantBraidPresentation

/-- Generator alphabet for the redundant presentation of `BraidGroup n`, combining elementary braid
crossings `sigma k` (`k : Fin (n - 1)`) and right pure braid generators `pure p`
(`p : StrandPair n`). -/
inductive RedundantBraidGen (n : ℕ) : Type
  | sigma (k : Fin (n - 1))
  | pure (p : StrandPair n)
  deriving DecidableEq

/-- Free-group basis generator corresponding to `RedundantBraidGen.sigma k`. -/
abbrev RedundantBraidGen.ofSigma {n : ℕ} (k : Fin (n - 1)) : FreeGroup (RedundantBraidGen n) :=
  FreeGroup.of (.sigma k)

/-- Free-group basis generator corresponding to `RedundantBraidGen.pure ⟨(i, j), hij⟩`. -/
abbrev RedundantBraidGen.ofPure {n : ℕ} (i j : Fin n) (hij : i < j) :
    FreeGroup (RedundantBraidGen n) :=
  FreeGroup.of (.pure ⟨(i, j), hij⟩)

open RedundantBraidGen in
/-- Defining relator predicate on `FreeGroup (RedundantBraidGen n)` for the redundant presentation
of `BraidGroup n`, consisting of the twelve relation families `Σ₁–Σ₃`, `P₁–P₄`, `M₁–M₅`. -/
inductive RedundantBraidRel (n : ℕ) : FreeGroup (RedundantBraidGen n) → Prop
  | sigma1 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      RedundantBraidRel n ((ofSigma i * ofSigma j) * (ofSigma j * ofSigma i)⁻¹)
  | sigma2 {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
      RedundantBraidRel n ((ofSigma i * ofSigma j * ofSigma i) *
        (ofSigma j * ofSigma i * ofSigma j)⁻¹)
  | sigma3 (i : Fin (n - 1)) :
      RedundantBraidRel n ((ofSigma i ^ 2) * (FreeGroup.of (.pure (adjStrandPair i)))⁻¹)
  | p1 {i j r s : Fin n} (hij : i < j) (hrs : r < s) (h : (i < r ∧ s < j) ∨ j < r) :
      RedundantBraidRel n ((ofPure i j hij * ofPure r s hrs) * (ofPure r s hrs * ofPure i j hij)⁻¹)
  | p2 {i r s : Fin n} (hir : i < r) (hrs : r < s) :
      RedundantBraidRel n ((ofPure i r hir * (ofPure i s (hir.trans hrs) * ofPure r s hrs)) *
        ((ofPure i s (hir.trans hrs) * ofPure r s hrs) * ofPure i r hir)⁻¹)
  | p3 {i r s : Fin n} (hir : i < r) (hrs : r < s) :
      RedundantBraidRel n ((ofPure r s hrs * (ofPure i r hir * ofPure i s (hir.trans hrs))) *
        ((ofPure i r hir * ofPure i s (hir.trans hrs)) * ofPure r s hrs)⁻¹)
  | p4 {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s) :
      RedundantBraidRel n
        (((ofPure r j hrj * ofPure r s (hrj.trans hjs) * (ofPure r j hrj)⁻¹) *
            ofPure i j (hir.trans hrj)) *
          (ofPure i j (hir.trans hrj) *
            (ofPure r j hrj * ofPure r s (hrj.trans hjs) * (ofPure r j hrj)⁻¹))⁻¹)
  | m1 {i j : Fin n} (hi : 0 < i.1) (hij : i < j) :
      RedundantBraidRel n
        (((ofSigma ⟨i.1 - 1, by have := j.2; omega⟩)⁻¹ * ofPure i j hij *
            ofSigma ⟨i.1 - 1, by have := j.2; omega⟩) *
          (ofPure ⟨i.1 - 1, by have := i.2; omega⟩ j (Fin.mk_lt_mk.mpr (by omega)))⁻¹)
  | m2 {i j : Fin n} (hij : i.1 + 1 < j.1) :
      RedundantBraidRel n
        (((ofSigma ⟨i.1, by have := j.2; omega⟩)⁻¹ * ofPure i j (Fin.mk_lt_mk.mpr (by omega)) *
            ofSigma ⟨i.1, by have := j.2; omega⟩) *
          ((FreeGroup.of (.pure (adjStrandPair ⟨i.1, by have := j.2; omega⟩)))⁻¹ *
            ofPure ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij) *
            FreeGroup.of (.pure (adjStrandPair ⟨i.1, by have := j.2; omega⟩)))⁻¹)
  | m3 {i j : Fin n} (hij : i.1 + 1 < j.1) :
      RedundantBraidRel n
        (((ofSigma ⟨j.1 - 1, by have := j.2; omega⟩)⁻¹ * ofPure i j (Fin.mk_lt_mk.mpr (by omega)) *
            ofSigma ⟨j.1 - 1, by have := j.2; omega⟩) *
          (ofPure i ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega)))⁻¹)
  | m4 {i j : Fin n} (hij : i < j) (hj : j.1 + 1 < n) :
      RedundantBraidRel n
        (((ofSigma ⟨j.1, by omega⟩)⁻¹ * ofPure i j hij * ofSigma ⟨j.1, by omega⟩) *
          (ofPure i j hij * ofPure i ⟨j.1 + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            (ofPure i j hij)⁻¹)⁻¹)
  | m5 (k : Fin (n - 1)) {r s : Fin n} (hrs : r < s)
      (hk : k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1) :
      RedundantBraidRel n (((ofSigma k)⁻¹ * ofPure r s hrs * ofSigma k) * (ofPure r s hrs)⁻¹)

/-- Set of defining relators on `FreeGroup (RedundantBraidGen n)` for `RedundantBraidGroup n`. -/
def redundantBraidRelSet (n : ℕ) : Set (FreeGroup (RedundantBraidGen n)) :=
  {w | RedundantBraidRel n w}

/-- Membership in `redundantBraidRelSet n` unfolds to `RedundantBraidRel n`. -/
@[simp, grind =]
theorem mem_redundantBraidRelSet_iff {n : ℕ} {w : FreeGroup (RedundantBraidGen n)} :
    w ∈ redundantBraidRelSet n ↔ RedundantBraidRel n w := Iff.rfl

/-- Redundantly presented braid group on `n` strands, `PresentedGroup (redundantBraidRelSet n)`. -/
abbrev RedundantBraidGroup (n : ℕ) : Type := PresentedGroup (redundantBraidRelSet n)

/-- Elementary crossing generator `σ_k` in `RedundantBraidGroup n`. -/
def redundantSigma {n : ℕ} (k : Fin (n - 1)) : RedundantBraidGroup n :=
  PresentedGroup.of (.sigma k)

/-- Defining equation for `redundantSigma`. -/
theorem redundantSigma_def {n : ℕ} (k : Fin (n - 1)) :
    redundantSigma k = PresentedGroup.of (rels := redundantBraidRelSet n) (.sigma k) := (rfl)

/-- Right pure loop generator `A_{i, j}` in `RedundantBraidGroup n`. -/
def redundantPure {n : ℕ} (p : StrandPair n) : RedundantBraidGroup n := PresentedGroup.of (.pure p)

/-- Defining equation for `redundantPure`. -/
theorem redundantPure_def {n : ℕ} (p : StrandPair n) :
    redundantPure p = PresentedGroup.of (rels := redundantBraidRelSet n) (.pure p) := (rfl)

/-- Distant crossing commutativity `Σ₁` in `RedundantBraidGroup n`. -/
theorem redundantSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    redundantSigma i * redundantSigma j = redundantSigma j * redundantSigma i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.sigma1 h)

/-- Adjacent braid relation `Σ₂` in `RedundantBraidGroup n`. -/
theorem redundantSigma_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    redundantSigma i * redundantSigma j * redundantSigma i =
      redundantSigma j * redundantSigma i * redundantSigma j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.sigma2 hij)

/-- Square relation `Σ₃` in `RedundantBraidGroup n`: `σ_i² = A_{i, i+1}`. -/
theorem redundantSigma_sq_eq_redundantPure {n : ℕ} (i : Fin (n - 1)) :
    redundantSigma i ^ 2 = redundantPure (adjStrandPair i) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.sigma3 i)

/-- Cyclic relation `P₁` in `RedundantBraidGroup n`. -/
theorem redundantPure_p1 {n : ℕ} {i j r s : Fin n} (hij : i < j) (hrs : r < s)
    (h : (i < r ∧ s < j) ∨ j < r) :
    redundantPure (strandPair i j hij) * redundantPure (strandPair r s hrs) =
      redundantPure (strandPair r s hrs) * redundantPure (strandPair i j hij) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.p1 hij hrs h)

/-- Cyclic relation `P₂` in `RedundantBraidGroup n`. -/
theorem redundantPure_p2 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    redundantPure (strandPair i r hir) *
        (redundantPure (strandPair i s (hir.trans hrs)) * redundantPure (strandPair r s hrs)) =
      (redundantPure (strandPair i s (hir.trans hrs)) * redundantPure (strandPair r s hrs)) *
        redundantPure (strandPair i r hir) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.p2 hir hrs)

/-- Cyclic relation `P₃` in `RedundantBraidGroup n`. -/
theorem redundantPure_p3 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    redundantPure (strandPair r s hrs) *
        (redundantPure (strandPair i r hir) * redundantPure (strandPair i s (hir.trans hrs))) =
      (redundantPure (strandPair i r hir) * redundantPure (strandPair i s (hir.trans hrs))) *
        redundantPure (strandPair r s hrs) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.p3 hir hrs)

/-- Cyclic sliding relation `P₄` in `RedundantBraidGroup n`. -/
theorem redundantPure_p4 {n : ℕ} {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s) :
    (redundantPure (strandPair r j hrj) * redundantPure (strandPair r s (hrj.trans hjs)) *
          (redundantPure (strandPair r j hrj))⁻¹) *
        redundantPure (strandPair i j (hir.trans hrj)) =
      redundantPure (strandPair i j (hir.trans hrj)) *
        (redundantPure (strandPair r j hrj) * redundantPure (strandPair r s (hrj.trans hjs)) *
          (redundantPure (strandPair r j hrj))⁻¹) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.p4 hir hrj hjs)

/-- Mixed conjugation relation `M₁` in `RedundantBraidGroup n`:
`σ_{i-1}⁻¹ * A_{i, j} * σ_{i-1} = A_{i-1, j}`. -/
theorem redundantPure_conj_sigma_m1 {n : ℕ} {i j : Fin n} (hi : 0 < i.1) (hij : i < j) :
    (redundantSigma ⟨i.1 - 1, by have := j.2; omega⟩)⁻¹ * redundantPure (strandPair i j hij) *
        redundantSigma ⟨i.1 - 1, by have := j.2; omega⟩ =
      redundantPure (strandPair ⟨i.1 - 1, by have := i.2; omega⟩ j (Fin.mk_lt_mk.mpr (by omega))) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.m1 hi hij)

/-- Mixed conjugation relation `M₂` in `RedundantBraidGroup n`:
`σ_i⁻¹ * A_{i, j} * σ_i = A_{i, i+1}⁻¹ * A_{i+1, j} * A_{i, i+1}`. -/
theorem redundantPure_conj_sigma_m2 {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    (redundantSigma ⟨i.1, by have := j.2; omega⟩)⁻¹ *
        redundantPure (strandPair i j (Fin.mk_lt_mk.mpr (by omega))) *
        redundantSigma ⟨i.1, by have := j.2; omega⟩ =
      (redundantPure (adjStrandPair ⟨i.1, by have := j.2; omega⟩))⁻¹ *
        redundantPure (strandPair ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij)) *
        redundantPure (adjStrandPair ⟨i.1, by have := j.2; omega⟩) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.m2 hij)

/-- Mixed conjugation relation `M₃` in `RedundantBraidGroup n`:
`σ_{j-1}⁻¹ * A_{i, j} * σ_{j-1} = A_{i, j-1}`. -/
theorem redundantPure_conj_sigma_m3 {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    (redundantSigma ⟨j.1 - 1, by have := j.2; omega⟩)⁻¹ *
        redundantPure (strandPair i j (Fin.mk_lt_mk.mpr (by omega))) *
        redundantSigma ⟨j.1 - 1, by have := j.2; omega⟩ =
      redundantPure (strandPair i ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega))) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.m3 hij)

/-- Mixed conjugation relation `M₄` in `RedundantBraidGroup n`:
`σ_j⁻¹ * A_{i, j} * σ_j = A_{i, j} * A_{i, j+1} * A_{i, j}⁻¹`. -/
theorem redundantPure_conj_sigma_m4 {n : ℕ} {i j : Fin n} (hij : i < j) (hj : j.1 + 1 < n) :
    (redundantSigma ⟨j.1, by omega⟩)⁻¹ * redundantPure (strandPair i j hij) *
        redundantSigma ⟨j.1, by omega⟩ =
      redundantPure (strandPair i j hij) *
        redundantPure (strandPair i ⟨j.1 + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega))) *
        (redundantPure (strandPair i j hij))⁻¹ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.m4 hij hj)

/-- Mixed conjugation relation `M₅` in `RedundantBraidGroup n`: `σ_k⁻¹ * A_{r, s} * σ_k = A_{r, s}`
for separated indices. -/
theorem redundantPure_conj_sigma_m5 {n : ℕ} (k : Fin (n - 1)) {r s : Fin n} (hrs : r < s)
    (hk : k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1) :
    (redundantSigma k)⁻¹ * redundantPure (strandPair r s hrs) * redundantSigma k =
      redundantPure (strandPair r s hrs) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (RedundantBraidRel.m5 k hrs hk)

/-- Derived mixed conjugation relation `M₆` in `RedundantBraidGroup n`:
`σ_i⁻¹ * A_{i, i+1} * σ_i = A_{i, i+1}`, deduced directly from `Σ₃` (`σ_i² = A_{i, i+1}`). -/
theorem redundantPure_conj_sigma_m6 {n : ℕ} (i : Fin (n - 1)) :
    (redundantSigma i)⁻¹ * redundantPure (adjStrandPair i) * redundantSigma i =
      redundantPure (adjStrandPair i) := by
  rw [← redundantSigma_sq_eq_redundantPure i, sq]; group

/-- Universal lift out of `RedundantBraidGroup n` for families `fσ : Fin (n - 1) → G` and
`fA : StrandPair n → G` satisfying `Σ₁–Σ₃`, `P₁–P₄`, and `M₁–M₅`. -/
def RedundantBraidGroup.lift {n : ℕ} {G : Type*} [Group G]
    (fσ : Fin (n - 1) → G) (fA : StrandPair n → G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hσ2 : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fσ i * fσ j * fσ i = fσ j * fσ i * fσ j)
    (hσ3 : ∀ i : Fin (n - 1), fσ i ^ 2 = fA (adjStrandPair i))
    (hp1 : ∀ {i j r s : Fin n} (hij : i < j) (hrs : r < s), (i < r ∧ s < j) ∨ j < r →
      fA (strandPair i j hij) * fA (strandPair r s hrs) =
        fA (strandPair r s hrs) * fA (strandPair i j hij))
    (hp2 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      fA (strandPair i r hir) * (fA (strandPair i s (hir.trans hrs)) * fA (strandPair r s hrs)) =
        (fA (strandPair i s (hir.trans hrs)) * fA (strandPair r s hrs)) * fA (strandPair i r hir))
    (hp3 : ∀ {i r s : Fin n} (hir : i < r) (hrs : r < s),
      fA (strandPair r s hrs) * (fA (strandPair i r hir) * fA (strandPair i s (hir.trans hrs))) =
        (fA (strandPair i r hir) * fA (strandPair i s (hir.trans hrs))) * fA (strandPair r s hrs))
    (hp4 : ∀ {i r j s : Fin n} (hir : i < r) (hrj : r < j) (hjs : j < s),
      (fA (strandPair r j hrj) * fA (strandPair r s (hrj.trans hjs)) *
          (fA (strandPair r j hrj))⁻¹) * fA (strandPair i j (hir.trans hrj)) =
        fA (strandPair i j (hir.trans hrj)) *
          (fA (strandPair r j hrj) * fA (strandPair r s (hrj.trans hjs)) *
            (fA (strandPair r j hrj))⁻¹))
    (hm1 : ∀ {i j : Fin n} (hi : 0 < i.1) (hij : i < j),
      (fσ ⟨i.1 - 1, by have := j.2; omega⟩)⁻¹ * fA (strandPair i j hij) *
          fσ ⟨i.1 - 1, by have := j.2; omega⟩ =
        fA (strandPair ⟨i.1 - 1, by have := i.2; omega⟩ j (Fin.mk_lt_mk.mpr (by omega))))
    (hm2 : ∀ {i j : Fin n} (hij : i.1 + 1 < j.1),
      (fσ ⟨i.1, by have := j.2; omega⟩)⁻¹ * fA (strandPair i j (Fin.mk_lt_mk.mpr (by omega))) *
          fσ ⟨i.1, by have := j.2; omega⟩ =
        (fA (adjStrandPair ⟨i.1, by have := j.2; omega⟩))⁻¹ *
          fA (strandPair ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij)) *
          fA (adjStrandPair ⟨i.1, by have := j.2; omega⟩))
    (hm3 : ∀ {i j : Fin n} (hij : i.1 + 1 < j.1),
      (fσ ⟨j.1 - 1, by have := j.2; omega⟩)⁻¹ * fA (strandPair i j (Fin.mk_lt_mk.mpr (by omega))) *
          fσ ⟨j.1 - 1, by have := j.2; omega⟩ =
        fA (strandPair i ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega))))
    (hm4 : ∀ {i j : Fin n} (hij : i < j) (hj : j.1 + 1 < n),
      (fσ ⟨j.1, by omega⟩)⁻¹ * fA (strandPair i j hij) * fσ ⟨j.1, by omega⟩ =
        fA (strandPair i j hij) * fA (strandPair i ⟨j.1 + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega))) *
          (fA (strandPair i j hij))⁻¹)
    (hm5 : ∀ (k : Fin (n - 1)) {r s : Fin n} (hrs : r < s),
      k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1 →
      (fσ k)⁻¹ * fA (strandPair r s hrs) * fσ k = fA (strandPair r s hrs)) :
    RedundantBraidGroup n →* G :=
  PresentedGroup.toGroup
    (f := fun g ↦ match g with | .sigma k => fσ k | .pure p => fA p)
    fun w hw ↦ by
      rcases hw with
        ⟨h⟩ | ⟨hij⟩ | ⟨i⟩ | ⟨hij, hrs, h⟩ | ⟨hir, hrs⟩ | ⟨hir, hrs⟩ | ⟨hir, hrj, hjs⟩ |
          ⟨hi, hij⟩ | ⟨hij⟩ | ⟨hij⟩ | ⟨hij, hj⟩ | ⟨k, hrs, hk⟩ <;>
        simp only [RedundantBraidGen.ofSigma, RedundantBraidGen.ofPure, map_mul, map_inv, map_pow,
          FreeGroup.lift_apply_of, mul_inv_eq_one]
      exacts [hσ1 h, hσ2 hij, hσ3 i, hp1 hij hrs h, hp2 hir hrs, hp3 hir hrs, hp4 hir hrj hjs,
        hm1 hi hij, hm2 hij, hm3 hij, hm4 hij hj, hm5 k hrs hk]

/-- `RedundantBraidGroup.lift` evaluates to `fσ k` on `redundantSigma k`. -/
@[simp, grind =] theorem RedundantBraidGroup.lift_sigma {n : ℕ} {G : Type*} [Group G]
    (fσ : Fin (n - 1) → G) (fA : StrandPair n → G)
    (hσ1) (hσ2) (hσ3) (hp1) (hp2) (hp3) (hp4) (hm1) (hm2) (hm3) (hm4) (hm5) (k : Fin (n - 1)) :
    RedundantBraidGroup.lift fσ fA hσ1 hσ2 hσ3 hp1 hp2 hp3 hp4 hm1 hm2 hm3 hm4 hm5
        (redundantSigma k) = fσ k := PresentedGroup.toGroup.of _

/-- `RedundantBraidGroup.lift` evaluates to `fA p` on `redundantPure p`. -/
@[simp, grind =] theorem RedundantBraidGroup.lift_pure {n : ℕ} {G : Type*} [Group G]
    (fσ : Fin (n - 1) → G) (fA : StrandPair n → G)
    (hσ1) (hσ2) (hσ3) (hp1) (hp2) (hp3) (hp4) (hm1) (hm2) (hm3) (hm4) (hm5) (p : StrandPair n) :
    RedundantBraidGroup.lift fσ fA hσ1 hσ2 hσ3 hp1 hp2 hp3 hp4 hm1 hm2 hm3 hm4 hm5
        (redundantPure p) = fA p := PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `RedundantBraidGroup n` are equal if they agree on all `redundantSigma`
and all `redundantPure` generators. -/
@[ext] theorem RedundantBraidGroup.hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : RedundantBraidGroup n →* G}
    (hσ : ∀ k : Fin (n - 1), φ (redundantSigma k) = ψ (redundantSigma k))
    (hA : ∀ p : StrandPair n, φ (redundantPure p) = ψ (redundantPure p)) : φ = ψ :=
  PresentedGroup.ext fun g ↦ match g with | .sigma k => hσ k | .pure p => hA p

private def redundantToBraid (n : ℕ) : RedundantBraidGroup n →* BraidGroup n :=
  RedundantBraidGroup.lift sigma (fun p ↦ rightPureGen p.1.1 p.1.2 p.2)
    (fun h ↦ sigma_mul_sigma_comm h) (fun hij ↦ sigma_braid (Or.inl hij))
    (fun (i : Fin (n - 1)) ↦ by
      have h := rightPureGen_of_succ (n := n) (i := ⟨i.1, by have := i.2; omega⟩)
        (j := ⟨i.1 + 1, by have := i.2; omega⟩) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)) rfl
      simpa using h.symm)
    (fun hij hrs h ↦ rightPureGen_p1 hij hrs h) (fun hir hrs ↦ rightPureGen_p2 hir hrs)
    (fun hir hrs ↦ rightPureGen_p3 hir hrs) (fun hir hrj hjs ↦ rightPureGen_p4 hir hrj hjs)
    (fun hi hij ↦ rightPureGen_conj_sigma_m1 hi hij) (fun hij ↦ rightPureGen_conj_sigma_m2 hij)
    (fun hij ↦ rightPureGen_conj_sigma_m3 hij) (fun hij hj ↦ rightPureGen_conj_sigma_m4 hij hj)
    (fun k _ _ hrs hk ↦ rightPureGen_conj_sigma_m5 k hrs hk)

private def braidToRedundant (n : ℕ) : BraidGroup n →* RedundantBraidGroup n :=
  BraidGroup.lift redundantSigma
    (fun h ↦ redundantSigma_comm h)
    (fun h ↦ h.elim (fun hij ↦ redundantSigma_braid hij) fun hji ↦ (redundantSigma_braid hji).symm)

@[simp] private lemma braidToRedundant_sigma {n : ℕ} (k : Fin (n - 1)) :
    braidToRedundant n (sigma k) = redundantSigma k := by
  rw [braidToRedundant, lift_sigma]

private lemma braidToRedundant_rightPureGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    braidToRedundant n (rightPureGen i j hij) = redundantPure ⟨(i, j), hij⟩ := by
  induction hd : j.1 - 1 - i.1 generalizing i with
  | zero =>
    rw [rightPureGen_of_succ hij (by omega), map_pow, braidToRedundant_sigma,
      redundantSigma_sq_eq_redundantPure]
    exact congrArg redundantPure
      (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))))
  | succ l ih =>
    let i' : Fin n := ⟨i.1 + 1, by have := j.2; omega⟩
    have hi'j : i' < j := Fin.mk_lt_mk.mpr (by omega)
    rw [rightPureGen_step_left (by omega), map_mul, map_mul, map_inv, braidToRedundant_sigma]
    change (redundantSigma ⟨i.1, _⟩)⁻¹ * braidToRedundant n (rightPureGen i' j hi'j) *
        redundantSigma ⟨i.1, _⟩ = _
    rw [ih i' hi'j (by dsimp [i']; omega)]
    have hm1 := redundantPure_conj_sigma_m1 (n := n) (i := i') (j := j) (by dsimp [i']; omega) hi'j
    have hidx1 : (⟨i'.1 - 1, by have := j.2; omega⟩ : Fin (n - 1)) = ⟨i.1, by have := j.2; omega⟩ :=
      Fin.ext (by dsimp [i'])
    have hidx2 : strandPair ⟨i'.1 - 1, by have := i'.2; omega⟩ j (Fin.mk_lt_mk.mpr (by omega)) =
        ⟨(i, j), hij⟩ :=
      Subtype.ext (Prod.ext (Fin.ext (by dsimp [i'])) rfl)
    rwa [hidx1, hidx2] at hm1

/-- Descending crossing sweep in `RedundantBraidGroup n`, matching `descSweep` in `BraidGroup n`. -/
def redundantDescSweep (n : ℕ) (i : ℕ) : ℕ → RedundantBraidGroup n
  | 0 => 1
  | l + 1 =>
    (if h : i + l < n - 1 then redundantSigma ⟨i + l, h⟩ else 1) * redundantDescSweep n i l

private lemma braidToRedundant_descSweep (n i l : ℕ) :
    braidToRedundant n (descSweep n i l) = redundantDescSweep n i l := by
  induction l with
  | zero => simp [redundantDescSweep]
  | succ l ih =>
    rw [descSweep_succ, map_mul, ih, redundantDescSweep]
    by_cases h : i + l < n - 1
    · rw [sigmaNat_eq_sigma h, braidToRedundant_sigma]; simp [h]
    · rw [sigmaNat_of_le (Nat.le_of_not_lt h)]; simp [h]

/-- Explicit clasp-conjugation factorization of `redundantPure ⟨(i, j), hij⟩` inside
`RedundantBraidGroup n`. -/
theorem redundantPure_eq_conj_descSweep {n : ℕ} (i j : Fin n) (hij : i < j) :
    redundantPure ⟨(i, j), hij⟩ =
      (redundantDescSweep n i.1 (j.1 - 1 - i.1))⁻¹ *
        redundantSigma ⟨j.1 - 1, by have := j.2; omega⟩ ^ 2 *
        redundantDescSweep n i.1 (j.1 - 1 - i.1) := by
  rw [← braidToRedundant_rightPureGen i j hij, rightPureGen_def, map_mul, map_mul, map_inv,
    map_pow, braidToRedundant_descSweep, braidToRedundant_sigma]

/-- Redundant braid group presentation isomorphism `RedundantBraidGroup n ≃* BraidGroup n` sending
`redundantSigma k ↦ sigma k` and `redundantPure ⟨(i, j), hij⟩ ↦ rightPureGen i j hij`. -/
def redundantBraidGroupEquiv (n : ℕ) : RedundantBraidGroup n ≃* BraidGroup n :=
  MonoidHom.toMulEquiv (redundantToBraid n) (braidToRedundant n)
    (RedundantBraidGroup.hom_ext (fun k ↦ by simp [redundantToBraid])
      (fun p ↦ by simp [redundantToBraid, braidToRedundant_rightPureGen]))
    (hom_ext fun k ↦ by simp [redundantToBraid])

/-- `redundantBraidGroupEquiv n` sends `redundantSigma k` to `sigma k`. -/
@[simp, grind =] theorem redundantBraidGroupEquiv_sigma {n : ℕ} (k : Fin (n - 1)) :
    redundantBraidGroupEquiv n (redundantSigma k) = sigma k := by
  simp [redundantBraidGroupEquiv, redundantToBraid]

/-- `redundantBraidGroupEquiv n` sends `redundantPure p` to `rightPureGen p.1.1 p.1.2 p.2`. -/
@[simp, grind =] theorem redundantBraidGroupEquiv_pure {n : ℕ} (p : StrandPair n) :
    redundantBraidGroupEquiv n (redundantPure p) = rightPureGen p.1.1 p.1.2 p.2 := by
  simp [redundantBraidGroupEquiv, redundantToBraid]

/-- `(redundantBraidGroupEquiv n).symm` sends `sigma k` to `redundantSigma k`. -/
@[simp, grind =] theorem redundantBraidGroupEquiv_symm_sigma {n : ℕ} (k : Fin (n - 1)) :
    (redundantBraidGroupEquiv n).symm (sigma k) = redundantSigma k := braidToRedundant_sigma k

/-- `(redundantBraidGroupEquiv n).symm` sends `rightPureGen i j hij` to `redundantPure`. -/
@[simp, grind =] theorem redundantBraidGroupEquiv_symm_rightPureGen {n : ℕ}
    (i j : Fin n) (hij : i < j) :
    (redundantBraidGroupEquiv n).symm (rightPureGen i j hij) = redundantPure ⟨(i, j), hij⟩ :=
  braidToRedundant_rightPureGen i j hij

/-- Canonical homomorphism `CyclicPureGroup n →* RedundantBraidGroup n` on pure generators. -/
def cyclicToRedundant (n : ℕ) : CyclicPureGroup n →* RedundantBraidGroup n :=
  CyclicPureGroup.lift redundantPure
    (fun hij hrs h ↦ redundantPure_p1 hij hrs h) (fun hir hrs ↦ redundantPure_p2 hir hrs)
    (fun hir hrs ↦ redundantPure_p3 hir hrs) (fun hir hrj hjs ↦ redundantPure_p4 hir hrj hjs)

/-- `cyclicToRedundant n` maps `cyclicPureOf p` to `redundantPure p`. -/
@[simp, grind =] theorem cyclicToRedundant_of {n : ℕ} (p : StrandPair n) :
    cyclicToRedundant n (cyclicPureOf p) = redundantPure p := CyclicPureGroup.lift_of _ _ _ _ _ p

/-- Composing `cyclicToRedundant n` with `redundantBraidGroupEquiv n` coerces
`cyclicPureGroupEquiv n` into `BraidGroup n`. -/
theorem redundantBraidGroupEquiv_cyclicToRedundant {n : ℕ} (x : CyclicPureGroup n) :
    redundantBraidGroupEquiv n (cyclicToRedundant n x) =
      (cyclicPureGroupEquiv n x : BraidGroup n) := by
  suffices (redundantBraidGroupEquiv n).toMonoidHom.comp (cyclicToRedundant n) =
      (pureSubgroup n).subtype.comp (cyclicPureGroupEquiv n).toMonoidHom from
    DFunLike.congr_fun this x
  exact CyclicPureGroup.hom_ext fun p ↦ by simp

/-- The homomorphism `cyclicToRedundant n : CyclicPureGroup n →* RedundantBraidGroup n` is
injective. -/
theorem cyclicToRedundant_injective (n : ℕ) : Function.Injective (cyclicToRedundant n) :=
  fun _ _ hxy ↦ (cyclicPureGroupEquiv n).injective (Subtype.ext (by
    rw [← redundantBraidGroupEquiv_cyclicToRedundant, ← redundantBraidGroupEquiv_cyclicToRedundant,
      hxy]))

/-- Underlying strand-permutation homomorphism `RedundantBraidGroup n →* Equiv.Perm (Fin n)`. -/
def redundantPermHom (n : ℕ) : RedundantBraidGroup n →* Equiv.Perm (Fin n) :=
  (permHom n).comp (redundantBraidGroupEquiv n).toMonoidHom

/-- `redundantPermHom n` maps `redundantSigma k` to the adjacent transposition `transposition k`. -/
@[simp, grind =] theorem redundantPermHom_sigma {n : ℕ} (k : Fin (n - 1)) :
    redundantPermHom n (redundantSigma k) = transposition k := by simp [redundantPermHom]

/-- `redundantPermHom n` maps every `redundantPure p` to the trivial permutation `1`. -/
@[simp, grind =] theorem redundantPermHom_pure {n : ℕ} (p : StrandPair n) :
    redundantPermHom n (redundantPure p) = 1 := by
  rw [redundantPermHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    redundantBraidGroupEquiv_pure]
  exact mem_pureSubgroup.mp (rightPureGen_mem_pureSubgroup p.1.1 p.1.2 p.2)

/-- Pure braid subgroup inside `RedundantBraidGroup n`, preimage of `pureSubgroup n`. -/
def redundantPureSubgroup (n : ℕ) : Subgroup (RedundantBraidGroup n) :=
  (pureSubgroup n).comap (redundantBraidGroupEquiv n).toMonoidHom

/-- Membership in `redundantPureSubgroup n` iff `redundantBraidGroupEquiv n g ∈ pureSubgroup n`. -/
@[simp, grind =] theorem mem_redundantPureSubgroup_iff {n : ℕ} {g : RedundantBraidGroup n} :
    g ∈ redundantPureSubgroup n ↔ redundantBraidGroupEquiv n g ∈ pureSubgroup n := Iff.rfl

/-- Every pure generator `redundantPure p` belongs to `redundantPureSubgroup n`. -/
theorem redundantPure_mem_redundantPureSubgroup {n : ℕ} (p : StrandPair n) :
    redundantPure p ∈ redundantPureSubgroup n :=
  by rw [mem_redundantPureSubgroup_iff, redundantBraidGroupEquiv_pure]; exact
    rightPureGen_mem_pureSubgroup p.1.1 p.1.2 p.2

/-- `redundantPureSubgroup n` equals the kernel of `redundantPermHom n`. -/
theorem redundantPureSubgroup_eq_ker (n : ℕ) :
    redundantPureSubgroup n = (redundantPermHom n).ker := by
  ext g; rw [mem_redundantPureSubgroup_iff, pureSubgroup_eq_ker, MonoidHom.mem_ker,
    MonoidHom.mem_ker, redundantPermHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- `redundantPureSubgroup n` equals the range of `cyclicToRedundant n`. -/
theorem redundantPureSubgroup_eq_range_cyclicToRedundant (n : ℕ) :
    redundantPureSubgroup n = (cyclicToRedundant n).range := by
  ext g; refine ⟨fun hg ↦ ⟨(cyclicPureGroupEquiv n).symm ⟨redundantBraidGroupEquiv n g, hg⟩,
    (redundantBraidGroupEquiv n).injective ?_⟩, ?_⟩
  · rw [redundantBraidGroupEquiv_cyclicToRedundant, MulEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    rw [mem_redundantPureSubgroup_iff, redundantBraidGroupEquiv_cyclicToRedundant]
    exact (cyclicPureGroupEquiv n x).2

/-- `redundantPureSubgroup n` equals the subgroup generated by `Set.range redundantPure`. -/
theorem redundantPureSubgroup_eq_closure_redundantPure (n : ℕ) :
    redundantPureSubgroup n = Subgroup.closure (Set.range (redundantPure (n := n))) := by
  have hgen := (PresentedGroup.closure_range_of (cyclicPureRelSet n)).symm
  have hcomp : cyclicToRedundant n ∘ PresentedGroup.of (rels := cyclicPureRelSet n) =
      redundantPure (n := n) := funext fun p ↦ cyclicToRedundant_of p
  rw [redundantPureSubgroup_eq_range_cyclicToRedundant, MonoidHom.range_eq_map, hgen,
    MonoidHom.map_closure, ← Set.range_comp, hcomp]

/-- Induced group isomorphism `CyclicPureGroup n ≃* redundantPureSubgroup n`. -/
noncomputable def cyclicPureEquivRedundantPureSubgroup (n : ℕ) :
    CyclicPureGroup n ≃* redundantPureSubgroup n :=
  (cyclicPureGroupEquiv n).trans
    { toFun := fun p ↦ ⟨(redundantBraidGroupEquiv n).symm p.1, by simp [p.2]⟩
      invFun := fun g ↦ ⟨redundantBraidGroupEquiv n g.1, g.2⟩
      left_inv := fun p ↦ Subtype.ext ((redundantBraidGroupEquiv n).apply_symm_apply p.1)
      right_inv := fun g ↦ Subtype.ext ((redundantBraidGroupEquiv n).symm_apply_apply g.1)
      map_mul' := fun p q ↦ Subtype.ext (map_mul (redundantBraidGroupEquiv n).symm p.1 q.1) }

/-- Coercing `cyclicPureEquivRedundantPureSubgroup n x` applies `cyclicToRedundant n`. -/
@[simp, grind =] theorem coe_cyclicPureEquivRedundantPureSubgroup {n : ℕ} (x : CyclicPureGroup n) :
    (cyclicPureEquivRedundantPureSubgroup n x : RedundantBraidGroup n) = cyclicToRedundant n x := by
  apply (redundantBraidGroupEquiv n).injective
  simp [cyclicPureEquivRedundantPureSubgroup, redundantBraidGroupEquiv_cyclicToRedundant]

/-- Inverse evaluation of `(cyclicPureEquivRedundantPureSubgroup n).symm` on `redundantPure p`. -/
@[simp, grind =] theorem cyclicPureEquivRedundantPureSubgroup_symm_pure {n : ℕ} (p : StrandPair n) :
    (cyclicPureEquivRedundantPureSubgroup n).symm
        ⟨redundantPure p, redundantPure_mem_redundantPureSubgroup p⟩ = cyclicPureOf p := by
  apply (cyclicPureEquivRedundantPureSubgroup n).injective; ext; simp

/-- Non-vacuity witness on `3` strands: `A_{0, 1}` and `A_{1, 2}` do not commute in
`CyclicPureGroup 3`, so neither `CyclicPureGroup 3`, `ArtinPureGroup 3`, nor `RedundantBraidGroup 3`
collapses to an abelian group. -/
theorem not_commute_cyclicPureOf_three :
    ¬ Commute (cyclicPureOf (n := 3) ⟨(0, 1), by decide⟩)
        (cyclicPureOf (n := 3) ⟨(1, 2), by decide⟩) := by
  intro hcomm
  have himg := congrArg (fun x ↦ strandRev 3 (cyclicPureGroupEquiv 3 x).1) hcomm.eq
  simp only [map_mul, Subgroup.coe_mul, cyclicPureGroupEquiv_of, coe_rightPureSubgen,
    strandRev_rightPureGen] at himg
  apply not_commute_pureBraidGen_three
  rw [commute_iff_eq]; exact himg.symm

end RedundantBraidPresentation

end Papers.arxiv_2609_35340
