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

public import Papers.arxiv_2609_35340.ClaspPresentation

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Redundant Clasp Presentation of the Braid Group and Forward-Conjugation Counterexample

Formalizes Section 5.5 of Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and
bonded braids* (`arXiv:2609.35340v1`), on `TauCeti.BraidGroup n`,
`TauCeti.BraidGroup.pureSubgroup n`, and `PresentedGroup`, under standard Lean axioms:

1. **Sharp disproof when forward clasp conjugation `\label{Prel1}` is omitted**: defines
   `ClaspLiteralAmbientGroup n` keeping every relation listed literally in `\label{Pclaspres}`
   (Artin braid relations, far commutation, and the four contracted clasp
   relations) while omitting `\label{Prel1}`, and constructs an explicit `16`-point permutation
   representation on `Fin 4 × Fin 4` proving `literalConjGen_p2_zero_one_three_ne` and
   `not_exists_pureSubgroup_to_claspLiteralAmbient_four`.
2. **Redundant clasp presentation of `B_n`**: defines
   `ClaspBraidGroup n` on the nine relation families of `\label{braidpreswclasp}`, derives relation
   4 algebraically from relations 7, 8, and 9 in any group (`\label{claspremarkrel4}`,
   `rel4_of_rel7_rel8_rel9`), proves `claspBraidGroupEquiv : ClaspBraidGroup n ≃* BraidGroup n`,
   and identifies the normal closure of the clasp generators with `pureSubgroup n`
   (`claspBraidPureSubgroupEquiv`).

## Main declarations

- `ClaspLiteralAmbientRel`, `claspLiteralAmbientRelSet`, `ClaspLiteralAmbientGroup`,
  `literalSigma`, `literalClasp`, `literalDescSweep`, `literalConjGen`,
  `ClaspLiteralAmbientGroup.lift`, `ClaspLiteralAmbientGroup.hom_ext`,
  `literalConjGen_p2_zero_one_three_ne`, `not_exists_pureSubgroup_to_claspLiteralAmbient_four`.
- `rel4_of_rel7_rel8_rel9`, `ClaspBraidRel`, `claspBraidRelSet`, `ClaspBraidGroup`,
  `claspBraidSigma`, `claspBraidClasp`, `claspBraidSigma_comm`, `claspBraidSigma_braid`,
  `claspBraidClasp_eq_sigma_sq`, `ClaspBraidGroup.lift`, `ClaspBraidGroup.hom_ext`,
  `claspBraidGroupEquiv`, `claspBraidPureSubgroup`, `claspBraidPureSubgroup_eq_comap`,
  `claspBraidPureSubgroupEquiv`.

## Source correspondence (`newmain.tex`)

- Section 5.5 (`\label{Pclaspres}` literal omission counterexample): `ClaspLiteralAmbientGroup`,
  `literalConjGen_p2_zero_one_three_ne`, `not_exists_pureSubgroup_to_claspLiteralAmbient_four`.
- Section 5.5: `rel4_of_rel7_rel8_rel9`,
  `ClaspBraidRel`, `ClaspBraidGroup`, `claspBraidGroupEquiv`, `claspBraidPureSubgroup`,
  `claspBraidPureSubgroupEquiv`.

## Formalization Notes

In `arXiv:2609.35340v1`, the printed statement of Theorem `\label{Pclaspres}` (Section 5.5,
lines 1584–1594) lists the defining relations of `B_n`, Eq. `\label{Prel3}`, and far commutation
`σ_j p_i σ_j⁻¹ = p_i` (`|i - j| > 1`), omitting Eq. `\label{Prel1}` (`σ_i⁻¹ p_{i+1} σ_i =
σ_{i+1} p_i σ_{i+1}⁻¹`), even though the contraction proof in Section 5.4 invokes `\label{Prel1}`
and line 1596 immediately following `\label{Pclaspres}` explicitly adds `\label{Prel1}`. Omitting
`\label{Prel1}` yields `ClaspLiteralAmbientGroup n`, where `literalConjGen_p2_zero_one_three_ne`
and `not_exists_pureSubgroup_to_claspLiteralAmbient_four` show on `n = 4` strands that cyclic
relation `P₂` fails on `(0, 1, 3)`.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Sharp Counterexample When Omitting Forward Clasp Conjugation -/

section ClaspLiteralCounterexample

open ClaspBraidGen in
/-- Defining relator predicate for `ClaspLiteralAmbientGroup n`, keeping all relations of
`ClaspAmbientRel n` except the forward crossing-clasp conjugation relation `prel1`. -/
inductive ClaspLiteralAmbientRel (n : ℕ) : FreeGroup (ClaspBraidGen n) → Prop
  | sigma1 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      ClaspLiteralAmbientRel n ((ofSigma i * ofSigma j) * (ofSigma j * ofSigma i)⁻¹)
  | sigma2 {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
      ClaspLiteralAmbientRel n ((ofSigma i * ofSigma j * ofSigma i) *
        (ofSigma j * ofSigma i * ofSigma j)⁻¹)
  | farComm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      ClaspLiteralAmbientRel n ((ofSigma j * ofClasp i * (ofSigma j)⁻¹) * (ofClasp i)⁻¹)
  | prel3 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspLiteralAmbientRel n (ofClasp ⟨i + 1, hi⟩ *
        ((ofSigma ⟨i, by omega⟩)⁻¹ * (ofSigma ⟨i + 1, hi⟩)⁻¹ * ofClasp ⟨i, by omega⟩ *
          ofSigma ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩)⁻¹)
  | clasp1 {i : ℕ} (hi : i + 2 < n - 1) :
      ClaspLiteralAmbientRel n ((ofClasp ⟨i, by omega⟩ * ofClasp ⟨i + 2, hi⟩) *
        (ofClasp ⟨i + 2, hi⟩ * ofClasp ⟨i, by omega⟩)⁻¹)
  | clasp2 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspLiteralAmbientRel n
        ((ofClasp ⟨i, by omega⟩ *
            ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            ofClasp ⟨i + 1, hi⟩) *
          (ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            ofClasp ⟨i + 1, hi⟩ * ofClasp ⟨i, by omega⟩)⁻¹)
  | clasp3 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspLiteralAmbientRel n
        ((ofClasp ⟨i, by omega⟩ *
            ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            ofClasp ⟨i + 1, hi⟩) *
          (ofClasp ⟨i + 1, hi⟩ * ofClasp ⟨i, by omega⟩ *
            ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))⁻¹)
  | clasp4 {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1) :
      ClaspLiteralAmbientRel n
        (((ofClasp ⟨i, by omega⟩ *
              ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
              (ofClasp ⟨i, by omega⟩)⁻¹) *
            ofConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) *
          (ofConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            (ofClasp ⟨i, by omega⟩ *
              ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
              (ofClasp ⟨i, by omega⟩)⁻¹))⁻¹)

/-- Set of defining relators for `ClaspLiteralAmbientGroup n`. -/
def claspLiteralAmbientRelSet (n : ℕ) : Set (FreeGroup (ClaspBraidGen n)) :=
  {w | ClaspLiteralAmbientRel n w}

/-- Membership in `claspLiteralAmbientRelSet n` unfolds to `ClaspLiteralAmbientRel n`. -/
@[simp, grind =] theorem mem_claspLiteralAmbientRelSet_iff {n : ℕ}
    {w : FreeGroup (ClaspBraidGen n)} :
    w ∈ claspLiteralAmbientRelSet n ↔ ClaspLiteralAmbientRel n w := Iff.rfl

/-- Presented group on `ClaspBraidGen n` omitting forward clasp conjugation `prel1`. -/
abbrev ClaspLiteralAmbientGroup (n : ℕ) : Type := PresentedGroup (claspLiteralAmbientRelSet n)

/-- Crossing generator `σ_k` in `ClaspLiteralAmbientGroup n`. -/
def literalSigma {n : ℕ} (k : Fin (n - 1)) : ClaspLiteralAmbientGroup n :=
  PresentedGroup.of (.sigma k)

/-- Clasp generator `p_k` in `ClaspLiteralAmbientGroup n`. -/
def literalClasp {n : ℕ} (k : Fin (n - 1)) : ClaspLiteralAmbientGroup n :=
  PresentedGroup.of (.clasp k)

/-- Descending sweep in `ClaspLiteralAmbientGroup n`. -/
def literalDescSweep (n i : ℕ) : ℕ → ClaspLiteralAmbientGroup n
  | 0 => 1
  | l + 1 =>
    (if h : i + l < n - 1 then literalSigma ⟨i + l, h⟩ else 1) * literalDescSweep n i l

/-- Clasp-conjugate word `p_{i, j}` in `ClaspLiteralAmbientGroup n` (`i < j`). -/
def literalConjGen {n : ℕ} (i j : Fin n) (hij : i < j) : ClaspLiteralAmbientGroup n :=
  (literalDescSweep n i.1 (j.1 - 1 - i.1))⁻¹ *
    literalClasp ⟨j.1 - 1, by have := Fin.lt_def.mp hij; have := j.2; omega⟩ *
    literalDescSweep n i.1 (j.1 - 1 - i.1)

/-- Defining formula for `literalConjGen`. -/
theorem literalConjGen_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    literalConjGen i j hij =
      (literalDescSweep n i.1 (j.1 - 1 - i.1))⁻¹ *
        literalClasp ⟨j.1 - 1, by have := Fin.lt_def.mp hij; have := j.2; omega⟩ *
        literalDescSweep n i.1 (j.1 - 1 - i.1) := (rfl)

/-- Universal lift out of `ClaspLiteralAmbientGroup n`. -/
def ClaspLiteralAmbientGroup.lift {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hσ2 : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fσ i * fσ j * fσ i = fσ j * fσ i * fσ j)
    (hfar : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fσ j * fP i * (fσ j)⁻¹ = fP i)
    (hprel3 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fP ⟨i + 1, hi⟩ = (fσ ⟨i, by omega⟩)⁻¹ * (fσ ⟨i + 1, hi⟩)⁻¹ * fP ⟨i, by omega⟩ *
        fσ ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩)
    (hc1 : ∀ {i : ℕ} (hi : i + 2 < n - 1),
      fP ⟨i, by omega⟩ * fP ⟨i + 2, hi⟩ = fP ⟨i + 2, hi⟩ * fP ⟨i, by omega⟩)
    (hc2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
          fP ⟨i + 1, hi⟩ =
        ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) * fP ⟨i + 1, hi⟩ *
          fP ⟨i, by omega⟩)
    (hc3 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
          fP ⟨i + 1, hi⟩ =
        fP ⟨i + 1, hi⟩ * fP ⟨i, by omega⟩ *
          ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩))
    (hc4 : ∀ {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1),
      (fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
          (fP ⟨i, by omega⟩)⁻¹) *
          ((fσ ⟨i - 1, by omega⟩)⁻¹ * fP ⟨i, by omega⟩ * fσ ⟨i - 1, by omega⟩) =
        ((fσ ⟨i - 1, by omega⟩)⁻¹ * fP ⟨i, by omega⟩ * fσ ⟨i - 1, by omega⟩) *
          (fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
            (fP ⟨i, by omega⟩)⁻¹)) :
    ClaspLiteralAmbientGroup n →* G :=
  PresentedGroup.toGroup (f := fun g ↦ match g with | .sigma k => fσ k | .clasp k => fP k)
    fun w hw ↦ by
      rcases hw with
        ⟨h⟩ | ⟨hij⟩ | ⟨h⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | @⟨i, hi0, hi⟩
      · simp only [ClaspBraidGen.ofSigma_def, map_mul, map_inv, FreeGroup.lift_apply_of,
          mul_inv_eq_one]; exact hσ1 h
      · simp only [ClaspBraidGen.ofSigma_def, map_mul, map_inv, FreeGroup.lift_apply_of,
          mul_inv_eq_one]; exact hσ2 hij
      · simp only [ClaspBraidGen.ofSigma_def, ClaspBraidGen.ofClasp_def, map_mul, map_inv,
          FreeGroup.lift_apply_of, mul_inv_eq_one]; exact hfar h
      · simp only [ClaspBraidGen.ofSigma_def, ClaspBraidGen.ofClasp_def, map_mul, map_inv,
          FreeGroup.lift_apply_of, mul_inv_eq_one]; exact hprel3 hi
      · simp only [ClaspBraidGen.ofClasp_def, map_mul, map_inv, FreeGroup.lift_apply_of,
          mul_inv_eq_one]; exact hc1 hi
      · simp only [ClaspBraidGen.ofClasp_def, map_mul, map_inv, FreeGroup.lift_apply_of,
          ClaspBraidGen.lift_ofConjGen_add_two _ hi, mul_inv_eq_one]; exact hc2 hi
      · simp only [ClaspBraidGen.ofClasp_def, map_mul, map_inv, FreeGroup.lift_apply_of,
          ClaspBraidGen.lift_ofConjGen_add_two _ hi, mul_inv_eq_one]; exact hc3 hi
      · have hprev : (⟨(i - 1) + 2, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
          Fin.ext (show (i - 1) + 2 = i + 1 by omega)
        have hidx1 : (⟨(i - 1) + 1, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ :=
          Fin.ext (show (i - 1) + 1 = i by omega)
        have hprev_eq : ClaspBraidGen.ofConjGen (n := n) ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) =
          ClaspBraidGen.ofConjGen ⟨i - 1, by omega⟩ ⟨(i - 1) + 2, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) := by simp only [hprev]
        simp only [hprev_eq, ClaspBraidGen.ofClasp_def, map_mul, map_inv, FreeGroup.lift_apply_of,
          ClaspBraidGen.lift_ofConjGen_add_two _ hi,
          ClaspBraidGen.lift_ofConjGen_add_two (n := n) _ (k := i - 1) (by omega), hidx1,
          mul_inv_eq_one]
        exact hc4 hi0 hi

/-- `ClaspLiteralAmbientGroup.lift` evaluates to `fσ k` on `literalSigma k`. -/
@[simp, grind =] theorem ClaspLiteralAmbientGroup.lift_sigma {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G) (hσ1) (hσ2) (hfar) (hprel3) (hc1) (hc2) (hc3) (hc4)
    (k : Fin (n - 1)) :
    ClaspLiteralAmbientGroup.lift fσ fP hσ1 hσ2 hfar hprel3 hc1 hc2 hc3 hc4 (literalSigma k) =
      fσ k := PresentedGroup.toGroup.of _

/-- `ClaspLiteralAmbientGroup.lift` evaluates to `fP k` on `literalClasp k`. -/
@[simp, grind =] theorem ClaspLiteralAmbientGroup.lift_clasp {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G) (hσ1) (hσ2) (hfar) (hprel3) (hc1) (hc2) (hc3) (hc4)
    (k : Fin (n - 1)) :
    ClaspLiteralAmbientGroup.lift fσ fP hσ1 hσ2 hfar hprel3 hc1 hc2 hc3 hc4 (literalClasp k) =
      fP k := PresentedGroup.toGroup.of _

/-- Homomorphisms out of `ClaspLiteralAmbientGroup n` are determined on generators. -/
@[ext] theorem ClaspLiteralAmbientGroup.hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : ClaspLiteralAmbientGroup n →* G}
    (hσ : ∀ k : Fin (n - 1), φ (literalSigma k) = ψ (literalSigma k))
    (hP : ∀ k : Fin (n - 1), φ (literalClasp k) = ψ (literalClasp k)) : φ = ψ :=
  PresentedGroup.ext fun g ↦ match g with | .sigma k => hσ k | .clasp k => hP k

private def litCrossFun (k : Fin 3) (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if p.1 = k.castSucc then (k.succ, p.2 + 1) else if p.1 = k.succ then (k.castSucc, p.2) else p

private def litCrossInv (k : Fin 3) (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if p.1 = k.succ then (k.castSucc, p.2 - 1) else if p.1 = k.castSucc then (k.succ, p.2) else p

private def litCrossing (k : Fin 3) : Equiv.Perm (Fin 4 × Fin 4) :=
  ⟨litCrossFun k, litCrossInv k,
    by intro p; revert k p; decide, by intro p; revert k p; decide⟩

private def litClaspFun (k : Fin 3) (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if p.1 = k.castSucc then (p.1, match p.2 with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2)
  else if p.1 = k.succ then (p.1, match p.2 with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3)
  else p

private def litClaspPerm (k : Fin 3) : Equiv.Perm (Fin 4 × Fin 4) :=
  ⟨litClaspFun k, litClaspFun k,
    by intro p; revert k p; decide, by intro p; revert k p; decide⟩

private def literalFourToPerm : ClaspLiteralAmbientGroup 4 →* Equiv.Perm (Fin 4 × Fin 4) :=
  ClaspLiteralAmbientGroup.lift litCrossing litClaspPerm
    (fun {i j} h ↦ Equiv.ext fun p ↦ by revert i j h p; decide)
    (fun {i j} hij ↦ Equiv.ext fun p ↦ by revert i j hij p; decide)
    (fun {i j} h ↦ Equiv.ext fun p ↦ by revert i j h p; decide)
    (fun {i} hi ↦ by
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> exact Equiv.ext fun p ↦ by revert p; decide +revert)
    (fun {i} hi ↦ by
      obtain rfl : i = 0 := by omega
      exact Equiv.ext fun p ↦ by revert p; decide +revert)
    (fun {i} hi ↦ by
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> exact Equiv.ext fun p ↦ by revert p; decide +revert)
    (fun {i} hi ↦ by
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> exact Equiv.ext fun p ↦ by revert p; decide +revert)
    (fun {i} hi0 hi ↦ by
      obtain rfl : i = 1 := by omega
      exact Equiv.ext fun p ↦ by revert p; decide +revert)

/-- On `n = 4` strands, omitting forward clasp conjugation `prel1` allows cyclic relation `P₂` to
fail on `(0, 1, 3)` in `ClaspLiteralAmbientGroup 4`. -/
theorem literalConjGen_p2_zero_one_three_ne :
    literalConjGen (n := 4) 0 1 (by decide) *
        (literalConjGen 0 3 (by decide) * literalConjGen 1 3 (by decide)) ≠
      (literalConjGen 0 3 (by decide) * literalConjGen 1 3 (by decide)) *
        literalConjGen 0 1 (by decide) := by
  intro heq
  have himg := congrArg (fun g ↦ literalFourToPerm g ((1, 0) : Fin 4 × Fin 4)) heq
  have h01 : literalFourToPerm (literalConjGen (n := 4) 0 1 (by decide)) = litClaspPerm 0 := by
    simp [literalConjGen_def, literalDescSweep, literalFourToPerm]
  have h13 : literalFourToPerm (literalConjGen (n := 4) 1 3 (by decide)) =
      (litCrossing 1)⁻¹ * litClaspPerm 2 * litCrossing 1 := by
    simp [literalConjGen_def, literalDescSweep, literalFourToPerm]
  have h03 : literalFourToPerm (literalConjGen (n := 4) 0 3 (by decide)) =
      (litCrossing 1 * litCrossing 0)⁻¹ * litClaspPerm 2 * (litCrossing 1 * litCrossing 0) := by
    simp [literalConjGen_def, literalDescSweep, literalFourToPerm]
  simp only [map_mul, h01, h13, h03] at himg
  exact absurd himg (by decide)

/-- There is no group homomorphism `pureSubgroup 4 →* ClaspLiteralAmbientGroup 4` sending every
Artin generator `rightPureSubgen ⟨(i, j), hij⟩` to `literalConjGen i j hij`. -/
theorem not_exists_pureSubgroup_to_claspLiteralAmbient_four :
    ¬ ∃ φ : pureSubgroup 4 →* ClaspLiteralAmbientGroup 4,
      ∀ (i j : Fin 4) (hij : i < j),
        φ (rightPureSubgen ⟨(i, j), hij⟩) = literalConjGen i j hij := by
  rintro ⟨φ, hφ⟩
  have hp2 : rightPureSubgen (n := 4) ⟨(0, 1), by decide⟩ *
        (rightPureSubgen ⟨(0, 3), by decide⟩ * rightPureSubgen ⟨(1, 3), by decide⟩) =
      (rightPureSubgen ⟨(0, 3), by decide⟩ * rightPureSubgen ⟨(1, 3), by decide⟩) *
        rightPureSubgen ⟨(0, 1), by decide⟩ := by
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, coe_rightPureSubgen] using
      rightPureGen_p2 (n := 4) (i := 0) (r := 1) (s := 3) (by decide) (by decide)
  have himg := congrArg φ hp2
  simp only [map_mul, hφ] at himg
  exact literalConjGen_p2_zero_one_three_ne himg

end ClaspLiteralCounterexample

/-! ### 2. Redundant Clasp Presentation of the Braid Group -/

section ClaspBraidPresentation

/-- In any group `G`, the fourth clasp-braid relation `(s₀ * p₁ * s₀) * p₁ = p₁ * (s₀ * p₁ * s₀)`
follows algebraically from relations 7, 8, and 9. -/
theorem rel4_of_rel7_rel8_rel9 {G : Type*} [Group G] {s₀ s₁ p₀ p₁ : G}
    (h7 : p₀ * s₁ * s₀ = s₁ * s₀ * p₁) (h8 : s₀ * s₁ * p₀ = p₁ * s₀ * s₁) (h9 : p₁ = s₁ ^ 2) :
    (s₀ * p₁ * s₀) * p₁ = p₁ * (s₀ * p₁ * s₀) := by
  have hq : ((s₀ * s₁) * (s₁ * s₀)) * p₁ = p₁ * ((s₀ * s₁) * (s₁ * s₀)) := by
    calc ((s₀ * s₁) * (s₁ * s₀)) * p₁ = (s₀ * s₁) * (s₁ * s₀ * p₁) := by group
      _ = (s₀ * s₁ * p₀) * (s₁ * s₀) := by rw [h7.symm]; group
      _ = p₁ * ((s₀ * s₁) * (s₁ * s₀)) := by rw [h8]; group
  have hmid : (s₀ * s₁) * (s₁ * s₀) = s₀ * p₁ * s₀ := by rw [h9, sq]; group
  rwa [hmid] at hq

open ClaspBraidGen in
/-- Defining relator predicate on `FreeGroup (ClaspBraidGen n)` for the redundant clasp
presentation of `BraidGroup n` with all nine relation families. -/
inductive ClaspBraidRel (n : ℕ) : FreeGroup (ClaspBraidGen n) → Prop
  | rel1 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      ClaspBraidRel n ((ofSigma i * ofSigma j) * (ofSigma j * ofSigma i)⁻¹)
  | rel2 {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
      ClaspBraidRel n ((ofSigma i * ofSigma j * ofSigma i) *
        (ofSigma j * ofSigma i * ofSigma j)⁻¹)
  | rel3 {i : ℕ} (hi : i + 2 < n - 1) :
      ClaspBraidRel n ((ofClasp ⟨i, by omega⟩ * ofClasp ⟨i + 2, hi⟩) *
        (ofClasp ⟨i + 2, hi⟩ * ofClasp ⟨i, by omega⟩)⁻¹)
  | rel4 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspBraidRel n (((ofSigma ⟨i, by omega⟩ * ofClasp ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩) *
          ofClasp ⟨i + 1, hi⟩) *
        (ofClasp ⟨i + 1, hi⟩ *
          (ofSigma ⟨i, by omega⟩ * ofClasp ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩))⁻¹)
  | rel5 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      ClaspBraidRel n ((ofClasp i * ofSigma j) * (ofSigma j * ofClasp i)⁻¹)
  | rel6 (i : Fin (n - 1)) :
      ClaspBraidRel n ((ofClasp i * ofSigma i) * (ofSigma i * ofClasp i)⁻¹)
  | rel7 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspBraidRel n ((ofClasp ⟨i, by omega⟩ * ofSigma ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩) *
        (ofSigma ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩ * ofClasp ⟨i + 1, hi⟩)⁻¹)
  | rel8 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspBraidRel n ((ofSigma ⟨i, by omega⟩ * ofSigma ⟨i + 1, hi⟩ * ofClasp ⟨i, by omega⟩) *
        (ofClasp ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩ * ofSigma ⟨i + 1, hi⟩)⁻¹)
  | rel9 (i : Fin (n - 1)) :
      ClaspBraidRel n (ofClasp i * (ofSigma i ^ 2)⁻¹)

/-- Set of defining relators for `ClaspBraidGroup n`. -/
def claspBraidRelSet (n : ℕ) : Set (FreeGroup (ClaspBraidGen n)) := {w | ClaspBraidRel n w}

/-- Membership in `claspBraidRelSet n` unfolds to `ClaspBraidRel n`. -/
@[simp, grind =] theorem mem_claspBraidRelSet_iff {n : ℕ} {w : FreeGroup (ClaspBraidGen n)} :
    w ∈ claspBraidRelSet n ↔ ClaspBraidRel n w := Iff.rfl

/-- Redundant clasp presentation of the braid group on `n` strands,
`PresentedGroup (claspBraidRelSet n)`. -/
abbrev ClaspBraidGroup (n : ℕ) : Type := PresentedGroup (claspBraidRelSet n)

/-- Elementary crossing generator `σ_k` in `ClaspBraidGroup n`. -/
def claspBraidSigma {n : ℕ} (k : Fin (n - 1)) : ClaspBraidGroup n := PresentedGroup.of (.sigma k)

/-- Defining equation for `claspBraidSigma`. -/
theorem claspBraidSigma_def {n : ℕ} (k : Fin (n - 1)) :
    claspBraidSigma k = PresentedGroup.of (rels := claspBraidRelSet n) (.sigma k) := (rfl)

/-- Clasp generator `p_k` in `ClaspBraidGroup n`. -/
def claspBraidClasp {n : ℕ} (k : Fin (n - 1)) : ClaspBraidGroup n := PresentedGroup.of (.clasp k)

/-- Defining equation for `claspBraidClasp`. -/
theorem claspBraidClasp_def {n : ℕ} (k : Fin (n - 1)) :
    claspBraidClasp k = PresentedGroup.of (rels := claspBraidRelSet n) (.clasp k) := (rfl)

/-- Distant crossing commutation (relation 1) in `ClaspBraidGroup n`. -/
theorem claspBraidSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    claspBraidSigma i * claspBraidSigma j = claspBraidSigma j * claspBraidSigma i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspBraidRel.rel1 h)

/-- Adjacent braid relation (relation 2) in `ClaspBraidGroup n`. -/
theorem claspBraidSigma_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    claspBraidSigma i * claspBraidSigma j * claspBraidSigma i =
      claspBraidSigma j * claspBraidSigma i * claspBraidSigma j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspBraidRel.rel2 hij)

/-- Clasp-square relation `p_i = σ_i^2` (relation 9) in `ClaspBraidGroup n`. -/
theorem claspBraidClasp_eq_sigma_sq {n : ℕ} (i : Fin (n - 1)) :
    claspBraidClasp i = claspBraidSigma i ^ 2 :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspBraidRel.rel9 i)

/-- Universal lift out of `ClaspBraidGroup n` for families `fσ fP : Fin (n - 1) → G` satisfying
the nine relation families. -/
def ClaspBraidGroup.lift {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G)
    (hr1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hr2 : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fσ i * fσ j * fσ i = fσ j * fσ i * fσ j)
    (hr3 : ∀ {i : ℕ} (hi : i + 2 < n - 1),
      fP ⟨i, by omega⟩ * fP ⟨i + 2, hi⟩ = fP ⟨i + 2, hi⟩ * fP ⟨i, by omega⟩)
    (hr4 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      (fσ ⟨i, by omega⟩ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) * fP ⟨i + 1, hi⟩ =
        fP ⟨i + 1, hi⟩ * (fσ ⟨i, by omega⟩ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩))
    (hr5 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fP i * fσ j = fσ j * fP i)
    (hr6 : ∀ i : Fin (n - 1), fP i * fσ i = fσ i * fP i)
    (hr7 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fP ⟨i, by omega⟩ * fσ ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩ =
        fσ ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩ * fP ⟨i + 1, hi⟩)
    (hr8 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fσ ⟨i, by omega⟩ * fσ ⟨i + 1, hi⟩ * fP ⟨i, by omega⟩ =
        fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩ * fσ ⟨i + 1, hi⟩)
    (hr9 : ∀ i : Fin (n - 1), fP i = fσ i ^ 2) :
    ClaspBraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun g ↦ match g with | .sigma k => fσ k | .clasp k => fP k)
    fun w hw ↦ by
      rcases hw with
        ⟨h⟩ | ⟨hij⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | ⟨h⟩ | ⟨i⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | ⟨i⟩ <;>
        simp only [ClaspBraidGen.ofSigma_def, ClaspBraidGen.ofClasp_def, map_mul, map_inv,
          map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exacts [hr1 h, hr2 hij, hr3 hi, hr4 hi, hr5 h, hr6 i, hr7 hi, hr8 hi, hr9 i]

/-- `ClaspBraidGroup.lift` evaluates to `fσ k` on `claspBraidSigma k`. -/
@[simp, grind =] theorem ClaspBraidGroup.lift_sigma {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G) (hr1) (hr2) (hr3) (hr4) (hr5) (hr6) (hr7) (hr8) (hr9)
    (k : Fin (n - 1)) :
    ClaspBraidGroup.lift fσ fP hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 (claspBraidSigma k) = fσ k :=
  PresentedGroup.toGroup.of _

/-- `ClaspBraidGroup.lift` evaluates to `fP k` on `claspBraidClasp k`. -/
@[simp, grind =] theorem ClaspBraidGroup.lift_clasp {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G) (hr1) (hr2) (hr3) (hr4) (hr5) (hr6) (hr7) (hr8) (hr9)
    (k : Fin (n - 1)) :
    ClaspBraidGroup.lift fσ fP hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 (claspBraidClasp k) = fP k :=
  PresentedGroup.toGroup.of _

/-- Homomorphisms out of `ClaspBraidGroup n` are determined on `claspBraidSigma` and
`claspBraidClasp`. -/
@[ext] theorem ClaspBraidGroup.hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : ClaspBraidGroup n →* G}
    (hσ : ∀ k : Fin (n - 1), φ (claspBraidSigma k) = ψ (claspBraidSigma k))
    (hP : ∀ k : Fin (n - 1), φ (claspBraidClasp k) = ψ (claspBraidClasp k)) : φ = ψ :=
  PresentedGroup.ext fun g ↦ match g with | .sigma k => hσ k | .clasp k => hP k

private def claspBraidToBraid (n : ℕ) : ClaspBraidGroup n →* BraidGroup n :=
  ClaspBraidGroup.lift sigma claspGen
    (fun h ↦ sigma_mul_sigma_comm h) (fun hij ↦ sigma_braid (Or.inl hij))
    (fun hi ↦ claspGen_comm_add_two hi) (fun hi ↦ sigma_claspGen_succ_sigma_comm hi)
    (fun h ↦ claspGen_mul_sigma_comm h) (fun i ↦ by rw [claspGen_def]; group)
    (fun hi ↦ (sigma_succ_mul_sigma_mul_claspGen_succ hi).symm)
    (fun hi ↦ (claspGen_succ_mul_sigma_mul_sigma_succ hi).symm) (fun i ↦ claspGen_def i)

private def braidToClaspBraid (n : ℕ) : BraidGroup n →* ClaspBraidGroup n :=
  BraidGroup.lift claspBraidSigma (fun h ↦ claspBraidSigma_comm h)
    (fun h ↦ h.elim (fun hij ↦ claspBraidSigma_braid hij)
      fun hji ↦ (claspBraidSigma_braid hji).symm)

/-- Group isomorphism `ClaspBraidGroup n ≃* BraidGroup n` sending `claspBraidSigma k ↦ sigma k`
and `claspBraidClasp k ↦ claspGen k`. -/
def claspBraidGroupEquiv (n : ℕ) : ClaspBraidGroup n ≃* BraidGroup n :=
  MonoidHom.toMulEquiv (claspBraidToBraid n) (braidToClaspBraid n)
    (ClaspBraidGroup.hom_ext (fun k ↦ by simp [claspBraidToBraid, braidToClaspBraid])
      (fun k ↦ by simp [claspBraidToBraid, braidToClaspBraid, claspBraidClasp_eq_sigma_sq]))
    (hom_ext fun k ↦ by simp [claspBraidToBraid, braidToClaspBraid])

/-- `claspBraidGroupEquiv n` maps `claspBraidSigma k` to `sigma k`. -/
@[simp, grind =] theorem claspBraidGroupEquiv_sigma {n : ℕ} (k : Fin (n - 1)) :
    claspBraidGroupEquiv n (claspBraidSigma k) = sigma k := by
  simp [claspBraidGroupEquiv, claspBraidToBraid]

/-- `claspBraidGroupEquiv n` maps `claspBraidClasp k` to `claspGen k`. -/
@[simp, grind =] theorem claspBraidGroupEquiv_clasp {n : ℕ} (k : Fin (n - 1)) :
    claspBraidGroupEquiv n (claspBraidClasp k) = claspGen k := by
  simp [claspBraidGroupEquiv, claspBraidToBraid]

/-- `(claspBraidGroupEquiv n).symm` maps `sigma k` to `claspBraidSigma k`. -/
@[simp, grind =] theorem claspBraidGroupEquiv_symm_sigma {n : ℕ} (k : Fin (n - 1)) :
    (claspBraidGroupEquiv n).symm (sigma k) = claspBraidSigma k := by
  simp [claspBraidGroupEquiv, braidToClaspBraid]

/-- `(claspBraidGroupEquiv n).symm` maps `claspGen k` to `claspBraidClasp k`. -/
@[simp, grind =] theorem claspBraidGroupEquiv_symm_claspGen {n : ℕ} (k : Fin (n - 1)) :
    (claspBraidGroupEquiv n).symm (claspGen k) = claspBraidClasp k := by
  apply (claspBraidGroupEquiv n).injective; simp

/-- Normal closure of the clasp generators inside `ClaspBraidGroup n`. -/
def claspBraidPureSubgroup (n : ℕ) : Subgroup (ClaspBraidGroup n) :=
  Subgroup.normalClosure (Set.range (claspBraidClasp (n := n)))

/-- Defining equation for `claspBraidPureSubgroup n`. -/
theorem claspBraidPureSubgroup_def (n : ℕ) :
    claspBraidPureSubgroup n = Subgroup.normalClosure (Set.range (claspBraidClasp (n := n))) :=
  (rfl)

/-- Every clasp generator `claspBraidClasp k` lies in `claspBraidPureSubgroup n`. -/
theorem claspBraidClasp_mem_claspBraidPureSubgroup {n : ℕ} (k : Fin (n - 1)) :
    claspBraidClasp k ∈ claspBraidPureSubgroup n := Subgroup.subset_normalClosure ⟨k, rfl⟩

/-- `claspBraidPureSubgroup n` equals the preimage of `pureSubgroup n` under
`claspBraidGroupEquiv n`. -/
theorem claspBraidPureSubgroup_eq_comap (n : ℕ) :
    claspBraidPureSubgroup n = (pureSubgroup n).comap (claspBraidGroupEquiv n).toMonoidHom := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ ⟨k, rfl⟩
    change claspBraidGroupEquiv n (claspBraidClasp k) ∈ pureSubgroup n
    rw [claspBraidGroupEquiv_clasp]; exact claspGen_mem_pureSubgroup k
  · intro x hx
    have hnorm0 : (claspBraidPureSubgroup n).Normal := by
      rw [claspBraidPureSubgroup_def]; infer_instance
    have hnorm : ((claspBraidPureSubgroup n).comap
        (claspBraidGroupEquiv n).symm.toMonoidHom).Normal :=
      ⟨fun y hy g ↦ by
        change (claspBraidGroupEquiv n).symm (g * y * g⁻¹) ∈ claspBraidPureSubgroup n
        rw [map_mul, map_mul, map_inv]
        exact hnorm0.conj_mem _ hy _⟩
    have hle : pureSubgroup n ≤
        (claspBraidPureSubgroup n).comap (claspBraidGroupEquiv n).symm.toMonoidHom := by
      rw [pureSubgroup_eq_normalClosure_claspGen]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨k, rfl⟩
      change (claspBraidGroupEquiv n).symm (claspGen k) ∈ claspBraidPureSubgroup n
      rw [claspBraidGroupEquiv_symm_claspGen]; exact claspBraidClasp_mem_claspBraidPureSubgroup k
    have hx' : (claspBraidGroupEquiv n).symm (claspBraidGroupEquiv n x) ∈
        claspBraidPureSubgroup n := hle hx
    rwa [MulEquiv.symm_apply_apply] at hx'

/-- Induced group isomorphism `claspBraidPureSubgroup n ≃* pureSubgroup n`. -/
def claspBraidPureSubgroupEquiv (n : ℕ) : claspBraidPureSubgroup n ≃* pureSubgroup n where
  toFun x := ⟨claspBraidGroupEquiv n x.1,
    (SetLike.ext_iff.mp (claspBraidPureSubgroup_eq_comap n) x.1).mp x.2⟩
  invFun p := ⟨(claspBraidGroupEquiv n).symm p.1,
    (SetLike.ext_iff.mp (claspBraidPureSubgroup_eq_comap n) _).mpr (by simp [p.2])⟩
  left_inv x := Subtype.ext ((claspBraidGroupEquiv n).symm_apply_apply x.1)
  right_inv p := Subtype.ext ((claspBraidGroupEquiv n).apply_symm_apply p.1)
  map_mul' x y := Subtype.ext (map_mul (claspBraidGroupEquiv n) x.1 y.1)

/-- Coercing `claspBraidPureSubgroupEquiv n x` to `BraidGroup n` applies `claspBraidGroupEquiv n`.
-/
@[simp, grind =] theorem coe_claspBraidPureSubgroupEquiv {n : ℕ} (x : claspBraidPureSubgroup n) :
    (claspBraidPureSubgroupEquiv n x : BraidGroup n) = claspBraidGroupEquiv n x.1 := (rfl)

/-- `(claspBraidPureSubgroupEquiv n).symm` maps `claspGen k` to `claspBraidClasp k`. -/
@[simp, grind =] theorem claspBraidPureSubgroupEquiv_symm_claspGen {n : ℕ} (k : Fin (n - 1)) :
    (claspBraidPureSubgroupEquiv n).symm ⟨claspGen k, claspGen_mem_pureSubgroup k⟩ =
      ⟨claspBraidClasp k, claspBraidClasp_mem_claspBraidPureSubgroup k⟩ :=
  Subtype.ext (claspBraidGroupEquiv_symm_claspGen k)

end ClaspBraidPresentation

end Papers.arxiv_2609_35340
