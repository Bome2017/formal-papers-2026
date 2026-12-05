module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Subbaiah Yerrapati, Rahul Dixit,
   Ajay Kumar Shukla, "Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral
   Groups", arXiv:2605.22127, https://arxiv.org/abs/2605.22127. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22127.Defs
public import PaperLib.GroupTheory.SpecificGroups.Dihedral

/-!
# Examples, Table 1 of `D₃` Automorphisms, Case-1 Errata, and Non-Vacuity Witnesses

This module formalizes the concrete examples, Section 2 Table 1, the
Case-1 errata disproofs and repairs for `σ₄` and `σ₅` in Table 1, the `ℤ₃` counterexample to
general equality `m_e = T(G)`, and intended-domain non-vacuity witnesses for `arXiv:2605.22127`,
using standard Lean axioms.

## Main declarations

* `d3AutE`, `d3AutSigma1`, `d3AutSigma2`, `d3AutSigma3`, `d3AutSigma4`, `d3AutSigma5`: the six
  automorphisms of `DihedralGroup 3` realized via `DihedralGroup.autOfAffine 3`.
* `d3Aut_exhaustive`, `d3Aut_pairwise_ne`, `natCard_mulAut_dihedralThree`: exhaustive
  classification, pairwise distinctness, and order `6` of `MulAut (DihedralGroup 3)`.
* `twistedInvolutionSet_d3AutE`, `twistedInvolutionSet_d3AutSigma1`,
  `twistedInvolutionSet_d3AutSigma2`, `twistedInvolutionSet_d3AutSigma3`,
  `twistedInvolutionSet_d3AutSigma4`, `twistedInvolutionSet_d3AutSigma5` and corresponding
  `twistedInvolutionCount_*`: exact twisted involution sets and counts for Table 1.
* `d3AutSigma4_table_entry_false`, `d3AutSigma5_table_entry_false`: disproofs of the swapped
  reflection entries in Table 1 (`main.tex:289-290`), paired with the corrected sets and counts.
* `irreducibleCharacter_degrees_dihedralThree`, `characterDegreeSum_dihedralThree`,
  `twistedInvolutionCount_le_characterDegreeSum_dihedralThree`: exact irreducible character
  degree counts (`2` of degree `1`, `1` of degree `2`), computation `T(D₃) = 4`, and verification
  of `m_σ ≤ T(D₃)` across all `σ : MulAut (DihedralGroup 3)`.
* `twistedInvolutionSet_one_zmod3`, `twistedInvolutionCount_one_zmod3`, `characterDegreeSum_zmod3`,
  `twistedInvolutionCount_one_ne_characterDegreeSum_zmod3`,
  `exists_finite_abelian_twistedInvolutionCount_one_lt_characterDegreeSum`: formalization of the
  `ℤ₃` example and strict inequality `m_e < T(G)` for finite abelian groups.
* `dihedralThree_witness`, `dihedralFour_witness`, `zmodThree_witness`: intended-domain
  non-vacuity witnesses.

## Source correspondence

* `main.tex` (Section 2):
  - Example & Table 1 (`\label{tab:aut_d3}`, lines 273-295): `d3AutE` through `d3AutSigma5`,
    `d3Aut_exhaustive`, `twistedInvolutionSet_d3Aut*`, `twistedInvolutionCount_d3Aut*`,
    `irreducibleCharacter_degrees_dihedralThree`, `characterDegreeSum_dihedralThree`,
    `twistedInvolutionCount_le_characterDegreeSum_dihedralThree`.
  - Remark (lines 321-323):
    `exists_finite_abelian_twistedInvolutionCount_one_lt_characterDegreeSum`.
  - Example `ℤ₃` (lines 323-325): `twistedInvolutionSet_one_zmod3`,
    `twistedInvolutionCount_one_zmod3`, `characterDegreeSum_zmod3`,
    `twistedInvolutionCount_one_ne_characterDegreeSum_zmod3`.

## Formalization Notes

* Table 1 (`\label{tab:aut_d3}`, `main.tex:289-290`) swaps the
  reflections appearing in `S_{σ₄}` and `S_{σ₅}`: for `σ₄` (`r ↦ r²`, `s ↦ sr = r²s`),
  `σ₄(rs) = r²(r²s) = rs = (rs)⁻¹` whereas `σ₄(r²s) = r(r²s) = s ≠ r²s`, so the corrected set is
  `{e, r, r², rs}` (`d3AutSigma4_table_entry_false`, `twistedInvolutionSet_d3AutSigma4`);
  symmetrically, for `σ₅` (`r ↦ r²`, `s ↦ sr² = rs`), `σ₅(r²s) = r(rs) = r²s` whereas
  `σ₅(rs) = r²(rs) = s ≠ rs`, so the corrected set is `{e, r, r², r²s}`
  (`d3AutSigma5_table_entry_false`, `twistedInvolutionSet_d3AutSigma5`). Both counts remain `4`,
  so the inequality `T(D₃) ≥ m_σ` is unaffected.
-/

public section

namespace Papers.arxiv_2605_22127

open TauCeti

/-! ### 1. Automorphisms of `DihedralGroup 3` (Table 1) -/

section DihedralThreeAuts

/-- The identity automorphism `e` of `DihedralGroup 3` (`r 1 ↦ r 1`, `sr 0 ↦ sr 0`). -/
def d3AutE : MulAut (DihedralGroup 3) :=
  DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 0, 1⟩

/-- The automorphism `σ₁` of `DihedralGroup 3` (`r 1 ↦ r 1`, `sr 0 ↦ r 1 * sr 0`). -/
def d3AutSigma1 : MulAut (DihedralGroup 3) :=
  DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 2, 1⟩

/-- The automorphism `σ₂` of `DihedralGroup 3` (`r 1 ↦ r 1`, `sr 0 ↦ r 2 * sr 0`). -/
def d3AutSigma2 : MulAut (DihedralGroup 3) :=
  DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 1, 1⟩

/-- The automorphism `σ₃` of `DihedralGroup 3` (`r 1 ↦ r 2`, `sr 0 ↦ sr 0`). -/
def d3AutSigma3 : MulAut (DihedralGroup 3) :=
  DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 0, -1⟩

/-- The automorphism `σ₄` of `DihedralGroup 3` (`r 1 ↦ r 2`, `sr 0 ↦ sr 0 * r 1`). -/
def d3AutSigma4 : MulAut (DihedralGroup 3) :=
  DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 1, -1⟩

/-- The automorphism `σ₅` of `DihedralGroup 3` (`r 1 ↦ r 2`, `sr 0 ↦ sr 0 * r 2`). -/
def d3AutSigma5 : MulAut (DihedralGroup 3) :=
  DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 2, -1⟩

/-- Unfolding equation for `d3AutE`. -/
theorem d3AutE_def :
    d3AutE = DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 0, 1⟩ := (rfl)

/-- Unfolding equation for `d3AutSigma1`. -/
theorem d3AutSigma1_def :
    d3AutSigma1 = DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 2, 1⟩ := (rfl)

/-- Unfolding equation for `d3AutSigma2`. -/
theorem d3AutSigma2_def :
    d3AutSigma2 = DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 1, 1⟩ := (rfl)

/-- Unfolding equation for `d3AutSigma3`. -/
theorem d3AutSigma3_def :
    d3AutSigma3 = DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 0, -1⟩ := (rfl)

/-- Unfolding equation for `d3AutSigma4`. -/
theorem d3AutSigma4_def :
    d3AutSigma4 = DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 1, -1⟩ := (rfl)

/-- Unfolding equation for `d3AutSigma5`. -/
theorem d3AutSigma5_def :
    d3AutSigma5 = DihedralGroup.autOfAffine 3 ⟨Multiplicative.ofAdd 2, -1⟩ := (rfl)

/-- `d3AutE` equals the identity automorphism `1`. -/
theorem d3AutE_eq_one : d3AutE = 1 := by
  ext x; rw [d3AutE_def]; rcases x with i | i <;> simp

/-- Evaluation of `d3AutE` on any element of `DihedralGroup 3`. -/
@[simp, grind =]
theorem d3AutE_apply (g : DihedralGroup 3) : d3AutE g = g := by
  rw [d3AutE_eq_one, MulAut.one_apply]

/-- Evaluation of `d3AutSigma1` on a rotation `r i`. -/
@[simp, grind =]
theorem d3AutSigma1_r (i : ZMod 3) :
    d3AutSigma1 (DihedralGroup.r i) = DihedralGroup.r i := by
  rw [d3AutSigma1_def, DihedralGroup.autOfAffine_r]; simp

/-- Evaluation of `d3AutSigma1` on a reflection `sr i`. -/
@[simp, grind =]
theorem d3AutSigma1_sr (i : ZMod 3) :
    d3AutSigma1 (DihedralGroup.sr i) = DihedralGroup.sr (i + 2) := by
  rw [d3AutSigma1_def, DihedralGroup.autOfAffine_sr]; simp

/-- Evaluation of `d3AutSigma2` on a rotation `r i`. -/
@[simp, grind =]
theorem d3AutSigma2_r (i : ZMod 3) :
    d3AutSigma2 (DihedralGroup.r i) = DihedralGroup.r i := by
  rw [d3AutSigma2_def, DihedralGroup.autOfAffine_r]; simp

/-- Evaluation of `d3AutSigma2` on a reflection `sr i`. -/
@[simp, grind =]
theorem d3AutSigma2_sr (i : ZMod 3) :
    d3AutSigma2 (DihedralGroup.sr i) = DihedralGroup.sr (i + 1) := by
  rw [d3AutSigma2_def, DihedralGroup.autOfAffine_sr]; simp

/-- Evaluation of `d3AutSigma3` on a rotation `r i`. -/
@[simp, grind =]
theorem d3AutSigma3_r (i : ZMod 3) :
    d3AutSigma3 (DihedralGroup.r i) = DihedralGroup.r (2 * i) := by
  rw [d3AutSigma3_def, DihedralGroup.autOfAffine_r]
  change DihedralGroup.r ((-1 : ZMod 3) * i) = DihedralGroup.r (2 * i); rfl

/-- Evaluation of `d3AutSigma3` on a reflection `sr i`. -/
@[simp, grind =]
theorem d3AutSigma3_sr (i : ZMod 3) :
    d3AutSigma3 (DihedralGroup.sr i) = DihedralGroup.sr (2 * i) := by
  rw [d3AutSigma3_def, DihedralGroup.autOfAffine_sr]
  change DihedralGroup.sr ((-1 : ZMod 3) * i + 0) = DihedralGroup.sr (2 * i)
  rw [add_zero]; rfl

/-- Evaluation of `d3AutSigma4` on a rotation `r i`. -/
@[simp, grind =]
theorem d3AutSigma4_r (i : ZMod 3) :
    d3AutSigma4 (DihedralGroup.r i) = DihedralGroup.r (2 * i) := by
  rw [d3AutSigma4_def, DihedralGroup.autOfAffine_r]
  change DihedralGroup.r ((-1 : ZMod 3) * i) = DihedralGroup.r (2 * i); rfl

/-- Evaluation of `d3AutSigma4` on a reflection `sr i`. -/
@[simp, grind =]
theorem d3AutSigma4_sr (i : ZMod 3) :
    d3AutSigma4 (DihedralGroup.sr i) = DihedralGroup.sr (2 * i + 1) := by
  rw [d3AutSigma4_def, DihedralGroup.autOfAffine_sr]
  change DihedralGroup.sr ((-1 : ZMod 3) * i + 1) = DihedralGroup.sr (2 * i + 1); rfl

/-- Evaluation of `d3AutSigma5` on a rotation `r i`. -/
@[simp, grind =]
theorem d3AutSigma5_r (i : ZMod 3) :
    d3AutSigma5 (DihedralGroup.r i) = DihedralGroup.r (2 * i) := by
  rw [d3AutSigma5_def, DihedralGroup.autOfAffine_r]
  change DihedralGroup.r ((-1 : ZMod 3) * i) = DihedralGroup.r (2 * i); rfl

/-- Evaluation of `d3AutSigma5` on a reflection `sr i`. -/
@[simp, grind =]
theorem d3AutSigma5_sr (i : ZMod 3) :
    d3AutSigma5 (DihedralGroup.sr i) = DihedralGroup.sr (2 * i + 2) := by
  rw [d3AutSigma5_def, DihedralGroup.autOfAffine_sr]
  change DihedralGroup.sr ((-1 : ZMod 3) * i + 2) = DihedralGroup.sr (2 * i + 2); rfl

/-- Generator image `d3AutE (r 1) = r 1` in Table 1. -/
theorem d3AutE_r_one : d3AutE (DihedralGroup.r 1) = DihedralGroup.r 1 := by simp

/-- Generator image `d3AutE (sr 0) = sr 0` in Table 1. -/
theorem d3AutE_sr_zero : d3AutE (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by simp

/-- Generator image `d3AutSigma1 (r 1) = r 1` in Table 1. -/
theorem d3AutSigma1_r_one : d3AutSigma1 (DihedralGroup.r 1) = DihedralGroup.r 1 := by simp

/-- Generator image `d3AutSigma1 (sr 0) = r 1 * sr 0` in Table 1. -/
theorem d3AutSigma1_sr_zero :
    d3AutSigma1 (DihedralGroup.sr 0) = DihedralGroup.r 1 * DihedralGroup.sr 0 := by
  simp only [d3AutSigma1_sr, zero_add, DihedralGroup.r_mul_sr, zero_sub, DihedralGroup.sr.injEq]
  decide

/-- Generator image `d3AutSigma2 (r 1) = r 1` in Table 1. -/
theorem d3AutSigma2_r_one : d3AutSigma2 (DihedralGroup.r 1) = DihedralGroup.r 1 := by simp

/-- Generator image `d3AutSigma2 (sr 0) = r 2 * sr 0` in Table 1. -/
theorem d3AutSigma2_sr_zero :
    d3AutSigma2 (DihedralGroup.sr 0) = DihedralGroup.r 2 * DihedralGroup.sr 0 := by
  simp only [d3AutSigma2_sr, zero_add, DihedralGroup.r_mul_sr, zero_sub, DihedralGroup.sr.injEq]
  decide

/-- Generator image `d3AutSigma3 (r 1) = r 2` in Table 1. -/
theorem d3AutSigma3_r_one : d3AutSigma3 (DihedralGroup.r 1) = DihedralGroup.r 2 := by simp

/-- Generator image `d3AutSigma3 (sr 0) = sr 0` in Table 1. -/
theorem d3AutSigma3_sr_zero : d3AutSigma3 (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by simp

/-- Generator image `d3AutSigma4 (r 1) = r 2` in Table 1. -/
theorem d3AutSigma4_r_one : d3AutSigma4 (DihedralGroup.r 1) = DihedralGroup.r 2 := by simp

/-- Generator image `d3AutSigma4 (sr 0) = sr 0 * r 1` in Table 1. -/
theorem d3AutSigma4_sr_zero :
    d3AutSigma4 (DihedralGroup.sr 0) = DihedralGroup.sr 0 * DihedralGroup.r 1 := by
  simp [DihedralGroup.sr_mul_r]

/-- Generator image `d3AutSigma5 (r 1) = r 2` in Table 1. -/
theorem d3AutSigma5_r_one : d3AutSigma5 (DihedralGroup.r 1) = DihedralGroup.r 2 := by simp

/-- Generator image `d3AutSigma5 (sr 0) = sr 0 * r 2` in Table 1. -/
theorem d3AutSigma5_sr_zero :
    d3AutSigma5 (DihedralGroup.sr 0) = DihedralGroup.sr 0 * DihedralGroup.r 2 := by
  simp [DihedralGroup.sr_mul_r]

private lemma zmod3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma mulZMod3_cases (b : Multiplicative (ZMod 3)) :
    b = Multiplicative.ofAdd 0 ∨ b = Multiplicative.ofAdd 1 ∨ b = Multiplicative.ofAdd 2 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Every automorphism of `DihedralGroup 3` is one of `d3AutE, d3AutSigma1, ..., d3AutSigma5`. -/
theorem d3Aut_exhaustive (σ : MulAut (DihedralGroup 3)) :
    σ = d3AutE ∨ σ = d3AutSigma1 ∨ σ = d3AutSigma2 ∨
      σ = d3AutSigma3 ∨ σ = d3AutSigma4 ∨ σ = d3AutSigma5 := by
  obtain ⟨⟨b, u⟩, rfl⟩ := (DihedralGroup.affineToMulAut_bijective (n := 3) (by decide)
    (by decide)).2 σ
  rw [DihedralGroup.affineToMulAut_apply]
  have hu : u = 1 ∨ u = (-1 : (ZMod 3)ˣ) := by
    have hval := zmod3_cases (u : ZMod 3)
    rcases hval with hu0 | hu1 | hu2
    · exact absurd hu0 u.ne_zero
    · exact Or.inl (Units.ext hu1)
    · exact Or.inr (Units.ext (hu2.trans (by decide)))
  rcases hu with rfl | rfl <;> rcases mulZMod3_cases b with rfl | rfl | rfl
  · exact Or.inl d3AutE_def.symm
  · exact Or.inr (Or.inr (Or.inl d3AutSigma2_def.symm))
  · exact Or.inr (Or.inl d3AutSigma1_def.symm)
  · exact Or.inr (Or.inr (Or.inr (Or.inl d3AutSigma3_def.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d3AutSigma4_def.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d3AutSigma5_def.symm))))

/-- The six automorphisms `d3AutE, d3AutSigma1, ..., d3AutSigma5` are pairwise distinct. -/
theorem d3Aut_pairwise_ne :
    [d3AutE, d3AutSigma1, d3AutSigma2, d3AutSigma3, d3AutSigma4, d3AutSigma5].Pairwise
      (· ≠ ·) := by
  have hinj : Function.Injective (DihedralGroup.autOfAffine 3) := fun x y h ↦
    DihedralGroup.affineToMulAut_injective 3 (by simpa [DihedralGroup.affineToMulAut_apply] using h)
  rw [d3AutE_def, d3AutSigma1_def, d3AutSigma2_def, d3AutSigma3_def, d3AutSigma4_def,
    d3AutSigma5_def]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true, ne_eq, hinj.eq_iff,
    SemidirectProduct.ext_iff, Equiv.apply_eq_iff_eq, Units.ext_iff, Units.val_one,
    Units.val_neg]
  decide

/-- The automorphism group of `DihedralGroup 3` has cardinality `6`. -/
theorem natCard_mulAut_dihedralThree : Nat.card (MulAut (DihedralGroup 3)) = 6 := by
  rw [DihedralGroup.natCard_mulAut (by decide)]; decide

end DihedralThreeAuts

/-! ### 2. Twisted Involutions of `DihedralGroup 3` and Table 1 Errata -/

section DihedralThreeInvolutions

private lemma r_one_mul_sr_zero :
    (DihedralGroup.r 1 * DihedralGroup.sr 0 : DihedralGroup 3) = DihedralGroup.sr 2 := by
  rw [DihedralGroup.r_mul_sr]; decide

private lemma r_two_mul_sr_zero :
    (DihedralGroup.r 2 * DihedralGroup.sr 0 : DihedralGroup 3) = DihedralGroup.sr 1 := by
  rw [DihedralGroup.r_mul_sr]; decide

private lemma natCard_finset_coe {α : Type*} (s : Finset α) :
    Nat.card (s : Set α) = s.card :=
  (Nat.card_eq_fintype_card).trans (Fintype.card_coe s)

/-- Exact twisted involution set for `d3AutE` (`S_e = {s, rs, r²s, e}`). -/
theorem twistedInvolutionSet_d3AutE :
    twistedInvolutionSet d3AutE =
      {DihedralGroup.sr 0, DihedralGroup.r 1 * DihedralGroup.sr 0,
        DihedralGroup.r 2 * DihedralGroup.sr 0, 1} := by
  ext g
  rw [mem_twistedInvolutionSet_iff, d3AutE_apply, r_one_mul_sr_zero, r_two_mul_sr_zero]
  rcases g with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [DihedralGroup.inv_r, DihedralGroup.inv_sr, Set.mem_insert_iff,
      Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq, DihedralGroup.sr.injEq,
      reduceCtorEq] <;>
    decide

/-- Number of twisted involutions for `d3AutE`: `m_e = 4`. -/
theorem twistedInvolutionCount_d3AutE : twistedInvolutionCount d3AutE = 4 := by
  rw [twistedInvolutionCount_eq_card_set, twistedInvolutionSet_d3AutE, ← Finset.coe_singleton,
    ← Finset.coe_insert, ← Finset.coe_insert, ← Finset.coe_insert, natCard_finset_coe]
  decide

/-- Exact twisted involution set for `d3AutSigma1` (`S_{σ₁} = {e}`). -/
theorem twistedInvolutionSet_d3AutSigma1 :
    twistedInvolutionSet d3AutSigma1 = {1} := by
  ext g
  rw [mem_twistedInvolutionSet_iff]
  rcases g with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [d3AutSigma1_r, d3AutSigma1_sr, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq, DihedralGroup.sr.injEq,
      reduceCtorEq, zero_add] <;>
    decide

/-- Number of twisted involutions for `d3AutSigma1`: `m_{σ₁} = 1`. -/
theorem twistedInvolutionCount_d3AutSigma1 : twistedInvolutionCount d3AutSigma1 = 1 := by
  rw [twistedInvolutionCount_eq_card_set, twistedInvolutionSet_d3AutSigma1, ← Finset.coe_singleton,
    natCard_finset_coe, Finset.card_singleton]

/-- Exact twisted involution set for `d3AutSigma2` (`S_{σ₂} = {e}`). -/
theorem twistedInvolutionSet_d3AutSigma2 :
    twistedInvolutionSet d3AutSigma2 = {1} := by
  ext g
  rw [mem_twistedInvolutionSet_iff]
  rcases g with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [d3AutSigma2_r, d3AutSigma2_sr, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq, DihedralGroup.sr.injEq,
      reduceCtorEq, zero_add] <;>
    decide

/-- Number of twisted involutions for `d3AutSigma2`: `m_{σ₂} = 1`. -/
theorem twistedInvolutionCount_d3AutSigma2 : twistedInvolutionCount d3AutSigma2 = 1 := by
  rw [twistedInvolutionCount_eq_card_set, twistedInvolutionSet_d3AutSigma2, ← Finset.coe_singleton,
    natCard_finset_coe, Finset.card_singleton]

/-- Exact twisted involution set for `d3AutSigma3` (`S_{σ₃} = {e, r, r², s}`). -/
theorem twistedInvolutionSet_d3AutSigma3 :
    twistedInvolutionSet d3AutSigma3 =
      {1, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.sr 0} := by
  ext g
  rw [mem_twistedInvolutionSet_iff]
  rcases g with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [d3AutSigma3_r, d3AutSigma3_sr, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq,
      DihedralGroup.sr.injEq, reduceCtorEq] <;>
    decide

/-- Number of twisted involutions for `d3AutSigma3`: `m_{σ₃} = 4`. -/
theorem twistedInvolutionCount_d3AutSigma3 : twistedInvolutionCount d3AutSigma3 = 4 := by
  rw [twistedInvolutionCount_eq_card_set, twistedInvolutionSet_d3AutSigma3, ← Finset.coe_singleton,
    ← Finset.coe_insert, ← Finset.coe_insert, ← Finset.coe_insert, natCard_finset_coe]
  decide

/-- Explicit Case-1 witness for Table 1 row `σ₄`: `rs` is a `σ₄`-twisted involution. -/
theorem r_one_mul_sr_zero_mem_twistedInvolutionSet_d3AutSigma4 :
    DihedralGroup.r 1 * DihedralGroup.sr 0 ∈ twistedInvolutionSet d3AutSigma4 := by
  rw [mem_twistedInvolutionSet_iff, r_one_mul_sr_zero, d3AutSigma4_sr, DihedralGroup.inv_sr]
  decide

/-- Explicit Case-1 witness for Table 1 row `σ₄`: `r²s` is not a `σ₄`-twisted involution. -/
theorem r_two_mul_sr_zero_notMem_twistedInvolutionSet_d3AutSigma4 :
    DihedralGroup.r 2 * DihedralGroup.sr 0 ∉ twistedInvolutionSet d3AutSigma4 := by
  rw [mem_twistedInvolutionSet_iff, r_two_mul_sr_zero, d3AutSigma4_sr, DihedralGroup.inv_sr]
  decide

/-- Disproof of the published Table 1 entry for `S_{σ₄}` (`main.tex:289`):
`S_{σ₄} ≠ {e, r, r², r²s}`. -/
theorem d3AutSigma4_table_entry_false :
    twistedInvolutionSet d3AutSigma4 ≠
      {1, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 2 * DihedralGroup.sr 0} := by
  intro heq
  have hmem : DihedralGroup.r 1 * DihedralGroup.sr 0 ∈
      ({1, DihedralGroup.r 1, DihedralGroup.r 2,
        DihedralGroup.r 2 * DihedralGroup.sr 0} : Set (DihedralGroup 3)) :=
    heq ▸ r_one_mul_sr_zero_mem_twistedInvolutionSet_d3AutSigma4
  rw [r_one_mul_sr_zero, r_two_mul_sr_zero] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.one_def] at hmem
  rcases hmem with h | h | h | h <;> cases h

/-- Corrected twisted involution set for `d3AutSigma4`: `S_{σ₄} = {e, r, r², rs}`. -/
theorem twistedInvolutionSet_d3AutSigma4 :
    twistedInvolutionSet d3AutSigma4 =
      {1, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 1 * DihedralGroup.sr 0} := by
  ext g
  rw [mem_twistedInvolutionSet_iff, r_one_mul_sr_zero]
  rcases g with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [d3AutSigma4_r, d3AutSigma4_sr, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq,
      DihedralGroup.sr.injEq, reduceCtorEq] <;>
    decide

/-- Corrected number of twisted involutions for `d3AutSigma4`: `m_{σ₄} = 4`. -/
theorem twistedInvolutionCount_d3AutSigma4 : twistedInvolutionCount d3AutSigma4 = 4 := by
  rw [twistedInvolutionCount_eq_card_set, twistedInvolutionSet_d3AutSigma4, ← Finset.coe_singleton,
    ← Finset.coe_insert, ← Finset.coe_insert, ← Finset.coe_insert, natCard_finset_coe]
  decide

/-- Explicit Case-1 witness for Table 1 row `σ₅`: `r²s` is a `σ₅`-twisted involution. -/
theorem r_two_mul_sr_zero_mem_twistedInvolutionSet_d3AutSigma5 :
    DihedralGroup.r 2 * DihedralGroup.sr 0 ∈ twistedInvolutionSet d3AutSigma5 := by
  rw [mem_twistedInvolutionSet_iff, r_two_mul_sr_zero, d3AutSigma5_sr, DihedralGroup.inv_sr]
  decide

/-- Explicit Case-1 witness for Table 1 row `σ₅`: `rs` is not a `σ₅`-twisted involution. -/
theorem r_one_mul_sr_zero_notMem_twistedInvolutionSet_d3AutSigma5 :
    DihedralGroup.r 1 * DihedralGroup.sr 0 ∉ twistedInvolutionSet d3AutSigma5 := by
  rw [mem_twistedInvolutionSet_iff, r_one_mul_sr_zero, d3AutSigma5_sr, DihedralGroup.inv_sr]
  decide

/-- Disproof of the published Table 1 entry for `S_{σ₅}` (`main.tex:290`):
`S_{σ₅} ≠ {e, r, r², rs}`. -/
theorem d3AutSigma5_table_entry_false :
    twistedInvolutionSet d3AutSigma5 ≠
      {1, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 1 * DihedralGroup.sr 0} := by
  intro heq
  have hmem : DihedralGroup.r 2 * DihedralGroup.sr 0 ∈
      ({1, DihedralGroup.r 1, DihedralGroup.r 2,
        DihedralGroup.r 1 * DihedralGroup.sr 0} : Set (DihedralGroup 3)) :=
    heq ▸ r_two_mul_sr_zero_mem_twistedInvolutionSet_d3AutSigma5
  rw [r_one_mul_sr_zero, r_two_mul_sr_zero] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.one_def] at hmem
  rcases hmem with h | h | h | h <;> cases h

/-- Corrected twisted involution set for `d3AutSigma5`: `S_{σ₅} = {e, r, r², r²s}`. -/
theorem twistedInvolutionSet_d3AutSigma5 :
    twistedInvolutionSet d3AutSigma5 =
      {1, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 2 * DihedralGroup.sr 0} := by
  ext g
  rw [mem_twistedInvolutionSet_iff, r_two_mul_sr_zero]
  rcases g with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [d3AutSigma5_r, d3AutSigma5_sr, DihedralGroup.inv_r, DihedralGroup.inv_sr,
      Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq,
      DihedralGroup.sr.injEq, reduceCtorEq] <;>
    decide

/-- Corrected number of twisted involutions for `d3AutSigma5`: `m_{σ₅} = 4`. -/
theorem twistedInvolutionCount_d3AutSigma5 : twistedInvolutionCount d3AutSigma5 = 4 := by
  rw [twistedInvolutionCount_eq_card_set, twistedInvolutionSet_d3AutSigma5, ← Finset.coe_singleton,
    ← Finset.coe_insert, ← Finset.coe_insert, ← Finset.coe_insert, natCard_finset_coe]
  decide

end DihedralThreeInvolutions

/-! ### 3. Character Degree Sum `T(D₃) = 4` and Exhaustive Verification -/

section DihedralThreeCharacters

/-- `DihedralGroup 3` has `3` conjugacy classes, two degree-`1` irreducible characters, and one
degree-`2` irreducible character (`main.tex:294`). -/
theorem irreducibleCharacter_degrees_dihedralThree :
    (TauCeti.linearDegreeRows ℂ (DihedralGroup 3)).card = 2 ∧
    (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup 3))) ↦
      TauCeti.characterDegree ℂ i = 2).card = 1 ∧
    Nat.card {f : TauCeti.irreducibleCharacters ℂ (DihedralGroup 3) // f.1 1 = 1} = 2 ∧
    Nat.card {f : TauCeti.irreducibleCharacters ℂ (DihedralGroup 3) // f.1 1 = 2} = 1 := by
  have hconj : Nat.card (ConjClasses (DihedralGroup 3)) = 3 := by
    simpa using DihedralGroup.card_conjClasses_odd (n := 3) (by decide)
  have huniv :
      (Finset.univ : Finset (Fin (Nat.card (ConjClasses (DihedralGroup 3))))).card = 3 := by
    rw [Finset.card_univ, Fintype.card_fin, hconj]
  have hlin : (TauCeti.linearDegreeRows ℂ (DihedralGroup 3)).card = 2 := by
    rw [TauCeti.card_linearDegreeRows_eq_index_commutator,
      DihedralGroup.index_commutator_of_odd (by decide)]
  have hsdiff_card :
      (Finset.univ \ TauCeti.linearDegreeRows ℂ (DihedralGroup 3)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv, hlin]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hsdiff_card
  have hother : ∀ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      i ≠ j → TauCeti.characterDegree ℂ i = 1 := by
    intro i hij
    have hmem : i ∈ TauCeti.linearDegreeRows ℂ (DihedralGroup 3) := by
      by_contra hnot
      have hs : i ∈ Finset.univ \ TauCeti.linearDegreeRows ℂ (DihedralGroup 3) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hj, Finset.mem_singleton] at hs
      exact hij hs
    exact TauCeti.mem_linearDegreeRows_iff.mp hmem
  have hsum_sq : ∑ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      TauCeti.characterDegree ℂ i ^ 2 = 6 :=
    (TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := DihedralGroup 3)).trans
      DihedralGroup.nat_card
  have hsplit_sq :=
    Finset.add_sum_erase Finset.univ (fun i ↦ TauCeti.characterDegree ℂ i ^ 2)
      (Finset.mem_univ j)
  have herase_card : (Finset.univ.erase j).card = 2 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ j); omega
  have herase_sq : ∑ i ∈ Finset.univ.erase j, TauCeti.characterDegree ℂ i ^ 2 = 2 := by
    calc ∑ i ∈ Finset.univ.erase j, TauCeti.characterDegree ℂ i ^ 2
        = ∑ _ ∈ Finset.univ.erase j, 1 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hother i (Finset.mem_erase.mp hi).1]; norm_num
      _ = 2 := by simp [herase_card]
  rw [hsum_sq, herase_sq] at hsplit_sq
  have hj_deg : TauCeti.characterDegree ℂ j = 2 := by nlinarith
  have hfilt2 : (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup 3))) ↦
      TauCeti.characterDegree ℂ i = 2) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hi2 ↦ ?_, fun hij ↦ hij ▸ hj_deg⟩
    by_contra hij
    have := hother i hij
    omega
  have htwo : (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup 3))) ↦
      TauCeti.characterDegree ℂ i = 2).card = 1 := by
    rw [hfilt2, Finset.card_singleton]
  have hcard_deg (d : ℕ) :
      Nat.card {f : TauCeti.irreducibleCharacters ℂ (DihedralGroup 3) // f.1 1 = (d : ℂ)} =
        (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup 3))) ↦
          TauCeti.characterDegree ℂ i = d).card := by
    let S := Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup 3))) ↦
      TauCeti.characterDegree ℂ i = d
    rw [← Nat.card_eq_finsetCard S]
    refine (Nat.card_congr ?_).symm
    refine Equiv.ofBijective
      (fun i : S ↦ ⟨TauCeti.finEquivIrreducibleCharacters ℂ (DihedralGroup 3) i.1, ?_⟩) ⟨?_, ?_⟩
    · rw [TauCeti.coe_finEquivIrreducibleCharacters_apply, TauCeti.irreducibleCharacter_one]
      exact congrArg Nat.cast (Finset.mem_filter.mp i.2).2
    · intro i k hik
      exact Subtype.ext ((TauCeti.finEquivIrreducibleCharacters ℂ (DihedralGroup 3)).injective
        (congrArg Subtype.val hik))
    · rintro ⟨f, hf⟩
      obtain ⟨i, hi⟩ := (TauCeti.finEquivIrreducibleCharacters ℂ (DihedralGroup 3)).surjective f
      have hd : TauCeti.characterDegree ℂ i = d := by
        apply Nat.cast_injective (R := ℂ)
        rw [← TauCeti.irreducibleCharacter_one ℂ i,
          ← TauCeti.coe_finEquivIrreducibleCharacters_apply, hi]
        exact hf
      exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩⟩, Subtype.ext hi⟩
  have hc1 := hcard_deg 1
  have hc2 := hcard_deg 2
  rw [Nat.cast_one] at hc1
  rw [Nat.cast_ofNat] at hc2
  have hfilt1 : (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses (DihedralGroup 3))) ↦
      TauCeti.characterDegree ℂ i = 1) = TauCeti.linearDegreeRows ℂ (DihedralGroup 3) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_linearDegreeRows_iff]
  rw [hfilt1, hlin] at hc1
  rw [htwo] at hc2
  exact ⟨hlin, htwo, hc1, hc2⟩

/-- `DihedralGroup 3` has `3` conjugacy classes, two degree-`1` irreducible characters, one
degree-`2` irreducible character, and character degree sum `T(D₃) = 4`. -/
theorem characterDegreeSum_dihedralThree :
    characterDegreeSum (DihedralGroup 3) = 4 := by
  let _ : Invertible (Nat.card (DihedralGroup 3) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [characterDegreeSum_eq_sum]
  have hconj : Nat.card (ConjClasses (DihedralGroup 3)) = 3 := by
    simpa using DihedralGroup.card_conjClasses_odd (n := 3) (by decide)
  have huniv :
      (Finset.univ : Finset (Fin (Nat.card (ConjClasses (DihedralGroup 3))))).card = 3 := by
    rw [Finset.card_univ, Fintype.card_fin, hconj]
  have hlin : (TauCeti.linearDegreeRows ℂ (DihedralGroup 3)).card = 2 := by
    rw [TauCeti.card_linearDegreeRows_eq_index_commutator,
      DihedralGroup.index_commutator_of_odd (by decide)]
  have hsdiff_card :
      (Finset.univ \ TauCeti.linearDegreeRows ℂ (DihedralGroup 3)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv, hlin]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hsdiff_card
  have hother : ∀ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      i ≠ j → TauCeti.characterDegree ℂ i = 1 := by
    intro i hij
    have hmem : i ∈ TauCeti.linearDegreeRows ℂ (DihedralGroup 3) := by
      by_contra hnot
      have hs : i ∈ Finset.univ \ TauCeti.linearDegreeRows ℂ (DihedralGroup 3) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hj, Finset.mem_singleton] at hs
      exact hij hs
    exact TauCeti.mem_linearDegreeRows_iff.mp hmem
  have hsum_sq : ∑ i : Fin (Nat.card (ConjClasses (DihedralGroup 3))),
      TauCeti.characterDegree ℂ i ^ 2 = 6 :=
    (TauCeti.sum_characterDegree_sq_eq_card (k := ℂ) (G := DihedralGroup 3)).trans
      DihedralGroup.nat_card
  have hsplit_sq :=
    Finset.add_sum_erase Finset.univ (fun i ↦ TauCeti.characterDegree ℂ i ^ 2)
      (Finset.mem_univ j)
  have herase_card : (Finset.univ.erase j).card = 2 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ j); omega
  have herase_sq : ∑ i ∈ Finset.univ.erase j, TauCeti.characterDegree ℂ i ^ 2 = 2 := by
    calc ∑ i ∈ Finset.univ.erase j, TauCeti.characterDegree ℂ i ^ 2
        = ∑ _ ∈ Finset.univ.erase j, 1 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hother i (Finset.mem_erase.mp hi).1]; norm_num
      _ = 2 := by simp [herase_card]
  rw [hsum_sq, herase_sq] at hsplit_sq
  have hj_deg : TauCeti.characterDegree ℂ j = 2 := by nlinarith
  have hsplit :=
    Finset.add_sum_erase Finset.univ (fun i ↦ TauCeti.characterDegree ℂ i)
      (Finset.mem_univ j)
  have herase_sum : ∑ i ∈ Finset.univ.erase j, TauCeti.characterDegree ℂ i = 2 := by
    calc ∑ i ∈ Finset.univ.erase j, TauCeti.characterDegree ℂ i
        = ∑ _ ∈ Finset.univ.erase j, 1 :=
          Finset.sum_congr rfl fun i hi ↦ hother i (Finset.mem_erase.mp hi).1
      _ = 2 := by simp [herase_card]
  rw [← hsplit, hj_deg, herase_sum]

/-- Every automorphism `σ` of `DihedralGroup 3` satisfies `m_σ ≤ T(D₃)`. -/
theorem twistedInvolutionCount_le_characterDegreeSum_dihedralThree
    (σ : MulAut (DihedralGroup 3)) :
    twistedInvolutionCount σ ≤ characterDegreeSum (DihedralGroup 3) := by
  rw [characterDegreeSum_dihedralThree]
  rcases d3Aut_exhaustive σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [twistedInvolutionCount_d3AutE]
  · rw [twistedInvolutionCount_d3AutSigma1]; decide
  · rw [twistedInvolutionCount_d3AutSigma2]; decide
  · rw [twistedInvolutionCount_d3AutSigma3]
  · rw [twistedInvolutionCount_d3AutSigma4]
  · rw [twistedInvolutionCount_d3AutSigma5]

end DihedralThreeCharacters

/-! ### 4. Example `ℤ₃` and Failure of `m_e = T(G)` -/

section ZModThreeExample

/-- In `Multiplicative (ZMod 3)`, the only involution of the identity automorphism is `1`. -/
theorem twistedInvolutionSet_one_zmod3 :
    twistedInvolutionSet (1 : MulAut (Multiplicative (ZMod 3))) = {1} := by
  ext g
  rw [mem_twistedInvolutionSet_iff, MulAut.one_apply]
  fin_cases g <;> decide

/-- For `Multiplicative (ZMod 3)`, `m_e = 1`. -/
theorem twistedInvolutionCount_one_zmod3 :
    twistedInvolutionCount (1 : MulAut (Multiplicative (ZMod 3))) = 1 := by
  rw [twistedInvolutionCount_eq_card_set, twistedInvolutionSet_one_zmod3, ← Finset.coe_singleton,
    natCard_finset_coe, Finset.card_singleton]

/-- For `Multiplicative (ZMod 3)`, `T(ℤ₃) = 3`. -/
theorem characterDegreeSum_zmod3 :
    characterDegreeSum (Multiplicative (ZMod 3)) = 3 := by
  rw [characterDegreeSum_eq_card_of_abelian, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For `Multiplicative (ZMod 3)`, `m_e ≠ T(ℤ₃)`. -/
theorem twistedInvolutionCount_one_ne_characterDegreeSum_zmod3 :
    twistedInvolutionCount (1 : MulAut (Multiplicative (ZMod 3))) ≠
      characterDegreeSum (Multiplicative (ZMod 3)) := by
  rw [twistedInvolutionCount_one_zmod3, characterDegreeSum_zmod3]
  decide

/-- Existential witness for the Remark (`main.tex:322-323`): there exists a finite abelian group
`G` with `m_e < T(G)`. -/
theorem exists_finite_abelian_twistedInvolutionCount_one_lt_characterDegreeSum :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : IsMulCommutative G),
      twistedInvolutionCount (1 : MulAut G) < characterDegreeSum G := by
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, inferInstance, ?_⟩
  rw [twistedInvolutionCount_one_zmod3, characterDegreeSum_zmod3]
  decide

end ZModThreeExample

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for odd prime dihedral groups (`p = 3`, `|D₃| = 2 * 3`, non-abelian). -/
theorem dihedralThree_witness :
    Nontrivial (DihedralGroup 3) ∧
      ¬ IsMulCommutative (DihedralGroup 3) ∧
      Nat.card (DihedralGroup 3) = 2 * 3 :=
  ⟨inferInstance, DihedralGroup.not_commutative (by decide) (by decide), DihedralGroup.nat_card⟩

/-- Non-vacuity witness for even-parameter dihedral groups (`l = 4`, `|D₄| = 2 * 4`,
non-abelian). -/
theorem dihedralFour_witness :
    Nontrivial (DihedralGroup 4) ∧
      ¬ IsMulCommutative (DihedralGroup 4) ∧
      Even 4 ∧
      Nat.card (DihedralGroup 4) = 2 * 4 :=
  ⟨inferInstance, DihedralGroup.not_commutative (by decide) (by decide), ⟨2, rfl⟩,
    DihedralGroup.nat_card⟩

/-- Non-vacuity witness for prime-order abelian groups (`p = 3`, `|ℤ₃| = 3`). -/
theorem zmodThree_witness :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      IsMulCommutative (Multiplicative (ZMod 3)) ∧
      Nat.Prime 3 ∧
      Nat.card (Multiplicative (ZMod 3)) = 3 :=
  ⟨inferInstance, inferInstance, by decide,
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_22127
