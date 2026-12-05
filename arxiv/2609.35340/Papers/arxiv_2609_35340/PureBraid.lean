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

public import PaperLib.GroupTheory.Braid.ArtinFaithfulness

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Pure Braid Generators, Conjugation Identities, and Artin Relations

Formalizes Section 1 and element-level mixed/cyclic pure-braid relations of
Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and bonded braids*
(`arXiv:2609.35340v1`), on `TauCeti.BraidGroup n`, `TauCeti.BraidGroup.pureSubgroup n`, and
`Equiv.Perm (Fin n)` (`0`-indexed strands `Fin n`, crossings `Fin (n - 1)`):
1. Short exact sequence `1 → P_n ↪ B_n ↠ S_n → 1`, quotient isomorphisms
   `braidQuotPureEquivPerm` and `symmQuotBraidEquivPerm`, and normal generation of `pureSubgroup n`
   by elementary squares.
2. Right, left, and intermediate pure braid generators (`rightPureGen`, `leftPureGen`,
   `midPureGen`), square-conjugation identities, equivalences, strand-reversal automorphisms
   (`pureStrandRevAut`, `pureRevInvAut`), generation of `pureSubgroup n`, and underpass words.
3. Artin's four conjugation relations (`rightPureGen_artin1`–`4`), `IsIPure`, the general signed
   conjugation formula (`ε = ±1`), and element-level `P₁–P₄` and `M₁–M₆` relations.

## Main declarations

- `StrandPair`, `braidQuotPureEquivPerm`, `symmQuotBraidEquivPerm`,
  `pureSubgroup_eq_normalClosure_sigma_sq`, `pureSubgroup_eq_normalClosure_sigma_zero_sq`.
- `rightPureGen`, `rightPureSubgen`, `leftPureGen`, `midPureGen`, `rightPureGen_eq_leftPureGen`,
  `midPureGen_eq_rightPureGen`, `pureSubgroup_eq_closure_rightPureGen`, `pureRevInvAut`.
- `rightPureGen_conj_sigma_m1`..`m6`, `rightPureGen_artin1`..`4`, `rightPureGen_p1`..`p4`,
  `rightPureGen_slide_conj`, `symPureGen`, `IsIPure`, `rightPureGen_conj_rightPureGen_eq_formula`,
  `rightPureGen_conj_rightPureGen_isIPure`.

## Source correspondence (`newmain.tex`)

- `\label{Snpres}`, `\label{ses}`: `pureSubgroup_subtype_injective`, `permHom_surjective_braid`,
  `pureSubgroup_eq_ker`, `pureSubgroup_range_subtype_eq_ker`, `braidQuotPureEquivPerm`,
  `symmQuotBraidEquivPerm`, `pureSubgroup_eq_normalClosure_sigma_sq`,
  `pureSubgroup_eq_normalClosure_sigma_zero_sq`.
- `\label{AG}`, `\label{Eqgen}`: `rightPureGen`,
  `rightPureSubgen`, `leftPureGen`, `midPureGen`, `sigma_mul_sigma_succ_sq_mul_sigma_inv`,
  `sigma_mul_sigma_succ_inv_sq_mul_sigma_inv`, `sigma_inv_mul_sigma_succ_sq_mul_sigma`,
  `sigma_inv_mul_sigma_succ_inv_sq_mul_sigma`, `rightPureGen_eq_leftPureGen`,
  `midPureGen_eq_rightPureGen`.
- `\label{thm:Ar}`, `\label{redBn}`: `strandRev_pureBraidGen`,
  `strandRev_rightPureGen`, `strandRevInv_rightPureGen`, `pureSubgroup_eq_closure_rightPureGen`,
  `pureSubgroup_eq_closure_rightPureSubgen`, `pureStrandRevAut`, `pureRevInvAut`,
  `rightPureGen_conj_rightPureGen_eq_word`, `rightPureGen_conj_rightPureGen_eq_left_underpass`,
  `rightPureGen_artin1`..`4`, `IsIPure`, `rightPureGen_conj_rightPureGen_eq_formula`,
  `rightPureGen_conj_rightPureGen_isIPure`, `rightPureGen_p1`..`p4`, `rightPureGen_slide_conj`,
  `rightPureGen_conj_sigma_m1`..`m6`, `sigma_conj_rightPureGen_pred`,
  `commute_sigma_rightPureGen_m5`.

## Formalization Notes

None in the formalized Section 1 material and element-level relations (in `\label{automorphism}`,
0-indexed coordinates `0 ≤ i < j < n` give `A_{i, j} ↦ A_{n - 1 - j, n - 1 - i}⁻¹`,
corresponding to `(n + 1) - j` and `(n + 1) - i` in 1-indexed notation).
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Ordered Strand Pairs and Short Exact Sequence -/

section ShortExactSequence

/-- Strictly ordered strand pairs `{ p : Fin n × Fin n // p.1 < p.2 }` indexing pure braid
generators on `n` strands. -/
abbrev StrandPair (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- The subgroup inclusion `(pureSubgroup n).subtype : pureSubgroup n →* BraidGroup n` is
injective. -/
theorem pureSubgroup_subtype_injective (n : ℕ) :
    Function.Injective (pureSubgroup n).subtype :=
  Subtype.coe_injective

/-- The underlying permutation map `permHom n : BraidGroup n →* Equiv.Perm (Fin n)` is
surjective. -/
theorem permHom_surjective_braid (n : ℕ) : Function.Surjective (permHom n) :=
  permHom_surjective n

/-- The pure braid subgroup `pureSubgroup n` equals `(permHom n).ker`. -/
theorem pureSubgroup_eq_ker (n : ℕ) : pureSubgroup n = (permHom n).ker := by
  ext b; rw [mem_pureSubgroup, MonoidHom.mem_ker]

/-- Exactness at `BraidGroup n`: the range of `(pureSubgroup n).subtype` equals `(permHom n).ker`.
-/
theorem pureSubgroup_range_subtype_eq_ker (n : ℕ) :
    (pureSubgroup n).subtype.range = (permHom n).ker := by
  rw [Subgroup.range_subtype, pureSubgroup_eq_ker]

/-- The canonical quotient isomorphism `BraidGroup n ⧸ pureSubgroup n ≃* Equiv.Perm (Fin n)`
induced by `permHom n`. -/
noncomputable def braidQuotPureEquivPerm (n : ℕ) :
    BraidGroup n ⧸ pureSubgroup n ≃* Equiv.Perm (Fin n) :=
  (QuotientGroup.quotientMulEquivOfEq (pureSubgroup_eq_ker n)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (permHom n) (permHom_surjective n))

/-- Defining equation for `braidQuotPureEquivPerm n` via quotient-ker correspondence. -/
theorem braidQuotPureEquivPerm_def (n : ℕ) :
    braidQuotPureEquivPerm n =
      (QuotientGroup.quotientMulEquivOfEq (pureSubgroup_eq_ker n)).trans
        (QuotientGroup.quotientKerEquivOfSurjective (permHom n) (permHom_surjective n)) :=
  (rfl)

/-- Evaluating `braidQuotPureEquivPerm n` on the coset of `b` returns `permHom n b`. -/
@[simp, grind =]
theorem braidQuotPureEquivPerm_mk (n : ℕ) (b : BraidGroup n) :
    braidQuotPureEquivPerm n (QuotientGroup.mk b) = permHom n b := by
  rw [braidQuotPureEquivPerm_def]; rfl

/-- The pure braid group `pureSubgroup n` equals the normal closure in `BraidGroup n` of the
elementary squares `sigma i ^ 2`. -/
theorem pureSubgroup_eq_normalClosure_sigma_sq (n : ℕ) :
    pureSubgroup n = Subgroup.normalClosure (Set.range fun i : Fin (n - 1) ↦ sigma i ^ 2) := by
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · rw [pureSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, rfl⟩
    rw [pureBraidGen_def]
    exact (inferInstance :
      (Subgroup.normalClosure (Set.range fun k : Fin (n - 1) ↦ sigma k ^ 2)).Normal).conj_mem _
      (Subgroup.subset_normalClosure ⟨⟨j.1 - 1, by have := j.2; omega⟩, rfl⟩) _
  · rintro _ ⟨i, rfl⟩; exact sigma_sq_mem_pureSubgroup i

/-- For `n ≥ 2`, `pureSubgroup n` is normally generated by the single square `sigma 0 ^ 2`. -/
theorem pureSubgroup_eq_normalClosure_sigma_zero_sq {n : ℕ} (hn : 2 ≤ n) :
    pureSubgroup n = Subgroup.normalClosure {sigma (n := n) ⟨0, by omega⟩ ^ 2} := by
  rw [pureSubgroup_eq_normalClosure_sigma_sq]
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_sigma (n := n) ⟨0, by omega⟩ i)
    have hsq : c * (sigma (n := n) ⟨0, by omega⟩ ^ 2) * c⁻¹ = sigma i ^ 2 := by
      calc c * (sigma ⟨0, by omega⟩ ^ 2) * c⁻¹
          = (c * sigma ⟨0, by omega⟩ * c⁻¹) * (c * sigma ⟨0, by omega⟩ * c⁻¹) := by rw [sq]; group
        _ = sigma i ^ 2 := by rw [hc, sq]
    dsimp only; rw [← hsq]
    exact (inferInstance :
      (Subgroup.normalClosure {sigma (n := n) ⟨0, by omega⟩ ^ 2}).Normal).conj_mem _
      (Subgroup.subset_normalClosure rfl) _
  · rintro _ rfl; exact Subgroup.subset_normalClosure ⟨⟨0, by omega⟩, rfl⟩

/-- Quotient isomorphism
`BraidGroup n ⧸ normalClosure (Set.range fun i ↦ sigma i ^ 2) ≃* Equiv.Perm (Fin n)`
realizing the symmetric group presentation `S_n = B_n / ⟨σ_i² = 1⟩`. -/
noncomputable def symmQuotBraidEquivPerm (n : ℕ) :
    BraidGroup n ⧸ Subgroup.normalClosure (Set.range fun i : Fin (n - 1) ↦ sigma i ^ 2) ≃*
      Equiv.Perm (Fin n) :=
  (QuotientGroup.quotientMulEquivOfEq (pureSubgroup_eq_normalClosure_sigma_sq n).symm).trans
    (braidQuotPureEquivPerm n)

/-- Defining equation for `symmQuotBraidEquivPerm n`. -/
theorem symmQuotBraidEquivPerm_def (n : ℕ) :
    symmQuotBraidEquivPerm n =
      (QuotientGroup.quotientMulEquivOfEq (pureSubgroup_eq_normalClosure_sigma_sq n).symm).trans
        (braidQuotPureEquivPerm n) :=
  (rfl)

/-- Evaluating `symmQuotBraidEquivPerm n` on the coset of `b` returns `permHom n b`. -/
@[simp, grind =]
theorem symmQuotBraidEquivPerm_mk (n : ℕ) (b : BraidGroup n) :
    symmQuotBraidEquivPerm n (QuotientGroup.mk b) = permHom n b := by
  rw [symmQuotBraidEquivPerm_def, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  exact braidQuotPureEquivPerm_mk n b

end ShortExactSequence

/-! ### 2. Right and Left Pure Braid Generators -/

section PureBraidGenerators

/-- Artin's right pure braid generator `A_{i,j} = σ_i⁻¹ ⋯ σ_{j-2}⁻¹ σ_{j-1}² σ_{j-2} ⋯ σ_i` in
`BraidGroup n` for `0 ≤ i < j < n`. -/
def rightPureGen {n : ℕ} (i j : Fin n) (hij : i < j) : BraidGroup n :=
  (descSweep n i.1 (j.1 - 1 - i.1))⁻¹ * sigma ⟨j.1 - 1, by have := j.2; omega⟩ ^ 2 *
    descSweep n i.1 (j.1 - 1 - i.1)

/-- Defining formula for `rightPureGen i j hij` via `descSweep`. -/
theorem rightPureGen_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    rightPureGen i j hij =
      (descSweep n i.1 (j.1 - 1 - i.1))⁻¹ * sigma ⟨j.1 - 1, by have := j.2; omega⟩ ^ 2 *
        descSweep n i.1 (j.1 - 1 - i.1) :=
  (rfl)

/-- For adjacent strands `i.1 + 1 = j.1`, `rightPureGen i j hij` equals `sigma ⟨i.1, _⟩ ^ 2`. -/
theorem rightPureGen_of_succ {n : ℕ} {i j : Fin n} (hij : i < j) (hadj : i.1 + 1 = j.1) :
    rightPureGen i j hij = sigma ⟨i.1, by have := j.2; omega⟩ ^ 2 := by
  have hj : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin (n - 1)) =
      ⟨i.1, by have := j.2; omega⟩ := Fin.ext (by simp; omega)
  simp [rightPureGen_def, show j.1 - 1 - i.1 = 0 by omega, hj]

private lemma descSweep_succ_left' {n : ℕ} (i l : ℕ) (h : i + l < n - 1) :
    descSweep n i (l + 1) = descSweep n (i + 1) l * sigma ⟨i, by omega⟩ := by
  simpa only [Nat.add_comm 1 l, descSweep_one, sigmaNat_eq_sigma (by omega : i < n - 1)] using
    descSweep_add n i 1 l

/-- Left-conjugation recurrence for non-adjacent right pure braid generators (`i.1 + 1 < j.1`):
`A_{i,j} = σ_i⁻¹ * A_{i+1,j} * σ_i`. -/
theorem rightPureGen_step_left {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    rightPureGen i j (by omega) =
      (sigma ⟨i.1, by have := j.2; omega⟩)⁻¹ *
        rightPureGen ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij) *
        sigma ⟨i.1, by have := j.2; omega⟩ := by
  rw [rightPureGen_def, show j.1 - 1 - i.1 = (j.1 - 1 - (i.1 + 1)) + 1 by omega,
    descSweep_succ_left' i.1 (j.1 - 1 - (i.1 + 1)) (by have := j.2; omega), rightPureGen_def]
  dsimp only; group

/-- Every right pure braid generator `rightPureGen i j hij` lies in `pureSubgroup n`. -/
theorem rightPureGen_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    rightPureGen i j hij ∈ pureSubgroup n := by
  rw [rightPureGen_def]
  simpa only [mul_assoc] using (inferInstance : (pureSubgroup n).Normal).conj_mem' _
    (sigma_sq_mem_pureSubgroup ⟨j.1 - 1, by have := j.2; omega⟩) (descSweep n i.1 (j.1 - 1 - i.1))

/-- Every right pure braid generator `rightPureGen i j hij` has Artin exponent sum `2`. -/
theorem exponentSum_rightPureGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    ArtinGroup.exponentSum _ (rightPureGen i j hij) = Multiplicative.ofAdd 2 := by
  rw [rightPureGen_def, map_mul, map_mul, map_inv, map_pow, exponentSum_sigma, mul_assoc,
    mul_comm (Multiplicative.ofAdd 1 ^ 2), ← mul_assoc, inv_mul_cancel, one_mul,
    ← ofAdd_nsmul, nsmul_eq_mul]; rfl

/-- Right pure braid generator `rightPureGen p.1.1 p.1.2 p.2` bundled as an element of
`pureSubgroup n`. -/
def rightPureSubgen {n : ℕ} (p : StrandPair n) : pureSubgroup n :=
  ⟨rightPureGen p.1.1 p.1.2 p.2, rightPureGen_mem_pureSubgroup p.1.1 p.1.2 p.2⟩

/-- Defining equation for `rightPureSubgen`. -/
theorem rightPureSubgen_def {n : ℕ} (p : StrandPair n) :
    rightPureSubgen p =
      ⟨rightPureGen p.1.1 p.1.2 p.2, rightPureGen_mem_pureSubgroup p.1.1 p.1.2 p.2⟩ :=
  (rfl)

/-- Coercion of `rightPureSubgen p` to `BraidGroup n` equals `rightPureGen p.1.1 p.1.2 p.2`. -/
@[simp, grind =]
theorem coe_rightPureSubgen {n : ℕ} (p : StrandPair n) :
    (rightPureSubgen p : BraidGroup n) = rightPureGen p.1.1 p.1.2 p.2 :=
  (rfl)

/-- Left pure braid generator `σ_{j-1} ⋯ σ_{i+1} σ_i² σ_{i+1}⁻¹ ⋯ σ_{j-1}⁻¹` in `BraidGroup n`
for `0 ≤ i < j < n`. -/
def leftPureGen {n : ℕ} (i j : Fin n) (hij : i < j) : BraidGroup n :=
  descSweep n (i.1 + 1) (j.1 - 1 - i.1) * sigma ⟨i.1, by have := j.2; omega⟩ ^ 2 *
    (descSweep n (i.1 + 1) (j.1 - 1 - i.1))⁻¹

/-- Defining formula for `leftPureGen i j hij` via `descSweep`. -/
theorem leftPureGen_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    leftPureGen i j hij =
      descSweep n (i.1 + 1) (j.1 - 1 - i.1) * sigma ⟨i.1, by have := j.2; omega⟩ ^ 2 *
        (descSweep n (i.1 + 1) (j.1 - 1 - i.1))⁻¹ :=
  (rfl)

/-- For adjacent strands `i.1 + 1 = j.1`, `leftPureGen i j hij` equals `sigma ⟨i.1, _⟩ ^ 2`. -/
theorem leftPureGen_of_succ {n : ℕ} {i j : Fin n} (hij : i < j) (hadj : i.1 + 1 = j.1) :
    leftPureGen i j hij = sigma ⟨i.1, by have := j.2; omega⟩ ^ 2 := by
  simp [leftPureGen_def, show j.1 - 1 - i.1 = 0 by omega]

/-- Right-conjugation recurrence for non-adjacent left pure braid generators (`i.1 + 1 < j.1`):
`A^{(L)}_{i,j} = σ_{j-1} * A^{(L)}_{i,j-1} * σ_{j-1}⁻¹`. -/
theorem leftPureGen_step_right {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    leftPureGen i j (by omega) =
      sigma ⟨j.1 - 1, by have := j.2; omega⟩ *
        leftPureGen i ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (sigma ⟨j.1 - 1, by have := j.2; omega⟩)⁻¹ := by
  have hidx : (⟨i.1 + 1 + (j.1 - 1 - 1 - i.1), by have := j.2; omega⟩ : Fin (n - 1)) =
      ⟨j.1 - 1, by have := j.2; omega⟩ := Fin.ext (by simp; omega)
  rw [leftPureGen_def, show j.1 - 1 - i.1 = (j.1 - 1 - 1 - i.1) + 1 by omega, descSweep_succ,
    sigmaNat_eq_sigma (by have := j.2; omega), hidx, leftPureGen_def]
  dsimp only; group

/-- Every left pure braid generator `leftPureGen i j hij` lies in `pureSubgroup n`. -/
theorem leftPureGen_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    leftPureGen i j hij ∈ pureSubgroup n :=
  (inferInstance : (pureSubgroup n).Normal).conj_mem _ (sigma_sq_mem_pureSubgroup _) _

/-- Square-conjugation braid identity:
`σ_i * σ_j² * σ_i⁻¹ = σ_j⁻¹ * σ_i² * σ_j` when `i.1 + 1 = j.1`. -/
theorem sigma_mul_sigma_succ_sq_mul_sigma_inv {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    sigma i * sigma j ^ 2 * (sigma i)⁻¹ = (sigma j)⁻¹ * sigma i ^ 2 * sigma j := by
  have hrel := sigma_braid (Or.inl hij)
  apply mul_left_cancel (a := sigma j); apply mul_right_cancel (b := sigma i)
  calc sigma j * (sigma i * sigma j ^ 2 * (sigma i)⁻¹) * sigma i
      = (sigma j * sigma i * sigma j) * sigma j := by rw [sq]; group
    _ = (sigma i * sigma j * sigma i) * sigma j := by rw [← hrel]
    _ = sigma i * (sigma j * sigma i * sigma j) := by simp only [mul_assoc]
    _ = sigma i * (sigma i * sigma j * sigma i) := by rw [← hrel]
    _ = sigma j * ((sigma j)⁻¹ * sigma i ^ 2 * sigma j) * sigma i := by rw [sq]; group

/-- Inverse square-conjugation braid identity:
`σ_i * (σ_j²)⁻¹ * σ_i⁻¹ = σ_j⁻¹ * (σ_i²)⁻¹ * σ_j` when `i.1 + 1 = j.1`. -/
theorem sigma_mul_sigma_succ_inv_sq_mul_sigma_inv {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    sigma i * (sigma j ^ 2)⁻¹ * (sigma i)⁻¹ = (sigma j)⁻¹ * (sigma i ^ 2)⁻¹ * sigma j := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    congrArg Inv.inv (sigma_mul_sigma_succ_sq_mul_sigma_inv hij)

/-- Dual square-conjugation braid identity:
`σ_i⁻¹ * σ_j² * σ_i = σ_j * σ_i² * σ_j⁻¹` when `i.1 + 1 = j.1`. -/
theorem sigma_inv_mul_sigma_succ_sq_mul_sigma {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    (sigma i)⁻¹ * sigma j ^ 2 * sigma i = sigma j * sigma i ^ 2 * (sigma j)⁻¹ := by
  have hrel := sigma_braid (Or.inl hij)
  apply mul_left_cancel (a := sigma i); apply mul_right_cancel (b := sigma j)
  calc sigma i * ((sigma i)⁻¹ * sigma j ^ 2 * sigma i) * sigma j
      = sigma j * (sigma j * sigma i * sigma j) := by rw [sq]; group
    _ = sigma j * (sigma i * sigma j * sigma i) := by rw [← hrel]
    _ = (sigma j * sigma i * sigma j) * sigma i := by simp only [mul_assoc]
    _ = (sigma i * sigma j * sigma i) * sigma i := by rw [← hrel]
    _ = sigma i * (sigma j * sigma i ^ 2 * (sigma j)⁻¹) * sigma j := by rw [sq]; group

/-- Dual inverse square-conjugation braid identity:
`σ_i⁻¹ * (σ_j²)⁻¹ * σ_i = σ_j * (σ_i²)⁻¹ * σ_j⁻¹` when `i.1 + 1 = j.1`. -/
theorem sigma_inv_mul_sigma_succ_inv_sq_mul_sigma {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    (sigma i)⁻¹ * (sigma j ^ 2)⁻¹ * sigma i = sigma j * (sigma i ^ 2)⁻¹ * (sigma j)⁻¹ := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    congrArg Inv.inv (sigma_inv_mul_sigma_succ_sq_mul_sigma hij)

private lemma sigma_comm_descSweep_of_add_two_le {n : ℕ} (k : Fin (n - 1)) (i l : ℕ)
    (h : i + l + 1 ≤ k.1) :
    sigma k * descSweep n i l = descSweep n i l * sigma k := by
  induction l with
  | zero => simp
  | succ t ih =>
    rw [descSweep_succ, ← mul_assoc]
    conv_lhs =>
      rw [← sigmaNat_eq_sigma k.2, sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)),
        sigmaNat_eq_sigma k.2]
    rw [mul_assoc, ih (by omega), ← mul_assoc]

/-- The right and left pure braid generators coincide in `BraidGroup n` for all `i < j`. -/
theorem rightPureGen_eq_leftPureGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    rightPureGen i j hij = leftPureGen i j hij := by
  induction hd : j.1 - 1 - i.1 generalizing j with
  | zero =>
    rw [rightPureGen_of_succ hij (by omega), leftPureGen_of_succ hij (by omega)]
  | succ l ih =>
    let j' : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
    have hj' : i < j' := Fin.mk_lt_mk.mpr (by omega)
    have hj2_lt : j.1 - 2 < n - 1 := by have := j.2; omega
    have hj1_lt : j.1 - 1 < n - 1 := by have := j.2; omega
    have hds : descSweep n i.1 (l + 1) = sigma ⟨j.1 - 2, hj2_lt⟩ * descSweep n i.1 l := by
      rw [descSweep_succ, show i.1 + l = j.1 - 2 by omega, sigmaNat_eq_sigma hj2_lt]
    have hsq := sigma_inv_mul_sigma_succ_sq_mul_sigma
      (i := (⟨j.1 - 2, hj2_lt⟩ : Fin (n - 1))) (j := (⟨j.1 - 1, hj1_lt⟩ : Fin (n - 1)))
      (by dsimp; omega)
    have hcomm : Commute (sigma ⟨j.1 - 1, hj1_lt⟩) (descSweep n i.1 l) :=
      sigma_comm_descSweep_of_add_two_le ⟨j.1 - 1, hj1_lt⟩ i.1 l (by dsimp; omega)
    calc rightPureGen i j hij
        = (descSweep n i.1 l)⁻¹ * ((sigma ⟨j.1 - 2, hj2_lt⟩)⁻¹ * sigma ⟨j.1 - 1, hj1_lt⟩ ^ 2 *
            sigma ⟨j.1 - 2, hj2_lt⟩) * descSweep n i.1 l := by rw [rightPureGen_def, hd, hds]; group
      _ = ((descSweep n i.1 l)⁻¹ * sigma ⟨j.1 - 1, hj1_lt⟩) * sigma ⟨j.1 - 2, hj2_lt⟩ ^ 2 *
            ((sigma ⟨j.1 - 1, hj1_lt⟩)⁻¹ * descSweep n i.1 l) := by rw [hsq]; group
      _ = sigma ⟨j.1 - 1, hj1_lt⟩ * rightPureGen i j' hj' * (sigma ⟨j.1 - 1, hj1_lt⟩)⁻¹ := by
          rw [hcomm.symm.inv_left.eq, hcomm.inv_left.eq, rightPureGen_def]
          have hj'idx : (⟨j'.1 - 1, by have := j'.2; omega⟩ : Fin (n - 1)) =
              ⟨j.1 - 2, hj2_lt⟩ := Fin.ext (by dsimp [j']; omega)
          rw [show j'.1 - 1 - i.1 = l by dsimp [j']; omega, hj'idx]; group
      _ = leftPureGen i j hij := by
          rw [ih j' hj' (by dsimp [j']; omega), leftPureGen_step_right (i := i) (j := j) (by omega)]

/-- Intermediate pure braid generator placing the double twist `sigma k ^ 2` at any crossing `k`
with `i ≤ k < j`. -/
def midPureGen {n : ℕ} (i j : Fin n) (k : Fin (n - 1))
    (_hik : i.1 ≤ k.1) (_hkj : k.1 < j.1) : BraidGroup n :=
  (descSweep n i.1 (k.1 - i.1))⁻¹ * descSweep n (k.1 + 1) (j.1 - 1 - k.1) * sigma k ^ 2 *
    (descSweep n (k.1 + 1) (j.1 - 1 - k.1))⁻¹ * descSweep n i.1 (k.1 - i.1)

/-- Defining formula for `midPureGen`. -/
theorem midPureGen_def {n : ℕ} (i j : Fin n) (k : Fin (n - 1))
    (hik : i.1 ≤ k.1) (hkj : k.1 < j.1) :
    midPureGen i j k hik hkj =
      (descSweep n i.1 (k.1 - i.1))⁻¹ * descSweep n (k.1 + 1) (j.1 - 1 - k.1) * sigma k ^ 2 *
        (descSweep n (k.1 + 1) (j.1 - 1 - k.1))⁻¹ * descSweep n i.1 (k.1 - i.1) :=
  (rfl)

/-- Any intermediate placement of the double twist (`i ≤ k < j`) equals `rightPureGen i j`. -/
theorem midPureGen_eq_rightPureGen {n : ℕ} (i j : Fin n) (k : Fin (n - 1))
    (hik : i.1 ≤ k.1) (hkj : k.1 < j.1) :
    midPureGen i j k hik hkj = rightPureGen i j (Fin.mk_lt_mk.mpr (by omega)) := by
  let k' : Fin n := ⟨k.1, by have := j.2; omega⟩
  have hkj' : k' < j := Fin.mk_lt_mk.mpr hkj
  have hL : descSweep n (k.1 + 1) (j.1 - 1 - k.1) * sigma k ^ 2 *
      (descSweep n (k.1 + 1) (j.1 - 1 - k.1))⁻¹ = leftPureGen k' j hkj' :=
    (leftPureGen_def k' j hkj').symm
  have hds : descSweep n i.1 (j.1 - 1 - i.1) =
      descSweep n k.1 (j.1 - 1 - k.1) * descSweep n i.1 (k.1 - i.1) := by
    rw [show j.1 - 1 - i.1 = (k.1 - i.1) + (j.1 - 1 - k.1) by omega, descSweep_add,
      show i.1 + (k.1 - i.1) = k.1 by omega]
  calc midPureGen i j k hik hkj
      = (descSweep n i.1 (k.1 - i.1))⁻¹ * (descSweep n (k.1 + 1) (j.1 - 1 - k.1) * sigma k ^ 2 *
          (descSweep n (k.1 + 1) (j.1 - 1 - k.1))⁻¹) *
          descSweep n i.1 (k.1 - i.1) := by rw [midPureGen_def]; group
    _ = (descSweep n i.1 (k.1 - i.1))⁻¹ * rightPureGen k' j hkj' *
          descSweep n i.1 (k.1 - i.1) := by rw [hL, ← rightPureGen_eq_leftPureGen]
    _ = rightPureGen i j (Fin.mk_lt_mk.mpr (by omega)) := by
        rw [rightPureGen_def k' j hkj', rightPureGen_def, hds]; dsimp only [k']; group

private lemma strandRev_ascSweep {n i l : ℕ} (h : i + l ≤ n - 1) :
    strandRev n (ascSweep n i l) = descSweep n (n - 1 - (i + l)) l := by
  induction l with
  | zero => simp
  | succ t ih =>
    have hlt : i + t < n - 1 := by omega
    have hrev : (⟨i + t, hlt⟩ : Fin (n - 1)).rev = ⟨n - 2 - (i + t), by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have heq : (⟨n - 2 - (i + t), by omega⟩ : Fin (n - 1)) =
        ⟨n - 1 - (i + (t + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [ascSweep_succ, sigmaNat_eq_sigma hlt, map_mul, strandRev_sigma, hrev, heq, ih (by omega),
      show n - 1 - (i + t) = (n - 1 - (i + (t + 1))) + 1 by omega,
      ← descSweep_succ_left' (n - 1 - (i + (t + 1))) t (by omega)]

/-- Strand reversal maps the Markov–Artin generator `pureBraidGen i j hij` to
`rightPureGen ⟨n - 1 - j.1, _⟩ ⟨n - 1 - i.1, _⟩ _`. -/
theorem strandRev_pureBraidGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    strandRev n (pureBraidGen i j hij) =
      rightPureGen ⟨n - 1 - j.1, by have := j.2; omega⟩
        ⟨n - 1 - i.1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega)) := by
  have hrev : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin (n - 1)).rev =
      ⟨n - 1 - j.1, by have := j.2; omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
  rw [pureBraidGen_def, map_mul, map_mul, map_inv, map_pow,
    strandRev_ascSweep (by have := j.2; omega), strandRev_sigma, hrev,
    show n - 1 - (i.1 + (j.1 - 1 - i.1)) = n - 1 - j.1 + 1 by have := j.2; omega,
    rightPureGen_eq_leftPureGen, leftPureGen_def,
    show n - 1 - i.1 - 1 - (n - 1 - j.1) = j.1 - 1 - i.1 by have := j.2; omega]

/-- Strand reversal maps `rightPureGen i j hij` to
`pureBraidGen ⟨n - 1 - j.1, _⟩ ⟨n - 1 - i.1, _⟩ _`. -/
theorem strandRev_rightPureGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    strandRev n (rightPureGen i j hij) =
      pureBraidGen ⟨n - 1 - j.1, by have := j.2; omega⟩
        ⟨n - 1 - i.1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega)) := by
  have h := congrArg (strandRev n)
    (strandRev_pureBraidGen ⟨n - 1 - j.1, by have := j.2; omega⟩
      ⟨n - 1 - i.1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega)))
  have heq : rightPureGen ⟨n - 1 - (n - 1 - i.1), by have := j.2; omega⟩
      ⟨n - 1 - (n - 1 - j.1), by have := j.2; omega⟩
      (Fin.mk_lt_mk.mpr (by have := j.2; omega)) = rightPureGen i j hij := by
    congr 1 <;> exact Fin.ext (by dsimp; have := j.2; omega)
  rw [strandRev_strandRev] at h; dsimp only at h; rw [heq] at h; exact h.symm

/-- Inverted strand reversal `strandRevInv n` maps `rightPureGen i j hij` to
`(rightPureGen ⟨n - 1 - j.1, _⟩ ⟨n - 1 - i.1, _⟩ _)⁻¹`. -/
theorem strandRevInv_rightPureGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    strandRevInv n (rightPureGen i j hij) =
      (rightPureGen ⟨n - 1 - j.1, by have := j.2; omega⟩
        ⟨n - 1 - i.1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by have := j.2; omega)))⁻¹ := by
  rw [rightPureGen_eq_leftPureGen ⟨n - 1 - j.1, _⟩ ⟨n - 1 - i.1, _⟩ _]
  induction hd : j.1 - 1 - i.1 generalizing i with
  | zero =>
    rw [rightPureGen_of_succ hij (by omega), map_pow, strandRevInv_sigma]
    have hrev : (⟨i.1, by have := j.2; omega⟩ : Fin (n - 1)).rev =
        ⟨n - 1 - j.1, by have := j.2; omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; have := j.2; omega)
    rw [hrev, leftPureGen_of_succ _ (by dsimp; have := j.2; omega), inv_pow]
  | succ l ih =>
    have hj_lt : j.1 < n := j.2
    let i1 : Fin n := ⟨i.1 + 1, by omega⟩
    have hi1 : i1 < j := Fin.mk_lt_mk.mpr (by omega)
    rw [rightPureGen_step_left (by omega), map_mul, map_mul, map_inv, strandRevInv_sigma,
      ih i1 hi1 (by dsimp [i1]; omega)]
    have hrev : (⟨i.1, by omega⟩ : Fin (n - 1)).rev =
        ⟨n - 1 - i.1 - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
    have hstepL := leftPureGen_step_right (n := n)
      (i := ⟨n - 1 - j.1, by omega⟩) (j := ⟨n - 1 - i.1, by omega⟩) (by dsimp; omega)
    have hj_sub : (⟨n - 1 - i.1 - 1, by omega⟩ : Fin n) =
        ⟨n - 1 - i1.1, by omega⟩ := Fin.ext (by dsimp [i1]; omega)
    dsimp only at hstepL; rw [hrev, inv_inv, hstepL]
    simp only [hj_sub, mul_inv_rev, inv_inv, mul_assoc]

/-- The pure braid group `pureSubgroup n` is generated by `{rightPureGen i j hij | i < j}`. -/
theorem pureSubgroup_eq_closure_rightPureGen (n : ℕ) :
    pureSubgroup n =
      Subgroup.closure {b : BraidGroup n | ∃ (i j : Fin n) (hij : i < j),
        b = rightPureGen i j hij} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · have hcl : ∀ x ∈ Subgroup.closure
        {b : BraidGroup n | ∃ (i j : Fin n) (hij : i < j), b = pureBraidGen i j hij},
        strandRev n x ∈ Subgroup.closure
          {b : BraidGroup n | ∃ (i j : Fin n) (hij : i < j), b = rightPureGen i j hij} := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem _ hgen =>
        rcases hgen with ⟨i, j, hij, rfl⟩
        rw [strandRev_pureBraidGen]; exact Subgroup.subset_closure ⟨_, _, _, rfl⟩
      | one => simp
      | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
      | inv _ _ ih1 => rw [map_inv]; exact Subgroup.inv_mem _ ih1
    intro b hb
    have hrev : strandRev n b ∈ pureSubgroup n := (strandRev_mem_pureSubgroup_iff n b).mpr hb
    rw [pureSubgroup_eq_closure] at hrev
    simpa only [strandRev_strandRev] using hcl (strandRev n b) hrev
  · rintro _ ⟨i, j, hij, rfl⟩; exact rightPureGen_mem_pureSubgroup i j hij

/-- The bundled right pure braid generators `rightPureSubgen p` generate `pureSubgroup n`. -/
theorem pureSubgroup_eq_closure_rightPureSubgen (n : ℕ) :
    Subgroup.closure (Set.range (rightPureSubgen (n := n))) = ⊤ := by
  rw [eq_top_iff]; intro p _
  have hp : (p : BraidGroup n) ∈
      Subgroup.closure {b : BraidGroup n | ∃ (i j : Fin n) (hij : i < j),
        b = rightPureGen i j hij} := by
    rw [← pureSubgroup_eq_closure_rightPureGen]; exact p.2
  have hmap : Subgroup.map (pureSubgroup n).subtype
      (Subgroup.closure (Set.range (rightPureSubgen (n := n)))) =
      Subgroup.closure {b : BraidGroup n | ∃ (i j : Fin n) (hij : i < j),
        b = rightPureGen i j hij} := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; congr 1; ext b
    simp only [Set.mem_range, Function.comp_apply, Subgroup.coe_subtype, coe_rightPureSubgen,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.1.1, q.1.2, q.2, hq.symm⟩,
      fun ⟨i, j, hij, hb⟩ ↦ ⟨⟨(i, j), hij⟩, hb.symm⟩⟩
  rw [← hmap, Subgroup.mem_map] at hp
  rcases hp with ⟨q, hq, hqp⟩; exact Subtype.ext hqp ▸ hq

/-- Restriction of `strandRev n` to an involutive automorphism of `pureSubgroup n`, mapping
`pureBraidGen` generators to `rightPureGen`. -/
def pureStrandRevAut (n : ℕ) : pureSubgroup n ≃* pureSubgroup n where
  toFun p := ⟨strandRev n p.1, (strandRev_mem_pureSubgroup_iff n p.1).mpr p.2⟩
  invFun p := ⟨strandRev n p.1, (strandRev_mem_pureSubgroup_iff n p.1).mpr p.2⟩
  left_inv p := Subtype.ext (strandRev_strandRev n p.1)
  right_inv p := Subtype.ext (strandRev_strandRev n p.1)
  map_mul' p q := Subtype.ext (map_mul (strandRev n) p.1 q.1)

/-- Defining coercion formula for `pureStrandRevAut`. -/
theorem pureStrandRevAut_def (n : ℕ) (p : pureSubgroup n) :
    (pureStrandRevAut n p : BraidGroup n) = strandRev n p.1 :=
  (rfl)

/-- Restriction of `strandRevInv n` to an involutive automorphism of `pureSubgroup n`, sending
`A_{i, j} ↦ A_{n - 1 - j, n - 1 - i}⁻¹`. -/
def pureRevInvAut (n : ℕ) : pureSubgroup n ≃* pureSubgroup n where
  toFun p := ⟨strandRevInv n p.1, (strandRevInv_mem_pureSubgroup_iff n p.1).mpr p.2⟩
  invFun p := ⟨strandRevInv n p.1, (strandRevInv_mem_pureSubgroup_iff n p.1).mpr p.2⟩
  left_inv p := Subtype.ext (strandRevInv_strandRevInv n p.1)
  right_inv p := Subtype.ext (strandRevInv_strandRevInv n p.1)
  map_mul' p q := Subtype.ext (map_mul (strandRevInv n) p.1 q.1)

/-- Defining coercion formula for `pureRevInvAut`. -/
theorem pureRevInvAut_def (n : ℕ) (p : pureSubgroup n) :
    (pureRevInvAut n p : BraidGroup n) = strandRevInv n p.1 :=
  (rfl)

/-- Action of `pureRevInvAut n` on a right pure generator `rightPureSubgen ⟨(i, j), hij⟩`:
`A_{i, j} ↦ A_{n - 1 - j, n - 1 - i}⁻¹`. -/
@[simp, grind =]
theorem pureRevInvAut_rightPureSubgen {n : ℕ} (i j : Fin n) (hij : i < j) :
    pureRevInvAut n (rightPureSubgen ⟨(i, j), hij⟩) =
      (rightPureSubgen ⟨(⟨n - 1 - j.1, by have := j.2; omega⟩,
        ⟨n - 1 - i.1, by have := j.2; omega⟩),
        Fin.mk_lt_mk.mpr (by have := j.2; omega)⟩)⁻¹ :=
  Subtype.ext (strandRevInv_rightPureGen i j hij)

/-- Explicit simplified word for `A_{ir} * A_{ij} * A_{ir}⁻¹` (`i < r < j`), where strand `i`
underpasses strand `r` via inverted `σ_{r-1}` exponents. -/
theorem rightPureGen_conj_rightPureGen_eq_word {n : ℕ} {i r j : Fin n}
    (hir : i < r) (hrj : r < j) :
    rightPureGen i r hir * rightPureGen i j (hir.trans hrj) * (rightPureGen i r hir)⁻¹ =
      ((descSweep n i.1 (r.1 - 1 - i.1))⁻¹ * sigma ⟨r.1 - 1, by have := j.2; omega⟩ *
        (descSweep n r.1 (j.1 - 1 - r.1))⁻¹) *
        sigma ⟨j.1 - 1, by have := j.2; omega⟩ ^ 2 *
        ((descSweep n i.1 (r.1 - 1 - i.1))⁻¹ * sigma ⟨r.1 - 1, by have := j.2; omega⟩ *
          (descSweep n r.1 (j.1 - 1 - r.1))⁻¹)⁻¹ := by
  have hsplit : j.1 - 1 - i.1 = (r.1 - 1 - i.1) + 1 + (j.1 - 1 - r.1) := by omega
  have hds1 : descSweep n i.1 ((r.1 - 1 - i.1) + 1 + (j.1 - 1 - r.1)) =
      descSweep n r.1 (j.1 - 1 - r.1) * sigma ⟨r.1 - 1, by have := j.2; omega⟩ *
        descSweep n i.1 (r.1 - 1 - i.1) := by
    have ha := descSweep_add n i.1 ((r.1 - 1 - i.1) + 1) (j.1 - 1 - r.1)
    have hb := descSweep_succ n i.1 (r.1 - 1 - i.1)
    rw [show i.1 + (r.1 - 1 - i.1 + 1) = r.1 by omega] at ha
    rw [show i.1 + (r.1 - 1 - i.1) = r.1 - 1 by omega, sigmaNat_eq_sigma (by have := j.2; omega)]
      at hb
    rw [ha, hb, mul_assoc]
  rw [rightPureGen_def i r hir, rightPureGen_def i j (hir.trans hrj), hsplit, hds1]
  simp only [mul_inv_rev, inv_inv, mul_assoc]; group

end PureBraidGenerators

/-! ### 3. Mixed Conjugation Relations and Artin's Pure Braid Relations -/

section MixedAndArtinRelations

/-- Mixed conjugation `M₁`: `σ_{i-1}⁻¹ * A_{i, j} * σ_{i-1} = A_{i-1, j}` for `0 < i < j < n`. -/
theorem rightPureGen_conj_sigma_m1 {n : ℕ} {i j : Fin n} (hi : 0 < i.1) (hij : i < j) :
    (sigma ⟨i.1 - 1, by have := j.2; omega⟩)⁻¹ * rightPureGen i j hij *
        sigma ⟨i.1 - 1, by have := j.2; omega⟩ =
      rightPureGen ⟨i.1 - 1, by have := i.2; omega⟩ j (Fin.mk_lt_mk.mpr (by omega)) := by
  have hi_sub : i.1 - 1 < n := by have := i.2; omega
  let i' : Fin n := ⟨i.1 - 1, hi_sub⟩
  have hstep := rightPureGen_step_left (n := n) (i := i') (j := j) (by dsimp [i']; omega)
  have heq : (⟨i'.1 + 1, by dsimp [i']; have := j.2; omega⟩ : Fin n) = i :=
    Fin.ext (by dsimp [i']; omega)
  dsimp only [i'] at hstep heq
  simpa [heq] using hstep.symm

/-- Mixed conjugation `M₂`: `σ_i⁻¹ * A_{i, j} * σ_i = A_{i, i+1}⁻¹ * A_{i+1, j} * A_{i, i+1}` for
`i.1 + 1 < j.1`. -/
theorem rightPureGen_conj_sigma_m2 {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    (sigma ⟨i.1, by have := j.2; omega⟩)⁻¹ * rightPureGen i j (Fin.mk_lt_mk.mpr (by omega)) *
        sigma ⟨i.1, by have := j.2; omega⟩ =
      (rightPureGen i ⟨i.1 + 1, by have := j.2; omega⟩
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))⁻¹ *
        rightPureGen ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij) *
        rightPureGen i ⟨i.1 + 1, by have := j.2; omega⟩
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)) := by
  rw [rightPureGen_step_left hij,
    rightPureGen_of_succ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)) rfl]
  simp only [sq]
  group

/-- Mixed conjugation `M₃`: `σ_{j-1}⁻¹ * A_{i, j} * σ_{j-1} = A_{i, j-1}` for `i.1 + 1 < j.1`. -/
theorem rightPureGen_conj_sigma_m3 {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    (sigma ⟨j.1 - 1, by have := j.2; omega⟩)⁻¹ * rightPureGen i j (Fin.mk_lt_mk.mpr (by omega)) *
        sigma ⟨j.1 - 1, by have := j.2; omega⟩ =
      rightPureGen i ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) := by
  rw [rightPureGen_eq_leftPureGen i j _, leftPureGen_step_right hij,
    ← rightPureGen_eq_leftPureGen]
  group

/-- Direct `σ_{j-1}` conjugation step: `σ_{j-1} * A_{i, j-1} * σ_{j-1}⁻¹ = A_{i, j}` for
`i.1 + 1 < j.1`. -/
theorem sigma_conj_rightPureGen_pred {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    sigma ⟨j.1 - 1, by have := j.2; omega⟩ *
        rightPureGen i ⟨j.1 - 1, by have := j.2; omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (sigma ⟨j.1 - 1, by have := j.2; omega⟩)⁻¹ =
      rightPureGen i j (Fin.mk_lt_mk.mpr (by omega)) := by
  rw [← rightPureGen_conj_sigma_m3 hij]; group

/-- Mixed conjugation `M₄`: `σ_j⁻¹ * A_{i, j} * σ_j = A_{i, j} * A_{i, j+1} * A_{i, j}⁻¹` for
`i < j` and `j.1 + 1 < n`. -/
theorem rightPureGen_conj_sigma_m4 {n : ℕ} {i j : Fin n} (hij : i < j) (hj : j.1 + 1 < n) :
    (sigma ⟨j.1, by omega⟩)⁻¹ * rightPureGen i j hij * sigma ⟨j.1, by omega⟩ =
      rightPureGen i j hij *
        rightPureGen i ⟨j.1 + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (rightPureGen i j hij)⁻¹ := by
  let w := descSweep n i.1 (j.1 - 1 - i.1)
  have hw : descSweep n i.1 (j.1 - 1 - i.1) = w := rfl
  have hcomm : Commute (sigma ⟨j.1, by omega⟩) w :=
    sigma_comm_descSweep_of_add_two_le ⟨j.1, by omega⟩ i.1 (j.1 - 1 - i.1) (by dsimp; omega)
  have hnext : rightPureGen i ⟨j.1 + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      w⁻¹ * (sigma ⟨j.1 - 1, by omega⟩)⁻¹ * sigma ⟨j.1, by omega⟩ ^ 2 *
        sigma ⟨j.1 - 1, by omega⟩ * w := by
    have hds : descSweep n i.1 (j.1 + 1 - 1 - i.1) = sigma ⟨j.1 - 1, by omega⟩ * w := by
      rw [show j.1 + 1 - 1 - i.1 = (j.1 - 1 - i.1) + 1 by omega, descSweep_succ,
        show i.1 + (j.1 - 1 - i.1) = j.1 - 1 by omega, sigmaNat_eq_sigma (by omega), hw]
    rw [rightPureGen_def, hds]; simp only [Nat.add_sub_cancel, mul_inv_rev, mul_assoc]
  have hsq := sigma_mul_sigma_succ_sq_mul_sigma_inv
    (i := (⟨j.1 - 1, by omega⟩ : Fin (n - 1))) (j := (⟨j.1, by omega⟩ : Fin (n - 1)))
    (by dsimp; omega)
  calc (sigma ⟨j.1, by omega⟩)⁻¹ * rightPureGen i j hij * sigma ⟨j.1, by omega⟩
      = ((sigma ⟨j.1, by omega⟩)⁻¹ * w⁻¹) * sigma ⟨j.1 - 1, by omega⟩ ^ 2 *
          (w * sigma ⟨j.1, by omega⟩) := by rw [rightPureGen_def, hw]; group
    _ = w⁻¹ * ((sigma ⟨j.1, by omega⟩)⁻¹ * sigma ⟨j.1 - 1, by omega⟩ ^ 2 *
          sigma ⟨j.1, by omega⟩) * w := by
        rw [hcomm.inv_left.inv_right.eq, hcomm.symm.eq]; group
    _ = w⁻¹ * (sigma ⟨j.1 - 1, by omega⟩ * sigma ⟨j.1, by omega⟩ ^ 2 *
          (sigma ⟨j.1 - 1, by omega⟩)⁻¹) * w := by rw [← hsq]
    _ = rightPureGen i j hij * rightPureGen i ⟨j.1 + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          (rightPureGen i j hij)⁻¹ := by
        rw [rightPureGen_def, hw, hnext]; simp only [sq]; group

private lemma commute_sigma_rightPureGen_of_add_one_lt {n : ℕ} (k : Fin (n - 1))
    {r s : Fin n} (hrs : r < s) (h : k.1 + 1 < r.1) :
    Commute (sigma k) (rightPureGen r s hrs) := by
  rw [rightPureGen_def]
  have hds : Commute (sigma k) (descSweep n r.1 (s.1 - 1 - r.1)) := by
    induction (s.1 - 1 - r.1) with
    | zero => simp
    | succ t ih =>
      rw [descSweep_succ]; refine Commute.mul_right ?_ ih
      rw [← sigmaNat_eq_sigma k.2]; exact sigmaNat_mul_sigmaNat_comm (Or.inl (by omega))
  have hsq : Commute (sigma k) (sigma ⟨s.1 - 1, by have := s.2; omega⟩ ^ 2) :=
    Commute.pow_right (sigma_mul_sigma_comm (Or.inl (by dsimp; omega))) 2
  exact (hds.inv_right.mul_right hsq).mul_right hds

private lemma commute_sigma_rightPureGen_of_lt {n : ℕ} (k : Fin (n - 1))
    {r s : Fin n} (hrs : r < s) (h : s.1 < k.1) :
    Commute (sigma k) (rightPureGen r s hrs) := by
  rw [rightPureGen_def]
  have hds : Commute (sigma k) (descSweep n r.1 (s.1 - 1 - r.1)) :=
    sigma_comm_descSweep_of_add_two_le k r.1 (s.1 - 1 - r.1) (by omega)
  have hsq : Commute (sigma k) (sigma ⟨s.1 - 1, by have := s.2; omega⟩ ^ 2) :=
    Commute.pow_right (sigma_mul_sigma_comm (Or.inr (by dsimp; omega))) 2
  exact (hds.inv_right.mul_right hsq).mul_right hds

private lemma commute_sigma_rightPureGen_pred_add_two {n : ℕ} (k : Fin (n - 1))
    (hk0 : 0 < k.1) (hk2 : k.1 + 2 < n) :
    Commute (sigma k)
      (rightPureGen ⟨k.1 - 1, by omega⟩ ⟨k.1 + 2, hk2⟩ (Fin.mk_lt_mk.mpr (by omega))) := by
  let a := sigma (n := n) ⟨k.1 - 1, by omega⟩; let b := sigma k
  let c := sigma (n := n) ⟨k.1 + 1, by omega⟩
  have hexp :
      rightPureGen ⟨k.1 - 1, by omega⟩ ⟨k.1 + 2, hk2⟩ (Fin.mk_lt_mk.mpr (by omega)) =
        a⁻¹ * b⁻¹ * c ^ 2 * b * a := by
    have h1 := rightPureGen_step_left (n := n) (i := ⟨k.1 - 1, by omega⟩) (j := ⟨k.1 + 2, hk2⟩)
      (by dsimp; omega)
    have h2 := rightPureGen_step_left (n := n) (i := ⟨k.1, by omega⟩) (j := ⟨k.1 + 2, hk2⟩)
      (by dsimp; omega)
    have h3 := rightPureGen_of_succ (n := n) (i := ⟨k.1 + 1, by omega⟩)
      (j := ⟨k.1 + 2, hk2⟩) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp)
    have h12 : rightPureGen ⟨(⟨k.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩
        ⟨k.1 + 2, hk2⟩ (Fin.mk_lt_mk.mpr (by dsimp; omega)) =
        rightPureGen ⟨k.1, by omega⟩ ⟨k.1 + 2, hk2⟩ (Fin.mk_lt_mk.mpr (by omega)) := by
      congr 1; exact Fin.ext (by dsimp; omega)
    dsimp only at h1 h2 h3; rw [h1, h12, h2, h3]; change a⁻¹ * (b⁻¹ * c ^ 2 * b) * a = _; group
  have hbraid : a * b * a = b * a * b := sigma_braid (Or.inl (by dsimp [a]; omega))
  have hbraid_inv : b⁻¹ * a⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ * a⁻¹ := by
    simpa only [mul_inv_rev, mul_assoc] using (congrArg Inv.inv hbraid).symm
  have hcomm : a * c ^ 2 = c ^ 2 * a :=
    (Commute.pow_right (sigma_mul_sigma_comm (Or.inl (by dsimp [a, c]; omega))) 2).eq
  have hcomm' : a⁻¹ * c ^ 2 * a = c ^ 2 := by
    calc a⁻¹ * c ^ 2 * a = a⁻¹ * (c ^ 2 * a) := by group
      _ = a⁻¹ * (a * c ^ 2) := by rw [← hcomm]
      _ = c ^ 2 := by group
  rw [commute_iff_eq]
  calc b * rightPureGen ⟨k.1 - 1, by omega⟩ ⟨k.1 + 2, hk2⟩ (Fin.mk_lt_mk.mpr (by omega))
      = b * (a⁻¹ * b⁻¹ * (a⁻¹ * c ^ 2 * a) * b * a) := by rw [hexp, hcomm']
    _ = b * ((a⁻¹ * b⁻¹ * a⁻¹) * c ^ 2 * (a * b * a)) := by group
    _ = b * ((b⁻¹ * a⁻¹ * b⁻¹) * c ^ 2 * (b * a * b)) := by rw [← hbraid_inv, hbraid]
    _ = rightPureGen ⟨k.1 - 1, by omega⟩ ⟨k.1 + 2, hk2⟩ (Fin.mk_lt_mk.mpr (by omega)) * b := by
        rw [hexp]; group

private lemma commute_sigma_rightPureGen_pred_of_lt {n : ℕ} (k : Fin (n - 1))
    (hk0 : 0 < k.1) {s : Fin n} (hs : k.1 + 1 < s.1) :
    Commute (sigma k)
      (rightPureGen ⟨k.1 - 1, by omega⟩ s (Fin.mk_lt_mk.mpr (by omega))) := by
  induction d2 : s.1 - (k.1 + 2) generalizing s with
  | zero =>
    have hk2 : k.1 + 2 < n := by have := s.2; omega
    have hs_eq : s = ⟨k.1 + 2, hk2⟩ := Fin.ext (by dsimp; omega)
    subst hs_eq; exact commute_sigma_rightPureGen_pred_add_two k hk0 hk2
  | succ d2 ih2 =>
    have hs_lt : s.1 < n := s.2
    let s' : Fin n := ⟨s.1 - 1, by omega⟩
    have hs' : k.1 + 1 < s'.1 := by dsimp [s']; omega
    have hstep := sigma_conj_rightPureGen_pred (n := n) (i := ⟨k.1 - 1, by omega⟩) (j := s)
      (by dsimp; omega)
    have hcomm_sig : Commute (sigma k) (sigma ⟨s.1 - 1, by omega⟩) :=
      sigma_mul_sigma_comm (Or.inl (by dsimp; omega))
    rw [← hstep]
    exact (hcomm_sig.mul_right (ih2 (s := s') hs' (by dsimp [s']; omega))).mul_right
      hcomm_sig.inv_right

private lemma commute_sigma_rightPureGen_middle {n : ℕ} (k : Fin (n - 1))
    {r s : Fin n} (hrs : r < s) (hr : r.1 < k.1) (hs : k.1 + 1 < s.1) :
    Commute (sigma k) (rightPureGen r s hrs) := by
  induction d1 : k.1 - 1 - r.1 generalizing r with
  | zero =>
    have hk_lt : k.1 - 1 < n := by have := k.2; omega
    have hr_eq : r = ⟨k.1 - 1, hk_lt⟩ := Fin.ext (by dsimp; omega)
    subst hr_eq; exact commute_sigma_rightPureGen_pred_of_lt k (by omega) hs
  | succ d1 ih1 =>
    let r' : Fin n := ⟨r.1 + 1, by have := s.2; omega⟩
    have hr'lt : r' < s := Fin.mk_lt_mk.mpr (by omega)
    have hstep := rightPureGen_step_left (i := r) (j := s) (by omega)
    have hcomm_sig : Commute (sigma k) (sigma ⟨r.1, by have := s.2; omega⟩) :=
      sigma_mul_sigma_comm (Or.inr (by dsimp; omega))
    rw [hstep]
    exact (hcomm_sig.inv_right.mul_right
      (ih1 (r := r') hr'lt (by dsimp [r']; omega) (by dsimp [r']; omega))).mul_right hcomm_sig

/-- Commutativity criterion for `M₅`: `sigma k` commutes with `rightPureGen r s hrs` whenever
`k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1`. -/
theorem commute_sigma_rightPureGen_m5 {n : ℕ} (k : Fin (n - 1)) {r s : Fin n} (hrs : r < s)
    (hk : k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1) :
    Commute (sigma k) (rightPureGen r s hrs) := by
  rcases hk with h1 | ⟨h2, h3⟩ | h4
  · exact commute_sigma_rightPureGen_of_add_one_lt k hrs h1
  · exact commute_sigma_rightPureGen_middle k hrs h2 h3
  · exact commute_sigma_rightPureGen_of_lt k hrs h4

/-- Mixed conjugation `M₅`: `σ_k⁻¹ * A_{r, s} * σ_k = A_{r, s}` when
`k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1`. -/
theorem rightPureGen_conj_sigma_m5 {n : ℕ} (k : Fin (n - 1)) {r s : Fin n} (hrs : r < s)
    (hk : k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1) :
    (sigma k)⁻¹ * rightPureGen r s hrs * sigma k = rightPureGen r s hrs := by
  rw [mul_assoc, ← (commute_sigma_rightPureGen_m5 k hrs hk).eq]; group

/-- Mixed conjugation `M₆`: `σ_i⁻¹ * A_{i, i+1} * σ_i = A_{i, i+1}` for adjacent strands. -/
theorem rightPureGen_conj_sigma_m6 {n : ℕ} (i : Fin (n - 1)) :
    (sigma i)⁻¹ * rightPureGen ⟨i.1, by have := i.2; omega⟩
        ⟨i.1 + 1, by have := i.2; omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)) *
        sigma i =
      rightPureGen ⟨i.1, by have := i.2; omega⟩
        ⟨i.1 + 1, by have := i.2; omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)) := by
  rw [rightPureGen_of_succ _ rfl]; simp only [sq]; group

private lemma commute_rightPureGen_of_forall {n : ℕ} {i j r s : Fin n}
    (hij : i < j) (hrs : r < s)
    (hcomm : ∀ (k : Fin (n - 1)), r.1 ≤ k.1 → k.1 ≤ s.1 - 1 →
      Commute (sigma k) (rightPureGen i j hij)) :
    Commute (rightPureGen r s hrs) (rightPureGen i j hij) := by
  have hds : Commute (descSweep n r.1 (s.1 - 1 - r.1)) (rightPureGen i j hij) := by
    suffices ∀ t, r.1 + t ≤ s.1 - 1 →
        Commute (descSweep n r.1 t) (rightPureGen i j hij) from this _ (by omega)
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hlt : r.1 + t < n - 1 := by have := s.2; omega
      rw [descSweep_succ, sigmaNat_eq_sigma hlt]
      exact (hcomm ⟨r.1 + t, hlt⟩ (by dsimp; omega) (by dsimp; omega)).mul_left (ih (by omega))
  have hsq : Commute (sigma ⟨s.1 - 1, by have := s.2; omega⟩ ^ 2) (rightPureGen i j hij) :=
    (hcomm ⟨s.1 - 1, by have := s.2; omega⟩ (by dsimp; omega) (by dsimp; omega)).pow_left 2
  rw [rightPureGen_def r s hrs]
  exact (hds.inv_left.mul_left hsq).mul_left hds

/-- Artin relation 1 (disjoint pairs `i < j < r < s`): `A_{rs}` commutes with `A_{ij}`. -/
theorem rightPureGen_artin1_disjoint {n : ℕ} {i j r s : Fin n}
    (hij : i < j) (hjr : j < r) (hrs : r < s) :
    rightPureGen r s hrs * rightPureGen i j hij * (rightPureGen r s hrs)⁻¹ =
      rightPureGen i j hij := by
  have hcomm := commute_rightPureGen_of_forall hij hrs fun k hkr _ ↦
    commute_sigma_rightPureGen_m5 k hij (Or.inr (Or.inr (by omega)))
  rw [hcomm.eq]; group

/-- Artin relation 1 (nested pairs `i < r < s < j`): `A_{rs}` commutes with `A_{ij}`. -/
theorem rightPureGen_artin1_nested {n : ℕ} {i r s j : Fin n}
    (hir : i < r) (hrs : r < s) (hsj : s < j) :
    rightPureGen r s hrs * rightPureGen i j (hir.trans (hrs.trans hsj)) *
        (rightPureGen r s hrs)⁻¹ =
      rightPureGen i j (hir.trans (hrs.trans hsj)) := by
  have hcomm := commute_rightPureGen_of_forall (hir.trans (hrs.trans hsj)) hrs fun k hkr hks ↦
    commute_sigma_rightPureGen_m5 k (hir.trans (hrs.trans hsj))
      (Or.inr (Or.inl ⟨by omega, by omega⟩))
  rw [hcomm.eq]; group

/-- Combined Artin relation 1 (`i < r < s < j` or `i < j < r < s`):
`A_{rs} * A_{ij} * A_{rs}⁻¹ = A_{ij}`. -/
theorem rightPureGen_artin1 {n : ℕ} {i j r s : Fin n} (hij : i < j) (hrs : r < s)
    (h : (i < r ∧ s < j) ∨ j < r) :
    rightPureGen r s hrs * rightPureGen i j hij * (rightPureGen r s hrs)⁻¹ =
      rightPureGen i j hij := by
  rcases h with ⟨hir, hsj⟩ | hjr
  · exact rightPureGen_artin1_nested hir hrs hsj
  · exact rightPureGen_artin1_disjoint hij hjr hrs

private lemma rightPureGen_artin2_3_aux {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    (rightPureGen r s hrs * rightPureGen i r hir * (rightPureGen r s hrs)⁻¹ =
      (rightPureGen i s (hir.trans hrs))⁻¹ * rightPureGen i r hir *
        rightPureGen i s (hir.trans hrs)) ∧
    (rightPureGen r s hrs * rightPureGen i s (hir.trans hrs) * (rightPureGen r s hrs)⁻¹ =
      (rightPureGen i s (hir.trans hrs))⁻¹ * (rightPureGen i r hir)⁻¹ *
        rightPureGen i s (hir.trans hrs) * rightPureGen i r hir *
        rightPureGen i s (hir.trans hrs)) := by
  induction d : s.1 - (r.1 + 1) generalizing s with
  | zero =>
    have hr1 : r.1 + 1 < n := by have := s.2; omega
    have hs_eq : s = ⟨r.1 + 1, hr1⟩ := Fin.ext (by dsimp; omega)
    subst hs_eq
    have hadj : rightPureGen r ⟨r.1 + 1, hr1⟩ hrs = sigma ⟨r.1, by omega⟩ ^ 2 :=
      rightPureGen_of_succ hrs rfl
    have hm3 : sigma ⟨r.1, by omega⟩ * rightPureGen i r hir * (sigma ⟨r.1, by omega⟩)⁻¹ =
        rightPureGen i ⟨r.1 + 1, hr1⟩ (hir.trans hrs) := by
      simpa using sigma_conj_rightPureGen_pred (n := n) (i := i) (j := ⟨r.1 + 1, hr1⟩)
        (by dsimp; omega)
    have hm4 := rightPureGen_conj_sigma_m4 hir hr1
    set x := rightPureGen i r hir; set y := rightPureGen i ⟨r.1 + 1, hr1⟩ (hir.trans hrs)
    set σ := sigma (n := n) ⟨r.1, by omega⟩
    have hconj_y : σ * y * σ⁻¹ = y⁻¹ * x * y := by
      calc σ * y * σ⁻¹ = σ * (x⁻¹ * (σ⁻¹ * x * σ) * x) * σ⁻¹ := by rw [hm4]; group
        _ = (σ * x * σ⁻¹)⁻¹ * x * (σ * x * σ⁻¹) := by group
        _ = y⁻¹ * x * y := by rw [hm3]
    have hinv_y : σ * y⁻¹ * σ⁻¹ = y⁻¹ * x⁻¹ * y := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hconj_y
    refine ⟨?_, ?_⟩
    · rw [hadj, sq]; calc (σ * σ) * x * (σ * σ)⁻¹ = σ * (σ * x * σ⁻¹) * σ⁻¹ := by group
        _ = y⁻¹ * x * y := by rw [hm3, hconj_y]
    · rw [hadj, sq]
      calc (σ * σ) * y * (σ * σ)⁻¹ = σ * (y⁻¹ * x * y) * σ⁻¹ := by rw [← hconj_y]; group
        _ = (σ * y⁻¹ * σ⁻¹) * (σ * x * σ⁻¹) * (σ * y * σ⁻¹) := by group
        _ = y⁻¹ * x⁻¹ * y * x * y := by rw [hinv_y, hm3, hconj_y]; group
  | succ k ih =>
    let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
    have hrs' : r < s' := Fin.mk_lt_mk.mpr (by omega)
    obtain ⟨ih2, ih3⟩ := ih (s := s') hrs' (by dsimp [s']; omega)
    let τ := sigma (n := n) ⟨s.1 - 1, by have := s.2; omega⟩
    have hτ_rs : τ * rightPureGen r s' hrs' * τ⁻¹ = rightPureGen r s hrs :=
      sigma_conj_rightPureGen_pred (by omega)
    have hτ_is : τ * rightPureGen i s' (hir.trans hrs') * τ⁻¹ =
        rightPureGen i s (hir.trans hrs) := sigma_conj_rightPureGen_pred (by omega)
    have hτ_ir : τ * rightPureGen i r hir * τ⁻¹ = rightPureGen i r hir := by
      have hc := (commute_sigma_rightPureGen_m5 ⟨s.1 - 1, by have := s.2; omega⟩ hir
        (Or.inr (Or.inr (by dsimp; omega)))).eq
      change τ * rightPureGen i r hir = rightPureGen i r hir * τ at hc; rw [hc]; group
    exact ⟨by simpa only [MulAut.conj_apply, map_mul, map_inv, hτ_rs, hτ_is, hτ_ir] using
        congrArg (MulAut.conj τ) ih2,
      by simpa only [MulAut.conj_apply, map_mul, map_inv, hτ_rs, hτ_is, hτ_ir] using
        congrArg (MulAut.conj τ) ih3⟩

/-- Artin relation 2 (`i < r < s`): `A_{rs} * A_{ir} * A_{rs}⁻¹ = A_{is}⁻¹ * A_{ir} * A_{is}`. -/
theorem rightPureGen_artin2 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    rightPureGen r s hrs * rightPureGen i r hir * (rightPureGen r s hrs)⁻¹ =
      (rightPureGen i s (hir.trans hrs))⁻¹ * rightPureGen i r hir *
        rightPureGen i s (hir.trans hrs) :=
  (rightPureGen_artin2_3_aux hir hrs).1

/-- Artin relation 3 (`i < r < s`):
`A_{rs} * A_{is} * A_{rs}⁻¹ = A_{is}⁻¹ * A_{ir}⁻¹ * A_{is} * A_{ir} * A_{is}`. -/
theorem rightPureGen_artin3 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    rightPureGen r s hrs * rightPureGen i s (hir.trans hrs) * (rightPureGen r s hrs)⁻¹ =
      (rightPureGen i s (hir.trans hrs))⁻¹ * (rightPureGen i r hir)⁻¹ *
        rightPureGen i s (hir.trans hrs) * rightPureGen i r hir *
        rightPureGen i s (hir.trans hrs) :=
  (rightPureGen_artin2_3_aux hir hrs).2

/-- Left-generator underpass formula for `i < r < j`:
`A_{ir} * A_{ij} * A_{ir}⁻¹ = A_{rj}⁻¹ * A_{ij} * A_{rj}`. -/
theorem rightPureGen_conj_rightPureGen_eq_left_underpass {n : ℕ} {i r j : Fin n}
    (hir : i < r) (hrj : r < j) :
    rightPureGen i r hir * rightPureGen i j (hir.trans hrj) * (rightPureGen i r hir)⁻¹ =
      (rightPureGen r j hrj)⁻¹ * rightPureGen i j (hir.trans hrj) * rightPureGen r j hrj := by
  set a := rightPureGen i r hir
  set b := rightPureGen i j (hir.trans hrj)
  set c := rightPureGen r j hrj
  have h2' : c * a = b⁻¹ * a * b * c := by
    calc c * a = (c * a * c⁻¹) * c := by group
      _ = b⁻¹ * a * b * c := by rw [rightPureGen_artin2 hir hrj]
  have h3' : c * b = b⁻¹ * a⁻¹ * b * a * b * c := by
    calc c * b = (c * b * c⁻¹) * c := by group
      _ = b⁻¹ * a⁻¹ * b * a * b * c := by rw [rightPureGen_artin3 hir hrj]
  have hcb : b * c * a = a * b * c := by
    calc b * c * a = b * (c * a) := by group
      _ = a * b * c := by rw [h2']; group
  have hca : c * a * b = a * b * c := by
    calc c * a * b = b⁻¹ * a * b * (c * b) := by rw [h2']; group
      _ = a * b * c := by rw [h3']; group
  calc a * b * a⁻¹ = c⁻¹ * (c * a * b) * a⁻¹ := by group
    _ = c⁻¹ * (b * c * a) * a⁻¹ := by rw [hca, ← hcb]
    _ = c⁻¹ * b * c := by group

/-- Cyclic relation `P₁`: `A_{ij} * A_{rs} = A_{rs} * A_{ij}` for `i < r < s < j` or
`i < j < r < s`. -/
theorem rightPureGen_p1 {n : ℕ} {i j r s : Fin n} (hij : i < j) (hrs : r < s)
    (h : (i < r ∧ s < j) ∨ j < r) :
    rightPureGen i j hij * rightPureGen r s hrs =
      rightPureGen r s hrs * rightPureGen i j hij := by
  calc rightPureGen i j hij * rightPureGen r s hrs
      = (rightPureGen r s hrs * rightPureGen i j hij * (rightPureGen r s hrs)⁻¹) *
          rightPureGen r s hrs := by rw [rightPureGen_artin1 hij hrs h]
    _ = rightPureGen r s hrs * rightPureGen i j hij := by group

/-- Cyclic relation `P₂` (`i < r < s`): `A_{ir} * (A_{is} * A_{rs}) = (A_{is} * A_{rs}) * A_{ir}`.
-/
theorem rightPureGen_p2 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    rightPureGen i r hir * (rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs) =
      (rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs) * rightPureGen i r hir := by
  calc rightPureGen i r hir * (rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs)
      = rightPureGen i s (hir.trans hrs) *
          ((rightPureGen i s (hir.trans hrs))⁻¹ * rightPureGen i r hir *
            rightPureGen i s (hir.trans hrs)) * rightPureGen r s hrs := by group
    _ = rightPureGen i s (hir.trans hrs) *
          (rightPureGen r s hrs * rightPureGen i r hir * (rightPureGen r s hrs)⁻¹) *
          rightPureGen r s hrs := by rw [← rightPureGen_artin2 hir hrs]
    _ = (rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs) * rightPureGen i r hir := by group

/-- Cyclic relation `P₃` (`i < r < s`): `A_{rs} * (A_{ir} * A_{is}) = (A_{ir} * A_{is}) * A_{rs}`.
-/
theorem rightPureGen_p3 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    rightPureGen r s hrs * (rightPureGen i r hir * rightPureGen i s (hir.trans hrs)) =
      (rightPureGen i r hir * rightPureGen i s (hir.trans hrs)) * rightPureGen r s hrs := by
  set a := rightPureGen i r hir
  set b := rightPureGen i s (hir.trans hrs)
  set c := rightPureGen r s hrs
  calc c * (a * b) = (c * a * c⁻¹) * (c * b * c⁻¹) * c := by group
    _ = (b⁻¹ * a * b) * (b⁻¹ * a⁻¹ * b * a * b) * c := by
        rw [rightPureGen_artin2 hir hrs, rightPureGen_artin3 hir hrs]
    _ = (a * b) * c := by group

/-- Cyclic sliding relation `P₄` (`i < r < j < s`):
`(A_{rj} * A_{rs} * A_{rj}⁻¹) * A_{ij} = A_{ij} * (A_{rj} * A_{rs} * A_{rj}⁻¹)`. -/
theorem rightPureGen_p4 {n : ℕ} {i r j s : Fin n}
    (hir : i < r) (hrj : r < j) (hjs : j < s) :
    (rightPureGen r j hrj * rightPureGen r s (hrj.trans hjs) * (rightPureGen r j hrj)⁻¹) *
        rightPureGen i j (hir.trans hrj) =
      rightPureGen i j (hir.trans hrj) *
        (rightPureGen r j hrj * rightPureGen r s (hrj.trans hjs) * (rightPureGen r j hrj)⁻¹) := by
  induction d : s.1 - (j.1 + 1) generalizing s with
  | zero =>
    have hj1 : j.1 + 1 < n := by have := s.2; omega
    have hs_eq : s = ⟨j.1 + 1, hj1⟩ := Fin.ext (by dsimp; omega)
    subst hs_eq
    let τ := sigma (n := n) ⟨j.1, by omega⟩
    have hm4 : τ⁻¹ * rightPureGen r j hrj * τ =
        rightPureGen r j hrj * rightPureGen r ⟨j.1 + 1, hj1⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          (rightPureGen r j hrj)⁻¹ := rightPureGen_conj_sigma_m4 hrj hj1
    have hm3 : τ⁻¹ * rightPureGen i ⟨j.1 + 1, hj1⟩
          (Fin.mk_lt_mk.mpr (by have := hir.trans hrj; omega)) * τ =
        rightPureGen i j (hir.trans hrj) :=
      rightPureGen_conj_sigma_m3 (n := n) (i := i) (j := ⟨j.1 + 1, hj1⟩)
        (by dsimp; have := hir.trans hrj; omega)
    have hcomm1 := rightPureGen_p1 (i := i) (j := ⟨j.1 + 1, hj1⟩) (r := r) (s := j)
      (Fin.mk_lt_mk.mpr (by have := hir.trans hrj; omega)) hrj
      (Or.inl ⟨hir, Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)⟩)
    simpa only [MulAut.conj_apply, map_mul, inv_inv, hm4, hm3] using
      congrArg (MulAut.conj τ⁻¹) hcomm1.symm
  | succ k ih =>
    let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
    have hjs' : j < s' := Fin.mk_lt_mk.mpr (by omega)
    have ih_res := ih (s := s') hjs' (by dsimp [s']; omega)
    let τ := sigma (n := n) ⟨s.1 - 1, by have := s.2; omega⟩
    have hτ_rs : τ * rightPureGen r s' (hrj.trans hjs') * τ⁻¹ =
        rightPureGen r s (hrj.trans hjs) := sigma_conj_rightPureGen_pred (by omega)
    have hτ_comm : ∀ {a : Fin n} (haj : a < j),
        τ * rightPureGen a j haj * τ⁻¹ = rightPureGen a j haj := fun {a} haj ↦ by
      have hc := (commute_sigma_rightPureGen_m5 ⟨s.1 - 1, by have := s.2; omega⟩ haj
        (Or.inr (Or.inr (by dsimp; omega)))).eq
      change τ * rightPureGen a j haj = rightPureGen a j haj * τ at hc
      rw [hc]; group
    simpa only [MulAut.conj_apply, map_mul, map_inv, hτ_rs, hτ_comm hrj,
      hτ_comm (hir.trans hrj)] using congrArg (MulAut.conj τ) ih_res

/-- Alternative cyclic sliding identity (`i < r < j < s`):
`A_{rs} * (A_{ir} * A_{ij} * A_{ir}⁻¹) = (A_{ir} * A_{ij} * A_{ir}⁻¹) * A_{rs}`. -/
theorem rightPureGen_slide_conj {n : ℕ} {i r j s : Fin n}
    (hir : i < r) (hrj : r < j) (hjs : j < s) :
    rightPureGen r s (hrj.trans hjs) *
        (rightPureGen i r hir * rightPureGen i j (hir.trans hrj) * (rightPureGen i r hir)⁻¹) =
      (rightPureGen i r hir * rightPureGen i j (hir.trans hrj) * (rightPureGen i r hir)⁻¹) *
        rightPureGen r s (hrj.trans hjs) := by
  have hp4 := rightPureGen_p4 hir hrj hjs
  rw [rightPureGen_conj_rightPureGen_eq_left_underpass hir hrj]
  set x := rightPureGen r j hrj
  set y := rightPureGen r s (hrj.trans hjs)
  set z := rightPureGen i j (hir.trans hrj)
  calc y * (x⁻¹ * z * x) = x⁻¹ * ((x * y * x⁻¹) * z) * x := by group
    _ = x⁻¹ * (z * (x * y * x⁻¹)) * x := by rw [hp4]
    _ = (x⁻¹ * z * x) * y := by group

/-- Artin relation 4 (`i < r < j < s`): `A_{rs} * A_{ij} * A_{rs}⁻¹` equals
`A_{is}⁻¹ * A_{ir}⁻¹ * A_{is} * A_{ir} * A_{ij} * A_{ir}⁻¹ * A_{is}⁻¹ * A_{ir} * A_{is}`. -/
theorem rightPureGen_artin4 {n : ℕ} {i r j s : Fin n}
    (hir : i < r) (hrj : r < j) (hjs : j < s) :
    rightPureGen r s (hrj.trans hjs) * rightPureGen i j (hir.trans hrj) *
        (rightPureGen r s (hrj.trans hjs))⁻¹ =
      (rightPureGen i s (hir.trans (hrj.trans hjs)))⁻¹ * (rightPureGen i r hir)⁻¹ *
        rightPureGen i s (hir.trans (hrj.trans hjs)) * rightPureGen i r hir *
        rightPureGen i j (hir.trans hrj) *
        (rightPureGen i r hir)⁻¹ * (rightPureGen i s (hir.trans (hrj.trans hjs)))⁻¹ *
        rightPureGen i r hir * rightPureGen i s (hir.trans (hrj.trans hjs)) := by
  have hp2 := rightPureGen_p2 hir (hrj.trans hjs)
  set a := rightPureGen i r hir
  set b := rightPureGen i s (hir.trans (hrj.trans hjs))
  set c := rightPureGen r s (hrj.trans hjs)
  set d := rightPureGen i j (hir.trans hrj)
  have hbc : b⁻¹ * a * b * c = c * a := by
    calc b⁻¹ * a * b * c = b⁻¹ * (a * (b * c)) := by group
      _ = b⁻¹ * ((b * c) * a) := by rw [hp2]
      _ = c * a := by group
  have hcb_inv : c⁻¹ * b⁻¹ * a⁻¹ * b = a⁻¹ * c⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hbc
  calc c * d * c⁻¹
      = (c * (a⁻¹ * c⁻¹)) * (c * (a * d * a⁻¹) * c⁻¹) * (c * a * c⁻¹) := by group
    _ = (c * (c⁻¹ * b⁻¹ * a⁻¹ * b)) * ((a * d * a⁻¹) * c * c⁻¹) *
          ((b⁻¹ * a * b * c) * c⁻¹) := by
        rw [rightPureGen_slide_conj hir hrj hjs, ← hbc, ← hcb_inv]
    _ = b⁻¹ * a⁻¹ * b * a * d * a⁻¹ * b⁻¹ * a * b := by group

end MixedAndArtinRelations

/-! ### 4. Symmetric Generators, `i`-Pure Braids, and General Signed Artin Conjugation -/

section IPureAndGeneralArtin

/-- Symmetric right pure braid generator `A_{min i j, max i j}` for any distinct strands
`i, j : Fin n`. -/
def symPureGen {n : ℕ} (i j : Fin n) (hij : j ≠ i) : BraidGroup n :=
  rightPureGen (min i j) (max i j) (by
    rcases lt_trichotomy i j with h | h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · exact absurd h.symm hij
    · simpa [min_eq_right h.le, max_eq_left h.le] using h)

/-- Defining formula for `symPureGen`. -/
theorem symPureGen_def {n : ℕ} (i j : Fin n) (hij : j ≠ i) :
    symPureGen i j hij =
      rightPureGen (min i j) (max i j) (by
        rcases lt_trichotomy i j with h | h | h
        · simpa [min_eq_left h.le, max_eq_right h.le] using h
        · exact absurd h.symm hij
        · simpa [min_eq_right h.le, max_eq_left h.le] using h) :=
  (rfl)

/-- When `i < j`, `symPureGen i j h` coincides with `rightPureGen i j`. -/
@[simp, grind =]
theorem symPureGen_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    symPureGen i j (ne_of_gt hij) = rightPureGen i j hij := by
  simp only [symPureGen_def, min_eq_left hij.le, max_eq_right hij.le]

/-- When `j < i`, `symPureGen i j h` coincides with `rightPureGen j i`. -/
@[simp, grind =]
theorem symPureGen_of_gt {n : ℕ} {i j : Fin n} (hji : j < i) :
    symPureGen i j (ne_of_lt hji) = rightPureGen j i hji := by
  simp only [symPureGen_def, min_eq_right hji.le, max_eq_left hji.le]

/-- Symmetry of `symPureGen`: `symPureGen i j h = symPureGen j i h.symm`. -/
theorem symPureGen_comm {n : ℕ} {i j : Fin n} (hij : j ≠ i) :
    symPureGen i j hij = symPureGen j i hij.symm := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [symPureGen_of_lt h, symPureGen_of_gt h]
  · exact absurd rfl hij
  · rw [symPureGen_of_gt h, symPureGen_of_lt h]

/-- A braid `b : BraidGroup n` is `i`-pure if it lies in the subgroup generated by
`{symPureGen i j h | j ≠ i}`. -/
def IsIPure {n : ℕ} (i : Fin n) (b : BraidGroup n) : Prop :=
  b ∈ Subgroup.closure {g : BraidGroup n | ∃ (j : Fin n) (h : j ≠ i), g = symPureGen i j h}

/-- Definitional unfolding of `IsIPure`. -/
theorem isIPure_iff {n : ℕ} (i : Fin n) (b : BraidGroup n) :
    IsIPure i b ↔
      b ∈ Subgroup.closure {g : BraidGroup n | ∃ (j : Fin n) (h : j ≠ i), g = symPureGen i j h} :=
  Iff.rfl

/-- Every generator `symPureGen i j h` is `i`-pure. -/
theorem isIPure_symPureGen {n : ℕ} (i j : Fin n) (h : j ≠ i) :
    IsIPure i (symPureGen i j h) :=
  Subgroup.subset_closure ⟨j, h, rfl⟩

/-- Every `rightPureGen i j hij` is `i`-pure. -/
theorem isIPure_rightPureGen_left {n : ℕ} {i j : Fin n} (hij : i < j) :
    IsIPure i (rightPureGen i j hij) := by
  rw [← symPureGen_of_lt hij]; exact isIPure_symPureGen i j (ne_of_gt hij)

/-- Every `rightPureGen r i hri` is `i`-pure. -/
theorem isIPure_rightPureGen_right {n : ℕ} {r i : Fin n} (hri : r < i) :
    IsIPure i (rightPureGen r i hri) := by
  rw [← symPureGen_of_gt hri]; exact isIPure_symPureGen i r (ne_of_lt hri)

/-- `IsIPure i` is closed under multiplication. -/
theorem isIPure_mul {n : ℕ} {i : Fin n} {a b : BraidGroup n}
    (ha : IsIPure i a) (hb : IsIPure i b) : IsIPure i (a * b) :=
  Subgroup.mul_mem _ ha hb

/-- `IsIPure i` is closed under inversion. -/
theorem isIPure_inv {n : ℕ} {i : Fin n} {a : BraidGroup n} (ha : IsIPure i a) :
    IsIPure i a⁻¹ :=
  Subgroup.inv_mem _ ha

/-- `IsIPure i` is closed under integer powers. -/
theorem isIPure_zpow {n : ℕ} {i : Fin n} {a : BraidGroup n} (ha : IsIPure i a) (k : ℤ) :
    IsIPure i (a ^ k) :=
  Subgroup.zpow_mem _ ha k

/-- Permutation sign (`±1`) of the triple `(a, b, c)` relative to natural increasing order. -/
def tripleOrderSign {n : ℕ} (a b c : Fin n) : ℤ :=
  (if b < a then -1 else 1) * (if c < a then -1 else 1) * (if c < b then -1 else 1)

/-- Definitional formula for `tripleOrderSign`. -/
theorem tripleOrderSign_def {n : ℕ} (a b c : Fin n) :
    tripleOrderSign a b c =
      (if b < a then -1 else 1) * (if c < a then -1 else 1) * (if c < b then -1 else 1) :=
  (rfl)

/-- Swapping the last two arguments negates `tripleOrderSign a b c` when `b ≠ c`. -/
theorem tripleOrderSign_swap {n : ℕ} {a b c : Fin n} (hbc : b ≠ c) :
    tripleOrderSign a c b = -tripleOrderSign a b c := by
  simp only [tripleOrderSign_def]
  rcases lt_trichotomy b c with h | rfl | h
  · simp only [h, not_lt.mpr h.le, ↓reduceIte]; ring
  · exact absurd rfl hbc
  · simp only [h, not_lt.mpr h.le, ↓reduceIte]; ring

/-- Separation predicate for two ordered pairs `(i, j)` and `(r, s)` with `i < j` and `r < s`. -/
def PairsSeparate {n : ℕ} (i j r s : Fin n) : Prop :=
  (i < r ∧ r < j ∧ j < s) ∨ (r < i ∧ i < s ∧ s < j)

/-- Definitional unfolding of `PairsSeparate`. -/
theorem pairsSeparate_iff {n : ℕ} (i j r s : Fin n) :
    PairsSeparate i j r s ↔ (i < r ∧ r < j ∧ j < s) ∨ (r < i ∧ i < s ∧ s < j) :=
  Iff.rfl

instance {n : ℕ} (i j r s : Fin n) : Decidable (PairsSeparate i j r s) :=
  decidable_of_iff _ (pairsSeparate_iff i j r s).symm

private lemma artin_r_lt_i_lt_s_cases {n : ℕ} {r i s : Fin n} (hri : r < i) (his : i < s) :
    (rightPureGen r s (hri.trans his) * rightPureGen r i hri *
        (rightPureGen r s (hri.trans his))⁻¹ =
      (rightPureGen r i hri)⁻¹ * (rightPureGen i s his)⁻¹ * rightPureGen r i hri *
        rightPureGen i s his * rightPureGen r i hri) ∧
    ((rightPureGen r s (hri.trans his))⁻¹ * rightPureGen r i hri *
        rightPureGen r s (hri.trans his) =
      rightPureGen i s his * rightPureGen r i hri * (rightPureGen i s his)⁻¹) ∧
    (rightPureGen r s (hri.trans his) * rightPureGen i s his *
        (rightPureGen r s (hri.trans his))⁻¹ =
      (rightPureGen r i hri)⁻¹ * rightPureGen i s his * rightPureGen r i hri) ∧
    ((rightPureGen r s (hri.trans his))⁻¹ * rightPureGen i s his *
        rightPureGen r s (hri.trans his) =
      rightPureGen i s his * rightPureGen r i hri * rightPureGen i s his *
        (rightPureGen r i hri)⁻¹ * (rightPureGen i s his)⁻¹) := by
  have hp2 := rightPureGen_p2 hri his; have hp3 := rightPureGen_p3 hri his
  set x := rightPureGen r i hri; set y := rightPureGen r s (hri.trans his)
  set z := rightPureGen i s his
  have hc3 : y * z * y⁻¹ = x⁻¹ * z * x := by
    calc y * z * y⁻¹ = x⁻¹ * (x * y * z) * y⁻¹ := by group
      _ = x⁻¹ * z * x := by rw [← hp3]; group
  have hc2 : y⁻¹ * x * y = z * x * z⁻¹ := (rightPureGen_artin2 hri his).symm
  have hc1 : y * x * y⁻¹ = x⁻¹ * z⁻¹ * x * z * x := by
    have hzx : y * z * x * y⁻¹ = z * x := by
      calc (y * z * x) * y⁻¹ = x * (y * z * y⁻¹) := by rw [← hp2]; group
        _ = z * x := by rw [hc3]; group
    have hc3i : y * z⁻¹ * y⁻¹ = x⁻¹ * z⁻¹ * x := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hc3
    calc y * x * y⁻¹ = (y * z⁻¹ * y⁻¹) * (y * z * x * y⁻¹) := by group
      _ = x⁻¹ * z⁻¹ * x * z * x := by rw [hc3i, hzx]; group
  have hc4 : y⁻¹ * z * y = z * x * z * x⁻¹ * z⁻¹ := by
    have hzx : y⁻¹ * z * x * y = z * x := by
      calc y⁻¹ * z * x * y = y⁻¹ * (z * (x * y)) := by group
        _ = y⁻¹ * (x * (y * z)) := by rw [hp3, mul_assoc]
        _ = z * x := by rw [hp2]; group
    have hc2i : y⁻¹ * x⁻¹ * y = z * x⁻¹ * z⁻¹ := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hc2
    calc y⁻¹ * z * y = (y⁻¹ * z * x * y) * (y⁻¹ * x⁻¹ * y) := by group
      _ = z * x * z * x⁻¹ * z⁻¹ := by rw [hzx, hc2i]; group
  exact ⟨hc1, hc2, hc3, hc4⟩

private lemma artin_i_lt_r_lt_s_inv_cases {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    ((rightPureGen r s hrs)⁻¹ * rightPureGen i r hir * rightPureGen r s hrs =
      rightPureGen i r hir * rightPureGen i s (hir.trans hrs) * rightPureGen i r hir *
        (rightPureGen i s (hir.trans hrs))⁻¹ * (rightPureGen i r hir)⁻¹) ∧
    ((rightPureGen r s hrs)⁻¹ * rightPureGen i s (hir.trans hrs) * rightPureGen r s hrs =
      rightPureGen i r hir * rightPureGen i s (hir.trans hrs) * (rightPureGen i r hir)⁻¹) := by
  have hp2 := rightPureGen_p2 hir hrs; have hp3 := rightPureGen_p3 hir hrs
  set x := rightPureGen i r hir; set y := rightPureGen i s (hir.trans hrs)
  set z := rightPureGen r s hrs
  have hc2 : z⁻¹ * y * z = x * y * x⁻¹ := by
    calc z⁻¹ * y * z = z⁻¹ * (y * z * x) * x⁻¹ := by group
      _ = z⁻¹ * (x * (y * z)) * x⁻¹ := by rw [hp2]
      _ = x * y * x⁻¹ := by rw [← mul_assoc x y z, ← hp3]; group
  have hc1 : z⁻¹ * x * z = x * y * x * y⁻¹ * x⁻¹ := by
    have hxy : z⁻¹ * (x * y) * z = x * y := by
      calc z⁻¹ * (x * y) * z = z⁻¹ * (x * y * z) := by group
        _ = x * y := by rw [← hp3]; group
    have hinv : z⁻¹ * y⁻¹ * z = x * y⁻¹ * x⁻¹ := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hc2
    calc z⁻¹ * x * z = (z⁻¹ * (x * y) * z) * (z⁻¹ * y⁻¹ * z) := by group
      _ = x * y * x * y⁻¹ * x⁻¹ := by rw [hxy, hinv]; group
  exact ⟨hc1, hc2⟩

private lemma conj_by_slide_inv {G : Type*} [Group G] {c u d : G}
    (hslide : c * (u * d * u⁻¹) = (u * d * u⁻¹) * c) :
    (c⁻¹ * d * c = (c⁻¹ * u * c)⁻¹ * (u * d * u⁻¹) * (c⁻¹ * u * c)) ∧
    (c * d * c⁻¹ = (c * u * c⁻¹)⁻¹ * (u * d * u⁻¹) * (c * u * c⁻¹)) := by
  have h1 : c⁻¹ * (u * d * u⁻¹) * c = u * d * u⁻¹ := by
    calc c⁻¹ * (u * d * u⁻¹) * c = c⁻¹ * ((u * d * u⁻¹) * c) := by group
      _ = u * d * u⁻¹ := by rw [← hslide]; group
  have h2 : c * (u * d * u⁻¹) * c⁻¹ = u * d * u⁻¹ := by rw [hslide]; group
  refine ⟨?_, ?_⟩
  · calc c⁻¹ * d * c = (c⁻¹ * u * c)⁻¹ * (c⁻¹ * (u * d * u⁻¹) * c) * (c⁻¹ * u * c) := by group
      _ = (c⁻¹ * u * c)⁻¹ * (u * d * u⁻¹) * (c⁻¹ * u * c) := by rw [h1]
  · calc c * d * c⁻¹ = (c * u * c⁻¹)⁻¹ * (c * (u * d * u⁻¹) * c⁻¹) * (c * u * c⁻¹) := by group
      _ = (c * u * c⁻¹)⁻¹ * (u * d * u⁻¹) * (c * u * c⁻¹) := by rw [h2]

private lemma conj_zpow_of_conj_eq {G : Type*} [Group G] {c d : G}
    (h : c * d * c⁻¹ = d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    c ^ ε * d * c ^ (-ε) = d := by
  have hc : c * d = d * c := by calc c * d = (c * d * c⁻¹) * c := by group
    _ = d * c := by rw [h]
  rcases hε with rfl | rfl
  · simpa using h
  · simp only [zpow_neg_one, neg_neg, zpow_one]; rw [mul_assoc, ← hc]; group

private lemma conj_eq_swap {G : Type*} [Group G] {a b : G} (h : a * b * a⁻¹ = b) :
    b * a * b⁻¹ = a := by
  have hab : a * b = b * a := by calc a * b = (a * b * a⁻¹) * a := by group
    _ = b * a := by rw [h]
  rw [← hab]; group

private lemma tripleOrderSign_eq_one_iff {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleOrderSign a b c = 1 ↔ (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
  have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
  simp only [tripleOrderSign_def, Fin.lt_def]
  split_ifs <;> constructor <;> intro h
  all_goals first
    | exact absurd h (by decide)
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    | exact (by decide)
    | (exfalso; rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)

/-- Explicit 4-case Artin conjugation formula (`ε = ±1`) when `i ∉ {r, s}` and `(r', s')` is
oriented so that `tripleOrderSign i r' s' = ε`. -/
theorem rightPureGen_conj_rightPureGen_eq_formula {n : ℕ} {i j r s r' s' : Fin n}
    (hij : i < j) (hrs : r < s) (hir : i ≠ r) (his : i ≠ s)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hswap : (r' = r ∧ s' = s) ∨ (r' = s ∧ s' = r))
    (hsgn : tripleOrderSign i r' s' = ε) :
    let Ar' : BraidGroup n := symPureGen i r' (by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Ne.symm (by assumption))
    let As' : BraidGroup n := symPureGen i s' (by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Ne.symm (by assumption))
    rightPureGen r s hrs ^ ε * rightPureGen i j hij * rightPureGen r s hrs ^ (-ε) =
      if j = r' then As' ^ (-ε) * Ar' * As' ^ ε
      else if j = s' then As' ^ (-ε) * Ar' ^ (-ε) * As' * Ar' ^ ε * As' ^ ε
      else if PairsSeparate i j r s then
        As' ^ (-ε) * Ar' ^ (-ε) * As' ^ ε * Ar' ^ ε * rightPureGen i j hij *
          Ar' ^ (-ε) * As' ^ (-ε) * Ar' ^ ε * As' ^ ε
      else rightPureGen i j hij := by
  intro Ar' As'
  have hrs_ne : r ≠ s := hrs.ne
  have hne_swap : ∀ {a b : Fin n}, a ≠ r → a ≠ s → (b = r ∨ b = s) → a ≠ b := by
    rintro a b har has (rfl | rfl) <;> assumption
  have hr'_mem : r' = r ∨ r' = s := by rcases hswap with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hs'_mem : s' = r ∨ s' = s := by rcases hswap with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hdisj : rightPureGen r s hrs * rightPureGen i j hij * (rightPureGen r s hrs)⁻¹ =
      rightPureGen i j hij →
      rightPureGen r s hrs ^ ε * rightPureGen i j hij * rightPureGen r s hrs ^ (-ε) =
        rightPureGen i j hij := fun hc ↦ conj_zpow_of_conj_eq hc hε
  rcases lt_trichotomy i r with hir_lt | rfl | hri_lt
  · have heven : tripleOrderSign i r s = 1 :=
      (tripleOrderSign_eq_one_iff hir his hrs_ne).mpr (Or.inl ⟨hir_lt, hrs⟩)
    have hr's' : (ε = 1 ∧ r' = r ∧ s' = s) ∨ (ε = -1 ∧ r' = s ∧ s' = r) := by
      rcases hε with rfl | rfl <;> rcases hswap with ⟨hr', hs'⟩ | ⟨hr', hs'⟩ <;>
        rw [hr', hs'] at hsgn
      · exact Or.inl ⟨rfl, hr', hs'⟩
      · rw [tripleOrderSign_swap hrs_ne, heven] at hsgn; omega
      · rw [heven] at hsgn; omega
      · exact Or.inr ⟨rfl, hr', hs'⟩
    rcases lt_trichotomy j r with hjr_lt | hjr_eq | hrj_lt
    · simp only [hne_swap hjr_lt.ne (by omega) hr'_mem, hne_swap hjr_lt.ne (by omega) hs'_mem,
        show ¬ PairsSeparate i j r s from by rw [pairsSeparate_iff]; omega, ↓reduceIte]
      exact hdisj (rightPureGen_artin1_disjoint hij hjr_lt hrs)
    · subst hjr_eq
      rcases hr's' with ⟨rfl, hr', hs'⟩ | ⟨rfl, hr', hs'⟩ <;> simp only [Ar', As', hr', hs',
        hrs_ne, ↓reduceIte, symPureGen_of_lt hir_lt, symPureGen_of_lt (hir_lt.trans hrs),
        zpow_one, zpow_neg_one, neg_neg]
      · exact rightPureGen_artin2 hir_lt hrs
      · exact (artin_i_lt_r_lt_s_inv_cases hir_lt hrs).1
    · rcases lt_trichotomy j s with hjs_lt | hjs_eq | hsj_lt
      · simp only [hne_swap hrj_lt.ne.symm hjs_lt.ne hr'_mem,
          hne_swap hrj_lt.ne.symm hjs_lt.ne hs'_mem,
          show PairsSeparate i j r s from Or.inl ⟨hir_lt, hrj_lt, hjs_lt⟩, ↓reduceIte]
        rcases hr's' with ⟨rfl, hr', hs'⟩ | ⟨rfl, hr', hs'⟩ <;> simp only [Ar', As', hr', hs',
          symPureGen_of_lt hir_lt, symPureGen_of_lt (hir_lt.trans hrs),
          zpow_one, zpow_neg_one, neg_neg]
        · exact rightPureGen_artin4 hir_lt hrj_lt hjs_lt
        · rw [(conj_by_slide_inv (rightPureGen_slide_conj hir_lt hrj_lt hjs_lt)).1,
            (artin_i_lt_r_lt_s_inv_cases hir_lt hrs).1]; group
      · subst hjs_eq
        rcases hr's' with ⟨rfl, hr', hs'⟩ | ⟨rfl, hr', hs'⟩ <;> simp only [Ar', As', hr', hs',
          hrs_ne.symm, ↓reduceIte, symPureGen_of_lt hir_lt, symPureGen_of_lt (hir_lt.trans hrs),
          zpow_one, zpow_neg_one, neg_neg]
        · exact rightPureGen_artin3 hir_lt hrs
        · exact (artin_i_lt_r_lt_s_inv_cases hir_lt hrs).2
      · simp only [hne_swap (by omega) hsj_lt.ne.symm hr'_mem,
          hne_swap (by omega) hsj_lt.ne.symm hs'_mem,
          show ¬ PairsSeparate i j r s from by rw [pairsSeparate_iff]; omega, ↓reduceIte]
        exact hdisj (rightPureGen_artin1_nested hir_lt hrs hsj_lt)
  · exact absurd rfl hir
  · rcases lt_trichotomy i s with his_lt | rfl | hsi_lt
    · have hodd : tripleOrderSign i r s = -1 := by
        have h1 : tripleOrderSign i r s ≠ 1 := by
          rw [ne_eq, tripleOrderSign_eq_one_iff hir his hrs_ne]; omega
        simp only [tripleOrderSign_def] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
      have hr's' : (ε = -1 ∧ r' = r ∧ s' = s) ∨ (ε = 1 ∧ r' = s ∧ s' = r) := by
        rcases hε with rfl | rfl <;> rcases hswap with ⟨hr', hs'⟩ | ⟨hr', hs'⟩ <;>
          rw [hr', hs'] at hsgn
        · rw [hodd] at hsgn; omega
        · exact Or.inr ⟨rfl, hr', hs'⟩
        · exact Or.inl ⟨rfl, hr', hs'⟩
        · rw [tripleOrderSign_swap hrs_ne, hodd] at hsgn; omega
      rcases lt_trichotomy j s with hjs_lt | hjs_eq | hsj_lt
      · simp only [hne_swap (by omega) hjs_lt.ne hr'_mem, hne_swap (by omega) hjs_lt.ne hs'_mem,
          show ¬ PairsSeparate i j r s from by rw [pairsSeparate_iff]; omega, ↓reduceIte]
        exact hdisj (conj_eq_swap (rightPureGen_artin1_nested hri_lt hij hjs_lt))
      · subst hjs_eq
        rcases hr's' with ⟨rfl, hr', hs'⟩ | ⟨rfl, hr', hs'⟩ <;> simp only [Ar', As', hr', hs',
          hrs_ne.symm, ↓reduceIte, symPureGen_of_gt hri_lt, symPureGen_of_lt his_lt,
          zpow_one, zpow_neg_one, neg_neg]
        · exact (artin_r_lt_i_lt_s_cases hri_lt his_lt).2.2.2
        · exact (artin_r_lt_i_lt_s_cases hri_lt his_lt).2.2.1
      · simp only [hne_swap (by omega) hsj_lt.ne.symm hr'_mem,
          hne_swap (by omega) hsj_lt.ne.symm hs'_mem,
          show PairsSeparate i j r s from Or.inr ⟨hri_lt, his_lt, hsj_lt⟩, ↓reduceIte]
        have hslide : rightPureGen r s hrs *
            (rightPureGen i s his_lt * rightPureGen i j hij * (rightPureGen i s his_lt)⁻¹) =
            (rightPureGen i s his_lt * rightPureGen i j hij * (rightPureGen i s his_lt)⁻¹) *
            rightPureGen r s hrs := (rightPureGen_p4 hri_lt his_lt hsj_lt).symm
        rcases hr's' with ⟨rfl, hr', hs'⟩ | ⟨rfl, hr', hs'⟩ <;> simp only [Ar', As', hr', hs',
          symPureGen_of_gt hri_lt, symPureGen_of_lt his_lt, zpow_one, zpow_neg_one, neg_neg]
        · rw [(conj_by_slide_inv hslide).1, (artin_r_lt_i_lt_s_cases hri_lt his_lt).2.2.2]; group
        · rw [(conj_by_slide_inv hslide).2, (artin_r_lt_i_lt_s_cases hri_lt his_lt).2.2.1]; group
    · exact absurd rfl his
    · simp only [hne_swap (a := j) (by omega) (by omega) hr'_mem,
        hne_swap (a := j) (by omega) (by omega) hs'_mem,
        show ¬ PairsSeparate i j r s from by rw [pairsSeparate_iff]; omega, ↓reduceIte]
      exact hdisj (conj_eq_swap (rightPureGen_artin1_disjoint hrs hsi_lt hij))

/-- General signed Artin conjugation (`ε = ±1`): `A_{rs}^ε * A_{ij} * A_{rs}^{-ε}` is always
`i`-pure in `BraidGroup n`. -/
theorem rightPureGen_conj_rightPureGen_isIPure {n : ℕ} {i j r s : Fin n}
    (hij : i < j) (hrs : r < s) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsIPure i (rightPureGen r s hrs ^ ε * rightPureGen i j hij * rightPureGen r s hrs ^ (-ε)) := by
  by_cases hir : i = r
  · subst hir
    exact isIPure_mul (isIPure_mul (isIPure_zpow (isIPure_rightPureGen_left hrs) _)
      (isIPure_rightPureGen_left hij)) (isIPure_zpow (isIPure_rightPureGen_left hrs) _)
  · by_cases his : i = s
    · subst his
      exact isIPure_mul (isIPure_mul (isIPure_zpow (isIPure_rightPureGen_right hrs) _)
        (isIPure_rightPureGen_left hij)) (isIPure_zpow (isIPure_rightPureGen_right hrs) _)
    · have hpm : tripleOrderSign i r s = 1 ∨ tripleOrderSign i r s = -1 := by
        simp only [tripleOrderSign_def]; split_ifs <;> omega
      obtain ⟨r', s', hswap, hsgn⟩ :
          ∃ r' s', ((r' = r ∧ s' = s) ∨ (r' = s ∧ s' = r)) ∧ tripleOrderSign i r' s' = ε := by
        by_cases h : tripleOrderSign i r s = ε
        · exact ⟨r, s, Or.inl ⟨rfl, rfl⟩, h⟩
        · refine ⟨s, r, Or.inr ⟨rfl, rfl⟩, ?_⟩
          rw [tripleOrderSign_swap hrs.ne]
          rcases hpm with h1 | h1 <;> rcases hε with rfl | rfl <;> omega
      rw [rightPureGen_conj_rightPureGen_eq_formula hij hrs hir his hε hswap hsgn]
      have hAr' : ∀ h, IsIPure i (symPureGen i r' h) := fun h ↦ isIPure_symPureGen _ _ h
      have hAs' : ∀ h, IsIPure i (symPureGen i s' h) := fun h ↦ isIPure_symPureGen _ _ h
      have hAij := isIPure_rightPureGen_left hij
      split_ifs
      · exact isIPure_mul (isIPure_mul (isIPure_zpow (hAs' _) _) (hAr' _)) (isIPure_zpow (hAs' _) _)
      · exact isIPure_mul (isIPure_mul (isIPure_mul (isIPure_mul (isIPure_zpow (hAs' _) _)
          (isIPure_zpow (hAr' _) _)) (hAs' _)) (isIPure_zpow (hAr' _) _))
          (isIPure_zpow (hAs' _) _)
      · exact isIPure_mul (isIPure_mul (isIPure_mul (isIPure_mul (isIPure_mul (isIPure_mul
          (isIPure_mul (isIPure_mul (isIPure_zpow (hAs' _) _) (isIPure_zpow (hAr' _) _))
          (isIPure_zpow (hAs' _) _)) (isIPure_zpow (hAr' _) _)) hAij) (isIPure_zpow (hAr' _) _))
          (isIPure_zpow (hAs' _) _)) (isIPure_zpow (hAr' _) _)) (isIPure_zpow (hAs' _) _)
      · exact hAij

end IPureAndGeneralArtin

end Papers.arxiv_2609_35340
