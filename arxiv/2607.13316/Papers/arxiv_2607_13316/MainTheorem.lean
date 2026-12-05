module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Dlugie, "Braid groups and Burnside
   groups", arXiv:2607.13316, https://arxiv.org/abs/2607.13316. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13316.Defs
public import Papers.arxiv_2607_13316.ModularAction
public import Papers.arxiv_2607_13316.SmallBurnside
public import Papers.arxiv_2607_13316.SplitQuotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Main Theorem and Primitive Burnside Order Corollaries

This module assembles the paper's main structural theorem and its finiteness/order corollaries:

1. **Identification of the mixed commutator subgroup**: combining the modular action
   (`Defs.lean`) with transitivity on conjugacy classes of primitive words (`ModularAction.lean`),
   we prove that for every `d : ℕ`, the mixed commutator subgroup
   `semidirectMixedComm modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d)` equals
   `primitivePowerRelators 2 d`.
2. **Main theorem (`thm:kernel_is_primitive_burnside`)**: applying Proposition
   `prop:braid_4_semidirect` (`braid4EquivSemidirect`) and Lemma
   `lemma:quotient_of_split_sequence` (`semidirectQuotientEquiv`), we construct for every `d : ℕ`
   the split short exact sequence
   `1 → PrimitiveBurnsideGroup 2 d → TruncatedBraidGroup 4 d → TruncatedBraidGroup 3 d → 1`
   and the semidirect product isomorphism
   `truncatedBraid4EquivSemidirect d : TruncatedBraidGroup 4 d ≃*
     PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] TruncatedBraidGroup 3 d`.
   For `d = 0` (the `d = ∞` case with empty torsion relations), this recovers
   `braid4EquivSemidirect`.
3. **Orders and infiniteness (`cor:primitive_Burnside_orders`)**: combining the semidirect product
   cardinality identity with the small-exponent Burnside presentations (`SmallBurnside.lean`) and
   Coxeter's finiteness/order/infiniteness theorems
   (`PaperLib.GroupTheory.Braid.TruncatedBraid`), we prove
   `Nat.card (TruncatedBraidGroup 4 3) = 648`, `Infinite (PrimitiveBurnsideGroup 2 4)`,
   `Infinite (PrimitiveBurnsideGroup 2 5)`, and bundle the full corollary statement.

## Main declarations

* `Papers.arxiv_2607_13316.semidirectMixedComm_modularAction_eq_primitivePowerRelators`
* `Papers.arxiv_2607_13316.inducedModularAction`
* `Papers.arxiv_2607_13316.truncatedBraid4EquivSemidirect`
* `Papers.arxiv_2607_13316.primitiveBurnsideToTruncatedBraid4`
* `Papers.arxiv_2607_13316.kerTruncatedBraid4ToBraid3Equiv`
* `Papers.arxiv_2607_13316.natCard_truncatedBraid_four_eq_mul`
* `Papers.arxiv_2607_13316.natCard_truncatedBraid_four_three`
* `Papers.arxiv_2607_13316.infinite_primitiveBurnside_two_four`
* `Papers.arxiv_2607_13316.infinite_primitiveBurnside_two_five`
* `Papers.arxiv_2607_13316.primitive_burnside_orders`

## Source correspondence

Corresponds to `arXiv:2607.13316v1` (`v1_arXiv.tex`):
* Theorem `thm:kernel_is_primitive_burnside` (lines 52–61, proof lines 215–232)
* Remark on `d = ∞` (lines 153–155, corresponding to `d = 0` with empty torsion relations)
* Corollary `cor:primitive_Burnside_orders` (lines 67–74, proof lines 234–263)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13316

open TauCeti

/-! ### 1. Identifying the Mixed Commutator `[F_2, N]` with Primitive `d`-th Powers -/

section MixedCommIdentification

private lemma modularAction_sigma_zero_pow_acts_trivially_on_primitiveBurnside (d : ℕ) :
    PrimitiveBurnsideGroup.mapAut 2 d
      (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)) ^ d)) = 1 := by
  apply MulEquiv.toMonoidHom_injective
  apply PrimitiveBurnsideGroup.hom_ext
  intro i
  fin_cases i
  · change PrimitiveBurnsideGroup.mapAut 2 d
      (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)) ^ d))
      (PrimitiveBurnsideGroup.of 0) = PrimitiveBurnsideGroup.of 0
    rw [PrimitiveBurnsideGroup.of_def, PrimitiveBurnsideGroup.mapAut_mk,
      modularAction_sigma_zero_pow_of_zero]
  · change PrimitiveBurnsideGroup.mapAut 2 d
      (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)) ^ d))
      (PrimitiveBurnsideGroup.of 1) = PrimitiveBurnsideGroup.of 1
    rw [PrimitiveBurnsideGroup.of_def, PrimitiveBurnsideGroup.mapAut_mk,
      modularAction_sigma_zero_pow_of_one, map_mul, map_pow, map_inv,
      PrimitiveBurnsideGroup.mk_of, inv_pow, PrimitiveBurnsideGroup.of_pow_eq_one,
      inv_one, one_mul]

private lemma relSubgroup_three_le_ker_mapAut_comp_modularAction (d : ℕ) :
    Group.TruncatedBraidGroup.relSubgroup 3 d ≤
      ((PrimitiveBurnsideGroup.mapAut 2 d).comp modularAction).ker := by
  rw [Group.TruncatedBraidGroup.relSubgroup_eq_normalClosure_zero (by decide : 2 ≤ 3)]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ rfl
  change PrimitiveBurnsideGroup.mapAut 2 d
    (modularAction (BraidGroup.sigma (0 : Fin (3 - 1)) ^ d)) = 1
  exact modularAction_sigma_zero_pow_acts_trivially_on_primitiveBurnside d

private lemma mapAut_modularAction_sigma_pow_eq_one (d : ℕ) (i : Fin (3 - 1)) :
    (PrimitiveBurnsideGroup.mapAut 2 d (modularAction (BraidGroup.sigma i))) ^ d = 1 := by
  rw [← map_pow, ← map_pow]
  have hmem : BraidGroup.sigma i ^ d ∈ Group.TruncatedBraidGroup.relSubgroup 3 d := by
    rw [Group.TruncatedBraidGroup.relSubgroup_def]
    exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  exact relSubgroup_three_le_ker_mapAut_comp_modularAction d hmem

/-- The modular action `Br_3 →* Aut(F_2)` descends to a homomorphism
`Br_3(d) →* Aut(PF_2(d))` for every `d : ℕ`. -/
noncomputable def inducedModularAction (d : ℕ) :
    Group.TruncatedBraidGroup 3 d →* MulAut (PrimitiveBurnsideGroup 2 d) :=
  Group.TruncatedBraidGroup.lift
    (fun i : Fin (3 - 1) ↦ PrimitiveBurnsideGroup.mapAut 2 d (modularAction (BraidGroup.sigma i)))
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
    (fun {i j} h ↦ by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        BraidGroup.sigma_braid h])
    (fun i ↦ mapAut_modularAction_sigma_pow_eq_one d i)

/-- Evaluation of `inducedModularAction d` on `TruncatedBraidGroup.mk 3 d b`. -/
@[simp, grind =]
theorem inducedModularAction_mk (d : ℕ) (b : BraidGroup 3) :
    inducedModularAction d (Group.TruncatedBraidGroup.mk 3 d b) =
      PrimitiveBurnsideGroup.mapAut 2 d (modularAction b) := by
  have h : (inducedModularAction d).comp (Group.TruncatedBraidGroup.mk 3 d) =
      (PrimitiveBurnsideGroup.mapAut 2 d).comp modularAction := by
    apply BraidGroup.hom_ext
    intro i
    simp [inducedModularAction]
  exact DFunLike.congr_fun h b

/-- Action of `inducedModularAction d` on `σ₁` fixes `x = of 0`. -/
@[simp]
theorem inducedModularAction_sigma_zero_of_zero (d : ℕ) :
    inducedModularAction d (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1)))
      (PrimitiveBurnsideGroup.of 0) = PrimitiveBurnsideGroup.of 0 := by
  rw [Group.TruncatedBraidGroup.sigma_def, inducedModularAction_mk, PrimitiveBurnsideGroup.of_def,
    PrimitiveBurnsideGroup.mapAut_mk, modularAction_sigma_zero, modularSigma1_of_zero]

/-- Core identification in the proof of Theorem `thm:kernel_is_primitive_burnside`:
for every `d : ℕ`, the mixed commutator subgroup
`[F_2, ⟨⟨σ₁^d⟩⟩]` under the modular action equals `primitivePowerRelators 2 d`. -/
theorem semidirectMixedComm_modularAction_eq_primitivePowerRelators (d : ℕ) :
    semidirectMixedComm modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d) =
      primitivePowerRelators 2 d := by
  apply le_antisymm
  · rw [semidirectMixedComm_le_iff]
    intro w n hn
    have hact : PrimitiveBurnsideGroup.mapAut 2 d (modularAction n) = 1 :=
      relSubgroup_three_le_ker_mapAut_comp_modularAction d hn
    have hmk : PrimitiveBurnsideGroup.mk 2 d (modularAction n w⁻¹) =
        PrimitiveBurnsideGroup.mk 2 d w⁻¹ := by
      rw [← PrimitiveBurnsideGroup.mapAut_mk, hact, MulAut.one_apply]
    have h1 : PrimitiveBurnsideGroup.mk 2 d (w * modularAction n w⁻¹) = 1 := by
      rw [map_mul, hmk, map_inv, mul_inv_cancel]
    rw [← PrimitiveBurnsideGroup.ker_mk 2 d]
    exact h1
  · rw [primitivePowerRelators_def]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨g, hconj⟩ := exists_modularAction_of_zero_isConj hw
    rw [isConj_iff] at hconj
    obtain ⟨c, hc⟩ := hconj
    have hpow_g : (modularAction g (FreeGroup.of 0)) ^ d ∈
        semidirectMixedComm modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d) := by
      let u : FreeGroup (Fin 2) := modularAction g (FreeGroup.of 1)
      let n : BraidGroup 3 := g * (BraidGroup.sigma (0 : Fin (3 - 1)) ^ d) * g⁻¹
      have hσ : BraidGroup.sigma (0 : Fin (3 - 1)) ^ d ∈
          Group.TruncatedBraidGroup.relSubgroup 3 d := by
        rw [Group.TruncatedBraidGroup.relSubgroup_eq_normalClosure_zero (by decide : 2 ≤ 3)]
        exact Subgroup.subset_normalClosure rfl
      have hn : n ∈ Group.TruncatedBraidGroup.relSubgroup 3 d :=
        (inferInstance : (Group.TruncatedBraidGroup.relSubgroup 3 d).Normal).conj_mem _ hσ g
      have hcomm : u * modularAction n u⁻¹ ∈
          semidirectMixedComm modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d) :=
        mul_map_inv_mem_semidirectMixedComm modularAction _ hn
      have hval : modularAction n u =
          (modularAction g (FreeGroup.of 0))⁻¹ ^ d * u := by
        dsimp only [n, u]
        rw [map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self,
          modularAction_sigma_zero_pow_of_one, map_mul, map_pow, map_inv]
      have heq : u * modularAction n u⁻¹ = (modularAction g (FreeGroup.of 0)) ^ d := by
        rw [map_inv, hval, mul_inv_rev, inv_pow, inv_inv]
        group
      rwa [heq] at hcomm
    have hconj_pow : c * (modularAction g (FreeGroup.of 0)) ^ d * c⁻¹ = w ^ d := by
      rw [← conj_pow, hc]
    rw [← hconj_pow]
    exact (inferInstance :
      (semidirectMixedComm modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d)).Normal
        ).conj_mem _ hpow_g c

end MixedCommIdentification

/-! ### 2. Theorem `thm:kernel_is_primitive_burnside`: Split SES and Semidirect Product -/

section MainDecomposition

private lemma relSubgroup_le_ker_mk (n d : ℕ) :
    Group.TruncatedBraidGroup.relSubgroup n d ≤ (Group.TruncatedBraidGroup.mk n d).ker := by
  rw [Group.TruncatedBraidGroup.relSubgroup_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, rfl⟩
  change Group.TruncatedBraidGroup.mk n d (BraidGroup.sigma i ^ d) = 1
  rw [map_pow, Group.TruncatedBraidGroup.mk_sigma, Group.TruncatedBraidGroup.sigma_pow_eq_one]

private lemma normalClosureInr_le_ker_mk_comp_symm (d : ℕ) :
    normalClosureInr modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d) ≤
      ((Group.TruncatedBraidGroup.mk 4 d).comp braid4EquivSemidirect.symm.toMonoidHom).ker := by
  rw [normalClosureInr_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨b, hb, rfl⟩
  change Group.TruncatedBraidGroup.mk 4 d (braid4EquivSemidirect.symm (SemidirectProduct.inr b)) = 1
  rw [braid4EquivSemidirect_symm_inr, ← Group.TruncatedBraidGroup.strandIncl_mk]
  have hb1 : Group.TruncatedBraidGroup.mk 3 d b = 1 := relSubgroup_le_ker_mk 3 d hb
  rw [hb1, map_one]

private noncomputable def quotSemidirectToTruncatedBraid4 (d : ℕ) :
    ((FreeGroup (Fin 2) ⋊[modularAction] BraidGroup 3) ⧸
      normalClosureInr modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d)) →*
      Group.TruncatedBraidGroup 4 d :=
  QuotientGroup.lift
    (normalClosureInr modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d))
    ((Group.TruncatedBraidGroup.mk 4 d).comp braid4EquivSemidirect.symm.toMonoidHom)
    (normalClosureInr_le_ker_mk_comp_symm d)

private noncomputable def mixedCommQuotientEquivPrimitive (d : ℕ) :
    (FreeGroup (Fin 2) ⧸
      semidirectMixedComm modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d)) ≃*
      PrimitiveBurnsideGroup 2 d :=
  QuotientGroup.quotientMulEquivOfEq
    (semidirectMixedComm_modularAction_eq_primitivePowerRelators d)

/-- The canonical homomorphism `PF_2(d) →* Br_4(d)` obtained via Lemma
`lemma:quotient_of_split_sequence` (`semidirectQuotientEquiv`) and the identification
`[F_2, ⟨⟨σ₁^d⟩⟩] = primitivePowerRelators 2 d`. -/
noncomputable def primitiveBurnsideToTruncatedBraid4 (d : ℕ) :
    PrimitiveBurnsideGroup 2 d →* Group.TruncatedBraidGroup 4 d :=
  ((quotSemidirectToTruncatedBraid4 d).comp
    (semidirectQuotientEquiv modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d)
      ).symm.toMonoidHom).comp
    (SemidirectProduct.inl.comp (mixedCommQuotientEquivPrimitive d).symm.toMonoidHom)

private lemma primitiveBurnsideToTruncatedBraid4_mk (d : ℕ) (w : FreeGroup (Fin 2)) :
    primitiveBurnsideToTruncatedBraid4 d (PrimitiveBurnsideGroup.mk 2 d w) =
      Group.TruncatedBraidGroup.mk 4 d (braid4EquivSemidirect.symm (SemidirectProduct.inl w)) := by
  rw [PrimitiveBurnsideGroup.mk_def]
  change quotSemidirectToTruncatedBraid4 d
      ((semidirectQuotientEquiv modularAction (Group.TruncatedBraidGroup.relSubgroup 3 d)).symm
        (SemidirectProduct.inl (QuotientGroup.mk w))) = _
  rw [semidirectQuotientEquiv_symm_inl]
  rfl

/-- Action of `primitiveBurnsideToTruncatedBraid4 d` on `x = of 0`: sends `x ↦ σ₁⁻¹ σ₃`. -/
@[simp, grind =]
theorem primitiveBurnsideToTruncatedBraid4_of_zero (d : ℕ) :
    primitiveBurnsideToTruncatedBraid4 d (PrimitiveBurnsideGroup.of 0) =
      (Group.TruncatedBraidGroup.sigma (0 : Fin (4 - 1)))⁻¹ *
        Group.TruncatedBraidGroup.sigma 2 := by
  rw [PrimitiveBurnsideGroup.of_def, primitiveBurnsideToTruncatedBraid4_mk,
    braid4EquivSemidirect_symm_inl_zero, map_mul, map_inv,
    Group.TruncatedBraidGroup.mk_sigma, Group.TruncatedBraidGroup.mk_sigma]

/-- Action of `primitiveBurnsideToTruncatedBraid4 d` on `y = of 1`: sends
`y ↦ σ₂ (σ₁⁻¹ σ₃) σ₂⁻¹`. -/
@[simp, grind =]
theorem primitiveBurnsideToTruncatedBraid4_of_one (d : ℕ) :
    primitiveBurnsideToTruncatedBraid4 d (PrimitiveBurnsideGroup.of 1) =
      Group.TruncatedBraidGroup.sigma (1 : Fin (4 - 1)) *
        ((Group.TruncatedBraidGroup.sigma 0)⁻¹ * Group.TruncatedBraidGroup.sigma 2) *
        (Group.TruncatedBraidGroup.sigma 1)⁻¹ := by
  rw [PrimitiveBurnsideGroup.of_def, primitiveBurnsideToTruncatedBraid4_mk,
    braid4EquivSemidirect_symm_inl_one, map_mul, map_mul, map_mul, map_inv, map_inv,
    Group.TruncatedBraidGroup.mk_sigma, Group.TruncatedBraidGroup.mk_sigma,
    Group.TruncatedBraidGroup.mk_sigma]

private noncomputable def semidirectToTruncatedBraid4 (d : ℕ) :
    PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] Group.TruncatedBraidGroup 3 d →*
      Group.TruncatedBraidGroup 4 d :=
  SemidirectProduct.lift (primitiveBurnsideToTruncatedBraid4 d)
    (Group.TruncatedBraidGroup.strandIncl (n := 2) (d := d)) fun g ↦ by
      ext k
      obtain ⟨b, rfl⟩ := Group.TruncatedBraidGroup.mk_surjective 3 d g
      obtain ⟨w, rfl⟩ := PrimitiveBurnsideGroup.mk_surjective 2 d k
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inducedModularAction_mk, PrimitiveBurnsideGroup.mapAut_mk,
        Group.TruncatedBraidGroup.strandIncl_mk, primitiveBurnsideToTruncatedBraid4_mk]
      rw [← map_inv, ← map_mul, ← map_mul, ← braid4EquivSemidirect_symm_inr b, ← map_inv,
        ← map_mul, ← map_mul, SemidirectProduct.inl_aut, map_inv]

private lemma inducedModularAction_sigma_zero_pow_of_zero (d m : ℕ) :
    inducedModularAction d (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1)) ^ m)
      (PrimitiveBurnsideGroup.of 0) = PrimitiveBurnsideGroup.of 0 := by
  induction m with
  | zero => simp
  | succ r ihr =>
    rw [pow_succ', map_mul, MulAut.mul_apply, ihr, inducedModularAction_sigma_zero_of_zero]

private lemma semidirect_sigma2_pow (d k : ℕ) :
    ((⟨PrimitiveBurnsideGroup.of 0,
      Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))⟩ :
      PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] Group.TruncatedBraidGroup 3 d)) ^ k =
      ⟨PrimitiveBurnsideGroup.of 0 ^ k,
        Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1)) ^ k⟩ := by
  induction k with
  | zero =>
    ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    ext
    · rw [SemidirectProduct.mul_left, inducedModularAction_sigma_zero_pow_of_zero]
    · rw [SemidirectProduct.mul_right]

private lemma inducedModularAction_sigma_one_of_zero (d : ℕ) :
    inducedModularAction d (Group.TruncatedBraidGroup.sigma (1 : Fin (3 - 1)))
      (PrimitiveBurnsideGroup.of 0) = PrimitiveBurnsideGroup.of 1 := by
  rw [Group.TruncatedBraidGroup.sigma_def, inducedModularAction_mk,
    PrimitiveBurnsideGroup.of_def, PrimitiveBurnsideGroup.mapAut_mk,
    modularAction_sigma_one, modularSigma2_of_zero, PrimitiveBurnsideGroup.mk_of]

private lemma inducedModularAction_sigma_zero_of_one (d : ℕ) :
    inducedModularAction d (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1)))
      (PrimitiveBurnsideGroup.of 1) =
      (PrimitiveBurnsideGroup.of 0)⁻¹ * PrimitiveBurnsideGroup.of 1 := by
  rw [Group.TruncatedBraidGroup.sigma_def, inducedModularAction_mk,
    PrimitiveBurnsideGroup.of_def, PrimitiveBurnsideGroup.mapAut_mk,
    modularAction_sigma_zero, modularSigma1_of_one, map_mul, map_inv,
    PrimitiveBurnsideGroup.mk_of, PrimitiveBurnsideGroup.mk_of]

private lemma inducedModularAction_sigma_zero_symm_of_zero (d : ℕ) :
    (inducedModularAction d (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1)))).symm
      (PrimitiveBurnsideGroup.of 0) = PrimitiveBurnsideGroup.of 0 :=
  (inducedModularAction d (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1)))).symm_apply_eq.mpr
    (inducedModularAction_sigma_zero_of_zero d).symm

private noncomputable def truncatedBraid4Gen (d : ℕ) :
    Fin (4 - 1) →
      PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] Group.TruncatedBraidGroup 3 d
  | ⟨0, _⟩ => SemidirectProduct.inr (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1)))
  | ⟨1, _⟩ => SemidirectProduct.inr (Group.TruncatedBraidGroup.sigma (1 : Fin (3 - 1)))
  | ⟨2, _⟩ => ⟨PrimitiveBurnsideGroup.of 0, Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))⟩

private lemma truncatedBraid4Gen_zero (d : ℕ) :
    truncatedBraid4Gen d 0 =
      SemidirectProduct.inr (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))) := rfl

private lemma truncatedBraid4Gen_one (d : ℕ) :
    truncatedBraid4Gen d 1 =
      SemidirectProduct.inr (Group.TruncatedBraidGroup.sigma (1 : Fin (3 - 1))) := rfl

private lemma truncatedBraid4Gen_two (d : ℕ) :
    truncatedBraid4Gen d 2 =
      ⟨PrimitiveBurnsideGroup.of 0, Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))⟩ := rfl

private noncomputable def truncatedBraid4ToSemidirect (d : ℕ) :
    Group.TruncatedBraidGroup 4 d →*
      PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] Group.TruncatedBraidGroup 3 d :=
  Group.TruncatedBraidGroup.lift (truncatedBraid4Gen d)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j <;> simp at h
      · dsimp [truncatedBraid4Gen]
        ext
        · simp [SemidirectProduct.mul_left]
        · simp [SemidirectProduct.mul_right]
      · dsimp [truncatedBraid4Gen]
        ext
        · simp [SemidirectProduct.mul_left]
        · simp [SemidirectProduct.mul_right])
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j <;> simp at h
      · dsimp [truncatedBraid4Gen]
        simp only [← map_mul]
        congr 1
        exact Group.TruncatedBraidGroup.sigma_braid (Or.inl rfl)
      · dsimp [truncatedBraid4Gen]
        simp only [← map_mul]
        congr 1
        exact Group.TruncatedBraidGroup.sigma_braid (Or.inr rfl)
      · dsimp [truncatedBraid4Gen]
        ext
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, mul_one, map_one,
            map_mul, MulAut.mul_apply, inducedModularAction_sigma_one_of_zero,
            inducedModularAction_sigma_zero_of_one, mul_inv_cancel_left]
        · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr]
          exact Group.TruncatedBraidGroup.sigma_braid (Or.inr rfl)
      · dsimp [truncatedBraid4Gen]
        ext
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, mul_one, map_one,
            map_mul, MulAut.mul_apply, inducedModularAction_sigma_one_of_zero,
            inducedModularAction_sigma_zero_of_one, mul_inv_cancel_left]
        · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr]
          exact Group.TruncatedBraidGroup.sigma_braid (Or.inl rfl))
    (fun i ↦ by
      fin_cases i
      · simp [truncatedBraid4Gen, ← map_pow]
      · simp [truncatedBraid4Gen, ← map_pow]
      · change (⟨PrimitiveBurnsideGroup.of 0,
            Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))⟩ :
            PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d]
              Group.TruncatedBraidGroup 3 d) ^ d = 1
        rw [semidirect_sigma2_pow]
        ext <;> simp)

/-- **Theorem `thm:kernel_is_primitive_burnside` (semidirect product decomposition)**:
for every `d : ℕ`, there is a group isomorphism
`Br_4(d) ≃* PF_2(d) ⋊[inducedModularAction d] Br_3(d)`. -/
noncomputable def truncatedBraid4EquivSemidirect (d : ℕ) :
    Group.TruncatedBraidGroup 4 d ≃*
      PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] Group.TruncatedBraidGroup 3 d :=
  MonoidHom.toMulEquiv (truncatedBraid4ToSemidirect d) (semidirectToTruncatedBraid4 d)
    (by
      apply Group.TruncatedBraidGroup.hom_ext
      intro i
      fin_cases i
      · simp [truncatedBraid4ToSemidirect, truncatedBraid4Gen, semidirectToTruncatedBraid4]
      · simp [truncatedBraid4ToSemidirect, truncatedBraid4Gen, semidirectToTruncatedBraid4]
      · change (semidirectToTruncatedBraid4 d)
            (truncatedBraid4ToSemidirect d (Group.TruncatedBraidGroup.sigma (2 : Fin (4 - 1)))) =
          Group.TruncatedBraidGroup.sigma (2 : Fin (4 - 1))
        rw [truncatedBraid4ToSemidirect, Group.TruncatedBraidGroup.lift_sigma]
        change (semidirectToTruncatedBraid4 d)
            ⟨PrimitiveBurnsideGroup.of 0, Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))⟩ = _
        rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, semidirectToTruncatedBraid4,
          SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
          primitiveBurnsideToTruncatedBraid4_of_zero, Group.TruncatedBraidGroup.strandIncl_sigma]
        have h02 : Group.TruncatedBraidGroup.sigma (d := d) (0 : Fin (4 - 1)) *
            Group.TruncatedBraidGroup.sigma (2 : Fin (4 - 1)) =
            Group.TruncatedBraidGroup.sigma (2 : Fin (4 - 1)) *
            Group.TruncatedBraidGroup.sigma (0 : Fin (4 - 1)) :=
          Group.TruncatedBraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
        change (Group.TruncatedBraidGroup.sigma (0 : Fin (4 - 1)))⁻¹ *
            Group.TruncatedBraidGroup.sigma 2 * Group.TruncatedBraidGroup.sigma 0 = _
        rw [mul_assoc, ← h02, inv_mul_cancel_left])
    (by
      apply SemidirectProduct.hom_ext
      · apply PrimitiveBurnsideGroup.hom_ext
        intro i
        fin_cases i
        · simp only [Fin.zero_eta, MonoidHom.comp_apply, MonoidHom.id_apply,
            semidirectToTruncatedBraid4, SemidirectProduct.lift_inl,
            primitiveBurnsideToTruncatedBraid4_of_zero, map_mul, map_inv]
          ext
          · simp [truncatedBraid4ToSemidirect, truncatedBraid4Gen_zero, truncatedBraid4Gen_two,
              SemidirectProduct.mul_left, inducedModularAction_sigma_zero_symm_of_zero]
          · simp [truncatedBraid4ToSemidirect, truncatedBraid4Gen_zero, truncatedBraid4Gen_two,
              SemidirectProduct.mul_right]
        · simp only [Fin.mk_one, MonoidHom.comp_apply, MonoidHom.id_apply,
            semidirectToTruncatedBraid4, SemidirectProduct.lift_inl,
            primitiveBurnsideToTruncatedBraid4_of_one, map_mul, map_inv]
          ext
          · simp [truncatedBraid4ToSemidirect, truncatedBraid4Gen_zero, truncatedBraid4Gen_one,
              truncatedBraid4Gen_two, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
              inducedModularAction_sigma_zero_symm_of_zero,
              inducedModularAction_sigma_one_of_zero]
          · simp [truncatedBraid4ToSemidirect, truncatedBraid4Gen_zero, truncatedBraid4Gen_one,
              truncatedBraid4Gen_two, SemidirectProduct.mul_right]
      · apply Group.TruncatedBraidGroup.hom_ext
        intro i
        fin_cases i
        · simp [semidirectToTruncatedBraid4, truncatedBraid4ToSemidirect, truncatedBraid4Gen]
        · simp [semidirectToTruncatedBraid4, truncatedBraid4ToSemidirect, truncatedBraid4Gen])

/-- Under `truncatedBraid4EquivSemidirect d`, `σ₁` maps to `inr σ₁`. -/
@[simp, grind =]
theorem truncatedBraid4EquivSemidirect_sigma_zero (d : ℕ) :
    truncatedBraid4EquivSemidirect d (Group.TruncatedBraidGroup.sigma (0 : Fin (4 - 1))) =
      SemidirectProduct.inr (Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))) := by
  simp [truncatedBraid4EquivSemidirect, truncatedBraid4ToSemidirect, truncatedBraid4Gen_zero]

/-- Under `truncatedBraid4EquivSemidirect d`, `σ₂` maps to `inr σ₂`. -/
@[simp, grind =]
theorem truncatedBraid4EquivSemidirect_sigma_one (d : ℕ) :
    truncatedBraid4EquivSemidirect d (Group.TruncatedBraidGroup.sigma (1 : Fin (4 - 1))) =
      SemidirectProduct.inr (Group.TruncatedBraidGroup.sigma (1 : Fin (3 - 1))) := by
  simp [truncatedBraid4EquivSemidirect, truncatedBraid4ToSemidirect, truncatedBraid4Gen_one]

/-- Under `truncatedBraid4EquivSemidirect d`, `σ₃` maps to `⟨x, σ₁⟩`. -/
@[simp, grind =]
theorem truncatedBraid4EquivSemidirect_sigma_two (d : ℕ) :
    truncatedBraid4EquivSemidirect d (Group.TruncatedBraidGroup.sigma (2 : Fin (4 - 1))) =
      ⟨PrimitiveBurnsideGroup.of 0, Group.TruncatedBraidGroup.sigma (0 : Fin (3 - 1))⟩ := by
  simp [truncatedBraid4EquivSemidirect, truncatedBraid4ToSemidirect, truncatedBraid4Gen_two]

/-- Explicit evaluation of `truncatedBraid4EquivSemidirect d` on `mk 4 d b`. -/
@[simp, grind =]
theorem truncatedBraid4EquivSemidirect_mk (d : ℕ) (b : BraidGroup 4) :
    truncatedBraid4EquivSemidirect d (Group.TruncatedBraidGroup.mk 4 d b) =
      ⟨PrimitiveBurnsideGroup.mk 2 d (braid4EquivSemidirect b).left,
        Group.TruncatedBraidGroup.mk 3 d (braid4EquivSemidirect b).right⟩ := by
  let lhs : BraidGroup 4 →*
      PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] Group.TruncatedBraidGroup 3 d :=
    (truncatedBraid4EquivSemidirect d).toMonoidHom.comp (Group.TruncatedBraidGroup.mk 4 d)
  let rhs : BraidGroup 4 →*
      PrimitiveBurnsideGroup 2 d ⋊[inducedModularAction d] Group.TruncatedBraidGroup 3 d :=
    (SemidirectProduct.map (PrimitiveBurnsideGroup.mk 2 d) (Group.TruncatedBraidGroup.mk 3 d)
      (fun g ↦ by
        apply FreeGroup.ext_hom
        intro i
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, inducedModularAction_mk,
          PrimitiveBurnsideGroup.mapAut_mk])).comp braid4EquivSemidirect.toMonoidHom
  have h : lhs = rhs := by
    apply BraidGroup.hom_ext
    intro i
    fin_cases i
    · change lhs (BraidGroup.sigma (0 : Fin (4 - 1))) = rhs (BraidGroup.sigma (0 : Fin (4 - 1)))
      simp only [lhs, rhs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Group.TruncatedBraidGroup.mk_sigma, truncatedBraid4EquivSemidirect_sigma_zero]
      ext <;> simp [SemidirectProduct.map]
    · change lhs (BraidGroup.sigma (1 : Fin (4 - 1))) = rhs (BraidGroup.sigma (1 : Fin (4 - 1)))
      simp only [lhs, rhs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Group.TruncatedBraidGroup.mk_sigma, truncatedBraid4EquivSemidirect_sigma_one]
      ext <;> simp [SemidirectProduct.map]
    · change lhs (BraidGroup.sigma (2 : Fin (4 - 1))) = rhs (BraidGroup.sigma (2 : Fin (4 - 1)))
      simp only [lhs, rhs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Group.TruncatedBraidGroup.mk_sigma, truncatedBraid4EquivSemidirect_sigma_two]
      ext <;> simp [SemidirectProduct.map]
  exact DFunLike.congr_fun h b

/-- Under `truncatedBraid4EquivSemidirect d`, the truncated quotient map
`truncatedBraid4ToBraid3 d` corresponds to `SemidirectProduct.rightHom`. -/
theorem rightHom_comp_truncatedBraid4EquivSemidirect (d : ℕ) :
    SemidirectProduct.rightHom.comp (truncatedBraid4EquivSemidirect d).toMonoidHom =
      truncatedBraid4ToBraid3 d := by
  apply Group.TruncatedBraidGroup.hom_ext
  intro i
  fin_cases i <;> simp [SemidirectProduct.rightHom_eq_right]

/-- Under `truncatedBraid4EquivSemidirect d`, `Group.TruncatedBraidGroup.strandIncl` corresponds to
`SemidirectProduct.inr`. -/
@[simp, grind =]
theorem truncatedBraid4EquivSemidirect_strandIncl (d : ℕ) (b : Group.TruncatedBraidGroup 3 d) :
    truncatedBraid4EquivSemidirect d (Group.TruncatedBraidGroup.strandIncl b) =
      SemidirectProduct.inr b := by
  obtain ⟨b₀, rfl⟩ := Group.TruncatedBraidGroup.mk_surjective 3 d b
  rw [Group.TruncatedBraidGroup.strandIncl_mk, truncatedBraid4EquivSemidirect_mk,
    braid4EquivSemidirect_strandIncl]
  ext <;> simp

/-- `truncatedBraid4EquivSemidirect.symm` restricted to `SemidirectProduct.inl` equals
`primitiveBurnsideToTruncatedBraid4 d`. -/
theorem truncatedBraid4EquivSemidirect_symm_inl (d : ℕ) (k : PrimitiveBurnsideGroup 2 d) :
    (truncatedBraid4EquivSemidirect d).symm (SemidirectProduct.inl k) =
      primitiveBurnsideToTruncatedBraid4 d k := by
  change semidirectToTruncatedBraid4 d (SemidirectProduct.inl k) = _
  simp [semidirectToTruncatedBraid4]

/-- `primitiveBurnsideToTruncatedBraid4 d` is injective. -/
theorem primitiveBurnsideToTruncatedBraid4_injective (d : ℕ) :
    Function.Injective (primitiveBurnsideToTruncatedBraid4 d) := by
  intro k₁ k₂ hk
  have h1 : (truncatedBraid4EquivSemidirect d).symm (SemidirectProduct.inl k₁) =
      (truncatedBraid4EquivSemidirect d).symm (SemidirectProduct.inl k₂) := by
    rw [truncatedBraid4EquivSemidirect_symm_inl, truncatedBraid4EquivSemidirect_symm_inl, hk]
  exact SemidirectProduct.inl_injective ((truncatedBraid4EquivSemidirect d).symm.injective h1)

/-- **Exactness in Theorem `thm:kernel_is_primitive_burnside`**: the range of
`primitiveBurnsideToTruncatedBraid4 d` equals `(truncatedBraid4ToBraid3 d).ker`. -/
theorem range_primitiveBurnsideToTruncatedBraid4 (d : ℕ) :
    (primitiveBurnsideToTruncatedBraid4 d).range = (truncatedBraid4ToBraid3 d).ker := by
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, ← rightHom_comp_truncatedBraid4EquivSemidirect d,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨k, rfl⟩
    rw [← truncatedBraid4EquivSemidirect_symm_inl d k, MulEquiv.apply_symm_apply]
    simp
  · intro hx
    have hmem : truncatedBraid4EquivSemidirect d x ∈ SemidirectProduct.rightHom.ker := hx
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at hmem
    rcases hmem with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← truncatedBraid4EquivSemidirect_symm_inl d k]
    apply (truncatedBraid4EquivSemidirect d).injective
    rw [MulEquiv.apply_symm_apply, hk]

/-- Explicit kernel isomorphism `(truncatedBraid4ToBraid3 d).ker ≃* PrimitiveBurnsideGroup 2 d`. -/
noncomputable def kerTruncatedBraid4ToBraid3Equiv (d : ℕ) :
    (truncatedBraid4ToBraid3 d).ker ≃* PrimitiveBurnsideGroup 2 d :=
  (MulEquiv.subgroupCongr (range_primitiveBurnsideToTruncatedBraid4 d).symm).trans
    (MulEquiv.ofBijective (primitiveBurnsideToTruncatedBraid4 d).rangeRestrict
      ⟨fun _ _ h ↦ primitiveBurnsideToTruncatedBraid4_injective d (congrArg Subtype.val h),
        (primitiveBurnsideToTruncatedBraid4 d).rangeRestrict_surjective⟩).symm

/-- **Theorem `thm:kernel_is_primitive_burnside` (bundled split short exact sequence)**:
for every `d : ℕ`, `1 → PF_2(d) → Br_4(d) → Br_3(d) → 1` is a split short exact sequence. -/
theorem kernel_is_primitive_burnside_split_ses (d : ℕ) :
    Function.Injective (primitiveBurnsideToTruncatedBraid4 d) ∧
      (primitiveBurnsideToTruncatedBraid4 d).range = (truncatedBraid4ToBraid3 d).ker ∧
      Function.Surjective (truncatedBraid4ToBraid3 d) ∧
      (truncatedBraid4ToBraid3 d).comp (Group.TruncatedBraidGroup.strandIncl (n := 2) (d := d)) =
        MonoidHom.id (Group.TruncatedBraidGroup 3 d) :=
  ⟨primitiveBurnsideToTruncatedBraid4_injective d,
    range_primitiveBurnsideToTruncatedBraid4 d,
    truncatedBraid4ToBraid3_surjective d,
    truncatedBraid4ToBraid3_comp_strandIncl d⟩

/-- **Remark (`d = ∞` case, `v1_arXiv.tex:153-155`)**: when `d = 0` (empty torsion relations),
`truncatedBraid4EquivSemidirect 0` agrees with `braid4EquivSemidirect` under the canonical
identifications `TruncatedBraidGroup n 0 ≃* BraidGroup n` and
`PrimitiveBurnsideGroup 2 0 ≃* FreeGroup (Fin 2)`. -/
theorem truncatedBraid4EquivSemidirect_zero_compat (b : BraidGroup 4) :
    PrimitiveBurnsideGroup.zeroEquiv 2
        (truncatedBraid4EquivSemidirect 0 (Group.TruncatedBraidGroup.mk 4 0 b)).left =
      (braid4EquivSemidirect b).left ∧
      Group.TruncatedBraidGroup.zeroEquiv 3
        (truncatedBraid4EquivSemidirect 0 (Group.TruncatedBraidGroup.mk 4 0 b)).right =
      (braid4EquivSemidirect b).right := by
  rw [truncatedBraid4EquivSemidirect_mk]
  refine ⟨PrimitiveBurnsideGroup.zeroEquiv_mk 2 _, ?_⟩
  rw [← Group.TruncatedBraidGroup.zeroEquiv_symm_apply 3]
  exact (Group.TruncatedBraidGroup.zeroEquiv 3).apply_symm_apply _

end MainDecomposition

/-! ### 3. Corollary `cor:primitive_Burnside_orders`: Orders and Infiniteness -/

section OrdersAndInfiniteness

/-- Cardinality multiplication formula from the semidirect product decomposition
`Br_4(d) ≃* PF_2(d) ⋊ Br_3(d)`. -/
theorem natCard_truncatedBraid_four_eq_mul (d : ℕ) :
    Nat.card (Group.TruncatedBraidGroup 4 d) =
      Nat.card (PrimitiveBurnsideGroup 2 d) * Nat.card (Group.TruncatedBraidGroup 3 d) := by
  have heq : Group.TruncatedBraidGroup 4 d ≃
      PrimitiveBurnsideGroup 2 d × Group.TruncatedBraidGroup 3 d :=
    (truncatedBraid4EquivSemidirect d).toEquiv.trans SemidirectProduct.equivProd
  rw [Nat.card_congr heq, Nat.card_prod]

/-- The truncated 4-strand braid group `Br_4(3)` has order `648 = 27 * 24` (Coxeter 1959). -/
theorem natCard_truncatedBraid_four_three :
    Nat.card (Group.TruncatedBraidGroup 4 3) = 648 := by
  rw [natCard_truncatedBraid_four_eq_mul 3, natCard_primitiveBurnside_two_three,
    Group.TruncatedBraidGroup.natCard_three_three]

/-- `PF_2(4)` is infinite: `Br_4(4) ≃* PF_2(4) ⋊ Br_3(4)`, `Br_3(4)` is finite, and `Br_4(4)` is
infinite. -/
theorem infinite_primitiveBurnside_two_four : Infinite (PrimitiveBurnsideGroup 2 4) := by
  have hfin3 : Finite (Group.TruncatedBraidGroup 3 4) :=
    Group.TruncatedBraidGroup.finite_three_of_le_five (by decide) (by decide)
  have hinf4 : Infinite (Group.TruncatedBraidGroup 4 4) :=
    Group.TruncatedBraidGroup.infinite_four_four
  rw [← not_finite_iff_infinite]
  intro hfinP
  have heq : Group.TruncatedBraidGroup 4 4 ≃
      PrimitiveBurnsideGroup 2 4 × Group.TruncatedBraidGroup 3 4 :=
    (truncatedBraid4EquivSemidirect 4).toEquiv.trans SemidirectProduct.equivProd
  exact not_finite_iff_infinite.mpr hinf4 (Finite.of_equiv _ heq.symm)

/-- `PF_2(5)` is infinite: `Br_4(5) ≃* PF_2(5) ⋊ Br_3(5)`, `Br_3(5)` is finite, and `Br_4(5)` is
infinite. -/
theorem infinite_primitiveBurnside_two_five : Infinite (PrimitiveBurnsideGroup 2 5) := by
  have hfin3 : Finite (Group.TruncatedBraidGroup 3 5) :=
    Group.TruncatedBraidGroup.finite_three_of_le_five (by decide) (by decide)
  have hinf4 : Infinite (Group.TruncatedBraidGroup 4 5) :=
    Group.TruncatedBraidGroup.infinite_four_five
  rw [← not_finite_iff_infinite]
  intro hfinP
  have heq : Group.TruncatedBraidGroup 4 5 ≃
      PrimitiveBurnsideGroup 2 5 × Group.TruncatedBraidGroup 3 5 :=
    (truncatedBraid4EquivSemidirect 5).toEquiv.trans SemidirectProduct.equivProd
  exact not_finite_iff_infinite.mpr hinf4 (Finite.of_equiv _ heq.symm)

/-- **Corollary `cor:primitive_Burnside_orders`**:
* `PF_2(2) ≃* F_2(2)` of order `4`;
* `PF_2(3) ≃* F_2(3)` of order `27`;
* `PF_2(4)` and `PF_2(5)` are both infinite groups. -/
theorem primitive_burnside_orders :
    Nonempty (PrimitiveBurnsideGroup 2 2 ≃* FreeBurnsideGroup 2 2) ∧
      Nat.card (PrimitiveBurnsideGroup 2 2) = 4 ∧
      Nonempty (PrimitiveBurnsideGroup 2 3 ≃* FreeBurnsideGroup 2 3) ∧
      Nat.card (PrimitiveBurnsideGroup 2 3) = 27 ∧
      Infinite (PrimitiveBurnsideGroup 2 4) ∧
      Infinite (PrimitiveBurnsideGroup 2 5) :=
  ⟨⟨primitiveBurnside22Equiv⟩, natCard_primitiveBurnside_two_two,
    ⟨primitiveBurnside23Equiv⟩, natCard_primitiveBurnside_two_three,
    infinite_primitiveBurnside_two_four, infinite_primitiveBurnside_two_five⟩

end OrdersAndInfiniteness

end Papers.arxiv_2607_13316
