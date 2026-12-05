module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2604_08166.SmithNormalFormPID

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FinCases

/-!
# Invariant-Factor Structure Theorem for Finitely Generated Modules over a PID

This module formalizes under standard Lean axioms the existence and associate-uniqueness
classification of finitely generated modules over any principal ideal domain `D` in
`arXiv:2604.08166v1`.

## Main declarations

* `Papers.arxiv_2604_08166.pidBettiNumber`,
  `Papers.arxiv_2604_08166.exists_invariantFactor_pi_decomposition`,
  `Papers.arxiv_2604_08166.exists_invariantFactor_decomposition`,
  `Papers.arxiv_2604_08166.invariantFactor_decomposition_unique`,
  `Papers.arxiv_2604_08166.int_invariantFactor_decomposition_unique`,
  `Papers.arxiv_2604_08166.int_quot_two_nonunique_raw_invariantFactors`: invariant-factor
  existence and uniqueness over a PID, Betti-number invariance and field specialization, positive
  uniqueness over `ℤ`, and associate-uniqueness counterexample over `ℤ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.08166v1`):
* `\label{thm:modules_structure}` and lines 556–569 ->
  `exists_invariantFactor_decomposition`, `exists_invariantFactor_pi_decomposition`,
  `invariantFactor_decomposition_unique`, `pidBettiNumber`, `pidBettiNumber_eq_of_decomposition`,
  `pidBettiNumber_eq_finrank_of_field`, `invariantFactors_empty_of_field`.

## Formalization Notes

* In `\label{thm:modules_structure}` (`arXiv:2604.08166v1`, lines 559–563), uniqueness of the
  torsion coefficients `a₁, …, a_m` is stated as literal sequence equality rather than uniqueness
  up to associates (equality of the principal ideals `(a_j)`). Over `D = ℤ`, both `a = ![2]` and
  `b = ![-2]` satisfy all hypotheses for `M = ℤ ⧸ Ideal.span {(2 : ℤ)}` while `a ≠ b`; see
  `int_quot_two_nonunique_raw_invariantFactors` and the repaired uniqueness theorem
  `invariantFactor_decomposition_unique` (plus `int_invariantFactor_decomposition_unique` under
  positivity).
-/

@[expose] public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2604_08166

/-! ### Invariant-factor structure theorem for finitely generated modules over a PID -/

/-- The **Betti number** (or torsion-free rank) of a `D`-module `M`, defined as the `D`-finrank of
the torsion-free quotient `M ⧸ Submodule.torsion D M`. -/
noncomputable def pidBettiNumber (D M : Type*) [CommRing D] [AddCommGroup M] [Module D M] : ℕ :=
  Module.finrank D (M ⧸ Submodule.torsion D M)

/-- Definitional equation for `pidBettiNumber`. -/
theorem pidBettiNumber_def (D M : Type*) [CommRing D] [AddCommGroup M] [Module D M] :
    pidBettiNumber D M = Module.finrank D (M ⧸ Submodule.torsion D M) :=
  rfl

private def torsionEquivOfLinearEquiv {D M₁ M₂ : Type*} [CommSemiring D]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module D M₁] [Module D M₂] (e : M₁ ≃ₗ[D] M₂) :
    Submodule.torsion D M₁ ≃ₗ[D] Submodule.torsion D M₂ :=
  e.ofSubmodules (Submodule.torsion D M₁) (Submodule.torsion D M₂) (by
    ext y
    constructor
    · rintro ⟨x, ⟨c, hc⟩, rfl⟩
      refine ⟨c, ?_⟩
      rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hc, map_zero]
    · rintro ⟨c, hc⟩
      refine ⟨e.symm y, ⟨c, ?_⟩, e.apply_symm_apply y⟩
      rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hc, map_zero])

private def quotTorsionEquivOfLinearEquiv {D M₁ M₂ : Type*} [CommRing D]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module D M₁] [Module D M₂] (e : M₁ ≃ₗ[D] M₂) :
    (M₁ ⧸ Submodule.torsion D M₁) ≃ₗ[D] (M₂ ⧸ Submodule.torsion D M₂) :=
  Submodule.Quotient.equiv (Submodule.torsion D M₁) (Submodule.torsion D M₂) e (by
    ext y
    constructor
    · rintro ⟨x, ⟨c, hc⟩, rfl⟩
      refine ⟨c, ?_⟩
      rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hc, map_zero]
    · rintro ⟨c, hc⟩
      refine ⟨e.symm y, ⟨c, ?_⟩, e.apply_symm_apply y⟩
      rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hc, map_zero])

/-- Isomorphic `D`-modules have equal Betti numbers. -/
theorem pidBettiNumber_congr {D M₁ M₂ : Type*} [CommRing D]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module D M₁] [Module D M₂] (e : M₁ ≃ₗ[D] M₂) :
    pidBettiNumber D M₁ = pidBettiNumber D M₂ :=
  (quotTorsionEquivOfLinearEquiv e).finrank_eq

private lemma mem_torsion_free_prod_quot_iff {D : Type*} [CommRing D] [IsDomain D]
    {β m : ℕ} {a : Fin m → D} (ha_ne : ∀ j : Fin m, a j ≠ 0)
    (p : (Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})) :
    p ∈ Submodule.torsion D ((Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})) ↔ p.1 = 0 := by
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hc_ne : (c : D) ≠ 0 := nonZeroDivisors.coe_ne_zero c
    have h1 : (c : D) • p.1 = 0 := congrArg Prod.fst hc
    ext i
    exact (mul_eq_zero.mp (congrFun h1 i)).resolve_left hc_ne
  · intro hp1
    let prodA : D := ∏ j : Fin m, a j
    have hprod_ne : prodA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha_ne j
    refine ⟨⟨prodA, mem_nonZeroDivisors_of_ne_zero hprod_ne⟩, ?_⟩
    ext i
    · change prodA * p.1 i = 0
      simp [hp1]
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p.2 i)
      change prodA • p.2 i = 0
      rw [← hr, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) r

private noncomputable def quotTorsionProdEquiv {D : Type*} [CommRing D] [IsDomain D]
    {β m : ℕ} {a : Fin m → D} (ha_ne : ∀ j : Fin m, a j ≠ 0) :
    (((Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})) ⧸
      Submodule.torsion D ((Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j}))) ≃ₗ[D]
      (Fin β → D) := by
  let fstMap := LinearMap.fst D (Fin β → D) (∀ j : Fin m, D ⧸ Ideal.span {a j})
  have hsurj : Function.Surjective fstMap := fun v ↦ ⟨(v, 0), rfl⟩
  have hker : Submodule.torsion D ((Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})) =
      LinearMap.ker fstMap := by
    ext p
    exact mem_torsion_free_prod_quot_iff ha_ne p
  exact (Submodule.quotEquivOfEq _ _ hker).trans (fstMap.quotKerEquivOfSurjective hsurj)

private noncomputable def torsionProdEquiv {D : Type*} [CommRing D] [IsDomain D]
    {β m : ℕ} {a : Fin m → D} (ha_ne : ∀ j : Fin m, a j ≠ 0) :
    (∀ j : Fin m, D ⧸ Ideal.span {a j}) ≃ₗ[D]
      Submodule.torsion D ((Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})) := by
  let inrMap := LinearMap.inr D (Fin β → D) (∀ j : Fin m, D ⧸ Ideal.span {a j})
  have hinj : Function.Injective inrMap := fun x y h ↦ congrArg Prod.snd h
  have hrange : LinearMap.range inrMap =
      Submodule.torsion D ((Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})) := by
    ext p
    rw [mem_torsion_free_prod_quot_iff ha_ne, LinearMap.mem_range]
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ rfl, fun hp1 ↦ ⟨p.2, Prod.ext hp1.symm rfl⟩⟩
  exact (LinearEquiv.ofInjective inrMap hinj).trans (LinearEquiv.ofEq _ _ hrange)

/-- For any invariant-factor decomposition `M ≃ₗ[D] (Fin β → D) × ⨁ j, D ⧸ (a j)` with `a j ≠ 0`,
`pidBettiNumber D M` equals `β`. -/
theorem pidBettiNumber_eq_of_decomposition {D M : Type*} [CommRing D] [IsDomain D]
    [AddCommGroup M] [Module D M] {β m : ℕ} {a : Fin m → D} (ha_ne : ∀ j : Fin m, a j ≠ 0)
    (e : M ≃ₗ[D] (Fin β → D) × (⨁ j : Fin m, D ⧸ Ideal.span {a j})) :
    pidBettiNumber D M = β := by
  let ePi : M ≃ₗ[D] (Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j}) :=
    e.trans (LinearEquiv.prodCongr (LinearEquiv.refl D _)
      (DirectSum.linearEquivFunOnFintype D (Fin m) _))
  rw [pidBettiNumber_congr ePi, pidBettiNumber_def,
    (quotTorsionProdEquiv ha_ne).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Over a field `F`, the torsion submodule vanishes and `pidBettiNumber F M = finrank F M`. -/
@[simp]
theorem pidBettiNumber_eq_finrank_of_field (F M : Type*) [Field F] [AddCommGroup M] [Module F M] :
    pidBettiNumber F M = Module.finrank F M := by
  rw [pidBettiNumber_def]
  have hbot : Submodule.torsion F M = ⊥ :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance
  exact (Submodule.quotEquivOfEqBot (Submodule.torsion F M) hbot).finrank_eq

/-- Over a field `F`, every sequence of nonzero nonunit elements `a : Fin m → F` has length `m = 0`
(so the torsion summand of any finitely generated `F`-vector space is trivial). -/
theorem invariantFactors_empty_of_field {F : Type*} [Field F] {m : ℕ} {a : Fin m → F}
    (ha_ne : ∀ j : Fin m, a j ≠ 0) (ha_nu : ∀ j : Fin m, ¬ IsUnit (a j)) :
    m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · exact False.elim (ha_nu ⟨0, hm⟩ (IsUnit.mk0 _ (ha_ne ⟨0, hm⟩)))

/-- **Existence of the invariant-factor decomposition (product form).** Every finitely generated
module `M` over a principal ideal domain `D` is `D`-linearly equivalent to
`(Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})` for some `β, m : ℕ` and `a : Fin m → D`
with `a j ≠ 0`, `¬ IsUnit (a j)`, and `i ≤ j → a i ∣ a j`. -/
theorem exists_invariantFactor_pi_decomposition {D M : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Finite D M] :
    ∃ (β m : ℕ) (a : Fin m → D),
      (∀ j : Fin m, a j ≠ 0) ∧
      (∀ j : Fin m, ¬ IsUnit (a j)) ∧
      (∀ i j : Fin m, i ≤ j → a i ∣ a j) ∧
      Nonempty (M ≃ₗ[D] (Fin β → D) × (∀ j : Fin m, D ⧸ Ideal.span {a j})) := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := D) (M := M)
  let π : (Fin k → D) →ₗ[D] M := Fintype.linearCombination D s
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [π]
  obtain ⟨l, bKer⟩ := Submodule.basisOfPid (Pi.basisFun D (Fin k)) (LinearMap.ker π)
  let A : Matrix (Fin k) (Fin l) D := Matrix.of fun i j ↦ (bKer j : Fin k → D) i
  have hrangeA : LinearMap.range A.mulVecLin = LinearMap.ker π := by
    ext v
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      have hsum : A.mulVecLin w = ∑ j : Fin l, w j • (bKer j : Fin k → D) := by
        ext i
        simp [A, Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bKer j).property
    · intro hv
      refine ⟨bKer.repr ⟨v, hv⟩, ?_⟩
      ext i
      calc
        A.mulVecLin (bKer.repr ⟨v, hv⟩) i
            = ∑ j : Fin l, (bKer j : Fin k → D) i * bKer.repr ⟨v, hv⟩ j := rfl
        _ = ∑ j : Fin l, bKer.repr ⟨v, hv⟩ j * (bKer j : Fin k → D) i :=
              Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = ((∑ j : Fin l, bKer.repr ⟨v, hv⟩ j • bKer j : ↥(LinearMap.ker π)) :
              Fin k → D) i := by
              rw [Submodule.coe_sum, Finset.sum_apply]
              simp
        _ = v i := by rw [bKer.sum_repr]
  obtain ⟨P, Q, d, hd_ne, hd_dvd, hPAQ⟩ := exists_pid_smithNormalForm A
  let r := A.rank
  have hrk : r ≤ k := (A.rank_le_card_height).trans_eq (Fintype.card_fin k)
  have hrl : r ≤ l := A.rank_le_width
  have hPPinv : (P : Matrix (Fin k) (Fin k) D) * (↑P⁻¹ : Matrix (Fin k) (Fin k) D) = 1 := by
    simp
  have hPinvP : (↑P⁻¹ : Matrix (Fin k) (Fin k) D) * (P : Matrix (Fin k) (Fin k) D) = 1 := by
    simp
  let eP : (Fin k → D) ≃ₗ[D] (Fin k → D) :=
    LinearEquiv.ofLinearMap
      (P : Matrix (Fin k) (Fin k) D).mulVecLin
      (↑P⁻¹ : Matrix (Fin k) (Fin k) D).mulVecLin
      (LinearMap.ext fun v ↦ by
        change (P : Matrix (Fin k) (Fin k) D) *ᵥ ((↑P⁻¹ : Matrix (Fin k) (Fin k) D) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec])
      (LinearMap.ext fun v ↦ by
        change (↑P⁻¹ : Matrix (Fin k) (Fin k) D) *ᵥ ((P : Matrix (Fin k) (Fin k) D) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec])
  have hQQinv : (Q : Matrix (Fin l) (Fin l) D) * (↑Q⁻¹ : Matrix (Fin l) (Fin l) D) = 1 := by
    simp
  have hmap_range : (LinearMap.ker π).map (eP : (Fin k → D) →ₗ[D] (Fin k → D)) =
      LinearMap.range (Matrix.rectDiagonal k l d).mulVecLin := by
    rw [← hrangeA]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      refine ⟨(↑Q⁻¹ : Matrix (Fin l) (Fin l) D) *ᵥ w, ?_⟩
      change Matrix.rectDiagonal k l d *ᵥ ((↑Q⁻¹ : Matrix (Fin l) (Fin l) D) *ᵥ w) =
        (P : Matrix (Fin k) (Fin k) D) *ᵥ (A *ᵥ w)
      rw [← hPAQ, Matrix.mulVec_mulVec,
        Matrix.mul_assoc ((P : Matrix (Fin k) (Fin k) D) * A) (Q : Matrix (Fin l) (Fin l) D)
          (↑Q⁻¹ : Matrix (Fin l) (Fin l) D),
        hQQinv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    · rintro ⟨z, rfl⟩
      refine ⟨A *ᵥ ((Q : Matrix (Fin l) (Fin l) D) *ᵥ z),
        ⟨(Q : Matrix (Fin l) (Fin l) D) *ᵥ z, rfl⟩, ?_⟩
      change (P : Matrix (Fin k) (Fin k) D) *ᵥ (A *ᵥ ((Q : Matrix (Fin l) (Fin l) D) *ᵥ z)) =
        Matrix.rectDiagonal k l d *ᵥ z
      rw [← hPAQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  let e₁ : M ≃ₗ[D] ((Fin k → D) ⧸ LinearMap.range (Matrix.rectDiagonal k l d).mulVecLin) :=
    (π.quotKerEquivOfSurjective hπ_surj).symm.trans
      (Submodule.Quotient.equiv _ _ eP hmap_range)
  let β := k - r
  let Φ : (Fin k → D) →ₗ[D] (Fin β → D) × (∀ i : Fin r, D ⧸ Ideal.span {d i}) :=
    { toFun := fun y ↦
        (fun j : Fin β ↦ y ⟨r + j, by omega⟩,
         fun i : Fin r ↦ Ideal.Quotient.mk (Ideal.span {d i}) (y (Fin.castLE hrk i)))
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by
        ext i
        · simp
        · dsimp
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul] }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨w, q⟩
    choose liftQ hliftQ using fun i : Fin r ↦ Ideal.Quotient.mk_surjective (q i)
    refine ⟨fun t : Fin k ↦ if ht : (t : ℕ) < r then liftQ ⟨t, ht⟩ else w ⟨(t : ℕ) - r, by omega⟩,
      Prod.ext ?_ ?_⟩
    · ext j
      have hnot : ¬ (r + (j : ℕ) < r) := by omega
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hnot, dite_false]
      congr 1
      ext
      dsimp
      omega
    · ext i
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castLE, i.isLt, dite_true]
      exact hliftQ i
  have hΦ_ker : LinearMap.range (Matrix.rectDiagonal k l d).mulVecLin = LinearMap.ker Φ := by
    ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      refine Prod.ext ?_ ?_
      · ext j
        change (Matrix.rectDiagonal k l d *ᵥ z) ⟨r + j, by omega⟩ = 0
        rw [Matrix.rectDiagonal_mulVec_apply]
        have hnot : ¬ (r + (j : ℕ) < r ∧ r + (j : ℕ) < l) := fun h ↦ by omega
        exact dite_eq_right hnot
      · ext i
        change Ideal.Quotient.mk (Ideal.span {d i})
          ((Matrix.rectDiagonal k l d *ᵥ z) (Fin.castLE hrk i)) = 0
        rw [Matrix.rectDiagonal_mulVec_apply,
          dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hrl⟩,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
    · intro hy
      have hy1 : ∀ j : Fin β, y ⟨r + j, by omega⟩ = 0 := congrFun (congrArg Prod.fst hy)
      have hy2 : ∀ i : Fin r, d i ∣ y (Fin.castLE hrk i) := by
        intro i
        have hi := congrFun (congrArg Prod.snd hy) i
        simpa [Φ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using hi
      choose c hc using hy2
      refine ⟨fun s : Fin l ↦ if hs : (s : ℕ) < r then c ⟨s, hs⟩ else 0, ?_⟩
      ext t
      rw [Matrix.mulVecLin_apply, Matrix.rectDiagonal_mulVec_apply]
      by_cases ht : (t : ℕ) < r
      · rw [dite_eq_left ⟨ht, lt_of_lt_of_le ht hrl⟩]
        simp only [ht, dite_true]
        exact (hc ⟨t, ht⟩).symm
      · have hnot : ¬ ((t : ℕ) < r ∧ (t : ℕ) < l) := fun h ↦ ht h.1
        rw [dite_eq_right hnot]
        have hteq : t = ⟨r + ((t : ℕ) - r), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hteq]
        exact (hy1 ⟨(t : ℕ) - r, by omega⟩).symm
  let e₂ := (Submodule.quotEquivOfEq _ _ hΦ_ker).trans (Φ.quotKerEquivOfSurjective hΦ_surj)
  let u := unitPrefixLen d
  have hu : u ≤ r := unitPrefixLen_le d
  let m := r - u
  let a : Fin m → D := fun j ↦ d ⟨u + j, by omega⟩
  have ha_ne : ∀ j : Fin m, a j ≠ 0 := fun j ↦ hd_ne _
  have ha_nu : ∀ j : Fin m, ¬ IsUnit (a j) := by
    intro j hunit
    have hlt := (isUnit_iff_lt_unitPrefixLen hd_dvd ⟨u + j, by omega⟩).mp hunit
    dsimp at hlt
    omega
  have ha_dvd : ∀ i j : Fin m, i ≤ j → a i ∣ a j := fun i j hij ↦
    hd_dvd _ _ (Fin.le_def.mpr (by dsimp; omega))
  have hunit_zero (i : Fin r) (hi : (i : ℕ) < u) (q : D ⧸ Ideal.span {d i}) : q = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_eq_top.mpr
      ((isUnit_iff_lt_unitPrefixLen hd_dvd i).mpr hi)]
    exact Submodule.mem_top
  have hcong : ∀ (q : ∀ i : Fin r, D ⧸ Ideal.span {d i}) (j₁ j₂ : Fin r) (h : j₁ = j₂)
      (hsp : Ideal.span {d j₁} = Ideal.span {d j₂}),
      Submodule.quotEquivOfEq (Ideal.span {d j₁}) (Ideal.span {d j₂}) hsp (q j₁) = q j₂ := by
    rintro q j₁ _ rfl hsp
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q j₁)
    rw [← hx]
    rfl
  have hcong' : ∀ (q' : ∀ j : Fin m, D ⧸ Ideal.span {a j}) (j₁ j₂ : Fin m) (h : j₁ = j₂)
      (hsp : Ideal.span {a j₁} = Ideal.span {a j₂}),
      Submodule.quotEquivOfEq (Ideal.span {a j₁}) (Ideal.span {a j₂}) hsp (q' j₁) = q' j₂ := by
    rintro q' j₁ _ rfl hsp
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q' j₁)
    rw [← hx]
    rfl
  let dropUnits : (∀ i : Fin r, D ⧸ Ideal.span {d i}) ≃ₗ[D]
      (∀ j : Fin m, D ⧸ Ideal.span {a j}) :=
    { toFun := fun q j ↦ q ⟨u + j, by omega⟩
      invFun := fun q' i ↦
        if hi : (i : ℕ) < u then 0
        else Submodule.quotEquivOfEq _ _ (by
            have hieq : (⟨u + ((i : ℕ) - u), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
            exact congrArg (fun t ↦ Ideal.span {d t}) hieq)
          (q' ⟨(i : ℕ) - u, by omega⟩)
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl
      left_inv := fun q ↦ by
        ext i
        by_cases hi : (i : ℕ) < u
        · simp [hi, hunit_zero i hi (q i)]
        · simp only [hi, dite_false]
          have hieq : (⟨u + ((i : ℕ) - u), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
          exact hcong q _ i hieq _
      right_inv := fun q' ↦ by
        ext j
        have hnot : ¬ (u + (j : ℕ) < u) := by omega
        simp only [hnot, dite_false]
        have hjeq : (⟨(u + (j : ℕ)) - u, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        exact hcong' q' _ j hjeq _ }
  exact ⟨β, m, a, ha_ne, ha_nu, ha_dvd,
    ⟨e₁.trans (e₂.trans (LinearEquiv.prodCongr (LinearEquiv.refl D _) dropUnits))⟩⟩

/-- **Structure theorem for finitely generated modules over a PID (existence, direct-sum form).**
Every finitely generated module `M` over a principal ideal domain `D` admits a Betti number `β : ℕ`
and nonzero nonunit invariant factors `a : Fin m → D` with `a₀ ∣ a₁ ∣ ⋯ ∣ a_{m-1}` such that
`M ≃ₗ[D] (Fin β → D) × (⨁ j : Fin m, D ⧸ Ideal.span {a j})`. -/
theorem exists_invariantFactor_decomposition (D M : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [AddCommGroup M] [Module D M] [Module.Finite D M] :
    ∃ (β m : ℕ) (a : Fin m → D),
      (∀ j : Fin m, a j ≠ 0) ∧
      (∀ j : Fin m, ¬ IsUnit (a j)) ∧
      (∀ i j : Fin m, i ≤ j → a i ∣ a j) ∧
      Nonempty (M ≃ₗ[D] (Fin β → D) × (⨁ j : Fin m, D ⧸ Ideal.span {a j})) := by
  obtain ⟨β, m, a, ha_ne, ha_nu, ha_dvd, ⟨e⟩⟩ :=
    exists_invariantFactor_pi_decomposition (D := D) (M := M)
  refine ⟨β, m, a, ha_ne, ha_nu, ha_dvd,
    ⟨e.trans (LinearEquiv.prodCongr (LinearEquiv.refl D _)
      (DirectSum.linearEquivFunOnFintype D (Fin m) _).symm)⟩⟩

/-! #### Primary-layer vector spaces and invariant-factor uniqueness -/

private abbrev pPowRange {D : Type*} [CommRing D] (p : D) (n : ℕ) (N : Type*)
    [AddCommGroup N] [Module D N] : Submodule D N :=
  LinearMap.range ((p ^ n) • LinearMap.id : N →ₗ[D] N)

private abbrev pLayerVec {D : Type*} [CommRing D] (p : D) (n : ℕ) (N : Type*)
    [AddCommGroup N] [Module D N] : Type _ :=
  Submodule.torsionBy D (pPowRange p n N) p

private def pLayerVecCongr {D N₁ N₂ : Type*} [CommRing D]
    [AddCommGroup N₁] [AddCommGroup N₂] [Module D N₁] [Module D N₂]
    (p : D) (n : ℕ) (e : N₁ ≃ₗ[D] N₂) :
    pLayerVec p n N₁ ≃ₗ[D ⧸ Ideal.span {p}] pLayerVec p n N₂ := by
  let eRange : pPowRange p n N₁ ≃ₗ[D] pPowRange p n N₂ :=
    e.ofSubmodules _ _ (by
      ext y
      simp only [pPowRange, Submodule.mem_map, LinearMap.mem_range, LinearMap.smul_apply,
        LinearMap.id_apply]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨e x, by simp⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(p ^ n) • e.symm z, ⟨e.symm z, rfl⟩, by simp⟩)
  let eTors : pLayerVec p n N₁ ≃ₗ[D] pLayerVec p n N₂ :=
    eRange.ofSubmodules _ _ (by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_torsionBy_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← map_smul, hx, map_zero]
      · intro hy
        refine ⟨eRange.symm y, ?_, eRange.apply_symm_apply y⟩
        rw [← map_smul, hy, map_zero])
  exact
    { eTors with
      map_smul' := fun q x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact eTors.map_smul r x }

private noncomputable def pLayerVecPiEquiv {D : Type*} [CommRing D] (p : D) (n m : ℕ)
    (M : Fin m → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module D (M j)] :
    pLayerVec p n (∀ j : Fin m, M j) ≃ₗ[D ⧸ Ideal.span {p}]
      ∀ j : Fin m, pLayerVec p n (M j) :=
  { toFun := fun x j ↦
      ⟨⟨(x.1 : ∀ k, M k) j, by
          obtain ⟨w, hw⟩ := x.1.2
          exact ⟨w j, congrFun hw j⟩⟩,
        by
          ext
          exact congrFun (congrArg Subtype.val x.2) j⟩
    invFun := fun f ↦
      ⟨⟨fun j ↦ ((f j).1 : M j), by
          choose w hw using fun j ↦ (f j).1.2
          exact ⟨w, funext hw⟩⟩,
        by
          ext j
          exact congrArg Subtype.val (f j).2⟩
    map_add' := fun x y ↦ rfl
    map_smul' := fun q x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rfl
    left_inv := fun x ↦ rfl
    right_inv := fun f ↦ rfl }

private lemma exists_pow_mul_not_dvd {D : Type*} [CommRing D] [IsDomain D] {p : D} :
    ∀ (n : ℕ) (a : D), a ≠ 0 → ¬ (p ^ (n + 1) ∣ a) →
      ∃ k ≤ n, ∃ u : D, a = p ^ k * u ∧ ¬ (p ∣ u)
  | 0, a, _, hndvd => ⟨0, le_rfl, a, by simp, by simpa using hndvd⟩
  | n + 1, a, ha, hndvd => by
    by_cases hp : p ∣ a
    · obtain ⟨b, rfl⟩ := hp
      have hb_ne : b ≠ 0 := right_ne_zero_of_mul ha
      have hnb : ¬ (p ^ (n + 1) ∣ b) := by
        rintro ⟨c, rfl⟩
        exact hndvd ⟨c, by ring⟩
      obtain ⟨k, hk, u, rfl, hpu⟩ := exists_pow_mul_not_dvd n b hb_ne hnb
      exact ⟨k + 1, Nat.succ_le_succ hk, u, by ring, hpu⟩
    · exact ⟨0, Nat.zero_le _, a, by simp, hp⟩

private lemma dvd_of_dvd_irreducible_pow_mul {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {p u : D} (hp : Irreducible p) (hpu : ¬ (p ∣ u)) :
    ∀ (k : ℕ) {y : D}, u ∣ p ^ k * y → u ∣ y
  | 0, y, h => by simpa using h
  | k + 1, y, h => by
    let I : Ideal D := Ideal.span ({p, u} : Set D)
    let g : D := Submodule.IsPrincipal.generator I
    obtain ⟨q, hq⟩ : g ∣ p :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (by simp))
    have hg_u : g ∣ u :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (by simp))
    have hg_unit : IsUnit g := by
      rcases hp.isUnit_or_isUnit hq with hu_g | hu_q
      · exact hu_g
      · exfalso
        obtain ⟨q_inv, hq_inv⟩ := hu_q.exists_right_inv
        have hp_dvd_g : p ∣ g := ⟨q_inv, by
          calc
            g = g * (q * q_inv) := by rw [hq_inv, mul_one]
            _ = (g * q) * q_inv := by ring
            _ = p * q_inv := by rw [← hq]⟩
        exact hpu (dvd_trans hp_dvd_g hg_u)
    have h1 : (1 : D) ∈ I := by
      rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
      exact hg_unit.dvd
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨r, s, hrs⟩ := h1
    have hstep : u ∣ p ^ k * y := by
      have hpz : u ∣ p * (p ^ k * y) := by
        simpa [pow_succ', mul_assoc] using h
      obtain ⟨w, hw⟩ := hpz
      refine ⟨r * w + s * (p ^ k * y), ?_⟩
      calc
        p ^ k * y = (r * p + s * u) * (p ^ k * y) := by rw [hrs, one_mul]
        _ = r * (p * (p ^ k * y)) + u * (s * (p ^ k * y)) := by ring
        _ = u * (r * w + s * (p ^ k * y)) := by rw [hw]; ring
    exact dvd_of_dvd_irreducible_pow_mul hp hpu k hstep

private lemma mk_smul_mk {D : Type*} [CommRing D] (I : Ideal D) (r x : D) :
    r • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (r * x) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

private noncomputable def pLayerVecQuotEquivOfDvd {D : Type*} [CommRing D] [IsDomain D]
    {p : D} (hp : Irreducible p) (n : ℕ) {a : D} (ha : a ≠ 0) (hdvd : p ^ (n + 1) ∣ a) :
    (D ⧸ Ideal.span {p}) ≃ₗ[D ⧸ Ideal.span {p}] pLayerVec p n (D ⧸ Ideal.span {a}) := by
  classical
  let c : D := Classical.choose hdvd
  have hca : a = p ^ (n + 1) * c := Classical.choose_spec hdvd
  have hc_ne : c ≠ 0 := fun hc0 ↦ ha (by simp [hca, hc0])
  have hpnc_ne : p ^ n * c ≠ 0 := mul_ne_zero (pow_ne_zero n hp.ne_zero) hc_ne
  let wVal : D ⧸ Ideal.span {a} := Ideal.Quotient.mk (Ideal.span {a}) (p ^ n * c)
  have hw_range : wVal ∈ pPowRange p n (D ⧸ Ideal.span {a}) :=
    ⟨Ideal.Quotient.mk (Ideal.span {a}) c, by
      change (p ^ n) • Ideal.Quotient.mk (Ideal.span {a}) c = wVal
      rw [mk_smul_mk]⟩
  have hw_tors : (⟨wVal, hw_range⟩ : pPowRange p n (D ⧸ Ideal.span {a})) ∈
      Submodule.torsionBy D (pPowRange p n (D ⧸ Ideal.span {a})) p := by
    rw [Submodule.mem_torsionBy_iff]
    refine Subtype.ext ?_
    change p • wVal = 0
    rw [mk_smul_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hca]
    exact ⟨1, by ring⟩
  let w : pLayerVec p n (D ⧸ Ideal.span {a}) := ⟨⟨wVal, hw_range⟩, hw_tors⟩
  let φ₀ : D →ₗ[D] pLayerVec p n (D ⧸ Ideal.span {a}) := LinearMap.toSpanSingleton D _ w
  have hφ₀_surj : Function.Surjective φ₀ := by
    intro z
    obtain ⟨yQ, hyQ⟩ := z.1.2
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yQ
    have hz_val : (z.1 : D ⧸ Ideal.span {a}) = Ideal.Quotient.mk (Ideal.span {a}) (p ^ n * y) := by
      rw [← hyQ]
      change (p ^ n) • Ideal.Quotient.mk (Ideal.span {a}) y = _
      rw [mk_smul_mk]
    have hpz : a ∣ p ^ (n + 1) * y := by
      have hz0 : p • (z.1 : D ⧸ Ideal.span {a}) = 0 := congrArg Subtype.val z.2
      rw [hz_val, mk_smul_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz0
      simpa [pow_succ', mul_assoc] using hz0
    have hc_dvd_y : c ∣ y := by
      rw [hca, mul_dvd_mul_iff_left (pow_ne_zero (n + 1) hp.ne_zero)] at hpz
      exact hpz
    obtain ⟨r, rfl⟩ := hc_dvd_y
    refine ⟨r, ?_⟩
    refine Subtype.ext (Subtype.ext ?_)
    change r • wVal = (z.1 : D ⧸ Ideal.span {a})
    rw [hz_val, mk_smul_mk]
    congr 1
    ring
  have hφ₀_ker : Ideal.span {p} = LinearMap.ker φ₀ := by
    ext r
    rw [Ideal.mem_span_singleton, LinearMap.mem_ker]
    have hrw : φ₀ r = 0 ↔ r • wVal = 0 := by
      constructor
      · intro h
        exact congrArg (fun x ↦ (x.1 : D ⧸ Ideal.span {a})) h
      · intro h
        exact Subtype.ext (Subtype.ext h)
    rw [hrw, mk_smul_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hca]
    have hrew : (p ^ (n + 1) * c ∣ r * (p ^ n * c)) ↔
        ((p ^ n * c) * p ∣ (p ^ n * c) * r) := by
      have h1 : p ^ (n + 1) * c = (p ^ n * c) * p := by ring
      have h2 : r * (p ^ n * c) = (p ^ n * c) * r := by ring
      rw [h1, h2]
    rw [hrew, mul_dvd_mul_iff_left hpnc_ne]
  let eD := (Submodule.quotEquivOfEq _ _ hφ₀_ker).trans (φ₀.quotKerEquivOfSurjective hφ₀_surj)
  exact
    { eD with
      map_smul' := fun q x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact eD.map_smul r x }

private lemma subsingleton_pLayerVec_quot_of_not_dvd {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {p : D} (hp : Irreducible p) (n : ℕ) {a : D} (ha : a ≠ 0)
    (hndvd : ¬ (p ^ (n + 1) ∣ a)) :
    Subsingleton (pLayerVec p n (D ⧸ Ideal.span {a})) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨k, hk, u, hau, hpu⟩ := exists_pow_mul_not_dvd n a ha hndvd
  obtain ⟨yQ, hyQ⟩ := z.1.2
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective yQ
  have hz_val : (z.1 : D ⧸ Ideal.span {a}) = Ideal.Quotient.mk (Ideal.span {a}) (p ^ n * y) := by
    rw [← hyQ]
    change (p ^ n) • Ideal.Quotient.mk (Ideal.span {a}) y = _
    rw [mk_smul_mk]
  have hpz : p ^ k * u ∣ p ^ k * (p ^ (n + 1 - k) * y) := by
    have hz0 : p • (z.1 : D ⧸ Ideal.span {a}) = 0 := congrArg Subtype.val z.2
    change p • (z.1 : D ⧸ Ideal.span {a}) = 0 at hz0
    rw [hz_val, mk_smul_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hau] at hz0
    have hpow : p * (p ^ n * y) = p ^ k * (p ^ (n + 1 - k) * y) := by
      have h1 : k + (n + 1 - k) = n + 1 := by omega
      calc
        p * (p ^ n * y) = p ^ (n + 1) * y := by rw [pow_succ]; ring
        _ = p ^ (k + (n + 1 - k)) * y := by rw [h1]
        _ = p ^ k * (p ^ (n + 1 - k) * y) := by rw [pow_add, mul_assoc]
    rwa [← hpow]
  have hu_dvd : u ∣ y := dvd_of_dvd_irreducible_pow_mul hp hpu (n + 1 - k)
    ((mul_dvd_mul_iff_left (pow_ne_zero k hp.ne_zero)).mp hpz)
  have ha_dvd : a ∣ p ^ n * y := by
    rw [hau]
    exact mul_dvd_mul (pow_dvd_pow p hk) hu_dvd
  refine Subtype.ext (Subtype.ext ?_)
  change (z.1 : D ⧸ Ideal.span {a}) = 0
  rw [hz_val, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ha_dvd

private lemma card_dvd_eq_of_pi_equiv {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {m₁ m₂ : ℕ} {a₁ : Fin m₁ → D} {a₂ : Fin m₂ → D}
    (ha₁_ne : ∀ j, a₁ j ≠ 0) (ha₂_ne : ∀ k, a₂ k ≠ 0)
    (eTors : (∀ j : Fin m₁, D ⧸ Ideal.span {a₁ j}) ≃ₗ[D]
      (∀ k : Fin m₂, D ⧸ Ideal.span {a₂ k}))
    {p : D} (hp : Irreducible p)
    (n : ℕ) [DecidablePred fun x : D ↦ p ^ (n + 1) ∣ x] :
    (Finset.univ.filter fun j : Fin m₁ ↦ p ^ (n + 1) ∣ a₁ j).card =
      (Finset.univ.filter fun k : Fin m₂ ↦ p ^ (n + 1) ∣ a₂ k).card := by
  have hmax : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  let F := D ⧸ Ideal.span {p}
  let _ : Field F := Ideal.Quotient.field (Ideal.span {p})
  have evalSide : ∀ {m : ℕ} (a : Fin m → D), (∀ j, a j ≠ 0) →
      Module.finrank F (pLayerVec p n (∀ j : Fin m, D ⧸ Ideal.span {a j})) =
        (Finset.univ.filter fun j : Fin m ↦ p ^ (n + 1) ∣ a j).card := by
    intro m a ha_ne
    let V : Fin m → Type _ := fun j ↦ pLayerVec p n (D ⧸ Ideal.span {a j})
    have hfin : ∀ j : Fin m, Module.Finite F (V j) := by
      intro j
      by_cases hdvd : p ^ (n + 1) ∣ a j
      · exact Module.Finite.equiv (pLayerVecQuotEquivOfDvd hp n (ha_ne j) hdvd)
      · have hsub := subsingleton_pLayerVec_quot_of_not_dvd hp n (ha_ne j) hdvd
        have hfinSub : Finite (V j) := @Finite.of_subsingleton (V j) hsub
        exact @Module.Finite.of_finite F (V j) _ _ _ hfinSub
    have hprod_fin := (pLayerVecPiEquiv p n m (fun j ↦ D ⧸ Ideal.span {a j})).finrank_eq
    rw [hprod_fin, Module.finrank_pi_fintype (R := F) (M := V), Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hdvd : p ^ (n + 1) ∣ a j
    · rw [ite_eq_left hdvd, ← (pLayerVecQuotEquivOfDvd hp n (ha_ne j) hdvd).finrank_eq,
        Module.finrank_self]
    · rw [ite_eq_right hdvd]
      have hsub := subsingleton_pLayerVec_quot_of_not_dvd hp n (ha_ne j) hdvd
      let _ : Subsingleton (V j) := hsub
      exact Module.finrank_zero_of_subsingleton
  rw [← evalSide a₁ ha₁_ne, ← evalSide a₂ ha₂_ne]
  exact (pLayerVecCongr p n eTors).finrank_eq

/-- **Structure theorem for finitely generated modules over a PID (uniqueness up to associates).**
If `(Fin β₁ → D) × ⨁ j, D ⧸ (a₁ j) ≃ₗ[D] (Fin β₂ → D) × ⨁ k, D ⧸ (a₂ k)` for two sequences `a₁, a₂`
of nonzero nonunit elements forming divisibility chains over a PID `D`, then `β₁ = β₂`, `m₁ = m₂`,
and the invariant factors match up to associates (`Associated` and literal equality of ideals
`Ideal.span {a₁ j} = Ideal.span {a₂ (finCongr hm j)}`). -/
theorem invariantFactor_decomposition_unique {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {β₁ β₂ m₁ m₂ : ℕ} {a₁ : Fin m₁ → D} {a₂ : Fin m₂ → D}
    (ha₁_ne : ∀ j, a₁ j ≠ 0) (ha₁_nu : ∀ j, ¬ IsUnit (a₁ j))
    (ha₁_dvd : ∀ i j, i ≤ j → a₁ i ∣ a₁ j)
    (ha₂_ne : ∀ k, a₂ k ≠ 0) (ha₂_nu : ∀ k, ¬ IsUnit (a₂ k))
    (ha₂_dvd : ∀ i k, i ≤ k → a₂ i ∣ a₂ k)
    (e : ((Fin β₁ → D) × (⨁ j : Fin m₁, D ⧸ Ideal.span {a₁ j})) ≃ₗ[D]
      ((Fin β₂ → D) × (⨁ k : Fin m₂, D ⧸ Ideal.span {a₂ k}))) :
    β₁ = β₂ ∧ ∃ hm : m₁ = m₂, ∀ j : Fin m₁,
      Associated (a₁ j) (a₂ (finCongr hm j)) ∧
      Ideal.span {a₁ j} = Ideal.span {a₂ (finCongr hm j)} := by
  classical
  have hβ : β₁ = β₂ := by
    let M₁ := (Fin β₁ → D) × (⨁ j : Fin m₁, D ⧸ Ideal.span {a₁ j})
    have h1 := pidBettiNumber_eq_of_decomposition ha₁_ne (LinearEquiv.refl D M₁)
    have h2 := pidBettiNumber_eq_of_decomposition ha₂_ne e
    exact h1.symm.trans h2
  let ePi : ((Fin β₁ → D) × (∀ j : Fin m₁, D ⧸ Ideal.span {a₁ j})) ≃ₗ[D]
      ((Fin β₂ → D) × (∀ k : Fin m₂, D ⧸ Ideal.span {a₂ k})) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl D _)
      (DirectSum.linearEquivFunOnFintype D (Fin m₁) _).symm).trans
      (e.trans (LinearEquiv.prodCongr (LinearEquiv.refl D _)
        (DirectSum.linearEquivFunOnFintype D (Fin m₂) _)))
  let eTors : (∀ j : Fin m₁, D ⧸ Ideal.span {a₁ j}) ≃ₗ[D]
      (∀ k : Fin m₂, D ⧸ Ideal.span {a₂ k}) :=
    ((torsionProdEquiv ha₁_ne).trans (torsionEquivOfLinearEquiv ePi)).trans
      (torsionProdEquiv ha₂_ne).symm
  have hm_le_left (hlt : m₁ < m₂) : False := by
    have hm₂_pos : 0 < m₂ := by omega
    obtain ⟨p, hp_irr, hp_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor (ha₂_nu ⟨0, hm₂_pos⟩) (ha₂_ne ⟨0, hm₂_pos⟩)
    have hcard := card_dvd_eq_of_pi_equiv ha₁_ne ha₂_ne eTors hp_irr 0
    have hall : (Finset.univ.filter fun k : Fin m₂ ↦ p ^ 1 ∣ a₂ k) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one, iff_true]
      exact dvd_trans hp_dvd (ha₂_dvd ⟨0, hm₂_pos⟩ k (Fin.le_def.mpr (Nat.zero_le _)))
    have hle : (Finset.univ.filter fun j : Fin m₁ ↦ p ^ 1 ∣ a₁ j).card ≤ m₁ :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m₁)
    rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
    change (Finset.univ.filter fun j : Fin m₁ ↦ p ^ 1 ∣ a₁ j).card = m₂ at hcard
    omega
  have hm_le_right (hlt : m₂ < m₁) : False := by
    have hm₁_pos : 0 < m₁ := by omega
    obtain ⟨p, hp_irr, hp_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor (ha₁_nu ⟨0, hm₁_pos⟩) (ha₁_ne ⟨0, hm₁_pos⟩)
    have hcard := card_dvd_eq_of_pi_equiv ha₁_ne ha₂_ne eTors hp_irr 0
    have hall : (Finset.univ.filter fun j : Fin m₁ ↦ p ^ 1 ∣ a₁ j) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one, iff_true]
      exact dvd_trans hp_dvd (ha₁_dvd ⟨0, hm₁_pos⟩ j (Fin.le_def.mpr (Nat.zero_le _)))
    have hle : (Finset.univ.filter fun k : Fin m₂ ↦ p ^ 1 ∣ a₂ k).card ≤ m₂ :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m₂)
    rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
    change m₁ = (Finset.univ.filter fun k : Fin m₂ ↦ p ^ 1 ∣ a₂ k).card at hcard
    omega
  have hm : m₁ = m₂ := by
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · exact False.elim (hm_le_left hlt)
    · exact heq
    · exact False.elim (hm_le_right hgt)
  subst hm
  refine ⟨hβ, rfl, fun j ↦ ?_⟩
  have hassoc : Associated (a₁ j) (a₂ j) := by
    rw [UniqueFactorizationMonoid.associated_iff_multiplicity_eq (ha₁_ne j) (ha₂_ne j)]
    intro p hp
    have hdvd_iff (n : ℕ) : p ^ (n + 1) ∣ a₁ j ↔ p ^ (n + 1) ∣ a₂ j := by
      let S₁ : Finset (Fin m₁) := Finset.univ.filter fun i ↦ p ^ (n + 1) ∣ a₁ i
      let S₂ : Finset (Fin m₁) := Finset.univ.filter fun i ↦ p ^ (n + 1) ∣ a₂ i
      have hS₁ : ∀ u v : Fin m₁, u ≤ v → u ∈ S₁ → v ∈ S₁ := by
        intro u v huv hu
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact dvd_trans hu (ha₁_dvd u v huv)
      have hS₂ : ∀ u v : Fin m₁, u ≤ v → u ∈ S₂ → v ∈ S₂ := by
        intro u v huv hu
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact dvd_trans hu (ha₂_dvd u v huv)
      have hSeq : S₁ = S₂ := eq_of_isUpperSet_fin_of_card_eq hS₁ hS₂
        (card_dvd_eq_of_pi_equiv ha₁_ne ha₂_ne eTors hp.irreducible n)
      simpa [S₁, S₂] using Finset.ext_iff.mp hSeq j
    have hle_iff (n : ℕ) :
        n + 1 ≤ multiplicity p (a₁ j) ↔ n + 1 ≤ multiplicity p (a₂ j) := by
      rw [← (FiniteMultiplicity.of_prime_left hp (ha₁_ne j)).pow_dvd_iff_le_multiplicity,
        ← (FiniteMultiplicity.of_prime_left hp (ha₂_ne j)).pow_dvd_iff_le_multiplicity]
      exact hdvd_iff n
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := (hle_iff (multiplicity p (a₂ j) - 1)).mpr (by omega)
      omega
    · have h := (hle_iff (multiplicity p (a₁ j) - 1)).mp (by omega)
      omega
  exact ⟨hassoc, Ideal.span_singleton_eq_span_singleton.mpr hassoc⟩

/-- **Literal invariant-factor uniqueness over `ℤ` for positive torsion coefficients.** Requiring
`1 < a j` (`0 < a j` and `¬ IsUnit (a j)`) fixes the sign of each invariant factor over `ℤ`, making
`β`, `m`, and the sequence `a` literally unique. -/
theorem int_invariantFactor_decomposition_unique {β₁ β₂ m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → ℤ} {a₂ : Fin m₂ → ℤ}
    (ha₁_gt : ∀ j, 1 < a₁ j) (ha₁_dvd : ∀ i j, i ≤ j → a₁ i ∣ a₁ j)
    (ha₂_gt : ∀ k, 1 < a₂ k) (ha₂_dvd : ∀ i k, i ≤ k → a₂ i ∣ a₂ k)
    (e : ((Fin β₁ → ℤ) × (⨁ j : Fin m₁, ℤ ⧸ Ideal.span {a₁ j})) ≃ₗ[ℤ]
      ((Fin β₂ → ℤ) × (⨁ k : Fin m₂, ℤ ⧸ Ideal.span {a₂ k}))) :
    β₁ = β₂ ∧ ∃ hm : m₁ = m₂, ∀ j : Fin m₁, a₁ j = a₂ (finCongr hm j) := by
  have ha₁_ne : ∀ j, a₁ j ≠ 0 := fun j ↦ by have := ha₁_gt j; omega
  have ha₂_ne : ∀ k, a₂ k ≠ 0 := fun k ↦ by have := ha₂_gt k; omega
  have ha₁_nu : ∀ j, ¬ IsUnit (a₁ j) := fun j hu ↦ by
    have := ha₁_gt j
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have ha₂_nu : ∀ k, ¬ IsUnit (a₂ k) := fun k hu ↦ by
    have := ha₂_gt k
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  obtain ⟨hβ, hm, hassoc⟩ := invariantFactor_decomposition_unique
    ha₁_ne ha₁_nu ha₁_dvd ha₂_ne ha₂_nu ha₂_dvd e
  refine ⟨hβ, hm, fun j ↦ ?_⟩
  obtain ⟨u, hu⟩ := (hassoc j).1
  have h1 := ha₁_gt j
  have h2 := ha₂_gt (finCongr hm j)
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, mul_one, mul_neg] at hu <;> omega

/-- **Concrete associate-ambiguity counterexample over `ℤ`.** For the finitely generated `ℤ`-module
`M = ℤ ⧸ Ideal.span {(2 : ℤ)}`, both `a₁ = ![2]` and `a₂ = ![-2]` are sequences of nonzero nonunit
elements satisfying `i ≤ j → a i ∣ a j` with
`M ≃ₗ[ℤ] (Fin 0 → ℤ) × (⨁ j : Fin 1, ℤ ⧸ Ideal.span {a j})`, while `a₁ ≠ a₂`. -/
theorem int_quot_two_nonunique_raw_invariantFactors :
    let M := ℤ ⧸ Ideal.span {(2 : ℤ)}
    let a₁ : Fin 1 → ℤ := ![2]
    let a₂ : Fin 1 → ℤ := ![-2]
    Module.Finite ℤ M ∧
      (∀ j, a₁ j ≠ 0) ∧ (∀ j, ¬ IsUnit (a₁ j)) ∧ (∀ i j, i ≤ j → a₁ i ∣ a₁ j) ∧
      (∀ j, a₂ j ≠ 0) ∧ (∀ j, ¬ IsUnit (a₂ j)) ∧ (∀ i j, i ≤ j → a₂ i ∣ a₂ j) ∧
      Nonempty (M ≃ₗ[ℤ] (Fin 0 → ℤ) × (⨁ j : Fin 1, ℤ ⧸ Ideal.span {a₁ j})) ∧
      Nonempty (M ≃ₗ[ℤ] (Fin 0 → ℤ) × (⨁ j : Fin 1, ℤ ⧸ Ideal.span {a₂ j})) ∧
      a₁ ≠ a₂ := by
  intro M a₁ a₂
  have heq_span : Ideal.span {(-2 : ℤ)} = Ideal.span {(2 : ℤ)} := Ideal.span_singleton_neg 2
  let mkEquiv (a : Fin 1 → ℤ) (h : Ideal.span {a 0} = Ideal.span {(2 : ℤ)}) :
      M ≃ₗ[ℤ] (Fin 0 → ℤ) × (⨁ j : Fin 1, ℤ ⧸ Ideal.span {a j}) :=
    let e0 : M ≃ₗ[ℤ] (ℤ ⧸ Ideal.span {a 0}) := Submodule.quotEquivOfEq _ _ h.symm
    let ePi : (ℤ ⧸ Ideal.span {a 0}) ≃ₗ[ℤ] (∀ j : Fin 1, ℤ ⧸ Ideal.span {a j}) :=
      { toFun := fun q j ↦ Submodule.quotEquivOfEq _ _
          (by rw [Subsingleton.elim j 0]) q
        invFun := fun f ↦ f 0
        map_add' := fun x y ↦ by ext j; rw [Subsingleton.elim j 0]; simp
        map_smul' := fun c x ↦ by
          ext j
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          rfl
        left_inv := fun q ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          rfl
        right_inv := fun f ↦ by
          ext j
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f 0)
          change Submodule.quotEquivOfEq _ _ _ (f 0) = f 0
          rw [← hr]
          rfl }
    let eDS : (∀ j : Fin 1, ℤ ⧸ Ideal.span {a j}) ≃ₗ[ℤ]
        (⨁ j : Fin 1, ℤ ⧸ Ideal.span {a j}) :=
      (DirectSum.linearEquivFunOnFintype ℤ (Fin 1) _).symm
    let eZero : (ℤ ⧸ Ideal.span {a 0}) ≃ₗ[ℤ]
        (Fin 0 → ℤ) × (ℤ ⧸ Ideal.span {a 0}) :=
      { toFun := fun q ↦ (0, q)
        invFun := fun p ↦ p.2
        map_add' := fun x y ↦ by ext i <;> [exact i.elim0; simp]
        map_smul' := fun c x ↦ by ext i <;> [exact i.elim0; simp]
        left_inv := fun q ↦ rfl
        right_inv := fun p ↦ by ext i <;> [exact i.elim0; rfl] }
    e0.trans (eZero.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℤ _) (ePi.trans eDS)))
  refine ⟨inferInstance,
    fun j ↦ by fin_cases j; decide,
    fun j hu ↦ by
      fin_cases j
      dsimp [a₁] at hu
      rw [Int.isUnit_iff] at hu
      omega,
    fun i j _ ↦ by rw [Subsingleton.elim i j],
    fun j ↦ by fin_cases j; decide,
    fun j hu ↦ by
      fin_cases j
      dsimp [a₂] at hu
      rw [Int.isUnit_iff] at hu
      omega,
    fun i j _ ↦ by rw [Subsingleton.elim i j],
    ⟨mkEquiv a₁ rfl⟩,
    ⟨mkEquiv a₂ heq_span⟩,
    fun h ↦ by have h0 := congrFun h 0; simp [a₁, a₂] at h0⟩


end arxiv_2604_08166

end Papers
