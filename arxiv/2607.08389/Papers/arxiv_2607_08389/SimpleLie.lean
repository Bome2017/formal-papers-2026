module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import Papers.arxiv_2607_08389.Constructions
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Algebra.Lie.Cohomology.CommutativeTwoCocycle
import PaperLib.Algebra.Lie.UnitarySimple
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Trace
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
import TauCeti.Algebra.Lie.Whitehead

/-!
# Compatible $q$-Pre-Lie Structures on Simple Lie Algebras (Section 4.1)

This module formalizes Section 4.1 of Chengyang Lu and Yanyong Hong, "On $q$-pre-Lie algebras"
(`arXiv:2607.08389v3`), proved over standard Lean axioms. Specifically, it establishes Helmstetter's
obstruction (`\cite[Corollary 21]{He}`) against compatible $1$-pre-Lie structures on nonzero
finite-dimensional Lie algebras with nondegenerate Killing form (and simple Lie algebras), and
proves Theorem `\ref{thm:classification-not-sl2}` classifying all compatible $q$-pre-Lie algebra
structures on finite-dimensional simple Lie algebras over an algebraically closed field of
characteristic zero not isomorphic to $\mathfrak{sl}_2$.

## Main declarations

* `not_equiv_sl3_sl2`: non-isomorphism of `SpecialLinear.sl (Fin 3) ℂ` and
  `SpecialLinear.sl (Fin 2) ℂ` via `TauCeti.finrank_sl` (`8 ≠ 3`).
* `not_exists_isCompatibleQPreLie_one_of_isKilling`,
  `not_exists_isCompatibleQPreLie_one_of_isSimple`: Helmstetter's obstruction
  (`\cite[Corollary 21]{He}`) proving no nonzero finite-dimensional Lie algebra with nondegenerate
  Killing form (in particular, no finite-dimensional simple Lie algebra) over a field of
  characteristic zero admits a compatible $1$-pre-Lie algebra structure.
* `eq_halfBracketMul_of_isCompatibleQPreLie_of_isSimple_not_sl2`,
  `isCompatibleQPreLie_iff_of_isSimple_not_sl2`,
  `exists_isCompatibleQPreLie_iff_of_isSimple_not_sl2`: Theorem `\ref{thm:classification-not-sl2}`,
  proving that on a finite-dimensional simple Lie algebra `L ≇ sl₂(K)` over an algebraically closed
  field of characteristic zero, a compatible $q$-pre-Lie structure exists iff `q = 2`, in which
  case it is uniquely `halfBracketMul`.
* `nonvacuity_simple_ne_sl2`, `sl3_isCompatibleQPreLie_iff`: non-vacuity witness using
  `SpecialLinear.sl (Fin 3) ℂ`, `LieAlgebra.SpecialLinear.isSimple_sl`, and
  `TauCeti.specialLinearDiagonalCartan 2 ℂ`, together with the concrete specialization to
  `SpecialLinear.sl (Fin 3) ℂ`.

## Source correspondence

* `q-pre-Lie_algebras-11-13-Final-1.tex` (`arXiv:2607.08389v3`):
  Section 4.1 (lines 1507–1551), Theorem `\label{thm:classification-not-sl2}` and
  `\cite[Corollary 21]{He}`.
-/

public section

namespace Papers.arxiv_2607_08389

open LieAlgebra LieModule LinearMap Module

/-- `SpecialLinear.sl (Fin 3) ℂ` is not isomorphic as a complex Lie algebra to
`SpecialLinear.sl (Fin 2) ℂ`. -/
theorem not_equiv_sl3_sl2 :
    IsEmpty (SpecialLinear.sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) := by
  refine ⟨fun e ↦ ?_⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [TauCeti.finrank_sl ℂ (Fin 3), TauCeti.finrank_sl ℂ (Fin 2)] at h
  norm_num [Fintype.card_fin] at h

section HelmstetterObstruction

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma trace_lieHom_eq_zero_of_derivedSeries_one_eq_top {K L M : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤) (f : L →ₗ⁅K⁆ Module.End K M) (x : L) :
    LinearMap.trace K M (f x) = 0 := by
  have hx : x ∈ Submodule.span K {⁅a, b⁆ | (a : L) (b : L)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq, hL]
    simp
  induction hx using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨y, z, rfl⟩ := hb
    rw [LieHom.map_lie, LinearMap.trace_lie]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | smul r u _ hu => rw [map_smul, map_smul, hu, smul_zero]

/-- Helmstetter's obstruction (`\cite[Corollary 21]{He}`): a nonzero finite-dimensional Lie
algebra with nondegenerate Killing form over a field of characteristic zero admits no compatible
$1$-pre-Lie (left-symmetric) algebra structure. -/
theorem not_exists_isCompatibleQPreLie_one_of_isKilling {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    [Nontrivial L] :
    ¬ ∃ mul : L →ₗ[K] L →ₗ[K] L, IsCompatibleQPreLie (1 : K) mul := by
  rintro ⟨mul, hmul⟩
  obtain ⟨hqpre, hcomm⟩ := (isCompatibleQPreLie_def (1 : K) mul).mp hmul
  let leftMulHom : L →ₗ⁅K⁆ Module.End K L :=
    { toFun := leftMul mul
      map_add' := leftMul_add mul
      map_smul' := leftMul_smul mul
      map_lie' := fun {a b} ↦ by
        ext c
        have h1 := hqpre.eq_one a b c
        rw [one_smul, hcomm a b] at h1
        simpa [leftMul_apply, Module.End.lie_apply] using h1.symm }
  let _ : FiniteDimensional K (BilinAlg mul) :=
    LinearEquiv.finiteDimensional (toBilinAlg mul)
  let _ : LieRingModule L (BilinAlg mul) :=
    { bracket := fun x m ↦ ⟨mul x m.val⟩
      add_lie := fun x y m ↦ by ext; simp [map_add]
      lie_add := fun x m n ↦ by ext; simp [map_add]
      leibniz_lie := fun x y m ↦ by
        apply BilinAlg.ext
        have h1 := hqpre.eq_one x y m.val
        rw [one_smul, hcomm x y] at h1
        change mul x (mul y m.val) = mul ⁅x, y⁆ m.val + mul y (mul x m.val)
        exact eq_add_of_sub_eq h1 }
  let _ : LieModule K L (BilinAlg mul) :=
    { smul_lie := fun r x m ↦ by
        apply BilinAlg.ext
        change mul (r • x) m.val = r • mul x m.val
        simp
      lie_smul := fun r x m ↦ by
        apply BilinAlg.ext
        change mul x (r • m.val) = r • mul x m.val
        simp }
  let D : LieDerivation K L (BilinAlg mul) :=
    { toLinearMap := (toBilinAlg mul).toLinearMap
      leibniz' := fun a b ↦ by
        apply BilinAlg.ext
        change ⁅a, b⁆ = mul a b - mul b a
        rw [← hcomm a b, commBracket_apply] }
  obtain ⟨vMod, hvMod⟩ := LieDerivation.IsKilling.exists_eq_inner D
  let v : L := vMod.val
  have hright_id : rightMul mul v = LinearMap.id := by
    ext a
    have hcongr := LieDerivation.congr_fun hvMod a
    have hval := congrArg BilinAlg.val hcongr
    have hinner : (LieDerivation.inner K L (BilinAlg mul) vMod a).val = mul a v := rfl
    have hD : (D a).val = a := rfl
    rw [hinner, hD] at hval
    simpa [rightMul_apply] using hval
  have hperfect : LieAlgebra.derivedSeries K L 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling K L
  have htr_left : LinearMap.trace K L (leftMul mul v) = 0 :=
    trace_lieHom_eq_zero_of_derivedSeries_one_eq_top hperfect leftMulHom v
  have htr_ad : LinearMap.trace K L (LieAlgebra.ad K L v) = 0 :=
    trace_lieHom_eq_zero_of_derivedSeries_one_eq_top hperfect (LieAlgebra.ad K L) v
  have hright_eq : rightMul mul v = leftMul mul v - LieAlgebra.ad K L v := by
    ext a
    simp [rightMul_apply, leftMul_apply, LieAlgebra.ad_apply, ← hcomm v a, commBracket_apply]
  have htr_right : LinearMap.trace K L (rightMul mul v) = 0 := by
    rw [hright_eq, map_sub, htr_left, htr_ad, sub_zero]
  have hdim0 : (Module.finrank K L : K) = 0 := by
    rw [← LinearMap.trace_id (R := K) (M := L), ← hright_id, htr_right]
  have hfin0 : Module.finrank K L = 0 := Nat.cast_eq_zero.mp hdim0
  have hsub : Subsingleton L := Module.finrank_zero_iff.mp hfin0
  exact false_of_nontrivial_of_subsingleton L

/-- Specialization of Helmstetter's obstruction (`not_exists_isCompatibleQPreLie_one_of_isKilling`)
to finite-dimensional simple Lie algebras over a field of characteristic zero. -/
theorem not_exists_isCompatibleQPreLie_one_of_isSimple {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSimple K L] :
    ¬ ∃ mul : L →ₗ[K] L →ₗ[K] L, IsCompatibleQPreLie (1 : K) mul := by
  have : Nontrivial L := LieAlgebra.IsSimple.nontrivial K L
  exact not_exists_isCompatibleQPreLie_one_of_isKilling

end HelmstetterObstruction

section SimpleClassification

/-- Theorem `\ref{thm:classification-not-sl2}` (classification direction, lines 1528–1551): on a
finite-dimensional simple Lie algebra `L` over an algebraically closed field `K` of characteristic
zero not isomorphic to `sl₂(K)`, any compatible $q$-pre-Lie algebra structure has `q = 2` and
equals `halfBracketMul`. -/
theorem eq_halfBracketMul_of_isCompatibleQPreLie_of_isSimple_not_sl2 {K L : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsSimple K L] (hnot : IsEmpty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    {q : K} {mul : L →ₗ[K] L →ₗ[K] L} (hmul : IsCompatibleQPreLie q mul) :
    q = 2 ∧ mul = halfBracketMul := by
  obtain ⟨hqpre, hcomm⟩ := (isCompatibleQPreLie_def q mul).mp hmul
  have hq0 : q ≠ 0 := hqpre.ne_zero
  have hq1 : q ≠ 1 := by
    rintro rfl
    exact not_exists_isCompatibleQPreLie_one_of_isSimple ⟨mul, hmul⟩
  let S : L →ₗ[K] L →ₗ[K] L := mul - halfBracketMul (k := K) (L := L)
  have hsym : ∀ a b : L, S a b = S b a := by
    intro a b
    apply eq_of_sub_eq_zero
    have hdiff : mul a b - mul b a = ⁅a, b⁆ := by
      simpa [commBracket_apply] using hcomm a b
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hhalf : (2⁻¹ : K) • ⁅a, b⁆ - (2⁻¹ : K) • ⁅b, a⁆ = ⁅a, b⁆ := by
      rw [← lie_skew b a, smul_neg, sub_neg_eq_add, ← two_smul K, smul_smul,
        mul_inv_cancel₀ h2, one_smul]
    simp only [S, LinearMap.sub_apply, halfBracketMul_apply]
    calc
      mul a b - (2 : K)⁻¹ • ⁅a, b⁆ - (mul b a - (2 : K)⁻¹ • ⁅b, a⁆)
          = (mul a b - mul b a) - ((2 : K)⁻¹ • ⁅a, b⁆ - (2 : K)⁻¹ • ⁅b, a⁆) := by abel
      _ = ⁅a, b⁆ - ⁅a, b⁆ := by rw [hdiff, hhalf]
      _ = 0 := sub_self _
  have hcyc : ∀ a b c : L, S ⁅a, b⁆ c + S ⁅b, c⁆ a + S ⁅c, a⁆ b = 0 := by
    intro a b c
    have h2 := hqpre.eq_two a b c
    have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hmul_cyc : mul ⁅a, b⁆ c + mul ⁅b, c⁆ a + mul ⁅c, a⁆ b = 0 := by
      have h := (smul_eq_zero_iff_right hq1').mp h2
      simpa [hcomm] using h
    have hjac : ⁅⁅a, b⁆, c⁆ + ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆ = 0 := by
      rw [← lie_skew ⁅a, b⁆ c, ← lie_skew ⁅b, c⁆ a, ← lie_skew ⁅c, a⁆ b]
      have hj := lie_jacobi c a b
      rw [show -⁅c, ⁅a, b⁆⁆ + -⁅a, ⁅b, c⁆⁆ + -⁅b, ⁅c, a⁆⁆ =
          -(⁅c, ⁅a, b⁆⁆ + ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆) by abel, hj, neg_zero]
    simp only [S, LinearMap.sub_apply, halfBracketMul_apply]
    calc
      (mul ⁅a, b⁆ c - (2 : K)⁻¹ • ⁅⁅a, b⁆, c⁆) +
          (mul ⁅b, c⁆ a - (2 : K)⁻¹ • ⁅⁅b, c⁆, a⁆) +
          (mul ⁅c, a⁆ b - (2 : K)⁻¹ • ⁅⁅c, a⁆, b⁆)
          = (mul ⁅a, b⁆ c + mul ⁅b, c⁆ a + mul ⁅c, a⁆ b) -
              (2 : K)⁻¹ • (⁅⁅a, b⁆, c⁆ + ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆) := by
            rw [smul_add, smul_add]
            abel
      _ = 0 := by rw [hmul_cyc, hjac, smul_zero, sub_zero]
  have hS : S = 0 := LieAlgebra.IsSimple.bilinMap_eq_zero_of_symm_of_cyclic hnot hsym hcyc
  have hmul_eq : mul = halfBracketMul := sub_eq_zero.mp hS
  have hbr_nz : ∃ a b c : L, ⁅⁅a, b⁆, c⁆ ≠ 0 := by
    have ⟨a, b, hab⟩ : ∃ a b : L, ⁅a, b⁆ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact LieAlgebra.IsSimple.non_abelian (R := K) (L := L) ⟨hcon⟩
    have ⟨c, hc⟩ : ∃ c : L, ⁅⁅a, b⁆, c⁆ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hzero : ⁅a, b⁆ = 0 :=
        LieModule.ext_of_isFaithful (R := K) (L := L) (M := L) fun m ↦ by simpa using hcon m
      exact hab hzero
    exact ⟨a, b, c, hc⟩
  obtain ⟨a, b, c, habc⟩ := hbr_nz
  have h1 := hqpre.eq_one a b c
  rw [hcomm a b, hmul_eq] at h1
  simp only [halfBracketMul_apply, lie_smul, ← smul_sub, smul_smul] at h1
  rw [← lie_lie a b c] at h1
  have hrep : (q * 2⁻¹ - (q * 2⁻¹) ^ 2 : K) • ⁅⁅a, b⁆, c⁆ = 0 := by
    have hq1' := congrArg (fun x : L ↦ q • x) h1
    rw [smul_smul, smul_smul] at hq1'
    rw [show (q * 2⁻¹ - (q * 2⁻¹) ^ 2 : K) = q * 2⁻¹ - q * (q * (2⁻¹ * 2⁻¹)) by ring,
      sub_smul, hq1', sub_self]
  have hpoly := (smul_eq_zero.mp hrep).resolve_right habc
  have hq2 : q = 2 := by
    have hfact : q * (2 - q) = 0 := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2] at hpoly
      simpa using hpoly
    have h2sub : 2 - q = 0 := (mul_eq_zero.mp hfact).resolve_left hq0
    exact (sub_eq_zero.mp h2sub).symm
  exact ⟨hq2, hmul_eq⟩

/-- Theorem `\ref{thm:classification-not-sl2}` (lines 1528–1530): on a finite-dimensional simple
Lie algebra `L` over an algebraically closed field `K` of characteristic zero not isomorphic to
`sl₂(K)`, `mul` is a compatible $q$-pre-Lie algebra structure if and only if `q = 2` and
`mul = halfBracketMul`. -/
theorem isCompatibleQPreLie_iff_of_isSimple_not_sl2 {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsSimple K L] (hnot : IsEmpty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K))
    (q : K) (mul : L →ₗ[K] L →ₗ[K] L) :
    IsCompatibleQPreLie q mul ↔ q = 2 ∧ mul = halfBracketMul := by
  constructor
  · exact eq_halfBracketMul_of_isCompatibleQPreLie_of_isSimple_not_sl2 hnot
  · rintro ⟨rfl, rfl⟩
    exact isCompatibleQPreLie_two_halfBracketMul two_ne_zero

/-- Theorem `\ref{thm:classification-not-sl2}` (existence criterion, lines 1528–1530): on a
finite-dimensional simple Lie algebra `L` over an algebraically closed field `K` of characteristic
zero not isomorphic to `sl₂(K)`, there exists a compatible $q$-pre-Lie algebra structure on `L` if
and only if `q = 2`. -/
theorem exists_isCompatibleQPreLie_iff_of_isSimple_not_sl2 {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.IsSimple K L] (hnot : IsEmpty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K)) (q : K) :
    (∃ mul : L →ₗ[K] L →ₗ[K] L, IsCompatibleQPreLie q mul) ↔ q = 2 := by
  constructor
  · rintro ⟨mul, hmul⟩
    exact (eq_halfBracketMul_of_isCompatibleQPreLie_of_isSimple_not_sl2 hnot hmul).1
  · rintro rfl
    exact ⟨halfBracketMul, isCompatibleQPreLie_two_halfBracketMul two_ne_zero⟩

/-- Non-vacuity witness showing that `SpecialLinear.sl (Fin 3) ℂ` and
`TauCeti.specialLinearDiagonalCartan 2 ℂ` jointly satisfy all standing hypotheses of Theorem
`\ref{thm:classification-not-sl2}`. -/
theorem nonvacuity_simple_ne_sl2 :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℂ L) (_ : FiniteDimensional ℂ L)
      (_ : LieAlgebra.IsSimple ℂ L) (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra),
      IsEmpty (L ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) :=
  ⟨SpecialLinear.sl (Fin 3) ℂ, inferInstance, inferInstance, inferInstance,
    LieAlgebra.SpecialLinear.isSimple_sl (by decide : 2 ≤ Fintype.card (Fin 3)),
    TauCeti.specialLinearDiagonalCartan 2 ℂ, inferInstance, not_equiv_sl3_sl2⟩

/-- Concrete specialization of Theorem `\ref{thm:classification-not-sl2}` to
`SpecialLinear.sl (Fin 3) ℂ`, witnessing non-vacuity of all hypotheses. -/
theorem sl3_isCompatibleQPreLie_iff (q : ℂ)
    (mul : SpecialLinear.sl (Fin 3) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 3) ℂ →ₗ[ℂ]
      SpecialLinear.sl (Fin 3) ℂ) :
    IsCompatibleQPreLie q mul ↔ q = 2 ∧ mul = halfBracketMul := by
  let _ : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 3) ℂ) :=
    LieAlgebra.SpecialLinear.isSimple_sl (by decide : 2 ≤ Fintype.card (Fin 3))
  exact isCompatibleQPreLie_iff_of_isSimple_not_sl2 not_equiv_sl3_sl2 q mul

end SimpleClassification

end Papers.arxiv_2607_08389
