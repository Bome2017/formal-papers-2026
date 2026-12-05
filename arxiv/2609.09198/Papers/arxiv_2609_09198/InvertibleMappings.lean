module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2609_09198.LeibnizDefs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Invertible Mappings in Reflexive Hulls, Local Derivations, and Leibniz Derivations

Formalization of Section 2.4 of Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra*
(`arXiv:2609.09198`, Israel J. Math., 2026) under standard Lean axioms.

Given a finite-dimensional vector space `V` over an infinite field `K` and a subspace
`E ≤ Module.End K V`, if the algebraic reflexive hull $\mathrm{Ref}_a(E)$ contains an invertible
linear operator, then `E` itself contains an invertible operator. Consequently, a
finite-dimensional nonassociative algebra over an infinite field admits an invertible local
derivation (resp. local $f$-Leibniz, local left/right Leibniz, or local Leibniz derivation) if
and only if it admits an invertible derivation (resp. $f$-Leibniz, left/right Leibniz, or
Leibniz derivation).

## Main declarations

- `Papers.arxiv_2609_09198.exists_isUnit_of_id_mem_reflexiveHull`
- `Papers.arxiv_2609_09198.exists_isUnit_of_exists_isUnit_reflexiveHull`
- `Papers.arxiv_2609_09198.exists_isUnit_reflexiveHull_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localDerivation_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localLieDer_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localFLeibnizDer_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localLeftLeibnizDer_order_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localRightLeibnizDer_order_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localLeibnizDer_order_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localLeftLeibnizDer_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localRightLeibnizDer_iff`
- `Papers.arxiv_2609_09198.exists_isUnit_localLeibnizDer_iff`
- `Papers.arxiv_2609_09198.bracketArrangement_two_eq`
- `Papers.arxiv_2609_09198.fLeibnizDerSubmodule_two_eq_derivation`
- `Papers.arxiv_2609_09198.leibnizDerSubmodule_two_eq_derivation`
- `Papers.arxiv_2609_09198.leftLeibnizDerSubmodule_two_eq_derivation`
- `Papers.arxiv_2609_09198.rightLeibnizDerSubmodule_two_eq_derivation`
- `Papers.arxiv_2609_09198.localFLeibnizDerSubmodule_two_eq_localDerivation`
- `Papers.arxiv_2609_09198.localLeibnizDerSubmodule_two_eq_localDerivation`
- `Papers.arxiv_2609_09198.localLeftLeibnizDerSubmodule_two_eq_localDerivation`
- `Papers.arxiv_2609_09198.localRightLeibnizDerSubmodule_two_eq_localDerivation`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Lemma 2.16 — `exists_isUnit_of_id_mem_reflexiveHull`
  - Theorem 2.17 — `exists_isUnit_of_exists_isUnit_reflexiveHull`,
    `exists_isUnit_reflexiveHull_iff`
  - Theorem 2.18 — `exists_isUnit_localDerivation_iff`,
    `exists_isUnit_localLieDer_iff`
  - Theorem 2.22 — `exists_isUnit_localFLeibnizDer_iff`,
    `exists_isUnit_localLeftLeibnizDer_order_iff`,
    `exists_isUnit_localRightLeibnizDer_order_iff`,
    `exists_isUnit_localLeibnizDer_order_iff`, `exists_isUnit_localLeftLeibnizDer_iff`,
    `exists_isUnit_localRightLeibnizDer_iff`, `exists_isUnit_localLeibnizDer_iff`
  - Remark 2.23 (L608–610) — `bracketArrangement_two_eq`,
    `fLeibnizDerSubmodule_two_eq_derivation`, `leibnizDerSubmodule_two_eq_derivation`,
    `leftLeibnizDerSubmodule_two_eq_derivation`, `rightLeibnizDerSubmodule_two_eq_derivation`,
    `localFLeibnizDerSubmodule_two_eq_localDerivation`,
    `localLeibnizDerSubmodule_two_eq_localDerivation`,
    `localLeftLeibnizDerSubmodule_two_eq_localDerivation`,
    `localRightLeibnizDerSubmodule_two_eq_localDerivation`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

open PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial

/-! ### 1. Polynomial and perturbation lemmas for invertible operators -/

section PerturbationHelpers

private theorem exists_eval_ne_zero_of_ne_zero {K : Type*} [Field K] [Infinite K]
    {P : K[X]} (hP : P ≠ 0) : ∃ t : K, P.eval t ≠ 0 := by
  classical
  obtain ⟨t, -, ht⟩ := Set.infinite_univ.exists_notMem_finset P.roots.toFinset
  refine ⟨t, fun h0 ↦ ht ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact h0

private theorem coeff_rootMultiplicity_zero_ne_zero {K : Type*} [Field K]
    {f : K[X]} (hf : f ≠ 0) : f.coeff (f.rootMultiplicity 0) ≠ 0 := by
  intro h0
  have hdvd : Polynomial.X ^ (f.rootMultiplicity 0 + 1) ∣ f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    by_cases hlt : d < f.rootMultiplicity 0
    · have hle : Polynomial.X ^ f.rootMultiplicity 0 ∣ f := by
        simpa [Polynomial.C_0, sub_zero] using
          (Polynomial.le_rootMultiplicity_iff (a := 0) hf).mp le_rfl
      exact (Polynomial.X_pow_dvd_iff.mp hle) d hlt
    · have heq : d = f.rootMultiplicity 0 := by omega
      rwa [heq]
  have hle : f.rootMultiplicity 0 + 1 ≤ f.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hf]
    simpa [Polynomial.C_0, sub_zero] using hdvd
  omega

private theorem rootMultiplicity_zero_le_of_coeff_ne_zero {K : Type*} [Field K]
    {f : K[X]} {k : ℕ} (hf : f.coeff k ≠ 0) : f.rootMultiplicity 0 ≤ k := by
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hf
  by_contra hlt
  push Not at hlt
  have hdvd : Polynomial.X ^ (k + 1) ∣ f := by
    simpa [Polynomial.C_0, sub_zero] using
      (Polynomial.le_rootMultiplicity_iff hf0).mp (Nat.succ_le_of_lt hlt)
  exact hf ((Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k))

private theorem exists_rank_persist_poly {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A B : Module.End K V) :
    ∃ q : K[X], q ≠ 0 ∧ ∀ t : K, q.eval t ≠ 0 →
      Module.finrank K (LinearMap.range A) ≤ Module.finrank K (LinearMap.range (A + t • B)) := by
  classical
  let r := Module.finrank K (LinearMap.range A)
  let bR : Module.Basis (Fin r) K (LinearMap.range A) := Module.finBasis K (LinearMap.range A)
  have hu : ∀ j : Fin r, ∃ v : V, A v = (bR j : V) := fun j ↦ (bR j).2
  choose u hu using hu
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range A).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let π : V →ₗ[K] (Fin r → K) := bR.equivFun.toLinearMap.comp p
  have hπA : ∀ j : Fin r, π (A (u j)) = Pi.single j 1 := by
    intro j
    have hpj : p (A (u j)) = bR j := by
      have h1 := LinearMap.congr_fun hp (bR j)
      simpa [LinearMap.comp_apply, hu j] using h1
    ext i
    change bR.equivFun (p (A (u j))) i = (Pi.single j (1 : K) : Fin r → K) i
    rw [hpj, bR.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  let M : Matrix (Fin r) (Fin r) K[X] :=
    Matrix.of fun i j ↦
      Polynomial.C (π (A (u j)) i) + Polynomial.X * Polynomial.C (π (B (u j)) i)
  refine ⟨M.det, ?_, ?_⟩
  · intro hq0
    have h0 : (M.map (Polynomial.evalRingHom (0 : K))).det = 0 := by
      have hdet : (Polynomial.evalRingHom (0 : K)) M.det =
          (M.map (Polynomial.evalRingHom (0 : K))).det :=
        RingHom.map_det (Polynomial.evalRingHom (0 : K)) M
      rw [← hdet, hq0, map_zero]
    have hM0 : M.map (Polynomial.evalRingHom (0 : K)) = 1 := by
      ext i j
      simp only [M, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul,
        add_zero, hπA j, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hM0, Matrix.det_one] at h0
    exact one_ne_zero h0
  · intro t ht
    let Mt : Matrix (Fin r) (Fin r) K := M.map (Polynomial.evalRingHom t)
    have hMt_det : Mt.det ≠ 0 := by
      have hdet : (Polynomial.evalRingHom t) M.det = Mt.det :=
        RingHom.map_det (Polynomial.evalRingHom t) M
      rw [← hdet]
      exact ht
    have hcol : ∀ j : Fin r, Mt.col j = π ((A + t • B) (u j)) := by
      intro j
      ext i
      simp only [Mt, M, Matrix.col_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hli_col : LinearIndependent K (fun j : Fin r ↦ π ((A + t • B) (u j))) := by
      have h := Matrix.linearIndependent_cols_of_det_ne_zero hMt_det
      simpa only [← hcol] using h
    let w : Fin r → LinearMap.range (A + t • B) := fun j ↦ ⟨(A + t • B) (u j), ⟨u j, rfl⟩⟩
    have hli_w : LinearIndependent K w := by
      apply LinearIndependent.of_comp (π.comp (LinearMap.range (A + t • B)).subtype)
      exact hli_col
    simpa only [Fintype.card_fin] using hli_w.fintype_card_le_finrank

private theorem exists_mult_drop_poly {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : Module.End K V} {x : V} (hx : x ≠ 0) (hAx : A x = 0) (hBx : B x = x) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ t : K, t ≠ 0 → p.eval t ≠ 0 →
      (A + t • B).charpoly.rootMultiplicity 0 < A.charpoly.rootMultiplicity 0 := by
  classical
  have hcharA_ne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hroot0 : A.charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.constantCoeff_apply, LinearMap.charpoly_constantCoeff_eq_zero_iff]
    exact ⟨x, hx, hAx⟩
  have ha_pos : 0 < A.charpoly.rootMultiplicity 0 :=
    (Polynomial.rootMultiplicity_pos hcharA_ne).mpr hroot0
  let a := A.charpoly.rootMultiplicity 0
  have hli_x : LinearIndependent K (fun _ : Unit ↦ x) :=
    linearIndependent_unique_iff.mpr hx
  let b := Module.Basis.sumExtend hli_x
  have _ : Finite (Unit ⊕ Module.Basis.sumExtendIndex hli_x) :=
    Module.Finite.finite_basis b
  have _ : Finite (Module.Basis.sumExtendIndex hli_x) :=
    Finite.of_injective (Sum.inr : _ → Unit ⊕ _) Sum.inr_injective
  let _ : Fintype (Module.Basis.sumExtendIndex hli_x) := Fintype.ofFinite _
  let ι := Module.Basis.sumExtendIndex hli_x
  let A₂ : Matrix ι ι K :=
    Matrix.of fun i j ↦ LinearMap.toMatrix b b A (Sum.inr i) (Sum.inr j)
  let B₂ : Matrix ι ι K :=
    Matrix.of fun i j ↦ LinearMap.toMatrix b b B (Sum.inr i) (Sum.inr j)
  have hb_inl : b (Sum.inl ()) = x := Module.Basis.sumExtend_apply_inl hli_x ()
  have hrepr_x : b.repr x = Finsupp.single (Sum.inl ()) 1 :=
    (congrArg b.repr hb_inl).symm.trans (b.repr_self (Sum.inl ()))
  have hfac : ∀ t : K,
      (A + t • B).charpoly = (Polynomial.X - Polynomial.C t) * (A₂ + t • B₂).charpoly := by
    intro t
    have hM_eq : LinearMap.toMatrix b b (A + t • B) =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ t)
          (Matrix.of fun u j ↦ LinearMap.toMatrix b b (A + t • B) (Sum.inl u) (Sum.inr j))
          0 (A₂ + t • B₂) := by
      ext i j
      cases i with
      | inl u =>
        cases u
        cases j with
        | inl v =>
          cases v
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, LinearMap.toMatrix_apply,
            hb_inl, LinearMap.add_apply, LinearMap.smul_apply, hAx, hBx, zero_add]
          rw [map_smul, hrepr_x, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        | inr j =>
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      | inr i =>
        cases j with
        | inl v =>
          cases v
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
            hb_inl, LinearMap.add_apply, LinearMap.smul_apply, hAx, hBx, zero_add]
          rw [map_smul, hrepr_x, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simp), smul_zero]
        | inr j =>
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, A₂, B₂,
            Matrix.of_apply, map_add, map_smul]
    rw [← (A + t • B).charpoly_toMatrix b, hM_eq, Matrix.charpoly_fromBlocks_zero₂₁]
    congr 1
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix, Matrix.diagonal]
  let N : Matrix ι ι K[X] :=
    Matrix.of fun i j ↦ Polynomial.C (A₂ i j) + Polynomial.X * Polynomial.C (B₂ i j)
  let p : K[X] := N.charpoly.coeff (a - 1)
  have hp_eval : ∀ t : K, p.eval t = (A₂ + t • B₂).charpoly.coeff (a - 1) := by
    intro t
    have hmap : N.map (Polynomial.evalRingHom t) = A₂ + t • B₂ := by
      ext i j
      simp only [N, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, smul_eq_mul]
    calc
      p.eval t = Polynomial.evalRingHom t (N.charpoly.coeff (a - 1)) := rfl
      _ = (N.charpoly.map (Polynomial.evalRingHom t)).coeff (a - 1) := by
        rw [Polynomial.coeff_map]
      _ = (N.map (Polynomial.evalRingHom t)).charpoly.coeff (a - 1) := by
        rw [Matrix.charpoly_map]
      _ = (A₂ + t • B₂).charpoly.coeff (a - 1) := by
        rw [hmap]
  refine ⟨p, ?_, ?_⟩
  · intro hp0
    have h0 := hp_eval 0
    rw [hp0, Polynomial.eval_zero, zero_smul, add_zero] at h0
    have hfac0 := hfac 0
    simp only [zero_smul, add_zero, Polynomial.C_0, sub_zero] at hfac0
    have hcoeff : A.charpoly.coeff a = A₂.charpoly.coeff (a - 1) := by
      have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel ha_pos).symm
      conv_lhs => rw [hfac0, ha_eq]
      exact Polynomial.coeff_X_mul A₂.charpoly (a - 1)
    have hne : A.charpoly.coeff a ≠ 0 := coeff_rootMultiplicity_zero_ne_zero hcharA_ne
    exact hne (hcoeff.trans h0.symm)
  · intro t ht hpt
    have hcoeff_ne : (A₂ + t • B₂).charpoly.coeff (a - 1) ≠ 0 := by
      rwa [← hp_eval t]
    have hchar2_ne : (A₂ + t • B₂).charpoly ≠ 0 := by
      intro h
      simp [h] at hcoeff_ne
    have hlin_ne : Polynomial.X - Polynomial.C t ≠ 0 :=
      (Polynomial.monic_X_sub_C t).ne_zero
    have hlin_not_root : ¬ (Polynomial.X - Polynomial.C t).IsRoot 0 := by
      simp [Polynomial.IsRoot.def, ht]
    have hlin_mult : (Polynomial.X - Polynomial.C t).rootMultiplicity 0 = 0 :=
      Polynomial.rootMultiplicity_eq_zero hlin_not_root
    have h2_le : (A₂ + t • B₂).charpoly.rootMultiplicity 0 ≤ a - 1 :=
      rootMultiplicity_zero_le_of_coeff_ne_zero hcoeff_ne
    rw [hfac t, Polynomial.rootMultiplicity_mul (mul_ne_zero hlin_ne hchar2_ne), hlin_mult,
      zero_add]
    omega

end PerturbationHelpers

/-! ### 2. Invertible operators in reflexive hulls -/

section ReflexiveHullInvertible

/-- Let `V` be a finite-dimensional vector space over an infinite field `K` and let
`E ≤ Module.End K V` be a linear subspace. If the identity operator lies in the algebraic
reflexive hull $\mathrm{Ref}_a(E)$, then `E` contains an invertible operator. -/
theorem exists_isUnit_of_id_mem_reflexiveHull {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Submodule K (Module.End K V)}
    (hid : (LinearMap.id : Module.End K V) ∈ reflexiveHullSubmodule E) :
    ∃ A ∈ E, IsUnit A := by
  classical
  by_contra hno
  push Not at hno
  by_cases hdim : Module.finrank K V = 0
  · have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have h0id : (0 : Module.End K V) = LinearMap.id := by
      ext v
      exact Subsingleton.elim _ _
    have hu : IsUnit (0 : Module.End K V) := by
      rw [h0id]
      exact isUnit_one
    exact hno 0 E.zero_mem hu
  · let R : Set ℕ := {k | ∃ A ∈ E, Module.finrank K (LinearMap.range A) = k}
    have hR_ne : R.Nonempty := ⟨Module.finrank K (LinearMap.range (0 : Module.End K V)),
      0, E.zero_mem, rfl⟩
    have hR_bdd : BddAbove R := by
      refine ⟨Module.finrank K V, ?_⟩
      rintro k ⟨A, -, rfl⟩
      exact Submodule.finrank_le (LinearMap.range A)
    let r : ℕ := sSup R
    have hr_mem : r ∈ R := Nat.sSup_mem hR_ne hR_bdd
    have hr_max : ∀ A ∈ E, Module.finrank K (LinearMap.range A) ≤ r := fun A hA ↦
      le_csSup hR_bdd ⟨A, hA, rfl⟩
    have hex_a : ∃ a : ℕ, ∃ A ∈ E,
        Module.finrank K (LinearMap.range A) = r ∧ A.charpoly.rootMultiplicity 0 = a := by
      obtain ⟨A₀, hA₀, hA₀r⟩ := hr_mem
      exact ⟨A₀.charpoly.rootMultiplicity 0, A₀, hA₀, hA₀r, rfl⟩
    let a : ℕ := Nat.find hex_a
    obtain ⟨A, hAE, hAr, hAa⟩ := Nat.find_spec hex_a
    have ha_min : ∀ C ∈ E, Module.finrank K (LinearMap.range C) = r →
        a ≤ C.charpoly.rootMultiplicity 0 := fun C hCE hCr ↦
      Nat.find_min' hex_a ⟨C, hCE, hCr, rfl⟩
    have hnot_inj : ¬ Function.Injective A := by
      intro hinj
      have hbij : Function.Bijective A := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      exact hno A hAE ((Module.End.isUnit_iff A).mpr hbij)
    have hker_ne : LinearMap.ker A ≠ ⊥ := by
      intro hbot
      exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
    obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hAx : A x = 0 := LinearMap.mem_ker.mp hxker
    obtain ⟨B, hBE, hBx_eq⟩ := (mem_reflexiveHullSubmodule_iff.mp hid) x
    have hBx : B x = x := hBx_eq.symm
    obtain ⟨q, hq_ne, hq_rank⟩ := exists_rank_persist_poly A B
    obtain ⟨p, hp_ne, hp_mult⟩ := exists_mult_drop_poly hx0 hAx hBx
    have hP_ne : Polynomial.X * p * q ≠ 0 :=
      mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hp_ne) hq_ne
    obtain ⟨t, htP⟩ := exists_eval_ne_zero_of_ne_zero hP_ne
    simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at htP
    obtain ⟨⟨ht0, hpt⟩, hqt⟩ := htP
    let At : Module.End K V := A + t • B
    have hAtE : At ∈ E := E.add_mem hAE (E.smul_mem t hBE)
    have hAt_le : Module.finrank K (LinearMap.range At) ≤ r := hr_max At hAtE
    have hAt_ge : r ≤ Module.finrank K (LinearMap.range At) := by
      rw [← hAr]
      exact hq_rank t hqt
    have hAt_rank : Module.finrank K (LinearMap.range At) = r := le_antisymm hAt_le hAt_ge
    have hAt_lt : At.charpoly.rootMultiplicity 0 < a := by
      change At.charpoly.rootMultiplicity 0 < Nat.find hex_a
      rw [← hAa]
      exact hp_mult t ht0 hpt
    have hAt_ge_a : a ≤ At.charpoly.rootMultiplicity 0 := ha_min At hAtE hAt_rank
    omega

/-- If the algebraic reflexive hull $\mathrm{Ref}_a(E)$ of a subspace
$E \subseteq \mathrm{End}_K(V)$ on a finite-dimensional vector space `V` over an infinite field
`K` contains an invertible operator, then `E` itself contains an invertible operator. -/
theorem exists_isUnit_of_exists_isUnit_reflexiveHull {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Submodule K (Module.End K V)}
    (hT : ∃ T ∈ reflexiveHullSubmodule E, IsUnit T) :
    ∃ A ∈ E, IsUnit A := by
  obtain ⟨T, hTE, hTu⟩ := hT
  let u : (Module.End K V)ˣ := hTu.unit
  have hu : (u : Module.End K V) = T := hTu.unit_spec
  let E' : Submodule K (Module.End K V) :=
    E.map (LinearMap.mulLeft K (u⁻¹ : (Module.End K V)ˣ).val)
  have hid : (LinearMap.id : Module.End K V) ∈ reflexiveHullSubmodule E' := by
    rw [mem_reflexiveHullSubmodule_iff]
    intro v
    obtain ⟨A, hAE, hAv⟩ := (mem_reflexiveHullSubmodule_iff.mp hTE) v
    refine ⟨(u⁻¹ : (Module.End K V)ˣ).val * A, ⟨A, hAE, rfl⟩, ?_⟩
    change v = ((u⁻¹ : (Module.End K V)ˣ).val * A) v
    rw [mul_apply_eq_comp, ← hAv, ← hu, ← mul_apply_eq_comp, Units.inv_mul]
    rfl
  obtain ⟨A', hA'E', hA'u⟩ := exists_isUnit_of_id_mem_reflexiveHull hid
  obtain ⟨A, hAE, hAeq⟩ := hA'E'
  refine ⟨A, hAE, ?_⟩
  have hA_mul : A = (u : Module.End K V) * A' := by
    change (u⁻¹ : (Module.End K V)ˣ).val * A = A' at hAeq
    rw [← hAeq, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hA_mul]
  exact u.isUnit.mul hA'u

/-- For a subspace $E \subseteq \mathrm{End}_K(V)$ on a finite-dimensional vector space `V` over
an infinite field `K`, $\mathrm{Ref}_a(E)$ contains an invertible operator if and only if `E`
does. -/
theorem exists_isUnit_reflexiveHull_iff {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E : Submodule K (Module.End K V)) :
    (∃ T ∈ reflexiveHullSubmodule E, IsUnit T) ↔ (∃ A ∈ E, IsUnit A) :=
  ⟨exists_isUnit_of_exists_isUnit_reflexiveHull,
    fun ⟨A, hA, hu⟩ ↦ ⟨A, le_reflexiveHullSubmodule E hA, hu⟩⟩

/-- A finite-dimensional nonassociative algebra `A` over an infinite field `K` admits an invertible
local derivation if and only if it admits an invertible derivation. -/
theorem exists_isUnit_localDerivation_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] :
    (∃ Δ ∈ NonAssocRing.localDerivationSubmodule K A, IsUnit Δ) ↔
      (∃ D ∈ TauCeti.derivationLieAlgebra K A, IsUnit D) := by
  rw [localDerivationSubmodule_eq_reflexiveHullSubmodule]
  simpa only [LieSubalgebra.mem_toSubmodule] using
    exists_isUnit_reflexiveHull_iff (TauCeti.derivationLieAlgebra K A).toSubmodule

/-- A finite-dimensional Lie algebra `L` over an infinite field `K` admits an invertible local
Lie derivation if and only if it admits an invertible Lie derivation. -/
theorem exists_isUnit_localLieDer_iff {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    (∃ Δ ∈ reflexiveHullSubmodule (lieDerSubalgebra K L).toSubmodule, IsUnit Δ) ↔
      (∃ D ∈ lieDerSubalgebra K L, IsUnit D) := by
  simpa only [LieSubalgebra.mem_toSubmodule] using
    exists_isUnit_reflexiveHull_iff (lieDerSubalgebra K L).toSubmodule

end ReflexiveHullInvertible

/-! ### 3. Invertible local Leibniz derivations -/

section LeibnizInvertible

private theorem localFLeibnizDerSubmodule_eq_reflexiveHull {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (f : BracketArrangement n) :
    localFLeibnizDerSubmodule R A f = reflexiveHullSubmodule (fLeibnizDerSubmodule R A f) := by
  ext Δ
  simp only [mem_localFLeibnizDerSubmodule_iff, mem_reflexiveHullSubmodule_iff]

private theorem localLeibnizDerSubmodule_eq_reflexiveHull {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (n : ℕ) :
    localLeibnizDerSubmodule R A n = reflexiveHullSubmodule (leibnizDerSubmodule R A n) := by
  ext Δ
  simp only [mem_localLeibnizDerSubmodule_iff, mem_reflexiveHullSubmodule_iff]

private theorem localLeftLeibnizDerSubmodule_eq_reflexiveHull {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (hn : 1 ≤ n) :
    localLeftLeibnizDerSubmodule R A hn =
      reflexiveHullSubmodule (leftLeibnizDerSubmodule R A hn) := by
  rw [localLeftLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_def,
    leftLeibnizDerSubmodule_def]

private theorem localRightLeibnizDerSubmodule_eq_reflexiveHull {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (hn : 1 ≤ n) :
    localRightLeibnizDerSubmodule R A hn =
      reflexiveHullSubmodule (rightLeibnizDerSubmodule R A hn) := by
  rw [localRightLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_def,
    rightLeibnizDerSubmodule_def]

/-- For any bracket arrangement `f : BracketArrangement n`, a finite-dimensional algebra `A` over
an infinite field `K` admits an invertible local $f$-Leibniz derivation if and only if it admits an
invertible $f$-Leibniz derivation. -/
theorem exists_isUnit_localFLeibnizDer_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] {n : ℕ} (f : BracketArrangement n) :
    (∃ Δ ∈ localFLeibnizDerSubmodule K A f, IsUnit Δ) ↔
      (∃ D ∈ fLeibnizDerSubmodule K A f, IsUnit D) := by
  rw [localFLeibnizDerSubmodule_eq_reflexiveHull]
  exact exists_isUnit_reflexiveHull_iff (fLeibnizDerSubmodule K A f)

/-- A finite-dimensional algebra `A` over an infinite field `K` admits an invertible local left
Leibniz derivation of order `n` if and only if it admits an invertible left Leibniz derivation of
order `n`. -/
theorem exists_isUnit_localLeftLeibnizDer_order_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] {n : ℕ} (hn : 1 ≤ n) :
    (∃ Δ ∈ localLeftLeibnizDerSubmodule K A hn, IsUnit Δ) ↔
      (∃ D ∈ leftLeibnizDerSubmodule K A hn, IsUnit D) := by
  rw [localLeftLeibnizDerSubmodule_eq_reflexiveHull]
  exact exists_isUnit_reflexiveHull_iff (leftLeibnizDerSubmodule K A hn)

/-- A finite-dimensional algebra `A` over an infinite field `K` admits an invertible local right
Leibniz derivation of order `n` if and only if it admits an invertible right Leibniz derivation of
order `n`. -/
theorem exists_isUnit_localRightLeibnizDer_order_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] {n : ℕ} (hn : 1 ≤ n) :
    (∃ Δ ∈ localRightLeibnizDerSubmodule K A hn, IsUnit Δ) ↔
      (∃ D ∈ rightLeibnizDerSubmodule K A hn, IsUnit D) := by
  rw [localRightLeibnizDerSubmodule_eq_reflexiveHull]
  exact exists_isUnit_reflexiveHull_iff (rightLeibnizDerSubmodule K A hn)

/-- A finite-dimensional algebra `A` over an infinite field `K` admits an invertible local Leibniz
derivation of order `n` if and only if it admits an invertible Leibniz derivation of order `n`. -/
theorem exists_isUnit_localLeibnizDer_order_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] (n : ℕ) :
    (∃ Δ ∈ localLeibnizDerSubmodule K A n, IsUnit Δ) ↔
      (∃ D ∈ leibnizDerSubmodule K A n, IsUnit D) := by
  rw [localLeibnizDerSubmodule_eq_reflexiveHull]
  exact exists_isUnit_reflexiveHull_iff (leibnizDerSubmodule K A n)

/-- A finite-dimensional algebra `A` over an infinite field `K` admits an invertible local left
Leibniz derivation (of some order $n \ge 2$) if and only if it admits an invertible left Leibniz
derivation. -/
theorem exists_isUnit_localLeftLeibnizDer_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] :
    (∃ Δ ∈ localLeftLeibnizDerSet K A, IsUnit Δ) ↔
      (∃ D ∈ leftLeibnizDerSet K A, IsUnit D) := by
  constructor
  · rintro ⟨Δ, hΔ, hu⟩
    rw [mem_localLeftLeibnizDerSet_iff] at hΔ
    obtain ⟨n, hn, hΔn⟩ := hΔ
    obtain ⟨D, hDn, hDu⟩ :=
      (exists_isUnit_localLeftLeibnizDer_order_iff (by omega : 1 ≤ n)).mp ⟨Δ, hΔn, hu⟩
    exact ⟨D, (mem_leftLeibnizDerSet_iff K A).mpr ⟨n, hn, hDn⟩, hDu⟩
  · rintro ⟨D, hD, hu⟩
    rw [mem_leftLeibnizDerSet_iff] at hD
    obtain ⟨n, hn, hDn⟩ := hD
    obtain ⟨Δ, hΔn, hΔu⟩ :=
      (exists_isUnit_localLeftLeibnizDer_order_iff (by omega : 1 ≤ n)).mpr ⟨D, hDn, hu⟩
    exact ⟨Δ, (mem_localLeftLeibnizDerSet_iff K A).mpr ⟨n, hn, hΔn⟩, hΔu⟩

/-- A finite-dimensional algebra `A` over an infinite field `K` admits an invertible local right
Leibniz derivation (of some order $n \ge 2$) if and only if it admits an invertible right Leibniz
derivation. -/
theorem exists_isUnit_localRightLeibnizDer_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] :
    (∃ Δ ∈ localRightLeibnizDerSet K A, IsUnit Δ) ↔
      (∃ D ∈ rightLeibnizDerSet K A, IsUnit D) := by
  constructor
  · rintro ⟨Δ, hΔ, hu⟩
    rw [mem_localRightLeibnizDerSet_iff] at hΔ
    obtain ⟨n, hn, hΔn⟩ := hΔ
    obtain ⟨D, hDn, hDu⟩ :=
      (exists_isUnit_localRightLeibnizDer_order_iff (by omega : 1 ≤ n)).mp ⟨Δ, hΔn, hu⟩
    exact ⟨D, (mem_rightLeibnizDerSet_iff K A).mpr ⟨n, hn, hDn⟩, hDu⟩
  · rintro ⟨D, hD, hu⟩
    rw [mem_rightLeibnizDerSet_iff] at hD
    obtain ⟨n, hn, hDn⟩ := hD
    obtain ⟨Δ, hΔn, hΔu⟩ :=
      (exists_isUnit_localRightLeibnizDer_order_iff (by omega : 1 ≤ n)).mpr ⟨D, hDn, hu⟩
    exact ⟨Δ, (mem_localRightLeibnizDerSet_iff K A).mpr ⟨n, hn, hΔn⟩, hΔu⟩

/-- A finite-dimensional algebra `A` over an infinite field `K` admits an invertible local Leibniz
derivation (of some order $n \ge 2$) if and only if it admits an invertible Leibniz derivation. -/
theorem exists_isUnit_localLeibnizDer_iff {K A : Type*} [Field K] [Infinite K]
    [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
    [FiniteDimensional K A] :
    (∃ Δ ∈ localLeibnizDerSet K A, IsUnit Δ) ↔
      (∃ D ∈ leibnizDerSet K A, IsUnit D) := by
  constructor
  · rintro ⟨Δ, hΔ, hu⟩
    rw [mem_localLeibnizDerSet_iff] at hΔ
    obtain ⟨n, hn, hΔn⟩ := hΔ
    obtain ⟨D, hDn, hDu⟩ := (exists_isUnit_localLeibnizDer_order_iff n).mp ⟨Δ, hΔn, hu⟩
    exact ⟨D, (mem_leibnizDerSet_iff K A).mpr ⟨n, hn, hDn⟩, hDu⟩
  · rintro ⟨D, hD, hu⟩
    rw [mem_leibnizDerSet_iff] at hD
    obtain ⟨n, hn, hDn⟩ := hD
    obtain ⟨Δ, hΔn, hΔu⟩ := (exists_isUnit_localLeibnizDer_order_iff n).mpr ⟨D, hDn, hu⟩
    exact ⟨Δ, (mem_localLeibnizDerSet_iff K A).mpr ⟨n, hn, hΔn⟩, hΔu⟩

end LeibnizInvertible

/-! ### 4. Reduction of order-two Leibniz derivations to ordinary derivations -/

section OrderTwoReduction

/-- There is a unique bracket arrangement of length `2`, namely the single binary product tree
`node leaf leaf`. -/
theorem bracketArrangement_two_eq (f : BracketArrangement 2) :
    f = ⟨BracketTree.node BracketTree.leaf BracketTree.leaf, rfl⟩ :=
  NonAssocRing.bracketArrangement_two_eq f

/-- For any bracket arrangement `f` of length `2`, the space of $f$-Leibniz derivations coincides
with the derivation Lie algebra $\mathrm{Der}(A)$. -/
theorem fLeibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (f : BracketArrangement 2) :
    fLeibnizDerSubmodule R A f = (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  NonAssocRing.fLeibnizDerSubmodule_two_eq_derivation R A f

/-- The space of order-two Leibniz derivations coincides with the derivation Lie algebra
$\mathrm{Der}(A)$. -/
theorem leibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    leibnizDerSubmodule R A 2 = (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  NonAssocRing.leibnizDerSubmodule_two_eq_derivation R A

/-- The space of order-two left Leibniz derivations coincides with the derivation Lie algebra
$\mathrm{Der}(A)$. -/
theorem leftLeibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    leftLeibnizDerSubmodule R A (by omega : 1 ≤ 2) =
      (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  NonAssocRing.leftLeibnizDerSubmodule_two_eq_derivation R A

/-- The space of order-two right Leibniz derivations coincides with the derivation Lie algebra
$\mathrm{Der}(A)$. -/
theorem rightLeibnizDerSubmodule_two_eq_derivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    rightLeibnizDerSubmodule R A (by omega : 1 ≤ 2) =
      (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  NonAssocRing.rightLeibnizDerSubmodule_two_eq_derivation R A

/-- For any bracket arrangement `f` of length `2`, the space of local $f$-Leibniz derivations
coincides with the space of local derivations $\mathrm{LocDer}(A)$. -/
theorem localFLeibnizDerSubmodule_two_eq_localDerivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (f : BracketArrangement 2) :
    localFLeibnizDerSubmodule R A f = NonAssocRing.localDerivationSubmodule R A := by
  rw [localFLeibnizDerSubmodule_eq_reflexiveHull, fLeibnizDerSubmodule_two_eq_derivation,
    localDerivationSubmodule_eq_reflexiveHullSubmodule]

/-- The space of order-two local Leibniz derivations coincides with the space of local derivations
$\mathrm{LocDer}(A)$. -/
theorem localLeibnizDerSubmodule_two_eq_localDerivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    localLeibnizDerSubmodule R A 2 = NonAssocRing.localDerivationSubmodule R A := by
  rw [localLeibnizDerSubmodule_eq_reflexiveHull, leibnizDerSubmodule_two_eq_derivation,
    localDerivationSubmodule_eq_reflexiveHullSubmodule]

/-- The space of order-two local left Leibniz derivations coincides with the space of local
derivations $\mathrm{LocDer}(A)$. -/
theorem localLeftLeibnizDerSubmodule_two_eq_localDerivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    localLeftLeibnizDerSubmodule R A (by omega : 1 ≤ 2) =
      NonAssocRing.localDerivationSubmodule R A := by
  rw [localLeftLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_two_eq_localDerivation]

/-- The space of order-two local right Leibniz derivations coincides with the space of local
derivations $\mathrm{LocDer}(A)$. -/
theorem localRightLeibnizDerSubmodule_two_eq_localDerivation (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    localRightLeibnizDerSubmodule R A (by omega : 1 ≤ 2) =
      NonAssocRing.localDerivationSubmodule R A := by
  rw [localRightLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_two_eq_localDerivation]

end OrderTwoReduction

end Papers.arxiv_2609_09198
