module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.JordanDecomposition
public import Papers.arxiv_2601_05382.NilpotentMould
public import Papers.arxiv_2601_05382.VectorFieldVariance

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Mould Expansion and Geometric Variance Proof for `X_dia` and `X_nil`

Bridges the canonical formal Jordan–Chevalley decomposition (`diaPart`, `nilPart`), the universal
prenormalization and nilpotent/diagonalizable moulds (`preNormP`, `preNormQ`, `preNormR`,
`nilMould`, `diaMould`), and vector-field variance (`actEps`, `varVF`) to establish Section 5.1
of Jacky Cresson and Jordy Palafox, "Variance of vector fields -- Definition
and properties" (`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.actDeriv_unitMould`, `Papers.arxiv_2601_05382.act_unitMould`,
  `Papers.arxiv_2601_05382.linearVF_comp_act`,
  `Papers.arxiv_2601_05382.raisesDeg_actDeriv`, `Papers.arxiv_2601_05382.actAlgEquiv`,
  `Papers.arxiv_2601_05382.isOriginAlgEquiv_actAlgEquiv`:
  mould action identities for `unitMould`, `nablaMould`, degree raising, and symmetral
  origin-preserving formal automorphisms.
- `Papers.arxiv_2601_05382.preNormAuto`,
  `Papers.arxiv_2601_05382.conjDeriv_preNormAuto_totalOp`,
  `Papers.arxiv_2601_05382.nilPart_preparedVF_eq_actDeriv`,
  `Papers.arxiv_2601_05382.diaPart_preparedVF_eq_linearVF_add_actDeriv`,
  `Papers.arxiv_2601_05382.diaPart_preparedVF_eq_conj_linearVF`,
  `Papers.arxiv_2601_05382.raisesDeg_nilPart_preparedVF`:
  prenormalization of a prepared vector field, explicit mould expansions of `X_nil` and `X_dia`,
  formal linearizability of `X_dia`, and vanishing of the linear part of `X_nil`.
- `Papers.arxiv_2601_05382.infConjPrepared`,
  `Papers.arxiv_2601_05382.infConjPrepared_totalOp`,
  `Papers.arxiv_2601_05382.actEps_nilMould_eq_infConj_nilPart`,
  `Papers.arxiv_2601_05382.varVF_nilMould_eq_lie`,
  `Papers.arxiv_2601_05382.act_varMould_nilMould_eq_act_comm`:
  geometric variance proof of `\label{thm_var_nil}` via chart invariance of `X_nil`.

## Source correspondence

- `main.tex` (`\label{varnilpo}`, Section 5.1, lines 615–723).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Line 631 of `main.tex` states `X_dia = ∑_{n ∈ A*} Dia^n B_n`, omitting the diagonal linear
  term `X_lin +`. Because `unitMould` and `nilMould` vanish on `[]`, `diaMould` vanishes on `[]`
  and `actDeriv X.term ... (diaMould ...)` always raises degree (`raisesDeg_actDeriv`), whereas
  `diaPart X.totalOp` has linear part `linearVF X.eig`
  (`diaPart_preparedVF_eq_linearVF_add_actDeriv`; counterexample in
  `exists_counterexample_diaPart_mould_erratum`).
- Consistent with the `infConj` sign convention recorded in `InfinitesimalAuto.lean`, the
  order-one variation of `infConj ε Bc _ Y` is `⁅Y, Bc⁆` (`adRight`), so `varVF` of `nilMould`
  equals `⁅X_nil, Bc⁆` and specializes via anti-multiplicativity of `act` to
  `act X.term (I_c * Nil - Nil * I_c)` (`main.tex:660, 672`).
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Action of `unitMould`, `nablaMould`, and symmetral automorphisms -/

section MouldActionBridge

variable {d : ℕ}

/-- The derivation action of `unitMould` equals the nonlinear part `X.nonlinOp`. -/
theorem actDeriv_unitMould (X : PreparedVF d) :
    actDeriv X.term X.isHomogFamily_term (Mould.unitMould (Fin d → ℤ))
      Mould.isAlternal_unitMould = X.nonlinOp := by
  refine derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ ?_
  rw [actDeriv_apply, coeff_act, PreparedVF.coeff_nonlinOp_X]
  by_cases he : e.degree = 0
  · have hL : (∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree,
        Mould.unitMould (Fin d → ℤ) w *
          coeff e (wordOp X.term w (MvPowerSeries.X j))) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hw0 : w = [] := List.length_eq_zero_iff.mp
          (by have := (mem_wordsUpTo_iff.mp hw).1; omega)
        subst hw0; simp
    have hR : (∑ n ∈ preparedIndexFinset d e.degree,
        coeff e (X.term n (MvPowerSeries.X j))) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [mem_preparedIndexFinset] at hn
        have := (isPreparedIndex_iff.mp hn.1).2; have := hn.2; omega
    rw [hL, hR]
  · have h1 : 1 ≤ e.degree := Nat.pos_of_ne_zero he
    rw [sum_wordsUpTo_eq_sum_range, Finset.sum_eq_single 1]
    · rw [sum_biUnion_wordsOfLen]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [wordsOfLen_zero, Finset.sum_singleton, Mould.unitMould_apply,
        List.length_singleton, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
        wordOp_singleton, Derivation.coeFn_coe]
    · intro r _ hr1
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [mem_wordsOfLen_iff] at hw
      rw [Mould.unitMould_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (hw.1.symm.trans h) hr1, zero_mul]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

/-- The mould action of `unitMould` equals `X.nonlinOp.toLinearMap`. -/
theorem act_unitMould (X : PreparedVF d) :
    act X.term (Mould.unitMould (Fin d → ℤ)) = X.nonlinOp.toLinearMap := by
  rw [← actDeriv_toLinearMap X.term X.isHomogFamily_term (Mould.unitMould (Fin d → ℤ))
    Mould.isAlternal_unitMould, actDeriv_unitMould]

/-- Intertwining between `linearVF X.eig` and `act X.term M`:
`X_lin ∘ Act^M(X) = Act^{∇M}(X) + Act^M(X) ∘ X_lin`. -/
theorem linearVF_comp_act (X : PreparedVF d) (M : Mould (Fin d → ℤ)) :
    (linearVF X.eig).toLinearMap ∘ₗ act X.term M =
      act X.term (Mould.nablaMould (weight X.eig) M) +
        act X.term M ∘ₗ (linearVF X.eig).toLinearMap := by
  refine LinearMap.ext fun f ↦ MvPowerSeries.ext fun e ↦ ?_
  rw [LinearMap.comp_apply, Derivation.coeFn_coe, coeff_linearVF, coeff_act, Finset.mul_sum,
    LinearMap.add_apply, LinearMap.comp_apply, Derivation.coeFn_coe, map_add, coeff_act,
    coeff_act, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcw := congrArg (coeff e) (LinearMap.congr_fun (linearVF_comp_wordOp_term X w) f)
  simp only [LinearMap.comp_apply, Derivation.coeFn_coe, coeff_linearVF, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, coeff_smul] at hcw
  rw [mul_left_comm, hcw, Mould.nablaMould_apply]
  ring

/-- The derivation action `actDeriv B hB M hM` of any alternal mould `M` raises total degree by
at least `1`. -/
theorem raisesDeg_actDeriv {B : (Fin d → ℤ) → FormalVF d} (hB : IsHomogFamily B)
    {M : Mould (Fin d → ℤ)} (hM : M.IsAlternal) : RaisesDeg (actDeriv B hB M hM) := by
  rw [raisesDeg_iff]
  intro k f hf e he
  rw [actDeriv_apply, coeff_act]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  cases w with
  | nil => simp [(Mould.isAlternal_iff.mp hM).1]
  | cons a u =>
    rw [coeff_wordOp_eq_zero_of_lt_add B hB.raisesDeg (a :: u) hf
      (by simp only [List.length_cons] at he ⊢; omega), mul_zero]

/-- Any pair of mutually inverse symmetral moulds `P, Q` induces a `ℂ`-algebra automorphism
`actAlgEquiv` of `FormalSeries d`. -/
noncomputable def actAlgEquiv (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    {P Q : Mould (Fin d → ℤ)} (hP : P.IsSymmetral) (hQ : Q.IsSymmetral)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) : FormalSeries d ≃ₐ[ℂ] FormalSeries d :=
  AlgEquiv.ofAlgHom (actAlgHom B hB P hP) (actAlgHom B hB Q hQ)
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, actAlgHom_apply, actAlgHom_apply, AlgHom.id_apply,
        ← LinearMap.comp_apply, act_mul B hB P Q, hQP, act_one, LinearMap.id_apply])
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, actAlgHom_apply, actAlgHom_apply, AlgHom.id_apply,
        ← LinearMap.comp_apply, act_mul B hB Q P, hPQ, act_one, LinearMap.id_apply])

@[simp] theorem actAlgEquiv_apply (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    {P Q : Mould (Fin d → ℤ)} (hP : P.IsSymmetral) (hQ : Q.IsSymmetral)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (f : FormalSeries d) :
    actAlgEquiv B hB hP hQ hPQ hQP f = act B P f := by
  rw [actAlgEquiv, AlgEquiv.ofAlgHom_apply, actAlgHom_apply]

@[simp] theorem actAlgEquiv_symm_apply (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    {P Q : Mould (Fin d → ℤ)} (hP : P.IsSymmetral) (hQ : Q.IsSymmetral)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (f : FormalSeries d) :
    (actAlgEquiv B hB hP hQ hPQ hQP).symm f = act B Q f := by
  rw [actAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, actAlgHom_apply]

private lemma constantCoeff_act_X (B : (Fin d → ℤ) → FormalVF d) (M : Mould (Fin d → ℤ))
    (j : Fin d) : constantCoeff (act B M (MvPowerSeries.X j)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_act]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw0 : w = [] := List.length_eq_zero_iff.mp
    (by have := (mem_wordsUpTo_iff.mp hw).1; simp only [map_zero] at this; omega)
  subst hw0; simp [coeff_zero_eq_constantCoeff]

/-- Every symmetral mould automorphism `actAlgEquiv` preserves the maximal ideal `varsIdeal`. -/
theorem isOriginAlgEquiv_actAlgEquiv (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    {P Q : Mould (Fin d → ℤ)} (hP : P.IsSymmetral) (hQ : Q.IsSymmetral)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    IsOriginAlgEquiv (actAlgEquiv B hB hP hQ hPQ hQP) := by
  rw [isOriginAlgEquiv_iff]; intro j
  rw [actAlgEquiv_apply, actAlgEquiv_symm_apply]
  exact ⟨constantCoeff_act_X B P j, constantCoeff_act_X B Q j⟩

private lemma conjDeriv_actAlgEquiv_symm_actDeriv (B : (Fin d → ℤ) → FormalVF d)
    (hB : IsHomogFamily B) {P Q R : Mould (Fin d → ℤ)}
    (hP : P.IsSymmetral) (hQ : Q.IsSymmetral) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hR : R.IsAlternal) :
    conjDeriv (actAlgEquiv B hB hP hQ hPQ hQP).symm (actDeriv B hB R hR) =
      actDeriv B hB (P * R * Q) (hR.conj_of_symmetral hP hQ hPQ) := by
  refine derivation_ext fun j ↦ ?_
  have hf := LinearMap.congr_fun (act_mul B hB R P) (MvPowerSeries.X j)
  have hg := LinearMap.congr_fun (act_mul B hB Q (P * R)) (MvPowerSeries.X j)
  rw [LinearMap.comp_apply] at hf hg
  rw [conjDeriv_apply, AlgEquiv.symm_symm, actAlgEquiv_symm_apply, actAlgEquiv_apply,
    actDeriv_apply, actDeriv_apply, hf, hg]

private lemma lie_actDeriv_eq_act_comm (B : (Fin d → ℤ) → FormalVF d) (hB : IsHomogFamily B)
    {M N : Mould (Fin d → ℤ)} (hM : M.IsAlternal) (hN : N.IsAlternal) :
    (⁅actDeriv B hB M hM, actDeriv B hB N hN⁆ : FormalVF d).toLinearMap =
      act B (N * M - M * N) := by
  refine LinearMap.ext fun f ↦ ?_
  have h1 := LinearMap.congr_fun (act_mul B hB M N) f
  have h2 := LinearMap.congr_fun (act_mul B hB N M) f
  rw [LinearMap.comp_apply] at h1 h2
  change actDeriv B hB M hM (actDeriv B hB N hN f) -
    actDeriv B hB N hN (actDeriv B hB M hM f) = _
  rw [actDeriv_apply, actDeriv_apply, actDeriv_apply, actDeriv_apply, h1, h2,
    ← LinearMap.sub_apply, ← act_sub]

end MouldActionBridge

/-! ### 2. Prenormalization automorphism and mould expansion of `X_dia` and `X_nil` -/

section PreNormalizationBridge

variable {d : ℕ}

/-- The formal prenormalization automorphism `Θ = Act^{P^•}(X)` induced by `preNormP`. -/
noncomputable def preNormAuto (X : PreparedVF d) : FormalSeries d ≃ₐ[ℂ] FormalSeries d :=
  actAlgEquiv X.term X.isHomogFamily_term
    (Mould.isSymmetral_preNormP (weight X.eig))
    (Mould.isSymmetral_preNormQ (weight X.eig))
    (Mould.preNormP_mul_preNormQ (weight X.eig))
    (Mould.preNormQ_mul_preNormP (weight X.eig))

/-- Defining formula for `preNormAuto`. -/
theorem preNormAuto_def (X : PreparedVF d) :
    preNormAuto X =
      actAlgEquiv X.term X.isHomogFamily_term
        (Mould.isSymmetral_preNormP (weight X.eig))
        (Mould.isSymmetral_preNormQ (weight X.eig))
        (Mould.preNormP_mul_preNormQ (weight X.eig))
        (Mould.preNormQ_mul_preNormP (weight X.eig)) := by rfl

@[simp] theorem preNormAuto_apply (X : PreparedVF d) (f : FormalSeries d) :
    preNormAuto X f = act X.term (Mould.preNormP (weight X.eig)) f := by
  rw [preNormAuto_def, actAlgEquiv_apply]

@[simp] theorem preNormAuto_symm_apply (X : PreparedVF d) (f : FormalSeries d) :
    (preNormAuto X).symm f = act X.term (Mould.preNormQ (weight X.eig)) f := by
  rw [preNormAuto_def, actAlgEquiv_symm_apply]

/-- The prenormalization automorphism `preNormAuto X` is origin-preserving. -/
theorem isOriginAlgEquiv_preNormAuto (X : PreparedVF d) :
    IsOriginAlgEquiv (preNormAuto X) :=
  isOriginAlgEquiv_actAlgEquiv X.term X.isHomogFamily_term
    (Mould.isSymmetral_preNormP (weight X.eig))
    (Mould.isSymmetral_preNormQ (weight X.eig))
    (Mould.preNormP_mul_preNormQ (weight X.eig))
    (Mould.preNormQ_mul_preNormP (weight X.eig))

/-- **Prenormalization theorem**: conjugating `X.totalOp` by `preNormAuto X` sends it into
resonant normal form `X_lin + Act^{R^•}(X)`. -/
theorem conjDeriv_preNormAuto_totalOp (X : PreparedVF d) :
    conjDeriv (preNormAuto X) X.totalOp =
      linearVF X.eig +
        actDeriv X.term X.isHomogFamily_term (Mould.preNormR (weight X.eig))
          (Mould.isAlternal_preNormR (weight X.eig)) := by
  let R := Mould.preNormR (weight X.eig)
  have hR := Mould.isAlternal_preNormR (weight X.eig)
  have hL : (conjDeriv (preNormAuto X) X.totalOp).toLinearMap ∘ₗ
      (preNormAuto X).toLinearMap =
      (preNormAuto X).toLinearMap ∘ₗ X.totalOp.toLinearMap :=
    LinearMap.ext fun f ↦ by
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
        conjDeriv_apply, AlgEquiv.symm_apply_apply, LinearMap.comp_apply,
        AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe]
  have hP : (preNormAuto X).toLinearMap = act X.term (Mould.preNormP (weight X.eig)) :=
    LinearMap.ext fun f ↦ by rw [AlgEquiv.toLinearMap_apply, preNormAuto_apply]
  have hX : X.totalOp.toLinearMap =
      (linearVF X.eig).toLinearMap + act X.term (Mould.unitMould (Fin d → ℤ)) :=
    LinearMap.ext fun f ↦ by
      change X.totalOp f = linearVF X.eig f + act X.term (Mould.unitMould (Fin d → ℤ)) f
      rw [PreparedVF.totalOp_def, add_apply, act_unitMould X, Derivation.coeFn_coe]
  have hRHS : (linearVF X.eig + actDeriv X.term X.isHomogFamily_term R hR).toLinearMap =
      (linearVF X.eig).toLinearMap + act X.term R :=
    LinearMap.ext fun f ↦ by
      change (linearVF X.eig + actDeriv X.term X.isHomogFamily_term R hR) f =
        linearVF X.eig f + act X.term R f
      rw [add_apply, actDeriv_apply]
  have hcomp :
      (conjDeriv (preNormAuto X) X.totalOp).toLinearMap ∘ₗ (preNormAuto X).toLinearMap =
        (linearVF X.eig + actDeriv X.term X.isHomogFamily_term R hR).toLinearMap ∘ₗ
          (preNormAuto X).toLinearMap := by
    rw [hL, hRHS, hP, hX, LinearMap.comp_add, LinearMap.add_comp,
      act_mul X.term X.isHomogFamily_term, linearVF_comp_act X,
      act_mul X.term X.isHomogFamily_term, Mould.nablaMould_preNormP (weight X.eig), act_sub]
    abel
  refine Derivation.ext fun f ↦ ?_
  have hf := LinearMap.congr_fun hcomp ((preNormAuto X).symm f)
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply] at hf
  exact hf

private lemma actDeriv_congr {B : (Fin d → ℤ) → FormalVF d} (hB : IsHomogFamily B)
    {M N : Mould (Fin d → ℤ)} (hM : M.IsAlternal) (hN : N.IsAlternal) (h : M = N) :
    actDeriv B hB M hM = actDeriv B hB N hN := by subst h; rfl

private lemma jordan_conj_and_act_nil (X : PreparedVF d) :
    diaPart X.totalOp X.preservesVarsIdeal_totalOp =
        conjDeriv (preNormAuto X).symm (linearVF X.eig) ∧
      nilPart X.totalOp X.preservesVarsIdeal_totalOp =
        actDeriv X.term X.isHomogFamily_term (Mould.nilMould (weight X.eig))
          (Mould.isAlternal_nilMould (weight X.eig)) := by
  let Φ := (preNormAuto X).symm
  let R := Mould.preNormR (weight X.eig)
  let hR := Mould.isAlternal_preNormR (weight X.eig)
  let N := actDeriv X.term X.isHomogFamily_term (Mould.nilMould (weight X.eig))
    (Mould.isAlternal_nilMould (weight X.eig))
  have hN_conj : conjDeriv Φ (actDeriv X.term X.isHomogFamily_term R hR) = N := by
    dsimp only [Φ]; rw [preNormAuto_def]
    exact (conjDeriv_actAlgEquiv_symm_actDeriv X.term X.isHomogFamily_term
      (Mould.isSymmetral_preNormP (weight X.eig))
      (Mould.isSymmetral_preNormQ (weight X.eig))
      (Mould.preNormP_mul_preNormQ (weight X.eig))
      (Mould.preNormQ_mul_preNormP (weight X.eig)) hR).trans
      (actDeriv_congr X.isHomogFamily_term _ _ (Mould.nilMould_def (weight X.eig)).symm)
  have hsum : X.totalOp = conjDeriv Φ (linearVF X.eig) + N := by
    have hconj := congrArg (conjDeriv Φ) (conjDeriv_preNormAuto_totalOp X)
    have hcancel : conjDeriv Φ (conjDeriv (preNormAuto X) X.totalOp) = X.totalOp :=
      Derivation.ext fun f ↦ by
        dsimp only [Φ]
        rw [conjDeriv_apply, conjDeriv_apply, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply,
          AlgEquiv.symm_apply_apply]
    rwa [hcancel, conjDeriv_add, hN_conj] at hconj
  have hcommR : ⁅linearVF X.eig, actDeriv X.term X.isHomogFamily_term R hR⁆ = 0 := by
    refine Derivation.ext fun f ↦ ?_
    rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
    have hcomp := linearVF_comp_act X R
    rw [Mould.nablaMould_preNormR (weight X.eig), act_zero, zero_add] at hcomp
    have hf := LinearMap.congr_fun hcomp f
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe] at hf
    rw [actDeriv_apply, actDeriv_apply]; exact hf
  have hcomm : ⁅conjDeriv Φ (linearVF X.eig), N⁆ = 0 := by
    rw [← hN_conj, ← conjDeriv_lie, hcommR]
    exact Derivation.ext fun f ↦ by simp
  exact eq_diaPart_and_nilPart_of_conj_linearVF X.preservesVarsIdeal_totalOp
    (isOriginAlgEquiv_preNormAuto X).symm X.eig hsum hcomm rfl
    (raisesDeg_actDeriv X.isHomogFamily_term (Mould.isAlternal_nilMould (weight X.eig)))

/-- **Formal linearizability of `X_dia`**: `diaPart X.totalOp` is formally conjugate to
`linearVF X.eig` via `preNormAuto X`. -/
theorem diaPart_preparedVF_eq_conj_linearVF (X : PreparedVF d) :
    diaPart X.totalOp X.preservesVarsIdeal_totalOp =
      conjDeriv (preNormAuto X).symm (linearVF X.eig) :=
  (jordan_conj_and_act_nil X).1

/-- **Mould expansion of `X_nil`**: `nilPart X.totalOp` equals `Act^{Nil^•}(X)`. -/
theorem nilPart_preparedVF_eq_actDeriv (X : PreparedVF d) :
    nilPart X.totalOp X.preservesVarsIdeal_totalOp =
      actDeriv X.term X.isHomogFamily_term (Mould.nilMould (weight X.eig))
        (Mould.isAlternal_nilMould (weight X.eig)) :=
  (jordan_conj_and_act_nil X).2

/-- **Mould expansion of `X_dia`**: `diaPart X.totalOp` equals `X_lin + Act^{Dia^•}(X)`. -/
theorem diaPart_preparedVF_eq_linearVF_add_actDeriv (X : PreparedVF d) :
    diaPart X.totalOp X.preservesVarsIdeal_totalOp =
      linearVF X.eig +
        actDeriv X.term X.isHomogFamily_term (Mould.diaMould (weight X.eig))
          (Mould.isAlternal_diaMould (weight X.eig)) := by
  have hsum := diaPart_add_nilPart X.totalOp X.preservesVarsIdeal_totalOp
  rw [nilPart_preparedVF_eq_actDeriv X] at hsum
  have htot : X.totalOp = linearVF X.eig + actDeriv X.term X.isHomogFamily_term
      (Mould.unitMould (Fin d → ℤ)) Mould.isAlternal_unitMould := by
    rw [PreparedVF.totalOp_def, actDeriv_unitMould]
  have hsub : actDeriv X.term X.isHomogFamily_term (Mould.unitMould (Fin d → ℤ))
        Mould.isAlternal_unitMould -
      actDeriv X.term X.isHomogFamily_term (Mould.nilMould (weight X.eig))
        (Mould.isAlternal_nilMould (weight X.eig)) =
      actDeriv X.term X.isHomogFamily_term (Mould.diaMould (weight X.eig))
        (Mould.isAlternal_diaMould (weight X.eig)) :=
    Derivation.ext fun f ↦ by
      rw [sub_apply, actDeriv_apply, actDeriv_apply, actDeriv_apply,
        Mould.diaMould_def, act_sub, LinearMap.sub_apply]
  rw [eq_sub_of_add_eq hsum, htot, add_sub_assoc, hsub]

/-- `nilPart X.totalOp` has no linear component (`RaisesDeg`). -/
theorem raisesDeg_nilPart_preparedVF (X : PreparedVF d) :
    RaisesDeg (nilPart X.totalOp X.preservesVarsIdeal_totalOp) := by
  rw [nilPart_preparedVF_eq_actDeriv X]
  exact raisesDeg_actDeriv X.isHomogFamily_term (Mould.isAlternal_nilMould (weight X.eig))

end PreNormalizationBridge

/-! ### 3. Geometric variance proof of Section 5.1 -/

section GeometricVariance

variable {d : ℕ}

/-- Package the infinitesimally conjugated vector field `infConjOp X c hc Bc hBc ε` as a
`PreparedVF d` with identical eigenvalues `X.eig` and full prepared alphabet. -/
noncomputable def infConjPrepared (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) : PreparedVF d where
  eig := X.eig
  alphabet := {n | IsPreparedIndex n}
  alphabet_prepared _ hn := hn
  term := infConjTerm X c hc Bc hBc ε
  term_homog n := (isHomogFamily_iff.mp (isHomogFamily_infConjTerm X c hc Bc hBc ε) n).1
  term_outside n hn := by
    rw [infConjTerm_def]
    split_ifs with h
    · exact absurd h hn
    · rfl

@[simp] theorem infConjPrepared_eig (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) :
    (infConjPrepared X c hc Bc hBc ε).eig = X.eig := by rfl

@[simp] theorem infConjPrepared_alphabet (X : PreparedVF d) (c : Fin d → ℤ)
    (hc : IsPreparedIndex c) (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) :
    (infConjPrepared X c hc Bc hBc ε).alphabet = {n | IsPreparedIndex n} := by rfl

@[simp] theorem infConjPrepared_term (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) :
    (infConjPrepared X c hc Bc hBc ε).term = infConjTerm X c hc Bc hBc ε := by rfl

private lemma finsupp_degree_eq_zero_iff' {e : Fin d →₀ ℕ} : e.degree = 0 ↔ e = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ Finsupp.notMem_support_iff.mp fun hm ↦ ?_,
    by rintro rfl; simp⟩
  exact (Finsupp.mem_support_iff.mp hm)
    (Finset.sum_eq_zero_iff.mp (h : ∑ j ∈ e.support, e j = 0) i hm)

private lemma raisesDeg_lie_of_preservesVarsIdeal {D B : FormalVF d}
    (hD : PreservesVarsIdeal D) (hB : RaisesDeg B) : RaisesDeg ⁅D, B⁆ := by
  rw [raisesDeg_iff]; intro m f hf e he
  rw [Derivation.commutator_apply, map_sub,
    hD.coeff_eq_zero_of_lt (fun u hu ↦ raisesDeg_iff.mp hB m f hf u hu) he,
    raisesDeg_iff.mp hB m (D f) (fun u hu ↦ hD.coeff_eq_zero_of_lt hf hu) e he, sub_zero]

private lemma adRight_iterate_raisesDeg {D B : FormalVF d} (hD : PreservesVarsIdeal D)
    (hB : RaisesDeg B) (r : ℕ) :
    ∃ T : FormalVF d, RaisesDeg T ∧
      (adRight B.toLinearMap)^[r + 1] D.toLinearMap = T.toLinearMap := by
  induction r with
  | zero => exact ⟨⁅D, B⁆, raisesDeg_lie_of_preservesVarsIdeal hD hB, adRight_derivation B D⟩
  | succ r ih =>
    rcases ih with ⟨T, hT, hEq⟩
    exact ⟨⁅T, B⁆, raisesDeg_lie_of_preservesVarsIdeal hT.preservesVarsIdeal hB,
      by rw [Function.iterate_succ_apply', hEq, adRight_derivation]⟩

/-- The total derivation of `infConjPrepared X c hc Bc hBc ε` equals `infConjOp X c hc Bc hBc ε`.
-/
theorem infConjPrepared_totalOp (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) :
    (infConjPrepared X c hc Bc hBc ε).totalOp = infConjOp X c hc Bc hBc ε := by
  classical
  refine derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ ?_
  rw [PreparedVF.coeff_totalOp_X, infConjPrepared_eig, infConjPrepared_term]
  have hBc_rd : RaisesDeg Bc := hBc.raisesDeg_of_prepared hc
  by_cases he0 : e.degree = 0
  · have hez : e = 0 := finsupp_degree_eq_zero_iff'.mp he0
    subst hez
    have hL1 : coeff (0 : Fin d →₀ ℕ) (linearVF X.eig (MvPowerSeries.X j)) = 0 := by
      rw [coeff_zero_eq_constantCoeff]
      exact preservesVarsIdeal_iff.mp (preservesVarsIdeal_linearVF X.eig) j
    have hL2 : (∑ n ∈ preparedIndexFinset d (0 : Fin d →₀ ℕ).degree,
        coeff (0 : Fin d →₀ ℕ) (infConjTerm X c hc Bc hBc ε n (MvPowerSeries.X j))) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [mem_preparedIndexFinset] at hn
        have := (isPreparedIndex_iff.mp hn.1).2; have := hn.2
        simp only [map_zero, Nat.cast_zero] at this; omega
    have hR : coeff (0 : Fin d →₀ ℕ) (infConjOp X c hc Bc hBc ε (MvPowerSeries.X j)) = 0 := by
      rw [coeff_zero_eq_constantCoeff, infConjOp_def]
      exact preservesVarsIdeal_iff.mp (X.preservesVarsIdeal_totalOp.infConj ε hBc_rd) j
    rw [hL1, hL2, add_zero, hR]
  · by_cases he1 : e.degree = 1
    · have hL2 : (∑ n ∈ preparedIndexFinset d e.degree,
          coeff e (infConjTerm X c hc Bc hBc ε n (MvPowerSeries.X j))) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [mem_preparedIndexFinset] at hn
          rw [infConjTerm_def]
          split_ifs
          · apply isHomogDeriv_iff.mp (isHomogDeriv_homogPart n (infConjOp X c hc Bc hBc ε)) j e
            intro heq
            have htd := congrArg totalDeg heq
            rw [totalDeg_finsupp_coe, totalDeg_add, totalDeg_single] at htd
            have := (isPreparedIndex_iff.mp hn.1).2; omega
          · simp
      have hXj : ∀ m : Fin d →₀ ℕ, m.degree < 1 →
          coeff m (MvPowerSeries.X j : FormalSeries d) = 0 := fun m hm ↦ by
        have hm0 : m = 0 := finsupp_degree_eq_zero_iff'.mp (by omega)
        subst hm0; simp [coeff_zero_eq_constantCoeff]
      have hR : coeff e (infConjOp X c hc Bc hBc ε (MvPowerSeries.X j)) =
          coeff e (linearVF X.eig (MvPowerSeries.X j)) := by
        rw [infConjOp_def, coeff_infConj, Finset.sum_range_succ']
        have h0 : ε ^ 0 * coeff e ((expAdSeries Bc.toLinearMap X.totalOp.toLinearMap).coeff 0
              (MvPowerSeries.X j)) = coeff e (linearVF X.eig (MvPowerSeries.X j)) := by
          rw [pow_zero, one_mul, coeff_expAdSeries, Nat.factorial_zero, Nat.cast_one, inv_one,
            one_smul, Function.iterate_zero_apply, Derivation.coeFn_coe,
            PreparedVF.totalOp_def, add_apply, map_add,
            raisesDeg_iff.mp X.raisesDeg_nonlinOp 1 (MvPowerSeries.X j) hXj e (by omega),
            add_zero]
        have hrest : (∑ k ∈ Finset.range (e.degree + 1), ε ^ (k + 1) *
            coeff e ((expAdSeries Bc.toLinearMap X.totalOp.toLinearMap).coeff (k + 1)
              (MvPowerSeries.X j))) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rcases adRight_iterate_raisesDeg X.preservesVarsIdeal_totalOp hBc_rd k with
              ⟨T, hT, hEq⟩
            rw [coeff_expAdSeries, hEq, LinearMap.smul_apply, Derivation.coeFn_coe, coeff_smul,
              raisesDeg_iff.mp hT 1 (MvPowerSeries.X j) hXj e (by omega), mul_zero, mul_zero]
        rw [hrest, zero_add, h0]
      rw [hL2, add_zero, hR]
    · have he2 : 2 ≤ e.degree := by omega
      have hL1 : coeff e (linearVF X.eig (MvPowerSeries.X j)) = 0 := by
        rw [linearVF_X, coeff_C_mul, X_def, coeff_monomial,
          ite_eq_right_iff.mpr fun h ↦ ?_, mul_zero]
        have hd := congrArg Finsupp.degree h; rw [Finsupp.degree_single] at hd; omega
      let n₀ : Fin d → ℤ := (fun k ↦ (e k : ℤ)) - Pi.single j 1
      have hn₀_prep : IsPreparedIndex n₀ := by
        refine isPreparedIndex_iff.mpr ⟨⟨j, ?_, ?_⟩, ?_⟩
        · dsimp only [n₀]; rw [Pi.sub_apply, Pi.single_eq_same]; omega
        · intro k hkj; dsimp only [n₀]; rw [Pi.sub_apply, Pi.single_eq_of_ne hkj]; omega
        · rw [totalDeg_sub, totalDeg_finsupp_coe, totalDeg_single]; omega
      have hn₀_mem : n₀ ∈ preparedIndexFinset d e.degree :=
        mem_preparedIndexFinset.mpr
          ⟨hn₀_prep, by rw [totalDeg_sub, totalDeg_finsupp_coe, totalDeg_single]; omega⟩
      have hL2 : (∑ n ∈ preparedIndexFinset d e.degree,
          coeff e (infConjTerm X c hc Bc hBc ε n (MvPowerSeries.X j))) =
          coeff e (infConjOp X c hc Bc hBc ε (MvPowerSeries.X j)) := by
        rw [Finset.sum_eq_single n₀]
        · rw [infConjTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hn₀_prep h,
            coeff_homogPart_X, ite_eq_left_iff.mpr fun hne ↦ ?_]
          exfalso; apply hne; ext k; simp [n₀]
        · intro n hn hnn₀
          have hprep : IsPreparedIndex n := (mem_preparedIndexFinset.mp hn).1
          rw [infConjTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hprep h,
            coeff_homogPart_X, ite_eq_right_iff.mpr fun heq ↦ ?_]
          exfalso; apply hnn₀; ext k
          have hk := congrFun heq k; simp only [Pi.add_apply] at hk
          dsimp only [n₀]; rw [Pi.sub_apply]; omega
        · exact fun hnot ↦ absurd hn₀_mem hnot
      rw [hL1, zero_add, hL2]

/-- **Chart invariance for the mould action**: evaluating `Nil^•` on the perturbed family `X_ε`
recovers the infinitesimal conjugation `(X_nil)_ε` of `nilPart X.totalOp`. -/
theorem actEps_nilMould_eq_infConj_nilPart (X : PreparedVF d) (c : Fin d → ℤ)
    (hc : IsPreparedIndex c) (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) :
    actEps X c hc Bc hBc (Mould.nilMould (weight X.eig)) ε =
      (infConj ε Bc (hBc.raisesDeg_of_prepared hc)
        (nilPart X.totalOp X.preservesVarsIdeal_totalOp)).toLinearMap := by
  let Y := infConjPrepared X c hc Bc hBc ε
  have hact : act (infConjTerm X c hc Bc hBc ε) (Mould.nilMould (weight X.eig)) =
      (nilPart Y.totalOp Y.preservesVarsIdeal_totalOp).toLinearMap := by
    rw [nilPart_preparedVF_eq_actDeriv Y, actDeriv_toLinearMap]; simp [Y]
  have htot : Y.totalOp = infConj ε Bc (hBc.raisesDeg_of_prepared hc) X.totalOp :=
    (infConjPrepared_totalOp X c hc Bc hBc ε).trans (infConjOp_def X c hc Bc hBc ε)
  have hnil : nilPart Y.totalOp Y.preservesVarsIdeal_totalOp =
      infConj ε Bc (hBc.raisesDeg_of_prepared hc)
        (nilPart X.totalOp X.preservesVarsIdeal_totalOp) := by
    have hcongr : ∀ {D₁ D₂ : FormalVF d} (h₁ : PreservesVarsIdeal D₁)
        (h₂ : PreservesVarsIdeal D₂), D₁ = D₂ → nilPart D₁ h₁ = nilPart D₂ h₂ := by
      rintro D₁ _ h₁ h₂ rfl; rfl
    rw [hcongr Y.preservesVarsIdeal_totalOp
      (X.preservesVarsIdeal_totalOp.infConj ε (hBc.raisesDeg_of_prepared hc)) htot]
    exact nilPart_infConj ε Bc (hBc.raisesDeg_of_prepared hc) X.totalOp
      X.preservesVarsIdeal_totalOp
  rw [actEps_def, hact, hnil]

/-- The variance of `Act^{Nil^•}(X)` under perturbation `B_c` equals the Lie bracket
`⁅X_nil, B_c⁆`. -/
theorem varVF_nilMould_eq_lie (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) :
    varVF X c hc Bc hBc (Mould.nilMould (weight X.eig)) =
      (⁅nilPart X.totalOp X.preservesVarsIdeal_totalOp, Bc⁆ : FormalVF d).toLinearMap := by
  refine LinearMap.ext fun f ↦ MvPowerSeries.ext fun e ↦ ?_
  let Y := nilPart X.totalOp X.preservesVarsIdeal_totalOp
  let R : Polynomial ℂ := ∑ k ∈ Finset.range e.degree,
    Polynomial.C (coeff e ((expAdSeries Bc.toLinearMap Y.toLinearMap).coeff (k + 2) f)) *
      Polynomial.X ^ k
  have hexp : ∀ ε : ℂ,
      coeff e (actEps X c hc Bc hBc (Mould.nilMould (weight X.eig)) ε f) =
        coeff e (Y f) + ε * coeff e (⁅Y, Bc⁆ f) + ε ^ 2 * R.eval ε := by
    intro ε
    rw [actEps_nilMould_eq_infConj_nilPart, Derivation.coeFn_coe,
      coeff_infConj ε Bc (hBc.raisesDeg_of_prepared hc) Y f e,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : coeff e ((expAdSeries Bc.toLinearMap Y.toLinearMap).coeff 0 f) = coeff e (Y f) := by
      rw [coeff_expAdSeries, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        Function.iterate_zero_apply, Derivation.coeFn_coe]
    have h1 : coeff e ((expAdSeries Bc.toLinearMap Y.toLinearMap).coeff 1 f) =
        coeff e (⁅Y, Bc⁆ f) := by
      rw [coeff_expAdSeries, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        Function.iterate_one, adRight_derivation, Derivation.coeFn_coe]
    have heval : R.eval ε = ∑ k ∈ Finset.range e.degree,
        coeff e ((expAdSeries Bc.toLinearMap Y.toLinearMap).coeff (k + 2) f) * ε ^ k := by
      change Polynomial.evalRingHom ε R = _; dsimp only [R]; rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have htail :
        (∑ k ∈ Finset.range e.degree, ε ^ (k + 1 + 1) *
            coeff e ((expAdSeries Bc.toLinearMap Y.toLinearMap).coeff (k + 1 + 1) f)) =
        ∑ k ∈ Finset.range e.degree, ε ^ 2 *
          (coeff e ((expAdSeries Bc.toLinearMap Y.toLinearMap).coeff (k + 2) f) * ε ^ k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show k + 1 + 1 = k + 2 from rfl, pow_add]; ring
    rw [h0, h1, heval, Finset.mul_sum, pow_zero, one_mul, pow_one, htail]; ring
  exact (eq_varVF_of_expansion X c hc Bc hBc (Mould.nilMould (weight X.eig)) f e hexp).symm

/-- **Geometric variance proof of the `Var_c(Nil^•)` equation**: specializing
`varVF_nilMould_eq_lie` to `c ∈ X.alphabet` and `Bc = X.term c` identifies the action of
`Var_c(Nil^•)` with `Act^{I_c × Nil^• - Nil^• × I_c}(X)`. -/
theorem act_varMould_nilMould_eq_act_comm (X : PreparedVF d) {c : Fin d → ℤ}
    (hcA : c ∈ X.alphabet) :
    act X.term (Mould.varMould (weight X.eig) c (Mould.nilMould (weight X.eig))) =
      act X.term
        (Mould.letterMould c * Mould.nilMould (weight X.eig) -
          Mould.nilMould (weight X.eig) * Mould.letterMould c) := by
  have hc := X.alphabet_prepared c hcA
  have hIc : X.term c = actDeriv X.term X.isHomogFamily_term (Mould.letterMould c)
      (Mould.isAlternal_letterMould c) := by
    refine Derivation.ext fun f ↦ ?_
    rw [actDeriv_apply, act_letterMould X.term X.isHomogFamily_term c, Derivation.coeFn_coe]
  rw [← varVF_eq_act_varMould X hcA (Mould.nilMould (weight X.eig)),
    varVF_nilMould_eq_lie X c hc (X.term c) (X.term_homog c),
    nilPart_preparedVF_eq_actDeriv X, hIc]
  exact lie_actDeriv_eq_act_comm X.term X.isHomogFamily_term
    (Mould.isAlternal_nilMould (weight X.eig)) (Mould.isAlternal_letterMould c)

/-- From `[X_dia, X_nil] = 0` and `X_dia + X_nil = X`,
`Act^{∇(Nil^•)}(X) = Act^{I × Nil^• - Nil^• × I}(X)`. -/
theorem act_nablaMould_nilMould_eq_act_comm (X : PreparedVF d) :
    act X.term (Mould.nablaMould (weight X.eig) (Mould.nilMould (weight X.eig))) =
      act X.term
        (Mould.unitMould (Fin d → ℤ) * Mould.nilMould (weight X.eig) -
          Mould.nilMould (weight X.eig) * Mould.unitMould (Fin d → ℤ)) := by
  have hcomm_tot : ⁅X.totalOp, nilPart X.totalOp X.preservesVarsIdeal_totalOp⁆ = 0 := by
    have hd := congrArg (· + ⁅nilPart X.totalOp X.preservesVarsIdeal_totalOp,
        nilPart X.totalOp X.preservesVarsIdeal_totalOp⁆)
      (lie_diaPart_nilPart X.totalOp X.preservesVarsIdeal_totalOp)
    refine Derivation.ext fun f ↦ ?_
    have hdf := congrArg (fun D : FormalVF d ↦ D f) hd
    have hsum : ∀ g : FormalSeries d,
        diaPart X.totalOp X.preservesVarsIdeal_totalOp g +
          nilPart X.totalOp X.preservesVarsIdeal_totalOp g = X.totalOp g := fun g ↦ by
      rw [← add_apply, diaPart_add_nilPart]
    simp only [add_apply, Derivation.commutator_apply, zero_apply, add_zero, sub_self] at hdf
    rw [Derivation.commutator_apply, zero_apply,
      ← hsum (nilPart X.totalOp X.preservesVarsIdeal_totalOp f), ← hsum f, map_add]
    linear_combination hdf
  have hlin_nil :
      (linearVF X.eig).toLinearMap ∘ₗ
          (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap -
        (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap ∘ₗ
          (linearVF X.eig).toLinearMap =
      (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap ∘ₗ X.nonlinOp.toLinearMap -
        X.nonlinOp.toLinearMap ∘ₗ
          (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap := by
    refine LinearMap.ext fun f ↦ ?_
    have h0 := congrArg (fun D : FormalVF d ↦ D f) hcomm_tot
    have htot : ∀ g : FormalSeries d, X.totalOp g = linearVF X.eig g + X.nonlinOp g := fun g ↦ by
      rw [PreparedVF.totalOp_def, add_apply]
    rw [Derivation.commutator_apply, zero_apply,
      htot (nilPart X.totalOp X.preservesVarsIdeal_totalOp f), htot f, map_add] at h0
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
    linear_combination h0
  have hL :
      (linearVF X.eig).toLinearMap ∘ₗ
          (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap -
        (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap ∘ₗ
          (linearVF X.eig).toLinearMap =
      act X.term (Mould.nablaMould (weight X.eig) (Mould.nilMould (weight X.eig))) := by
    rw [nilPart_preparedVF_eq_actDeriv X, actDeriv_toLinearMap, linearVF_comp_act X]; abel
  have hR :
      (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap ∘ₗ X.nonlinOp.toLinearMap -
        X.nonlinOp.toLinearMap ∘ₗ
          (nilPart X.totalOp X.preservesVarsIdeal_totalOp).toLinearMap =
      act X.term (Mould.unitMould (Fin d → ℤ) * Mould.nilMould (weight X.eig) -
        Mould.nilMould (weight X.eig) * Mould.unitMould (Fin d → ℤ)) := by
    rw [nilPart_preparedVF_eq_actDeriv X, ← actDeriv_unitMould X]
    exact lie_actDeriv_eq_act_comm X.term X.isHomogFamily_term
      (Mould.isAlternal_nilMould (weight X.eig)) Mould.isAlternal_unitMould
  rw [← hL, ← hR, hlin_nil]

/-- Counterexample falsifying the un-repaired `main.tex:631` formula `X_dia = ∑ Dia^n B_n`
whenever `X_lin ≠ 0`: on `d = 2` with `λ = (1, 0)` and nonlinear term `x₀ x₁ ∂₀` of prepared
multidegree `(0, 1)`, `diaPart X.totalOp ≠ actDeriv X.term ... (Mould.diaMould (weight X.eig))`.
-/
theorem exists_counterexample_diaPart_mould_erratum :
    ∃ X : PreparedVF 2, X.eig ≠ 0 ∧ X.nonlinOp ≠ 0 ∧
      diaPart X.totalOp X.preservesVarsIdeal_totalOp ≠
        actDeriv X.term X.isHomogFamily_term (Mould.diaMould (weight X.eig))
          (Mould.isAlternal_diaMould (weight X.eig)) := by
  let a : Fin 2 → ℤ := ![0, 1]
  have ha_prep : IsPreparedIndex a := isPreparedIndex_iff.mpr
    ⟨⟨0, by simp [a], fun j _ ↦ by fin_cases j <;> simp [a]⟩,
      by simp [totalDeg_def, Fin.sum_univ_two, a]⟩
  let Ba : FormalVF 2 := MvPowerSeries.mkDerivation ℂ (Fin 2)
    fun i ↦ if i = 0 then (MvPowerSeries.X 0 * MvPowerSeries.X 1 : FormalSeries 2) else 0
  have hX01 : (MvPowerSeries.X (0 : Fin 2) : FormalSeries 2) * MvPowerSeries.X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  have hBa_hom : IsHomogDeriv a Ba := by
    rw [isHomogDeriv_iff]; intro j e he; dsimp only [Ba]; rw [mkDerivation_X]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, hX01, coeff_monomial]; split_ifs with h
      · exfalso; apply he; subst h; ext k; fin_cases k <;> simp [a]
      · rfl
    · simp
  let X : PreparedVF 2 :=
    { eig := ![1, 0]
      alphabet := {a}
      alphabet_prepared := fun n hn ↦ (Set.mem_singleton_iff.mp hn) ▸ ha_prep
      term := fun n ↦ if n = a then Ba else 0
      term_homog := fun n ↦ by
        split_ifs with h
        · subst h; exact hBa_hom
        · exact isHomogDeriv_zero n
      term_outside := fun n hn ↦ by simp [Set.mem_singleton_iff] at hn; simp [hn] }
  refine ⟨X, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [X] at h0
  · intro h
    have hcoeff := congrArg
      (fun D : FormalVF 2 ↦
        coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (D (MvPowerSeries.X 0))) h
    have ha_mem : a ∈ preparedIndexFinset 2
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree := by
      rw [mem_preparedIndexFinset]
      refine ⟨ha_prep, ?_⟩
      simp [totalDeg_def, Fin.sum_univ_two, a, map_add, Finsupp.degree_single]
    have hsum : (∑ n ∈ preparedIndexFinset 2
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree,
        coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (X.term n (MvPowerSeries.X 0))) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp [X, Ba, hX01]
      · intro n hn hna
        simp [X, hna]
      · exact fun hnot ↦ absurd ha_mem hnot
    rw [PreparedVF.coeff_nonlinOp_X, hsum] at hcoeff
    norm_num at hcoeff
  · intro h
    rw [diaPart_preparedVF_eq_linearVF_add_actDeriv X] at h
    have hlin0 : linearVF X.eig = 0 := by
      have hsub := congrArg (· - actDeriv X.term X.isHomogFamily_term
        (Mould.diaMould (weight X.eig)) (Mould.isAlternal_diaMould (weight X.eig))) h
      simpa [add_sub_cancel_right] using hsub
    have h0 := congrArg (fun D : FormalVF 2 ↦ coeff (Finsupp.single 0 1) (D (MvPowerSeries.X 0)))
      hlin0
    rw [linearVF_X, show X.eig 0 = 1 from rfl, map_one, one_mul, X_def, coeff_monomial,
      ite_eq_left rfl, zero_apply, coeff_zero] at h0
    norm_num at h0

end GeometricVariance

end Papers.arxiv_2601_05382
