module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Minpoly.EulerTrace
public import Papers.arxiv_2610_02352.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.Independence
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Perfect
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Differential Residue Invariant $\psi_P(f)$ over $\mathbb{F}_2[T]$

This module defines the differential $\omega_f = dT / (T(T+1)f) \in \Omega[\mathbb{F}_2(T) /
\mathbb{F}_2]$ (`omegaDiff`), identifies `ResidueFieldPoly P = AdjoinRoot P` with the residue
field of the finite place `TauCeti.Place.adicOfIrreducible` via `resFieldEquiv`, and defines
the exact algebraic residue `resAtPrime P f = \mathrm{Res}_P(\omega_f) \in \mathbb{F}_P` and its
$\mathbb{F}_2$-trace `psiPrime P f = \mathrm{Tr}_{\mathbb{F}_P/\mathbb{F}_2}
(\mathrm{Res}_P(\omega_f)) \in \mathbb{F}_2` directly through
`TauCeti.Place.kaehlerResidueResidueField` and `TauCeti.Place.kaehlerTraceResidue`.

It proves the vanishing of residues away from poles (`resAtPrime_of_not_dvd`), the exact simple-pole
formulas at $T$, $T + 1$, and $P \parallel f$ (`resAtPrime_X`, `resAtPrime_X_add_one`,
`resAtPrime_of_exact_dvd`, `psiPrime_of_exact_dvd`), Cartier's partial-fraction residue formula
via the `TauCeti` residue theorem (`psiPrime_eq_coeff_of_rem_mod_pow`), and the $P$-adic digit
trace characterization (`psiPrime_eq_trace_pAdicDigit_of_mul_modEq`).

## Source correspondence

`main.tex` Section 1 lines 113–127 (`eq:psi1`) and Section 2 lines
200–215.
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial
open scoped IntermediateField

/-! ### 1. $P$-adic Digit Projection -/

/-- The $k$-th $P$-adic digit of `u : F2Poly`, given by `(u /ₘ P ^ k) %ₘ P` modulo `P`. -/
noncomputable def pAdicDigit (P : F2Poly) (k : ℕ) (u : F2Poly) : ResidueFieldPoly P :=
  AdjoinRoot.mk P ((u /ₘ P ^ k) %ₘ P)

/-- Unfolding formula for `pAdicDigit`. -/
theorem pAdicDigit_def (P : F2Poly) (k : ℕ) (u : F2Poly) :
    pAdicDigit P k u = AdjoinRoot.mk P ((u /ₘ P ^ k) %ₘ P) := by
  unfold pAdicDigit; rfl

/-- The zeroth $P$-adic digit of `u` is its image under `AdjoinRoot.mk P`. -/
@[simp]
theorem pAdicDigit_zero_exp (P : F2Poly) (u : F2Poly) :
    pAdicDigit P 0 u = AdjoinRoot.mk P u := by
  rw [pAdicDigit_def, pow_zero, divByMonic_one, AdjoinRoot.mk_eq_mk,
    modByMonic_eq_sub_mul_div u P, sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right P (u /ₘ P))

/-- Shifting a polynomial `U` by `P ^ k * W` translates its $k$-th $P$-adic digit by `W mod P`. -/
theorem pAdicDigit_add_pow_mul {P U W : F2Poly} (hP : P.Monic) (k : ℕ) :
    pAdicDigit P k (U + P ^ k * W) = pAdicDigit P k U + AdjoinRoot.mk P W := by
  have hPk : (P ^ k).Monic := hP.pow k
  have hdiv : (U + P ^ k * W) /ₘ P ^ k = U /ₘ P ^ k + W := by
    have hdecomp : U %ₘ P ^ k + P ^ k * (U /ₘ P ^ k + W) = U + P ^ k * W := by
      calc U %ₘ P ^ k + P ^ k * (U /ₘ P ^ k + W)
          = (U %ₘ P ^ k + P ^ k * (U /ₘ P ^ k)) + P ^ k * W := by ring
        _ = U + P ^ k * W := by rw [modByMonic_add_div U (P ^ k)]
    exact (div_modByMonic_unique (U /ₘ P ^ k + W) (U %ₘ P ^ k) hPk
      ⟨hdecomp, degree_modByMonic_lt U hPk⟩).1
  rw [pAdicDigit_def, pAdicDigit_def, hdiv, ← map_add, AdjoinRoot.mk_eq_mk]
  have hm1 := modByMonic_eq_sub_mul_div (U /ₘ P ^ k + W) P
  have hm2 := modByMonic_eq_sub_mul_div (U /ₘ P ^ k) P
  refine ⟨-((U /ₘ P ^ k + W) /ₘ P - (U /ₘ P ^ k) /ₘ P), ?_⟩
  rw [hm1, hm2]; ring

/-! ### 2. Kähler Differential $\omega_f$, Residue Field Bridges, and `TauCeti` Residues -/

/-- The Kähler differential $\omega_f = dT / (T(T+1)f) \in \Omega[\mathbb{F}_2(T)/\mathbb{F}_2]$
attached to `f : F2Poly`. -/
noncomputable def omegaDiff (f : F2Poly) : Ω[F2RatFunc ⁄ ZMod 2] :=
  (algebraMap F2Poly F2RatFunc (X * (X + 1) * f))⁻¹ •
    KaehlerDifferential.D (ZMod 2) F2RatFunc RatFunc.X

/-- Unfolding formula for `omegaDiff`. -/
theorem omegaDiff_def (f : F2Poly) :
    omegaDiff f =
      (algebraMap F2Poly F2RatFunc (X * (X + 1) * f))⁻¹ •
        KaehlerDifferential.D (ZMod 2) F2RatFunc RatFunc.X := by
  unfold omegaDiff; rfl

private lemma eval₂_quotient_mk_X (P g : F2Poly) :
    Polynomial.eval₂
      ((Algebra.ofId (ZMod 2) (F2Poly ⧸ Ideal.span {P}) :
        ZMod 2 →ₐ[ZMod 2] F2Poly ⧸ Ideal.span {P}) : ZMod 2 →+* F2Poly ⧸ Ideal.span {P})
      (Ideal.Quotient.mk (Ideal.span {P}) X) g =
      Ideal.Quotient.mk (Ideal.span {P}) g := by
  change Polynomial.aeval (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {P}) X) g =
    Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {P}) g
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]

private noncomputable def adjoinRootToQuot (P : F2Poly) :
    ResidueFieldPoly P →ₐ[ZMod 2] F2Poly ⧸ Ideal.span {P} :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId (ZMod 2) (F2Poly ⧸ Ideal.span {P}))
    (Ideal.Quotient.mk (Ideal.span {P}) X) (by
      rw [eval₂_quotient_mk_X, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)

private noncomputable def quotToAdjoinRoot (P : F2Poly) :
    F2Poly ⧸ Ideal.span {P} →ₐ[ZMod 2] ResidueFieldPoly P :=
  Ideal.Quotient.liftₐ (Ideal.span {P}) (AdjoinRoot.mkₐ P) (fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    change AdjoinRoot.mk P a = 0
    exact AdjoinRoot.mk_eq_zero.mpr ha)

private lemma adjoinRootToQuot_mk (P p : F2Poly) :
    adjoinRootToQuot P (AdjoinRoot.mk P p) = Ideal.Quotient.mk (Ideal.span {P}) p := by
  dsimp only [adjoinRootToQuot]
  rw [AdjoinRoot.liftAlgHom_mk]
  exact eval₂_quotient_mk_X P p

private lemma quotToAdjoinRoot_mk (P p : F2Poly) :
    quotToAdjoinRoot P (Ideal.Quotient.mk (Ideal.span {P}) p) = AdjoinRoot.mk P p := rfl

/-- Canonical $\mathbb{F}_2$-algebra equivalence between `ResidueFieldPoly P` (`AdjoinRoot P`) and
the quotient ring `F2Poly ⧸ Ideal.span {P}`. -/
noncomputable def adjoinRootEquivQuotient (P : F2Poly) :
    ResidueFieldPoly P ≃ₐ[ZMod 2] F2Poly ⧸ Ideal.span {P} :=
  AlgEquiv.ofAlgHom (adjoinRootToQuot P) (quotToAdjoinRoot P)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [AlgHom.comp_apply, AlgHom.id_apply, quotToAdjoinRoot_mk, adjoinRootToQuot_mk])
    (by
      apply AlgHom.ext
      intro x
      induction x using AdjoinRoot.induction_on with
      | ih p =>
        rw [AlgHom.comp_apply, AlgHom.id_apply, adjoinRootToQuot_mk, quotToAdjoinRoot_mk])

@[simp]
theorem adjoinRootEquivQuotient_mk (P g : F2Poly) :
    adjoinRootEquivQuotient P (AdjoinRoot.mk P g) = Ideal.Quotient.mk (Ideal.span {P}) g :=
  adjoinRootToQuot_mk P g

@[simp]
theorem adjoinRootEquivQuotient_symm_mk (P g : F2Poly) :
    (adjoinRootEquivQuotient P).symm (Ideal.Quotient.mk (Ideal.span {P}) g) =
      AdjoinRoot.mk P g := by
  apply (adjoinRootEquivQuotient P).injective
  simp

/-- Canonical $\mathbb{F}_2$-algebra equivalence between `ResidueFieldPoly P` and the `TauCeti`
residue field `(TauCeti.Place.adicOfIrreducible hPirr).ResidueField`. -/
noncomputable def resFieldEquiv (P : F2Poly) (hPirr : Irreducible P) :
    ResidueFieldPoly P ≃ₐ[ZMod 2] (TauCeti.Place.adicOfIrreducible hPirr).ResidueField :=
  (adjoinRootEquivQuotient P).trans (TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hPirr)

private lemma resFieldEquiv_mk_aux {P : F2Poly} (hPirr : Irreducible P) (r : F2Poly)
    {v : TauCeti.Place (ZMod 2) F2RatFunc}
    (hv : v = TauCeti.Place.ofPrime (ZMod 2) F2RatFunc
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hPirr))
    (hr : algebraMap F2Poly F2RatFunc r ∈ v.integers) :
    AlgEquiv.cast (R := ZMod 2) hv.symm
      (algebraMap F2Poly
        (TauCeti.Place.ofPrime (ZMod 2) F2RatFunc
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hPirr)).ResidueField r) =
      IsLocalRing.residue v.integers ⟨algebraMap F2Poly F2RatFunc r, hr⟩ := by
  subst hv
  rw [TauCeti.Place.algebraMap_residueField]
  rfl

/-- Reduction compatibility: `resFieldEquiv P hPirr` identifies `AdjoinRoot.mk P r` with the
local-ring residue of `algebraMap F2Poly F2RatFunc r` at `TauCeti.Place.adicOfIrreducible hPirr`.
-/
theorem resFieldEquiv_mk {P : F2Poly} (hPirr : Irreducible P) (r : F2Poly)
    (hr : algebraMap F2Poly F2RatFunc r ∈ (TauCeti.Place.adicOfIrreducible hPirr).integers) :
    resFieldEquiv P hPirr (AdjoinRoot.mk P r) =
      IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hPirr).integers
        ⟨algebraMap F2Poly F2RatFunc r, hr⟩ := by
  simp only [resFieldEquiv, AlgEquiv.trans_apply, adjoinRootEquivQuotient_mk,
    TauCeti.Place.adicOfIrreducibleResidueFieldEquiv_mk]
  exact resFieldEquiv_mk_aux hPirr r (TauCeti.Place.adicOfIrreducible_def hPirr) hr

/-- Canonical separating uniformizer at every place of $\mathbb{P}^1_{\mathbb{F}_2}$:
`RatFunc.X⁻¹` at `TauCeti.Place.infty (ZMod 2)` and `algebraMap F2Poly F2RatFunc P` at
`TauCeti.Place.adicOfIrreducible` for a monic irreducible `P`. -/
noncomputable def p1Uniformizer (v : TauCeti.Place (ZMod 2) F2RatFunc) : F2RatFunc :=
  match (TauCeti.Place.ratFuncEquivMonicIrreducible (ZMod 2)).symm v with
  | none => (RatFunc.X : F2RatFunc)⁻¹
  | some q => algebraMap F2Poly F2RatFunc q.1

/-- Value of `p1Uniformizer` at the place at infinity. -/
@[simp]
theorem p1Uniformizer_infty :
    p1Uniformizer (TauCeti.Place.infty (ZMod 2)) = (RatFunc.X : F2RatFunc)⁻¹ := by
  simp [p1Uniformizer]

/-- Value of `p1Uniformizer` at a finite place `TauCeti.Place.adicOfIrreducible hPirr`. -/
@[simp]
theorem p1Uniformizer_adicOfIrreducible {P : F2Poly} (hP : P.Monic) (hPirr : Irreducible P) :
    p1Uniformizer (TauCeti.Place.adicOfIrreducible hPirr) = algebraMap F2Poly F2RatFunc P := by
  let q : {q : F2Poly // q.Monic ∧ Irreducible q} := ⟨P, hP, hPirr⟩
  have hq : (TauCeti.Place.ratFuncEquivMonicIrreducible (ZMod 2)).symm
      (TauCeti.Place.adicOfIrreducible q.2.2) = some q :=
    TauCeti.Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible (ZMod 2) q
  simp only [p1Uniformizer]
  rw [hq]

private lemma ord_adicOfIrreducible_self {P : F2Poly} (hPirr : Irreducible P) :
    (TauCeti.Place.adicOfIrreducible hPirr).ord (algebraMap F2Poly F2RatFunc P) = 1 := by
  rw [← TauCeti.Place.isUniformizer_iff_ord_eq_one]
  exact TauCeti.Place.isUniformizer_adicOfIrreducible hPirr

/-- `p1Uniformizer v` has valuation order `1` at `v` for every place `v` of `F2RatFunc`. -/
theorem ord_p1Uniformizer (v : TauCeti.Place (ZMod 2) F2RatFunc) :
    v.ord (p1Uniformizer v) = 1 := by
  unfold p1Uniformizer
  rcases h : (TauCeti.Place.ratFuncEquivMonicIrreducible (ZMod 2)).symm v with _ | q
  · have hv : v = TauCeti.Place.infty (ZMod 2) := by
      have h' := ((TauCeti.Place.ratFuncEquivMonicIrreducible (ZMod 2)).symm_apply_eq).mp h
      simpa using h'
    subst hv
    exact TauCeti.Place.ord_infty_inv_X
  · have hv : v = TauCeti.Place.adicOfIrreducible q.2.2 := by
      have h' := ((TauCeti.Place.ratFuncEquivMonicIrreducible (ZMod 2)).symm_apply_eq).mp h
      simpa using h'
    subst hv
    exact ord_adicOfIrreducible_self q.2.2

private lemma transcendental_adic {P : F2Poly} (hPirr : Irreducible P) :
    Transcendental (ZMod 2) (algebraMap F2Poly F2RatFunc P) :=
  ((TauCeti.Place.adicOfIrreducible hPirr).transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) (ord_adicOfIrreducible_self hPirr)).1

private lemma isSeparable_adjoin_adic {P : F2Poly} (hPirr : Irreducible P) :
    Algebra.IsSeparable (ZMod 2)⟮algebraMap F2Poly F2RatFunc P⟯ F2RatFunc :=
  ((TauCeti.Place.adicOfIrreducible hPirr).transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) (ord_adicOfIrreducible_self hPirr)).2

private lemma isSeparable_residueField_adic {P : F2Poly} (hPirr : Irreducible P) :
    Algebra.IsSeparable (ZMod 2) (TauCeti.Place.adicOfIrreducible hPirr).ResidueField :=
  (TauCeti.Place.adicOfIrreducible hPirr).isSeparable_residueField_of_perfectField
    (TauCeti.IsFunctionField.ratFunc (ZMod 2))

/-- Exact algebraic residue $\mathrm{Res}_P(\omega_f) \in \mathbb{F}_P$ of $\omega_f =
dT/(T(T+1)f)$ at an irreducible $P \in \mathbb{F}_2[T]$ (and `0` otherwise), defined directly
via `TauCeti.Place.kaehlerResidueResidueField` at `TauCeti.Place.adicOfIrreducible`. -/
noncomputable def resAtPrime (P f : F2Poly) : ResidueFieldPoly P := by
  classical
  exact if hPirr : Irreducible P then
    have := isSeparable_adjoin_adic hPirr
    have := isSeparable_residueField_adic hPirr
    (resFieldEquiv P hPirr).symm
      ((TauCeti.Place.adicOfIrreducible hPirr).kaehlerResidueResidueField
        (ord_adicOfIrreducible_self hPirr) (transcendental_adic hPirr) (omegaDiff f))
  else 0

/-- The trace invariant $\psi_P(f) = \mathrm{Tr}_{\mathbb{F}_P / \mathbb{F}_2}
(\mathrm{Res}_P(\omega_f)) \in \mathbb{F}_2$ for an irreducible polynomial $P$ (and `0`
otherwise), defined directly via `TauCeti.Place.kaehlerTraceResidue`. -/
noncomputable def psiPrime (P f : F2Poly) : ZMod 2 := by
  classical
  exact if hPirr : Irreducible P then
    have := isSeparable_adjoin_adic hPirr
    have := isSeparable_residueField_adic hPirr
    (TauCeti.Place.adicOfIrreducible hPirr).kaehlerTraceResidue
      (ord_adicOfIrreducible_self hPirr) (transcendental_adic hPirr) (omegaDiff f)
  else 0

/-- Unfolding formula for `psiPrime`. -/
theorem psiPrime_def (P f : F2Poly) :
    psiPrime P f =
      have := Classical.propDecidable (Irreducible P)
      if Irreducible P then
        Algebra.trace (ZMod 2) (ResidueFieldPoly P) (resAtPrime P f)
      else 0 := by
  classical
  by_cases hPirr : Irreducible P
  · simp only [psiPrime, resAtPrime, hPirr, ↓reduceDIte, ↓reduceIte]
    have := isSeparable_adjoin_adic hPirr
    have := isSeparable_residueField_adic hPirr
    rw [TauCeti.Place.kaehlerTraceResidue_apply,
      ← Algebra.trace_eq_of_algEquiv (resFieldEquiv P hPirr).symm]
  · simp [psiPrime, hPirr]

/-- Characterization of `psiPrime P f` when `P` is irreducible. -/
@[simp]
theorem psiPrime_of_irreducible {P : F2Poly} (hPirr : Irreducible P) (f : F2Poly) :
    psiPrime P f = Algebra.trace (ZMod 2) (ResidueFieldPoly P) (resAtPrime P f) := by
  classical
  simp [psiPrime_def, hPirr]

/-- `resAtPrime P f` agrees with `kaehlerResidueResidueField` for any separating uniformizer at
`TauCeti.Place.adicOfIrreducible hPirr`. -/
theorem resAtPrime_eq_kaehlerResidueResidueField {P : F2Poly} (hPirr : Irreducible P)
    (f : F2Poly) {t : F2RatFunc} (ht : (TauCeti.Place.adicOfIrreducible hPirr).ord t = 1)
    (htr : Transcendental (ZMod 2) t) [Algebra.IsSeparable (ZMod 2)⟮t⟯ F2RatFunc]
    [Algebra.IsSeparable (ZMod 2) (TauCeti.Place.adicOfIrreducible hPirr).ResidueField] :
    resFieldEquiv P hPirr (resAtPrime P f) =
      (TauCeti.Place.adicOfIrreducible hPirr).kaehlerResidueResidueField ht htr (omegaDiff f) := by
  classical
  simp only [resAtPrime, hPirr, ↓reduceDIte, AlgEquiv.apply_symm_apply]
  have := isSeparable_adjoin_adic hPirr
  exact congrArg (· (omegaDiff f))
    (TauCeti.Place.kaehlerResidueResidueField_eq_kaehlerResidueResidueField
      (TauCeti.Place.adicOfIrreducible hPirr) ht htr
      (ord_adicOfIrreducible_self hPirr) (transcendental_adic hPirr))

/-- `psiPrime P f` agrees with `kaehlerTraceResidue` for any separating uniformizer at
`TauCeti.Place.adicOfIrreducible hPirr`. -/
theorem psiPrime_eq_kaehlerTraceResidue {P : F2Poly} (hPirr : Irreducible P)
    (f : F2Poly) {t : F2RatFunc} (ht : (TauCeti.Place.adicOfIrreducible hPirr).ord t = 1)
    (htr : Transcendental (ZMod 2) t) [Algebra.IsSeparable (ZMod 2)⟮t⟯ F2RatFunc]
    [Algebra.IsSeparable (ZMod 2) (TauCeti.Place.adicOfIrreducible hPirr).ResidueField] :
    psiPrime P f =
      (TauCeti.Place.adicOfIrreducible hPirr).kaehlerTraceResidue ht htr (omegaDiff f) := by
  classical
  simp only [psiPrime, hPirr, ↓reduceDIte]
  have := isSeparable_adjoin_adic hPirr
  exact congrArg (· (omegaDiff f))
    ((TauCeti.Place.adicOfIrreducible hPirr).kaehlerTraceResidue_eq_kaehlerTraceResidue
      ht htr (ord_adicOfIrreducible_self hPirr) (transcendental_adic hPirr))

/-- `psiPrime P f` equals the `TauCeti.traceResidue` of the Kähler coordinate of `omegaDiff f` in
`p1Uniformizer`. -/
theorem psiPrime_eq_traceResidue_p1Uniformizer {P : F2Poly} (hPirr : Irreducible P) (f : F2Poly) :
    let v := TauCeti.Place.adicOfIrreducible hPirr
    let ht := ord_p1Uniformizer v
    let htr : Transcendental (ZMod 2) (p1Uniformizer v) :=
      v.transcendental_of_ord_ne_zero (by simp [ht])
    have := (v.transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
    have := v.isSeparable_residueField_of_perfectField (TauCeti.IsFunctionField.ratFunc (ZMod 2))
    psiPrime P f = v.traceResidue ht
      ((TauCeti.kaehlerBasisOfSeparating htr).coord () (omegaDiff f)) := by
  dsimp only
  set v := TauCeti.Place.adicOfIrreducible hPirr
  have ht := ord_p1Uniformizer v
  have htr : Transcendental (ZMod 2) (p1Uniformizer v) :=
    v.transcendental_of_ord_ne_zero (by simp [ht])
  have := (v.transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
  have := v.isSeparable_residueField_of_perfectField (TauCeti.IsFunctionField.ratFunc (ZMod 2))
  rw [psiPrime_eq_kaehlerTraceResidue hPirr f ht htr, TauCeti.Place.kaehlerTraceResidue_apply,
    TauCeti.Place.traceResidue_apply, TauCeti.Place.kaehlerResidueResidueField_apply]

/-! ### 3. Local Differential Calculations, Simple Poles, and Cartier's Residue Formula -/

private lemma algebraMap_ne_zero_of_ne_zero {g : F2Poly} (hg : g ≠ 0) :
    algebraMap F2Poly F2RatFunc g ≠ 0 :=
  (map_ne_zero_iff (algebraMap F2Poly F2RatFunc)
    (IsFractionRing.injective F2Poly F2RatFunc)).mpr hg

private lemma derivativeOfSeparating_ratFuncX_algebraMap {P : F2Poly} (hPirr : Irreducible P)
    (htr : Transcendental (ZMod 2) (algebraMap F2Poly F2RatFunc P))
    [Algebra.IsSeparable (ZMod 2)⟮algebraMap F2Poly F2RatFunc P⟯ F2RatFunc] :
    TauCeti.derivativeOfSeparating htr RatFunc.X =
      (algebraMap F2Poly F2RatFunc (derivative P))⁻¹ := by
  have h1 : TauCeti.derivativeOfSeparating htr (algebraMap F2Poly F2RatFunc P) = 1 :=
    TauCeti.derivativeOfSeparating_self htr
  have h2 := congrArg (TauCeti.derivativeOfSeparating htr)
    (RatFunc.aeval_X_left_eq_algebraMap P).symm
  rw [Derivation.map_aeval, smul_eq_mul, RatFunc.aeval_X_left_eq_algebraMap] at h2
  have hd_ne : algebraMap F2Poly F2RatFunc (derivative P) ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero (derivative_ne_zero_of_irreducible hPirr)
  calc TauCeti.derivativeOfSeparating htr RatFunc.X
      = (algebraMap F2Poly F2RatFunc (derivative P))⁻¹ *
          (algebraMap F2Poly F2RatFunc (derivative P) *
            TauCeti.derivativeOfSeparating htr RatFunc.X) := by
          rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    _ = (algebraMap F2Poly F2RatFunc (derivative P))⁻¹ := by rw [← h2, h1, mul_one]

private lemma derivativeOfSeparating_ratFuncX_inv_X
    (ht : (TauCeti.Place.infty (ZMod 2)).ord (RatFunc.X : F2RatFunc)⁻¹ = 1)
    (htr : Transcendental (ZMod 2) (RatFunc.X : F2RatFunc)⁻¹) :
    have := ((TauCeti.Place.infty (ZMod 2)).transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
    TauCeti.derivativeOfSeparating htr RatFunc.X = -(RatFunc.X ^ 2) := by
  dsimp only
  have := ((TauCeti.Place.infty (ZMod 2)).transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
  have hmul : (RatFunc.X : F2RatFunc) * (RatFunc.X : F2RatFunc)⁻¹ = 1 :=
    mul_inv_cancel₀ RatFunc.X_ne_zero
  have hd := congrArg (TauCeti.derivativeOfSeparating htr) hmul
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, TauCeti.derivativeOfSeparating_self,
    smul_eq_mul, smul_eq_mul, mul_one] at hd
  have heq : (RatFunc.X : F2RatFunc)⁻¹ * TauCeti.derivativeOfSeparating htr RatFunc.X =
      -RatFunc.X := eq_neg_of_add_eq_zero_right hd
  calc TauCeti.derivativeOfSeparating htr RatFunc.X
      = RatFunc.X * ((RatFunc.X : F2RatFunc)⁻¹ * TauCeti.derivativeOfSeparating htr RatFunc.X) := by
          rw [← mul_assoc, mul_inv_cancel₀ RatFunc.X_ne_zero, one_mul]
    _ = RatFunc.X * (-RatFunc.X) := by rw [heq]
    _ = -(RatFunc.X ^ 2) := by ring

private lemma kaehlerResidueResidueField_smul_D_X {P : F2Poly} (hPirr : Irreducible P)
    {ht : (TauCeti.Place.adicOfIrreducible hPirr).ord (algebraMap F2Poly F2RatFunc P) = 1}
    (htr : Transcendental (ZMod 2) (algebraMap F2Poly F2RatFunc P))
    [Algebra.IsSeparable (ZMod 2)⟮algebraMap F2Poly F2RatFunc P⟯ F2RatFunc]
    [Algebra.IsSeparable (ZMod 2) (TauCeti.Place.adicOfIrreducible hPirr).ResidueField]
    (z : F2RatFunc) :
    (TauCeti.Place.adicOfIrreducible hPirr).kaehlerResidueResidueField ht htr
        (z • KaehlerDifferential.D (ZMod 2) F2RatFunc RatFunc.X) =
      (TauCeti.Place.adicOfIrreducible hPirr).residueResidueField ht
        (z * (algebraMap F2Poly F2RatFunc (derivative P))⁻¹) := by
  rw [← TauCeti.derivativeOfSeparating_smul_D htr (RatFunc.X : F2RatFunc), smul_smul,
    derivativeOfSeparating_ratFuncX_algebraMap hPirr htr,
    TauCeti.Place.kaehlerResidueResidueField_smul_D]

private lemma kaehlerTraceResidue_smul_D_X {P : F2Poly} (hPirr : Irreducible P)
    {ht : (TauCeti.Place.adicOfIrreducible hPirr).ord (algebraMap F2Poly F2RatFunc P) = 1}
    (htr : Transcendental (ZMod 2) (algebraMap F2Poly F2RatFunc P))
    [Algebra.IsSeparable (ZMod 2)⟮algebraMap F2Poly F2RatFunc P⟯ F2RatFunc]
    [Algebra.IsSeparable (ZMod 2) (TauCeti.Place.adicOfIrreducible hPirr).ResidueField]
    (z : F2RatFunc) :
    (TauCeti.Place.adicOfIrreducible hPirr).kaehlerTraceResidue ht htr
        (z • KaehlerDifferential.D (ZMod 2) F2RatFunc RatFunc.X) =
      (TauCeti.Place.adicOfIrreducible hPirr).traceResidue ht
        (z * (algebraMap F2Poly F2RatFunc (derivative P))⁻¹) := by
  rw [TauCeti.Place.kaehlerTraceResidue_apply, kaehlerResidueResidueField_smul_D_X hPirr htr,
    TauCeti.Place.traceResidue_apply]

/-- At the place at infinity, `kaehlerTraceResidue` of `z • dT` equals `traceResidue` of
`-T^2 * z` in the uniformizer `T⁻¹`. -/
theorem kaehlerTraceResidue_infty_smul_D_X
    {ht : (TauCeti.Place.infty (ZMod 2)).ord (RatFunc.X : F2RatFunc)⁻¹ = 1}
    (htr : Transcendental (ZMod 2) (RatFunc.X : F2RatFunc)⁻¹)
    (z : F2RatFunc) :
    have := ((TauCeti.Place.infty (ZMod 2)).transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
    (TauCeti.Place.infty (ZMod 2)).kaehlerTraceResidue ht htr
        (z • KaehlerDifferential.D (ZMod 2) F2RatFunc RatFunc.X) =
      (TauCeti.Place.infty (ZMod 2)).traceResidue ht (-(RatFunc.X ^ 2) * z) := by
  dsimp only
  have := ((TauCeti.Place.infty (ZMod 2)).transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
  rw [← TauCeti.derivativeOfSeparating_smul_D htr (RatFunc.X : F2RatFunc), smul_smul,
    derivativeOfSeparating_ratFuncX_inv_X ht htr, TauCeti.Place.kaehlerTraceResidue_smul_D,
    mul_comm]

/-- At the place at infinity, `omegaDiff f` is regular whenever `f ≠ 0`, so its trace residue at
`TauCeti.Place.infty (ZMod 2)` vanishes. -/
theorem kaehlerTraceResidue_infty_omegaDiff_eq_zero {f : F2Poly} (hf : f ≠ 0) :
    let v := TauCeti.Place.infty (ZMod 2)
    let ht := ord_p1Uniformizer v
    let htr : Transcendental (ZMod 2) (p1Uniformizer v) :=
      v.transcendental_of_ord_ne_zero (by simp [ht])
    have := (v.transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
    have := v.isSeparable_residueField_of_perfectField (TauCeti.IsFunctionField.ratFunc (ZMod 2))
    v.traceResidue ht ((TauCeti.kaehlerBasisOfSeparating htr).coord () (omegaDiff f)) = 0 := by
  dsimp only
  set v := TauCeti.Place.infty (ZMod 2)
  have ht := ord_p1Uniformizer v
  have htr : Transcendental (ZMod 2) (p1Uniformizer v) :=
    v.transcendental_of_ord_ne_zero (by simp [ht])
  have := (v.transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht).2
  have := v.isSeparable_residueField_of_perfectField (TauCeti.IsFunctionField.ratFunc (ZMod 2))
  rw [TauCeti.Place.traceResidue_apply, ← TauCeti.Place.kaehlerResidueResidueField_apply,
    ← TauCeti.Place.kaehlerTraceResidue_apply, omegaDiff_def]
  have ht_inv : v.ord (RatFunc.X : F2RatFunc)⁻¹ = 1 := TauCeti.Place.ord_infty_inv_X
  have htr_inv : Transcendental (ZMod 2) (RatFunc.X : F2RatFunc)⁻¹ :=
    v.transcendental_of_ord_ne_zero (by simp [ht_inv])
  have := (v.transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht_inv).2
  rw [← v.kaehlerTraceResidue_eq_kaehlerTraceResidue ht htr ht_inv htr_inv,
    kaehlerTraceResidue_infty_smul_D_X htr_inv]
  rw [TauCeti.Place.traceResidue_apply, v.residueResidueField_eq_zero_of_mem_integers]
  · simp
  · rw [TauCeti.Place.mem_integers_iff_ord_nonneg]
    set G : F2Poly := X * (X + 1) * f
    have hG_ne : G ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero X_add_one_ne_zero) hf
    have hG_deg : 2 ≤ G.natDegree := by
      have hX1_deg : (X + 1 : F2Poly).natDegree = 1 := by simp
      dsimp [G]
      rw [natDegree_mul (mul_ne_zero X_ne_zero X_add_one_ne_zero) hf,
        natDegree_mul X_ne_zero X_add_one_ne_zero, natDegree_X, hX1_deg]
      omega
    have halg_ne : algebraMap F2Poly F2RatFunc G ≠ 0 := algebraMap_ne_zero_of_ne_zero hG_ne
    rw [v.ord_mul (neg_ne_zero.mpr (pow_ne_zero 2 RatFunc.X_ne_zero)) (inv_ne_zero halg_ne),
      TauCeti.Place.ord_neg, TauCeti.Place.ord_pow, TauCeti.Place.ord_inv, TauCeti.Place.ord_infty,
      TauCeti.Place.ord_infty, RatFunc.intDegree_X, RatFunc.intDegree_polynomial]
    omega

private lemma ord_adicOfIrreducible_algebraMap_inv_nonneg {P A : F2Poly}
    (hPirr : Irreducible P) (hndvd : ¬ (P ∣ A)) :
    (algebraMap F2Poly F2RatFunc A)⁻¹ ∈ (TauCeti.Place.adicOfIrreducible hPirr).integers := by
  rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv,
    TauCeti.Place.ord_adicOfIrreducible_algebraMap]
  have hA0 : A ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero P)
  have hfin : FiniteMultiplicity P A := .of_not_isUnit hPirr.not_isUnit hA0
  rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, neg_zero]

/-- If `P` is irreducible and `¬ (P ∣ X * (X + 1) * f)`, then `omegaDiff f` is regular at `P`, so
`resAtPrime P f = 0`. -/
theorem resAtPrime_of_not_dvd {P f : F2Poly} (hPirr : Irreducible P)
    (hndvd : ¬ (P ∣ X * (X + 1) * f)) : resAtPrime P f = 0 := by
  classical
  have hP : P.Monic := f2Poly_monic_of_ne_zero hPirr.ne_zero
  simp only [resAtPrime, hPirr, ↓reduceDIte, omegaDiff_def]
  have := isSeparable_adjoin_adic hPirr
  have := isSeparable_residueField_adic hPirr
  rw [kaehlerResidueResidueField_smul_D_X hPirr (transcendental_adic hPirr), ← mul_inv, ← map_mul]
  have hndvd_prod : ¬ (P ∣ X * (X + 1) * f * derivative P) := fun hdvd ↦
    (hPirr.prime.dvd_or_dvd hdvd).elim hndvd (not_dvd_derivative hP hPirr)
  rw [(TauCeti.Place.adicOfIrreducible hPirr).residueResidueField_eq_zero_of_mem_integers
    (ord_adicOfIrreducible_self hPirr)
    (ord_adicOfIrreducible_algebraMap_inv_nonneg hPirr hndvd_prod), map_zero]

/-- If `P` is irreducible and `¬ (P ∣ X * (X + 1) * f)`, then `psiPrime P f = 0`. -/
theorem psiPrime_of_not_dvd {P f : F2Poly} (hPirr : Irreducible P)
    (hndvd : ¬ (P ∣ X * (X + 1) * f)) : psiPrime P f = 0 := by
  rw [psiPrime_of_irreducible hPirr, resAtPrime_of_not_dvd hPirr hndvd, map_zero]

private lemma resAtPrime_of_factor_one {P M f : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hG : X * (X + 1) * f = P * M)
    (hM : ¬ (P ∣ M)) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    resAtPrime P f = (AdjoinRoot.mk P (M * derivative P))⁻¹ := by
  classical
  let : Fact (Irreducible P) := ⟨hPirr⟩
  have hndvd_H : ¬ (P ∣ M * derivative P) := fun hdvd ↦
    (hPirr.prime.dvd_or_dvd hdvd).elim hM (not_dvd_derivative hP hPirr)
  have hH0 : M * derivative P ≠ 0 := fun h0 ↦ hndvd_H (h0 ▸ dvd_zero P)
  set v := TauCeti.Place.adicOfIrreducible hPirr
  have htP : v.ord (algebraMap F2Poly F2RatFunc P) = 1 := ord_adicOfIrreducible_self hPirr
  have := isSeparable_adjoin_adic hPirr
  have := isSeparable_residueField_adic hPirr
  have hres_eq : resFieldEquiv P hPirr (resAtPrime P f) =
      v.residueResidueField htP
        ((algebraMap F2Poly F2RatFunc (M * derivative P))⁻¹ *
          (algebraMap F2Poly F2RatFunc P)⁻¹) := by
    rw [resAtPrime_eq_kaehlerResidueResidueField hPirr f htP (transcendental_adic hPirr),
      omegaDiff_def, kaehlerResidueResidueField_smul_D_X hPirr (transcendental_adic hPirr), hG]
    congr 1
    simp only [map_mul, mul_inv]
    ring
  have hH_mem : algebraMap F2Poly F2RatFunc (M * derivative P) ∈ v.integers := by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_adicOfIrreducible_algebraMap]
    exact Int.natCast_nonneg _
  have hH_inv_mem : (algebraMap F2Poly F2RatFunc (M * derivative P))⁻¹ ∈ v.integers :=
    ord_adicOfIrreducible_algebraMap_inv_nonneg hPirr hndvd_H
  let u₀ : v.integers := ⟨algebraMap F2Poly F2RatFunc (M * derivative P), hH_mem⟩
  let u₁ : v.integers := ⟨(algebraMap F2Poly F2RatFunc (M * derivative P))⁻¹, hH_inv_mem⟩
  have hu01 : u₀ * u₁ = 1 := Subtype.ext (by
    change algebraMap F2Poly F2RatFunc (M * derivative P) *
        (algebraMap F2Poly F2RatFunc (M * derivative P))⁻¹ = 1
    exact mul_inv_cancel₀ (algebraMap_ne_zero_of_ne_zero hH0))
  have hres_inv : IsLocalRing.residue v.integers u₁ = (IsLocalRing.residue v.integers u₀)⁻¹ := by
    have hmul := congrArg (IsLocalRing.residue v.integers) hu01
    rw [map_mul, map_one] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [v.residueResidueField_mul_inv_uniformizer htP u₁, hres_inv] at hres_eq
  rw [← resFieldEquiv_mk hPirr (M * derivative P) hH_mem, ← map_inv₀] at hres_eq
  exact (resFieldEquiv P hPirr).injective hres_eq

private lemma resAtPrime_X_add_C (c : ZMod 2) {f : F2Poly}
    (hcop : IsCoprime f (X * (X + 1))) : resAtPrime (X + C c) f = 1 := by
  set P : F2Poly := X + C c
  set Q : F2Poly := X + C (c + 1)
  have hP := (monic_and_natDegree_X_add_C c).1
  have hPd := (monic_and_natDegree_X_add_C c).2
  have hPirr : Irreducible P := Polynomial.irreducible_of_degree_eq_one
    (by rw [degree_eq_natDegree hP.ne_zero, hPd]; rfl)
  have hPQ : P * Q = X * (X + 1) := by
    dsimp [P, Q]; rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [C_1]
    · have h2 : (1 : ZMod 2) + 1 = 0 := rfl; rw [h2, map_zero, add_zero, C_1, mul_comm]
  have hP_sub : P = X - C c := by dsimp [P]; rw [sub_eq_add_neg, CharTwo.neg_eq]
  have hP_ndvd_f : ¬ (P ∣ f) := fun hdvd ↦
    hPirr.not_isUnit (hcop.isUnit_of_dvd' hdvd (hPQ ▸ dvd_mul_right P Q))
  have hP_ndvd_Q : ¬ (P ∣ Q) := fun hdvd ↦ by
    have hroot : Q.IsRoot c := dvd_iff_isRoot.mp (hP_sub ▸ hdvd)
    rw [IsRoot.def] at hroot; dsimp [Q] at hroot
    rw [eval_add, eval_X, eval_C, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at hroot
    exact one_ne_zero hroot
  have hP_ndvd_Qf : ¬ (P ∣ Q * f) := fun hdvd ↦
    (hPirr.prime.dvd_or_dvd hdvd).elim hP_ndvd_Q hP_ndvd_f
  have hG : X * (X + 1) * f = P * (Q * f) := by rw [← hPQ, mul_assoc]
  let : Fact (Irreducible P) := ⟨hPirr⟩
  rw [resAtPrime_of_factor_one hP hPirr hG hP_ndvd_Qf]
  have hder : derivative P = 1 := by
    dsimp [P]; rw [derivative_add, derivative_X, derivative_C, add_zero]
  have hfc_ne : f.eval c ≠ 0 := mt (fun h0 ↦ hP_sub ▸ dvd_iff_isRoot.mpr h0) hP_ndvd_f
  have hfc : f.eval c = 1 := (zmod2_eq_zero_or_one _).resolve_left hfc_ne
  have hmk1 : AdjoinRoot.mk P (Q * f * derivative P) = 1 := by
    rw [hder, mul_one, ← map_one (AdjoinRoot.mk P), AdjoinRoot.mk_eq_mk, hP_sub, dvd_iff_isRoot,
      IsRoot.def, eval_sub, eval_mul, eval_one, hfc, mul_one]
    dsimp [Q]
    rw [eval_add, eval_X, eval_C, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, sub_self]
  rw [hmk1, inv_one]

/-- At the place $P = T$, when $f \in \mathbb{F}_2[T]$ is coprime to $T(T+1)$, the differential
$\omega_f = dT / (T(T+1)f)$ has a simple pole with exact residue
$\mathrm{Res}_T(\omega_f) = 1 \in \mathbb{F}_T$. -/
theorem resAtPrime_X {f : F2Poly} (hcop : IsCoprime f (X * (X + 1))) :
    resAtPrime X f = 1 := by
  have h0 : (X + C 0 : F2Poly) = X := by simp
  rw [← h0]; exact resAtPrime_X_add_C 0 hcop

/-- At the place $P = T + 1$, when $f \in \mathbb{F}_2[T]$ is coprime to $T(T+1)$, the
differential $\omega_f = dT / (T(T+1)f)$ has a simple pole with exact residue
$\mathrm{Res}_{T+1}(\omega_f) = 1 \in \mathbb{F}_{T+1}$. -/
theorem resAtPrime_X_add_one {f : F2Poly} (hcop : IsCoprime f (X * (X + 1))) :
    resAtPrime (X + 1) f = 1 := by
  have h1 : (X + C 1 : F2Poly) = X + 1 := by rw [C_1]
  rw [← h1]; exact resAtPrime_X_add_C 1 hcop

/-- Simple-pole formula for the algebraic residue: when $P$ is monic irreducible, $P \nmid T(T+1)$,
$P \mid f$, and $P^2 \nmid f$, the residue $\mathrm{Res}_P(\omega_f) \in \mathbb{F}_P$ equals
$((T(T+1)(f / P) P') \bmod P)^{-1}$. -/
theorem resAtPrime_of_exact_dvd {P f : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hP01 : ¬ (P ∣ X * (X + 1)))
    (hdvd1 : P ∣ f) (hdvd2 : ¬ (P ^ 2 ∣ f)) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    resAtPrime P f = (AdjoinRoot.mk P (X * (X + 1) * (f /ₘ P) * derivative P))⁻¹ := by
  let : Fact (Irreducible P) := ⟨hPirr⟩
  have hf_eq : P * (f /ₘ P) = f := by
    have h := modByMonic_add_div f P
    rwa [(modByMonic_eq_zero_iff_dvd hP).mpr hdvd1, zero_add] at h
  have hndvd_q : ¬ (P ∣ f /ₘ P) := fun hdvd ↦ by
    apply hdvd2
    rw [sq, ← hf_eq]
    exact mul_dvd_mul_left P hdvd
  have hndvd_M : ¬ (P ∣ X * (X + 1) * (f /ₘ P)) := fun hdvd ↦
    (hPirr.prime.dvd_or_dvd hdvd).elim hP01 hndvd_q
  have hG : X * (X + 1) * f = P * (X * (X + 1) * (f /ₘ P)) := by
    conv_lhs => rw [← hf_eq]
    ring
  exact resAtPrime_of_factor_one hP hPirr hG hndvd_M

/-- Simple-pole trace formula: when `P` is monic irreducible, `P ∤ T(T+1)`, `P ∣ f`, and
`P ^ 2 ∤ f`, the invariant `psiPrime P f` equals the trace of
`((T(T+1)(f /ₘ P) P') mod P)⁻¹`. -/
theorem psiPrime_of_exact_dvd {P f : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hP01 : ¬ (P ∣ X * (X + 1)))
    (hdvd1 : P ∣ f) (hdvd2 : ¬ (P ^ 2 ∣ f)) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    psiPrime P f = Algebra.trace (ZMod 2) (ResidueFieldPoly P)
      ((AdjoinRoot.mk P (X * (X + 1) * (f /ₘ P) * derivative P))⁻¹) := by
  let : Fact (Irreducible P) := ⟨hPirr⟩
  rw [psiPrime_of_irreducible hPirr, resAtPrime_of_exact_dvd hP hPirr hP01 hdvd1 hdvd2]

private lemma traceResidue_infty_neg_X_sq_mul_rem_div_pow
    {ht : (TauCeti.Place.infty (ZMod 2)).ord (RatFunc.X : F2RatFunc)⁻¹ = 1}
    {P R : F2Poly} (hP : P.Monic) (hPirr : Irreducible P) {e : ℕ} (he : 1 ≤ e)
    (hR_deg : R.natDegree < (P ^ e).natDegree) :
    (TauCeti.Place.infty (ZMod 2)).traceResidue ht
        (-(RatFunc.X ^ 2) *
          (algebraMap F2Poly F2RatFunc R / algebraMap F2Poly F2RatFunc (P ^ e))) =
      R.coeff (e * P.natDegree - 1) := by
  set v := TauCeti.Place.infty (ZMod 2)
  set N := e * P.natDegree
  have hN_pos : 1 ≤ N := Nat.mul_pos he hPirr.natDegree_pos
  set c : ZMod 2 := R.coeff (N - 1)
  have hR_le : R.natDegree ≤ N - 1 := by rw [hP.natDegree_pow] at hR_deg; omega
  set S : F2Poly := X ^ 2 * R - C c * X * P ^ e
  have hS_coeff_ge : ∀ m : ℕ, N + 1 ≤ m → S.coeff m = 0 := by
    intro m hm
    change (X ^ 2 * R - C c * X * P ^ e).coeff m = 0
    rw [coeff_sub]
    have hm2 : 2 ≤ m := by omega
    have h1 : (X ^ 2 * R).coeff m = R.coeff (m - 2) := by
      have hsq : X ^ 2 * R = R * X ^ 2 := mul_comm _ _
      rw [hsq, ← coeff_mul_X_pow R 2 (m - 2), Nat.sub_add_cancel hm2]
    have h2 : (C c * X * P ^ e).coeff m = c * (P ^ e).coeff (m - 1) := by
      have hring : C c * X * P ^ e = C c * (P ^ e * X) := by ring
      rw [hring, coeff_C_mul, ← coeff_mul_X (P ^ e) (m - 1), Nat.sub_add_cancel (by omega)]
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · rw [h1, h2, Nat.add_sub_cancel, show N + 1 - 2 = N - 1 by omega]
      have hlc : (P ^ e).coeff N = 1 := by
        rw [show N = (P ^ e).natDegree from (hP.natDegree_pow e).symm,
          ← leadingCoeff, (hP.pow e).leadingCoeff]
      rw [hlc, mul_one, sub_self]
    · have hR0 : R.coeff (m - 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hP0 : (P ^ e).coeff (m - 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hP.natDegree_pow]
        omega
      rw [h1, h2, hR0, hP0, mul_zero, sub_zero]
  have hS_deg_le : S.natDegree ≤ N := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · by_contra hgt
      have hnz := leadingCoeff_ne_zero.mpr hS0
      rw [leadingCoeff, hS_coeff_ge S.natDegree (by omega)] at hnz
      exact hnz rfl
  have hdiff_mem : (-(RatFunc.X ^ 2) *
        (algebraMap F2Poly F2RatFunc R / algebraMap F2Poly F2RatFunc (P ^ e))) -
      (-(algebraMap (ZMod 2) F2RatFunc c * ((RatFunc.X : F2RatFunc)⁻¹)⁻¹)) ∈ v.integers := by
    have hPe_ne : algebraMap F2Poly F2RatFunc (P ^ e) ≠ 0 :=
      algebraMap_ne_zero_of_ne_zero (hP.pow e).ne_zero
    have heq : -(RatFunc.X ^ 2) *
          (algebraMap F2Poly F2RatFunc R / algebraMap F2Poly F2RatFunc (P ^ e)) -
        (-(algebraMap (ZMod 2) F2RatFunc c * ((RatFunc.X : F2RatFunc)⁻¹)⁻¹)) =
        -(algebraMap F2Poly F2RatFunc S / algebraMap F2Poly F2RatFunc (P ^ e)) := by
      dsimp [S]
      have hX2 : algebraMap F2Poly F2RatFunc (X ^ 2) = RatFunc.X ^ 2 := by
        rw [map_pow, RatFunc.algebraMap_X]
      simp only [inv_inv, map_sub, map_mul, hX2, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      field_simp
      ring
    rw [heq, TauCeti.Place.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_neg]
    by_cases hS0 : S = 0
    · simp [hS0]
    · have hS_ne : algebraMap F2Poly F2RatFunc S ≠ 0 := algebraMap_ne_zero_of_ne_zero hS0
      rw [v.ord_div hS_ne hPe_ne, TauCeti.Place.ord_infty, TauCeti.Place.ord_infty,
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, hP.natDegree_pow]
      omega
  have hres_eq := v.residueResidueField_eq_of_sub_mem_integers ht hdiff_mem
  rw [TauCeti.Place.traceResidue_apply, hres_eq, map_neg, map_neg]
  have hsmul : algebraMap (ZMod 2) F2RatFunc c * ((RatFunc.X : F2RatFunc)⁻¹)⁻¹ =
      c • ((RatFunc.X : F2RatFunc)⁻¹)⁻¹ := (Algebra.smul_def c _).symm
  have h1_alg : (1 : v.ResidueField) = algebraMap (ZMod 2) v.ResidueField 1 := (map_one _).symm
  rw [hsmul, LinearMap.map_smul, TauCeti.Place.residueResidueField_inv_uniformizer, map_smul,
    h1_alg, Algebra.trace_algebraMap, ← TauCeti.Place.degree_eq_finrank,
    TauCeti.Place.degree_infty, one_smul]
  rcases zmod2_eq_zero_or_one c with hc | hc <;> rw [hc] <;> decide

/-- For a monic irreducible divisor `P` of `f` (`P ∤ T(T+1)`) and the partial-fraction numerator
`R` satisfying `deg R < e * deg P` and `R * (T(T+1)(f / P^e)) ≡ 1 (mod P^e)`, the invariant
`psiPrime P f` equals the coefficient of `T ^ (e * deg P - 1)` in `R`. -/
theorem psiPrime_eq_coeff_of_rem_mod_pow {P f R : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hf : f ≠ 0)
    (he : 1 ≤ factorization f P) (hP01 : ¬ (P ∣ X * (X + 1)))
    (hR_deg : R.natDegree < (P ^ (factorization f P)).natDegree)
    (hR_cong : Ideal.Quotient.mk (Ideal.span {P ^ (factorization f P)})
      (R * (X * (X + 1) * (f /ₘ P ^ (factorization f P)))) = 1) :
    psiPrime P f = R.coeff (factorization f P * P.natDegree - 1) := by
  classical
  set e : ℕ := factorization f P
  set M : F2Poly := X * (X + 1) * (f /ₘ P ^ e)
  have hPe : (P ^ e).Monic := hP.pow e
  have hf_decomp : P ^ e * (f /ₘ P ^ e) = f := by
    have h := modByMonic_add_div f (P ^ e)
    rwa [(modByMonic_eq_zero_iff_dvd hPe).mpr (pow_factorization_dvd hf P), zero_add] at h
  have hG_decomp : X * (X + 1) * f = P ^ e * M := by
    dsimp [M]; conv_lhs => rw [← hf_decomp]
    ring
  have hndvd_q : ¬ (P ∣ f /ₘ P ^ e) := fun hdvd ↦ by
    have hsucc : P ^ (e + 1) ∣ f := by
      rw [pow_succ, ← hf_decomp]; exact mul_dvd_mul_left (P ^ e) hdvd
    have hle := (pow_dvd_iff_le_factorization hPirr hf (e + 1)).mp hsucc
    omega
  have hndvd_M : ¬ (P ∣ M) := fun hdvd ↦
    (hPirr.prime.dvd_or_dvd hdvd).elim hP01 hndvd_q
  have hM_ne : M ≠ 0 := fun h0 ↦ hndvd_M (h0 ▸ dvd_zero P)
  have hRM_dvd : P ^ e ∣ 1 - R * M := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hR_cong,
      sub_self]
  obtain ⟨B, hB⟩ := hRM_dvd
  set z_aux : F2RatFunc := algebraMap F2Poly F2RatFunc R / algebraMap F2Poly F2RatFunc (P ^ e)
  set ω_aux : Ω[F2RatFunc ⁄ ZMod 2] :=
    z_aux • KaehlerDifferential.D (ZMod 2) F2RatFunc RatFunc.X
  set v := TauCeti.Place.adicOfIrreducible hPirr
  have hv_ord := ord_p1Uniformizer v
  have hv_tr : Transcendental (ZMod 2) (p1Uniformizer v) :=
    v.transcendental_of_ord_ne_zero (by simp [hv_ord])
  have := (v.transcendental_and_isSeparable_adjoin_of_ord_eq_one
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) hv_ord).2
  have := v.isSeparable_residueField_of_perfectField (TauCeti.IsFunctionField.ratFunc (ZMod 2))
  have hdiff_coord : psiPrime P f =
      v.kaehlerTraceResidue hv_ord hv_tr ω_aux := by
    rw [psiPrime_eq_kaehlerTraceResidue hPirr f hv_ord hv_tr, ← sub_eq_zero, ← map_sub]
    have htP_eq : p1Uniformizer v = algebraMap F2Poly F2RatFunc P :=
      p1Uniformizer_adicOfIrreducible hP hPirr
    have htP_ord : v.ord (algebraMap F2Poly F2RatFunc P) = 1 := by
      rwa [← htP_eq]
    have htP_tr : Transcendental (ZMod 2) (algebraMap F2Poly F2RatFunc P) :=
      v.transcendental_of_ord_ne_zero (by simp [htP_ord])
    have := (v.transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) htP_ord).2
    rw [← v.kaehlerTraceResidue_eq_kaehlerTraceResidue hv_ord hv_tr htP_ord htP_tr]
    have hdiff_omega : omegaDiff f - ω_aux =
        (algebraMap F2Poly F2RatFunc B / algebraMap F2Poly F2RatFunc M) •
          KaehlerDifferential.D (ZMod 2) F2RatFunc RatFunc.X := by
      rw [omegaDiff_def, ← sub_smul]
      congr 1
      have hPe_ne : algebraMap F2Poly F2RatFunc (P ^ e) ≠ 0 :=
        algebraMap_ne_zero_of_ne_zero hPe.ne_zero
      have hM_ne' : algebraMap F2Poly F2RatFunc M ≠ 0 := algebraMap_ne_zero_of_ne_zero hM_ne
      dsimp [z_aux]
      rw [hG_decomp, map_mul]
      field_simp
      rw [← map_mul, mul_comm M R, ← map_one (algebraMap F2Poly F2RatFunc), ← map_sub, hB, map_mul]
    rw [hdiff_omega, kaehlerTraceResidue_smul_D_X hPirr htP_tr, TauCeti.Place.traceResidue_apply,
      v.residueResidueField_eq_zero_of_mem_integers]
    · simp
    · rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← map_mul]
      have hndvd_MP : ¬ (P ∣ M * derivative P) := fun hdvd ↦
        (hPirr.prime.dvd_or_dvd hdvd).elim hndvd_M (not_dvd_derivative hP hPirr)
      have hB_mem : algebraMap F2Poly F2RatFunc B ∈ v.integers := by
        rw [TauCeti.Place.mem_integers_iff_ord_nonneg,
          TauCeti.Place.ord_adicOfIrreducible_algebraMap]
        exact Int.natCast_nonneg _
      exact MulMemClass.mul_mem hB_mem
        (ord_adicOfIrreducible_algebraMap_inv_nonneg hPirr hndvd_MP)
  have : ∀ w : TauCeti.Place (ZMod 2) F2RatFunc,
      Algebra.IsSeparable (ZMod 2) w.ResidueField := fun w ↦
    w.isSeparable_residueField_of_perfectField (TauCeti.IsFunctionField.ratFunc (ZMod 2))
  have : ∀ w : TauCeti.Place (ZMod 2) F2RatFunc,
      Algebra.IsSeparable (ZMod 2)⟮p1Uniformizer w⟯ F2RatFunc := fun w ↦
    (w.transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) (ord_p1Uniformizer w)).2
  have hsum := TauCeti.finsum_traceResidue_kaehlerBasisOfSeparating_coord_eq_zero
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) TauCeti.isIntegrallyClosedIn_ratFunc
    p1Uniformizer ord_p1Uniformizer ω_aux
  dsimp only at hsum
  have hother : ∀ w : TauCeti.Place (ZMod 2) F2RatFunc,
      w ∉ ({v, TauCeti.Place.infty (ZMod 2)} :
        Finset (TauCeti.Place (ZMod 2) F2RatFunc)) →
      w.traceResidue (ord_p1Uniformizer w)
        ((TauCeti.kaehlerBasisOfSeparating
          (w.transcendental_of_ord_ne_zero
            (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () ω_aux) =
        0 := by
    intro w hw_notMem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_notMem
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible w with rfl | ⟨Q, hQirr, rfl⟩
    · exact False.elim (hw_notMem.2 rfl)
    · have hQ : Q.Monic := f2Poly_monic_of_ne_zero hQirr.ne_zero
      set vQ := TauCeti.Place.adicOfIrreducible hQirr
      set htQ := ord_p1Uniformizer vQ
      have hQ_tr : Transcendental (ZMod 2) (p1Uniformizer vQ) :=
        vQ.transcendental_of_ord_ne_zero (by rw [htQ]; exact one_ne_zero)
      have := (vQ.transcendental_and_isSeparable_adjoin_of_ord_eq_one
        (TauCeti.IsFunctionField.ratFunc (ZMod 2)) htQ).2
      rw [TauCeti.Place.traceResidue_apply, ← TauCeti.Place.kaehlerResidueResidueField_apply,
        ← TauCeti.Place.kaehlerTraceResidue_apply]
      have hQ_eq : p1Uniformizer vQ = algebraMap F2Poly F2RatFunc Q :=
        p1Uniformizer_adicOfIrreducible hQ hQirr
      have hQ_ord : vQ.ord (algebraMap F2Poly F2RatFunc Q) = 1 := by rwa [← hQ_eq]
      have hQ_tr' : Transcendental (ZMod 2) (algebraMap F2Poly F2RatFunc Q) :=
        vQ.transcendental_of_ord_ne_zero (by simp [hQ_ord])
      have := (vQ.transcendental_and_isSeparable_adjoin_of_ord_eq_one
        (TauCeti.IsFunctionField.ratFunc (ZMod 2)) hQ_ord).2
      rw [← vQ.kaehlerTraceResidue_eq_kaehlerTraceResidue htQ hQ_tr hQ_ord hQ_tr',
        kaehlerTraceResidue_smul_D_X hQirr hQ_tr', TauCeti.Place.traceResidue_apply,
        vQ.residueResidueField_eq_zero_of_mem_integers]
      · simp
      · have hQ_ne_P : Q ≠ P := fun hEq ↦ by
          apply hw_notMem.1
          subst hEq
          rfl
        have hQ_ndvd_P : ¬ (Q ∣ P) := fun hdvd ↦ hQ_ne_P (Polynomial.eq_of_monic_of_associated
          hP hQ ((hPirr.dvd_iff.mp hdvd).resolve_left hQirr.not_isUnit)).symm
        have hQ_ndvd_den : ¬ (Q ∣ P ^ e * derivative Q) := fun hdvd ↦ by
          rcases hQirr.prime.dvd_or_dvd hdvd with h1 | h2
          · exact hQ_ndvd_P (hQirr.prime.dvd_of_dvd_pow h1)
          · exact not_dvd_derivative hQ hQirr h2
        dsimp [z_aux]
        rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← map_mul]
        have hR_mem : algebraMap F2Poly F2RatFunc R ∈ vQ.integers := by
          rw [TauCeti.Place.mem_integers_iff_ord_nonneg,
            TauCeti.Place.ord_adicOfIrreducible_algebraMap]
          exact Int.natCast_nonneg _
        exact MulMemClass.mul_mem hR_mem
          (ord_adicOfIrreducible_algebraMap_inv_nonneg hQirr hQ_ndvd_den)
  rw [finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.mpr hother),
    Finset.sum_pair (TauCeti.Place.adicOfIrreducible_ne_infty hPirr)] at hsum
  have hterm_v : v.traceResidue hv_ord
        ((TauCeti.kaehlerBasisOfSeparating hv_tr).coord () ω_aux) = psiPrime P f := by
    rw [TauCeti.Place.traceResidue_apply, ← TauCeti.Place.kaehlerResidueResidueField_apply,
      ← TauCeti.Place.kaehlerTraceResidue_apply, hdiff_coord]
  have hterm_inf : (TauCeti.Place.infty (ZMod 2)).traceResidue
      (ord_p1Uniformizer (TauCeti.Place.infty (ZMod 2)))
      ((TauCeti.kaehlerBasisOfSeparating
        ((TauCeti.Place.infty (ZMod 2)).transcendental_of_ord_ne_zero
          (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () ω_aux) =
      R.coeff (e * P.natDegree - 1) := by
    set w := TauCeti.Place.infty (ZMod 2)
    set htw := ord_p1Uniformizer w
    have htrw : Transcendental (ZMod 2) (p1Uniformizer w) :=
      w.transcendental_of_ord_ne_zero (by rw [htw]; exact one_ne_zero)
    have := (w.transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) htw).2
    rw [TauCeti.Place.traceResidue_apply, ← TauCeti.Place.kaehlerResidueResidueField_apply,
      ← TauCeti.Place.kaehlerTraceResidue_apply]
    have ht_inv : w.ord (RatFunc.X : F2RatFunc)⁻¹ = 1 := TauCeti.Place.ord_infty_inv_X
    have htr_inv : Transcendental (ZMod 2) (RatFunc.X : F2RatFunc)⁻¹ :=
      w.transcendental_of_ord_ne_zero (by simp [ht_inv])
    have := (w.transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ht_inv).2
    rw [← w.kaehlerTraceResidue_eq_kaehlerTraceResidue htw htrw ht_inv htr_inv,
      kaehlerTraceResidue_infty_smul_D_X htr_inv]
    exact traceResidue_infty_neg_X_sq_mul_rem_div_pow hP hPirr he hR_deg
  rw [hterm_v, hterm_inf] at hsum
  exact (zmod2_add_eq_zero_iff _ _).mp hsum

/-! ### 4. Euler Trace and $P$-adic Digit Trace Formula -/

private lemma isSeparable_adjoinRoot_of_irreducible {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) : Algebra.IsSeparable (ZMod 2) (AdjoinRoot P) := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Finite (AdjoinRoot P) := finite_adjoinRoot_of_monic hP
  exact inferInstance

/-- Euler's trace-derivative identity over $\mathbb{F}_2$: for a monic irreducible $P$ and any
$A \in \mathbb{F}_2[T]$ with $\deg A < \deg P$, the trace of $A / P'$ from $\mathbb{F}_P$ to
$\mathbb{F}_2$ equals the coefficient of $T^{\deg P - 1}$ in $A$. -/
theorem trace_mul_inv_derivative_eq_coeff {P A : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hA : A.natDegree < P.natDegree) :
    let : Fact (Irreducible P) := ⟨hPirr⟩
    Algebra.trace (ZMod 2) (ResidueFieldPoly P)
      ((AdjoinRoot.mk P A) * (AdjoinRoot.mk P (derivative P))⁻¹) =
      A.coeff (P.natDegree - 1) := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  have : Algebra.IsSeparable (ZMod 2) (AdjoinRoot P) :=
    isSeparable_adjoinRoot_of_irreducible hP hPirr
  let pb : PowerBasis (ZMod 2) (AdjoinRoot P) := AdjoinRoot.powerBasis' hP
  have hmin : minpoly (ZMod 2) pb.gen = P := by
    change minpoly (ZMod 2) (AdjoinRoot.root P) = P
    rw [AdjoinRoot.minpoly_root (K := ZMod 2) (f := P) hP.ne_zero, hP.leadingCoeff, inv_one,
      map_one, mul_one]
  have hdim : pb.dim = P.natDegree := rfl
  have hgen : pb.gen = AdjoinRoot.root P := rfl
  have h_euler := pb.trace_aeval_div_derivative_minpoly (g := A) (by simpa [hdim] using hA)
  rw [hmin, hdim, hgen, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, div_eq_mul_inv] at h_euler
  exact h_euler

/-- Multiplying a polynomial `A` of degree at most `m` by monic `Q` preserves the coefficient
shifted by `Q.natDegree`. -/
theorem coeff_mul_monic_add_natDegree {A Q : F2Poly} (hQ : Q.Monic)
    {m : ℕ} (hA : A.natDegree ≤ m) :
    (A * Q).coeff (m + Q.natDegree) = A.coeff m := by
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hA le_rfl, ← leadingCoeff, hQ.leadingCoeff,
    mul_one]

private lemma trace_pAdicDigit_mul_derivative_eq_coeff {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) {e : ℕ} (he : 1 ≤ e) (u : F2Poly) :
    Algebra.trace (ZMod 2) (ResidueFieldPoly P) (pAdicDigit P (e - 1) u) =
      ((u * derivative P) %ₘ P ^ e).coeff (e * P.natDegree - 1) := by
  let : Fact (Irreducible P) := ⟨hPirr⟩
  have hPpos : 0 < P.natDegree := hPirr.natDegree_pos
  set r1 : F2Poly := u %ₘ P ^ (e - 1)
  set q1 : F2Poly := u /ₘ P ^ (e - 1)
  set d0 : F2Poly := q1 %ₘ P
  set q2 : F2Poly := q1 /ₘ P
  set A : F2Poly := (d0 * derivative P) %ₘ P
  set q3 : F2Poly := (d0 * derivative P) /ₘ P
  have hPe_m : (P ^ e).Monic := hP.pow e
  have hPe1_m : (P ^ (e - 1)).Monic := hP.pow (e - 1)
  have hu_eq : u = r1 + P ^ (e - 1) * d0 + P ^ e * q2 := by
    have hu1 : r1 + P ^ (e - 1) * q1 = u := modByMonic_add_div u (P ^ (e - 1))
    have hq1 : d0 + P * q2 = q1 := modByMonic_add_div q1 P
    have he_eq : P ^ (e - 1) * P = P ^ e := by
      conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ]
    calc u = r1 + P ^ (e - 1) * q1 := hu1.symm
      _ = r1 + P ^ (e - 1) * (d0 + P * q2) := by rw [hq1]
      _ = r1 + P ^ (e - 1) * d0 + (P ^ (e - 1) * P) * q2 := by ring
      _ = r1 + P ^ (e - 1) * d0 + P ^ e * q2 := by rw [he_eq]
  have hd_eq : A + P * q3 = d0 * derivative P := modByMonic_add_div (d0 * derivative P) P
  have hfull : (r1 * derivative P + P ^ (e - 1) * A) + P ^ e * (q3 + q2 * derivative P) =
      u * derivative P := by
    have he_eq : P ^ (e - 1) * P = P ^ e := by
      conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ]
    calc (r1 * derivative P + P ^ (e - 1) * A) + P ^ e * (q3 + q2 * derivative P)
        = r1 * derivative P + P ^ (e - 1) * (A + P * q3) + P ^ e * (q2 * derivative P) := by
            rw [← he_eq]; ring
      _ = (r1 + P ^ (e - 1) * d0 + P ^ e * q2) * derivative P := by rw [hd_eq]; ring
      _ = u * derivative P := by rw [hu_eq]
  have hA_deg : A.natDegree < P.natDegree :=
    natDegree_lt_of_degree_lt_pos hPpos (degree_modByMonic_lt (d0 * derivative P) hP)
  have hdP_deg : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hPpos.ne'
  have hr1_dP_lt : (r1 * derivative P).natDegree < e * P.natDegree - 1 ∨
      r1 * derivative P = 0 := by
    rcases eq_or_lt_of_le he with rfl | he2
    · right; simp [r1]
    · by_cases hr0 : r1 = 0
      · exact Or.inr (by simp [hr0])
      · by_cases hd0 : derivative P = 0
        · exact Or.inr (by simp [hd0])
        · left
          have hpos1 : 0 < (P ^ (e - 1)).natDegree := by
            rw [hP.natDegree_pow]; exact Nat.mul_pos (by omega) hPpos
          have hr1_lt := natDegree_lt_of_degree_lt_pos hpos1 (degree_modByMonic_lt u hPe1_m)
          change r1.natDegree < (P ^ (e - 1)).natDegree at hr1_lt
          rw [hP.natDegree_pow] at hr1_lt
          rw [natDegree_mul hr0 hd0]
          have : 2 ≤ e * P.natDegree := by nlinarith
          have : (e - 1) * P.natDegree + P.natDegree = e * P.natDegree := by
            conv_lhs => rhs; rw [← one_mul P.natDegree]
            rw [← Nat.add_mul, Nat.sub_add_cancel he]
          omega
  have hrem_nat : (r1 * derivative P + P ^ (e - 1) * A).natDegree < (P ^ e).natDegree := by
    rw [hP.natDegree_pow]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rcases hr1_dP_lt with hlt | h0
      · omega
      · rw [h0, natDegree_zero]; exact Nat.mul_pos he hPpos
    · by_cases hA0 : A = 0
      · rw [hA0, mul_zero, natDegree_zero]; exact Nat.mul_pos he hPpos
      · rw [natDegree_mul hPe1_m.ne_zero hA0, hP.natDegree_pow]
        have : (e - 1) * P.natDegree + P.natDegree = e * P.natDegree := by
          conv_lhs => rhs; rw [← one_mul P.natDegree]
          rw [← Nat.add_mul, Nat.sub_add_cancel he]
        omega
  have hPe_pos : 0 < (P ^ e).natDegree := by
    rw [hP.natDegree_pow]; exact Nat.mul_pos he hPpos
  have hmod : (u * derivative P) %ₘ P ^ e = r1 * derivative P + P ^ (e - 1) * A :=
    (div_modByMonic_unique (q3 + q2 * derivative P) (r1 * derivative P + P ^ (e - 1) * A) hPe_m
      ⟨hfull, degree_lt_of_natDegree_lt_monic hPe_m hPe_pos hrem_nat⟩).2
  rw [hmod, coeff_add]
  have hzero : (r1 * derivative P).coeff (e * P.natDegree - 1) = 0 := by
    rcases hr1_dP_lt with hlt | h0
    · exact coeff_eq_zero_of_natDegree_lt hlt
    · simp [h0]
  rw [hzero, zero_add, mul_comm (P ^ (e - 1)) A]
  have hidx : e * P.natDegree - 1 = (P.natDegree - 1) + (P ^ (e - 1)).natDegree := by
    rw [hP.natDegree_pow]
    have : (e - 1) * P.natDegree + P.natDegree = e * P.natDegree := by
      conv_lhs => rhs; rw [← one_mul P.natDegree]
      rw [← Nat.add_mul, Nat.sub_add_cancel he]
    omega
  rw [hidx, coeff_mul_monic_add_natDegree hPe1_m (by omega),
    ← trace_mul_inv_derivative_eq_coeff hP hPirr hA_deg]
  congr 1
  have hA_mk : AdjoinRoot.mk P A = AdjoinRoot.mk P (d0 * derivative P) := by
    rw [AdjoinRoot.mk_eq_mk]
    dsimp [A]
    rw [modByMonic_eq_sub_mul_div (d0 * derivative P) P, sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hdP_ne : AdjoinRoot.mk P (derivative P) ≠ 0 := by
    rw [ne_eq, AdjoinRoot.mk_eq_zero]; exact not_dvd_derivative hP hPirr
  rw [hA_mk, map_mul, mul_inv_cancel_right₀ hdP_ne]
  rfl

/-- For a monic irreducible divisor `P` of `f` (`P ∤ T(T+1)`) of multiplicity `e ≥ 1` and any
polynomial `u` inverting `T(T+1)(f / P^e) P'` modulo `P^e`, the invariant `psiPrime P f` equals
the trace of the `(e - 1)`-st `P`-adic digit of `u`. -/
theorem psiPrime_eq_trace_pAdicDigit_of_mul_modEq {P f u : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hf : f ≠ 0)
    (he : 1 ≤ factorization f P) (hP01 : ¬ (P ∣ X * (X + 1)))
    (hu : Ideal.Quotient.mk (Ideal.span {P ^ (factorization f P)})
      (X * (X + 1) * (f /ₘ P ^ (factorization f P)) * derivative P * u) = 1) :
    psiPrime P f =
      Algebra.trace (ZMod 2) (ResidueFieldPoly P) (pAdicDigit P (factorization f P - 1) u) := by
  set e := factorization f P
  have hPe : (P ^ e).Monic := hP.pow e
  have hPe_pos : 0 < (P ^ e).natDegree := by
    rw [hP.natDegree_pow]; exact Nat.mul_pos he hPirr.natDegree_pos
  set R : F2Poly := (u * derivative P) %ₘ P ^ e
  have hR_deg : R.natDegree < (P ^ e).natDegree :=
    natDegree_lt_of_degree_lt_pos hPe_pos (degree_modByMonic_lt (u * derivative P) hPe)
  have hR_mk : Ideal.Quotient.mk (Ideal.span {P ^ e}) R =
      Ideal.Quotient.mk (Ideal.span {P ^ e}) (u * derivative P) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; dsimp [R]
    rw [modByMonic_eq_sub_mul_div (u * derivative P) (P ^ e), sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hR_cong : Ideal.Quotient.mk (Ideal.span {P ^ e})
      (R * (X * (X + 1) * (f /ₘ P ^ e))) = 1 := by
    rw [map_mul, hR_mk, ← map_mul]
    have hring : u * derivative P * (X * (X + 1) * (f /ₘ P ^ e)) =
        X * (X + 1) * (f /ₘ P ^ e) * derivative P * u := by ring
    rwa [hring]
  rw [psiPrime_eq_coeff_of_rem_mod_pow hP hPirr hf he hP01 hR_deg hR_cong,
    trace_pAdicDigit_mul_derivative_eq_coeff hP hPirr he u]

end Papers.arxiv_2610_02352
