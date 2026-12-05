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

public import Papers.arxiv_2610_02352.ResidueInvariant

import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Reciprocity Relation for $\psi_P(f)$ over $\mathbb{F}_2[T]$

This module proves Theorem 2 (`thm:B`, Reciprocity) and Remark 3 via the residue theorem on
$\mathbb{P}^1_{\mathbb{F}_2}$ (`TauCeti.finsum_traceResidue_kaehlerBasisOfSeparating_coord_eq_zero`)
applied to $\omega_f = dT / (T(T+1)f) \in \Omega[\mathbb{F}_2(T)/\mathbb{F}_2]$ (Section 1
lines 129–135 and Section 2 lines 198–223) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02352».psiPrime_X_of_isCoprime` and
  `Papers.«arxiv-2610.02352».psiPrime_X_add_one_of_isCoprime`:
  $\psi_T(f) = 1$ and $\psi_{T+1}(f) = 1$ when $f$ is monic and coprime to $T(T+1)$.
- `Papers.«arxiv-2610.02352».sum_psiPrime_dvd_eq_zero`: Theorem 2 (`thm:B`),
  $\sum_{P \mid f} \psi_P(f) = 0$ for monic $f \in \mathbb{F}_2[T]$ coprime to $T(T+1)$.
- `Papers.«arxiv-2610.02352».psiPrime_prime_pow_eq_zero`: Remark 3 corollary,
  $\psi_P(P^e) = 0$ for every monic irreducible $P$ of degree $\ge 2$ and every $e \ge 1$.

## Source correspondence

`main.tex` Theorem `thm:B` (L129–134, L198–215) and Remark 3
(L217–223).
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial
open scoped IntermediateField

/-- At $P = T$, for every polynomial $f \in \mathbb{F}_2[T]$ coprime to $T(T+1)$, the local trace
invariant satisfies $\psi_T(f) = 1$. -/
theorem psiPrime_X_of_isCoprime {f : F2Poly} (hcop : IsCoprime f (X * (X + 1))) :
    psiPrime X f = 1 := by
  have hX_irr : Irreducible (X : F2Poly) := irreducible_X
  let : Fact (Irreducible (X : F2Poly)) := ⟨hX_irr⟩
  rw [psiPrime_of_irreducible hX_irr, resAtPrime_X hcop]
  have h1 : (1 : ResidueFieldPoly X) = algebraMap (ZMod 2) (ResidueFieldPoly X) 1 :=
    (map_one _).symm
  have hfin : Module.finrank (ZMod 2) (ResidueFieldPoly X) = 1 := by
    rw [(resFieldEquiv X hX_irr).toLinearEquiv.finrank_eq, ← TauCeti.Place.degree_eq_finrank,
      TauCeti.Place.degree_adicOfIrreducible hX_irr, natDegree_X]
  rw [h1, Algebra.trace_algebraMap, hfin, one_smul]

/-- At $P = T + 1$, for every polynomial $f \in \mathbb{F}_2[T]$ coprime to $T(T+1)$, the local
trace invariant satisfies $\psi_{T+1}(f) = 1$. -/
theorem psiPrime_X_add_one_of_isCoprime {f : F2Poly} (hcop : IsCoprime f (X * (X + 1))) :
    psiPrime (X + 1) f = 1 := by
  have hX1_deg : (X + 1 : F2Poly).natDegree = 1 := by simp
  have hX1_irr : Irreducible (X + 1 : F2Poly) :=
    Polynomial.irreducible_of_degree_eq_one (by rw [← C_1, degree_X_add_C])
  let : Fact (Irreducible (X + 1 : F2Poly)) := ⟨hX1_irr⟩
  rw [psiPrime_of_irreducible hX1_irr, resAtPrime_X_add_one hcop]
  have h1 : (1 : ResidueFieldPoly (X + 1)) =
      algebraMap (ZMod 2) (ResidueFieldPoly (X + 1)) 1 := (map_one _).symm
  have hfin : Module.finrank (ZMod 2) (ResidueFieldPoly (X + 1)) = 1 := by
    rw [(resFieldEquiv (X + 1) hX1_irr).toLinearEquiv.finrank_eq,
      ← TauCeti.Place.degree_eq_finrank, TauCeti.Place.degree_adicOfIrreducible hX1_irr,
      hX1_deg]
  rw [h1, Algebra.trace_algebraMap, hfin, one_smul]

private noncomputable def placeOfPoly (P : F2Poly) : TauCeti.Place (ZMod 2) F2RatFunc :=
  have := Classical.propDecidable (Irreducible P)
  if h : Irreducible P then TauCeti.Place.adicOfIrreducible h else TauCeti.Place.infty (ZMod 2)

private lemma placeOfPoly_eq_adicOfIrreducible {P : F2Poly} (hPirr : Irreducible P) :
    placeOfPoly P = TauCeti.Place.adicOfIrreducible hPirr := by
  classical
  simp [placeOfPoly, hPirr]

private lemma adicOfIrreducible_eq_iff_of_monic {P Q : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hQ : Q.Monic) (hQirr : Irreducible Q) :
    TauCeti.Place.adicOfIrreducible hPirr = TauCeti.Place.adicOfIrreducible hQirr ↔ P = Q := by
  rw [TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
  exact ⟨fun h ↦ Polynomial.eq_of_monic_of_associated hP hQ h, fun h ↦ h ▸ Associated.refl P⟩

-- Section 2, Theorem 2 (`thm:B`, Reciprocity)
/-- Global reciprocity for the differential residue trace invariant: for every monic polynomial
$f \in \mathbb{F}_2[T]$ coprime to $T(T+1)$, the sum of $\psi_P(f)$ over all monic irreducible
divisors $P$ of $f$ vanishes in $\mathbb{F}_2$. -/
theorem sum_psiPrime_dvd_eq_zero {f : F2Poly}
    (hf : f.Monic) (hcop : IsCoprime f (X * (X + 1))) :
    ∑ P ∈ ((factorization f).support.filter fun P ↦ P.Monic), psiPrime P f = 0 := by
  classical
  set Sf := (factorization f).support
  have hSf_irr : ∀ P ∈ Sf, Irreducible P := fun P hP ↦ by
    have hP' : P ∈ (factorization f).support := hP
    rw [support_factorization, Multiset.mem_toFinset] at hP'
    exact UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP'
  have hSf_monic : ∀ P ∈ Sf, P.Monic := fun P hP ↦
    f2Poly_monic_of_ne_zero (hSf_irr P hP).ne_zero
  have hfilter : Sf.filter (fun P ↦ P.Monic) = Sf := Finset.filter_true_of_mem hSf_monic
  rw [hfilter]
  have hX_monic : (X : F2Poly).Monic := monic_X
  have hX1_monic : (X + 1 : F2Poly).Monic := monic_X_add_C 1
  have hX_irr : Irreducible (X : F2Poly) := irreducible_X
  have hX1_irr : Irreducible (X + 1 : F2Poly) :=
    Polynomial.irreducible_of_degree_eq_one (by rw [← C_1, degree_X_add_C])
  have hSf_not_dvd_01 : ∀ P ∈ Sf, ¬ (P ∣ X * (X + 1)) := by
    intro P hP hdvd
    have hPirr := hSf_irr P hP
    have hP_dvd_f : P ∣ f := by
      have hpos : 1 ≤ factorization f P := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hP)
      simpa using (pow_dvd_iff_le_factorization hPirr hf.ne_zero 1).mpr hpos
    exact hPirr.not_isUnit (hcop.isUnit_of_dvd' hP_dvd_f hdvd)
  set vInf := TauCeti.Place.infty (ZMod 2)
  set vX := TauCeti.Place.adicOfIrreducible hX_irr
  set vX1 := TauCeti.Place.adicOfIrreducible hX1_irr
  set SfPlaces : Finset (TauCeti.Place (ZMod 2) F2RatFunc) := Sf.image placeOfPoly
  set SPlaces : Finset (TauCeti.Place (ZMod 2) F2RatFunc) :=
    insert vInf (insert vX (insert vX1 SfPlaces))
  have hvInf_notMem : vInf ∉ insert vX (insert vX1 SfPlaces) := by
    simp only [Finset.mem_insert, Finset.mem_image, SfPlaces]
    rintro (h1 | h2 | ⟨P, hP, hEq⟩)
    · exact TauCeti.Place.adicOfIrreducible_ne_infty hX_irr h1.symm
    · exact TauCeti.Place.adicOfIrreducible_ne_infty hX1_irr h2.symm
    · rw [placeOfPoly_eq_adicOfIrreducible (hSf_irr P hP)] at hEq
      dsimp only [vInf] at hEq
      exact TauCeti.Place.adicOfIrreducible_ne_infty (hSf_irr P hP) hEq
  have hvX_notMem : vX ∉ insert vX1 SfPlaces := by
    simp only [Finset.mem_insert, Finset.mem_image, SfPlaces]
    rintro (h1 | ⟨P, hP, hEq⟩)
    · rw [adicOfIrreducible_eq_iff_of_monic hX_monic hX_irr hX1_monic hX1_irr] at h1
      exact X_ne_X_add_one h1
    · rw [placeOfPoly_eq_adicOfIrreducible (hSf_irr P hP),
        adicOfIrreducible_eq_iff_of_monic (hSf_monic P hP) (hSf_irr P hP) hX_monic hX_irr] at hEq
      have hdvd : P ∣ X * (X + 1) := by rw [hEq]; exact dvd_mul_right X (X + 1)
      exact hSf_not_dvd_01 P hP hdvd
  have hvX1_notMem : vX1 ∉ SfPlaces := by
    simp only [Finset.mem_image, SfPlaces]
    rintro ⟨P, hP, hEq⟩
    rw [placeOfPoly_eq_adicOfIrreducible (hSf_irr P hP),
      adicOfIrreducible_eq_iff_of_monic (hSf_monic P hP) (hSf_irr P hP) hX1_monic hX1_irr] at hEq
    have hdvd : P ∣ X * (X + 1) := by rw [hEq]; exact dvd_mul_left (X + 1) X
    exact hSf_not_dvd_01 P hP hdvd
  have hInj : Set.InjOn placeOfPoly (Sf : Set F2Poly) := by
    intro P₁ hP₁ P₂ hP₂ hEq
    rw [placeOfPoly_eq_adicOfIrreducible (hSf_irr P₁ hP₁),
      placeOfPoly_eq_adicOfIrreducible (hSf_irr P₂ hP₂),
      adicOfIrreducible_eq_iff_of_monic (hSf_monic P₁ hP₁) (hSf_irr P₁ hP₁)
        (hSf_monic P₂ hP₂) (hSf_irr P₂ hP₂)] at hEq
    exact hEq
  have : ∀ w : TauCeti.Place (ZMod 2) F2RatFunc,
      Algebra.IsSeparable (ZMod 2) w.ResidueField := fun w ↦
    w.isSeparable_residueField_of_perfectField (TauCeti.IsFunctionField.ratFunc (ZMod 2))
  have : ∀ w : TauCeti.Place (ZMod 2) F2RatFunc,
      Algebra.IsSeparable (ZMod 2)⟮p1Uniformizer w⟯ F2RatFunc := fun w ↦
    (w.transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (TauCeti.IsFunctionField.ratFunc (ZMod 2)) (ord_p1Uniformizer w)).2
  have hsum := TauCeti.finsum_traceResidue_kaehlerBasisOfSeparating_coord_eq_zero
    (TauCeti.IsFunctionField.ratFunc (ZMod 2)) TauCeti.isIntegrallyClosedIn_ratFunc
    p1Uniformizer ord_p1Uniformizer (omegaDiff f)
  dsimp only at hsum
  have hother : ∀ w : TauCeti.Place (ZMod 2) F2RatFunc, w ∉ SPlaces →
      w.traceResidue (ord_p1Uniformizer w)
        ((TauCeti.kaehlerBasisOfSeparating
          (w.transcendental_of_ord_ne_zero
            (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () (omegaDiff f)) = 0 := by
    intro w hw_notMem
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible w with rfl | ⟨Q, hQirr, rfl⟩
    · exact False.elim (hw_notMem (Finset.mem_insert_self _ _))
    · have hQ : Q.Monic := f2Poly_monic_of_ne_zero hQirr.ne_zero
      have hndvd : ¬ (Q ∣ X * (X + 1) * f) := by
        intro hdvd
        apply hw_notMem
        rcases hQirr.prime.dvd_or_dvd hdvd with h01 | hQf
        · rcases hQirr.prime.dvd_or_dvd h01 with hQX | hQX1
          · have hEq : Q = X := Polynomial.eq_of_monic_of_associated hQ hX_monic
              ((hX_irr.dvd_iff.mp hQX).resolve_left hQirr.not_isUnit).symm
            subst hEq
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hEq : Q = X + 1 := Polynomial.eq_of_monic_of_associated hQ hX1_monic
              ((hX1_irr.dvd_iff.mp hQX1).resolve_left hQirr.not_isUnit).symm
            subst hEq
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have hQ_mem : Q ∈ Sf := Finsupp.mem_support_iff.mpr
            (Nat.ne_of_gt ((pow_dvd_iff_le_factorization hQirr hf.ne_zero 1).mp (by simpa)))
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem ?_))
          exact Finset.mem_image.mpr ⟨Q, hQ_mem, placeOfPoly_eq_adicOfIrreducible hQirr⟩
      have hpsi_eq := psiPrime_eq_traceResidue_p1Uniformizer hQirr f
      dsimp only at hpsi_eq
      rw [← hpsi_eq, psiPrime_of_not_dvd hQirr hndvd]
  rw [finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.mpr hother)] at hsum
  simp only [SPlaces] at hsum
  rw [Finset.sum_insert hvInf_notMem, Finset.sum_insert hvX_notMem,
    Finset.sum_insert hvX1_notMem, Finset.sum_image hInj] at hsum
  have hterm_inf : vInf.traceResidue (ord_p1Uniformizer vInf)
      ((TauCeti.kaehlerBasisOfSeparating
        (vInf.transcendental_of_ord_ne_zero
          (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () (omegaDiff f)) = 0 :=
    kaehlerTraceResidue_infty_omegaDiff_eq_zero hf.ne_zero
  have hterm_X : vX.traceResidue (ord_p1Uniformizer vX)
      ((TauCeti.kaehlerBasisOfSeparating
        (vX.transcendental_of_ord_ne_zero
          (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () (omegaDiff f)) = 1 := by
    have hpsi := psiPrime_eq_traceResidue_p1Uniformizer hX_irr f
    dsimp only at hpsi
    rw [← hpsi, psiPrime_X_of_isCoprime hcop]
  have hterm_X1 : vX1.traceResidue (ord_p1Uniformizer vX1)
      ((TauCeti.kaehlerBasisOfSeparating
        (vX1.transcendental_of_ord_ne_zero
          (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () (omegaDiff f)) = 1 := by
    have hpsi := psiPrime_eq_traceResidue_p1Uniformizer hX1_irr f
    dsimp only at hpsi
    rw [← hpsi, psiPrime_X_add_one_of_isCoprime hcop]
  have hterm_Sf : ∀ P ∈ Sf, (placeOfPoly P).traceResidue (ord_p1Uniformizer (placeOfPoly P))
      ((TauCeti.kaehlerBasisOfSeparating
        ((placeOfPoly P).transcendental_of_ord_ne_zero
          (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () (omegaDiff f)) =
      psiPrime P f := by
    intro P hP
    have hPirr := hSf_irr P hP
    have hpsi := psiPrime_eq_traceResidue_p1Uniformizer hPirr f
    dsimp only at hpsi
    have haux : ∀ w : TauCeti.Place (ZMod 2) F2RatFunc,
        w = TauCeti.Place.adicOfIrreducible hPirr →
        w.traceResidue (ord_p1Uniformizer w)
          ((TauCeti.kaehlerBasisOfSeparating
            (w.transcendental_of_ord_ne_zero
              (by rw [ord_p1Uniformizer]; exact one_ne_zero))).coord () (omegaDiff f)) =
          psiPrime P f := by
      rintro w rfl
      exact hpsi.symm
    exact haux (placeOfPoly P) (placeOfPoly_eq_adicOfIrreducible hPirr)
  rw [hterm_inf, hterm_X, hterm_X1, Finset.sum_congr rfl hterm_Sf] at hsum
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [zero_add, ← add_assoc, h11, zero_add] at hsum
  exact hsum

-- Section 2, Remark 3
/-- Vanishing of the trace residue invariant on prime powers: for every monic irreducible
polynomial $P \in \mathbb{F}_2[T]$ of degree $\ge 2$ and every exponent $e \ge 1$,
$\psi_P(P^e) = 0$. -/
theorem psiPrime_prime_pow_eq_zero {P : F2Poly}
    (hP : P.Monic) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    {e : ℕ} (he : 1 ≤ e) :
    psiPrime P (P ^ e) = 0 := by
  have hcop : IsCoprime (P ^ e) (X * (X + 1)) := by
    have hPprime : Prime P := hPirr.prime
    have h1 : IsCoprime P X :=
      hPprime.coprime_iff_not_dvd.mpr (hP.not_dvd_of_natDegree_lt X_ne_zero (by simp; omega))
    have h2 : IsCoprime P (X + 1) :=
      hPprime.coprime_iff_not_dvd.mpr
        (hP.not_dvd_of_natDegree_lt (monic_X_add_C (1 : ZMod 2)).ne_zero (by simp; omega))
    exact (h1.mul_right h2).pow_left
  have hsum := sum_psiPrime_dvd_eq_zero (hP.pow e) hcop
  have hsupp : (factorization (P ^ e)).support.filter (fun Q ↦ Q.Monic) = {P} := by
    ext Q
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, factorization_irreducible_f2Poly hPirr,
      Finsupp.single_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, _⟩
      by_contra hneP
      simp [Ne.symm hneP] at hne
    · rintro rfl
      exact ⟨by simp; omega, hP⟩
  rw [hsupp, Finset.sum_singleton] at hsum
  exact hsum

end Papers.arxiv_2610_02352
