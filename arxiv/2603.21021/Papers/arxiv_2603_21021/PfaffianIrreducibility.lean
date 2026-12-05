module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu
   Kumari, Markus Reibnegger, Marcus Schönfelder, Atsuro Yoshida, "More minor summation
   formulae", arXiv:2603.21021, https://arxiv.org/abs/2603.21021. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Adjugate

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Irreducibility of the Generic Pfaffian

Characteristic-free proof over any integral domain `R` that the generic Pfaffian of an even-size
alternating matrix is an irreducible polynomial in its strictly upper-triangular indeterminates
`Matrix.StrictUpperIdx (2 * m)` for every `m ≥ 1`, together with unit (`m = 0`), non-domain
(`R = ZMod 6`), and low-dimensional (`m = 1, 2`) witnesses.

## Main declarations

* `degreeOf_genericPrincipalSubPfaffian_of_notMem`: vanishing variable degree off `S`.
* `degreeOf_genericPrincipalSubPfaffian_le_one`: multilinearity bound (`degreeOf e ≤ 1`).
* `genericPrincipalSubPfaffian_ne_zero`: nonvanishing over any nontrivial commutative ring.
* `degreeOf_genericPrincipalSubPfaffian_of_mem`: exact variable degree `1` on `S`.
* `irreducible_genericPrincipalSubPfaffian_univ`: irreducibility of the generic `2m × 2m`
  Pfaffian over any integral domain (`m ≥ 1`).
* `not_irreducible_genericPrincipalSubPfaffian_zero`,
  `not_irreducible_genericPrincipalSubPfaffian_zmod_six`,
  `irreducible_genericPrincipalSubPfaffian_fin_two`,
  `irreducible_genericPrincipalSubPfaffian_fin_four`: boundary, non-domain, and concrete
  low-dimensional witnesses.

## Source correspondence

Corresponds to Appendix Lemma A (`\label{lem:3}`,
`minorsum.tex`, lines 1401--1429).

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

section GenericPfaffianIrreducibility

private theorem degreeOf_genericSkewMatrix_le_one {R : Type*} [CommRing R] {h : ℕ}
    (e : StrictUpperIdx h) (a b : Fin h) :
    (genericSkewMatrix R h a b).degreeOf e ≤ 1 := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · rw [Subsingleton.elim (genericSkewMatrix R h a b) 0, MvPolynomial.degreeOf_zero]
    exact zero_le_one
  · rcases lt_trichotomy a b with hab | rfl | hba
    · rw [genericSkewMatrix_apply_of_lt hab, MvPolynomial.degreeOf_X]
      split_ifs <;> omega
    · rw [genericSkewMatrix_apply_diag, MvPolynomial.degreeOf_zero]
      exact zero_le_one
    · rw [genericSkewMatrix_apply_of_gt hba, MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X]
      split_ifs <;> omega

private theorem degreeOf_genericSkewMatrix_of_ne {R : Type*} [CommRing R] {h : ℕ}
    (e : StrictUpperIdx h) (a b : Fin h) (hne : (a, b) ≠ e.1 ∧ (b, a) ≠ e.1) :
    (genericSkewMatrix R h a b).degreeOf e = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [genericSkewMatrix_apply_of_lt hab]
    exact MvPolynomial.degreeOf_X_of_ne (fun heq ↦ hne.1 (congrArg Subtype.val heq.symm))
  · rw [genericSkewMatrix_apply_diag, MvPolynomial.degreeOf_zero]
  · rw [genericSkewMatrix_apply_of_gt hba, MvPolynomial.degreeOf_neg]
    exact MvPolynomial.degreeOf_X_of_ne (fun heq ↦ hne.2 (congrArg Subtype.val heq.symm))

private theorem degreeOf_neg_one_pow {R σ : Type*} [CommRing R] (x : σ) (k : ℕ) :
    ((-1 : MvPolynomial σ R) ^ k).degreeOf x = 0 := by
  have hC : (-1 : MvPolynomial σ R) ^ k = MvPolynomial.C ((-1 : R) ^ k) := by simp
  rw [hC, MvPolynomial.degreeOf_C]

private theorem degreeOf_pfaffian_submatrix_genericSkew_of_notMem {R : Type*} [CommRing R]
    {h : ℕ} :
    ∀ {k : ℕ} (f : Fin (2 * k) → Fin h) (e : StrictUpperIdx h),
      (e.1.1 ∉ Set.range f ∨ e.1.2 ∉ Set.range f) →
      (((genericSkewMatrix R h).submatrix f f).pfaffian).degreeOf e = 0
  | 0, _, _, _ => by simp [pfaffian_zero_dim, MvPolynomial.degreeOf_one]
  | k + 1, f, e, hnot => by
    rw [pfaffian_succ]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le e Finset.univ _).trans ?_)
    refine Finset.sup_le fun j _ ↦ ?_
    have hmul₁ := MvPolynomial.degreeOf_mul_le e
      ((-1 : MvPolynomial (StrictUpperIdx h) R) ^ (j : ℕ) *
        ((genericSkewMatrix R h).submatrix f f) 0 j.succ)
      ((((genericSkewMatrix R h).submatrix f f).submatrix
        (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian)
    have hmul₂ := MvPolynomial.degreeOf_mul_le e
      ((-1 : MvPolynomial (StrictUpperIdx h) R) ^ (j : ℕ))
      (((genericSkewMatrix R h).submatrix f f) 0 j.succ)
    have hentry : (((genericSkewMatrix R h).submatrix f f) 0 j.succ).degreeOf e = 0 := by
      rw [submatrix_apply]
      refine degreeOf_genericSkewMatrix_of_ne e (f 0) (f j.succ) ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases hnot with h1 | h2
        · exact h1 ⟨0, congrArg Prod.fst heq⟩
        · exact h2 ⟨j.succ, congrArg Prod.snd heq⟩
      · rcases hnot with h1 | h2
        · exact h1 ⟨j.succ, congrArg Prod.fst heq⟩
        · exact h2 ⟨0, congrArg Prod.snd heq⟩
    have hsub :
        ((((genericSkewMatrix R h).submatrix f f).submatrix
          (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian).degreeOf e = 0 := by
      rw [submatrix_submatrix]
      refine degreeOf_pfaffian_submatrix_genericSkew_of_notMem (f ∘ Fin.succ ∘ j.succAbove) e ?_
      rcases hnot with h1 | h2
      · exact Or.inl fun ⟨r, hr⟩ ↦ h1 ⟨(j.succAbove r).succ, hr⟩
      · exact Or.inr fun ⟨r, hr⟩ ↦ h2 ⟨(j.succAbove r).succ, hr⟩
    rw [degreeOf_neg_one_pow, hentry, zero_add] at hmul₂
    omega

private theorem degreeOf_pfaffian_submatrix_genericSkew_le_one {R : Type*} [CommRing R]
    {h : ℕ} :
    ∀ {k : ℕ} (f : Fin (2 * k) → Fin h), Function.Injective f → ∀ e : StrictUpperIdx h,
      (((genericSkewMatrix R h).submatrix f f).pfaffian).degreeOf e ≤ 1
  | 0, _, _, e => by simp [pfaffian_zero_dim, MvPolynomial.degreeOf_one]
  | k + 1, f, hf, e => by
    rw [pfaffian_succ]
    refine (MvPolynomial.degreeOf_sum_le e Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
    have hmul₁ := MvPolynomial.degreeOf_mul_le e
      ((-1 : MvPolynomial (StrictUpperIdx h) R) ^ (j : ℕ) *
        ((genericSkewMatrix R h).submatrix f f) 0 j.succ)
      ((((genericSkewMatrix R h).submatrix f f).submatrix
        (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian)
    have hmul₂ := MvPolynomial.degreeOf_mul_le e
      ((-1 : MvPolynomial (StrictUpperIdx h) R) ^ (j : ℕ))
      (((genericSkewMatrix R h).submatrix f f) 0 j.succ)
    rw [degreeOf_neg_one_pow, zero_add] at hmul₂
    have hsub_eq :
        ((genericSkewMatrix R h).submatrix f f).submatrix
            (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove) =
          (genericSkewMatrix R h).submatrix
            (f ∘ Fin.succ ∘ j.succAbove) (f ∘ Fin.succ ∘ j.succAbove) :=
      submatrix_submatrix _ _ _ _ _
    by_cases hp : (f 0, f j.succ) = e.1 ∨ (f j.succ, f 0) = e.1
    · have hf0 : e.1.1 = f 0 ∨ e.1.2 = f 0 := by
        rcases hp with heq | heq
        · exact Or.inl (congrArg Prod.fst heq).symm
        · exact Or.inr (congrArg Prod.snd heq).symm
      have hnot :
          e.1.1 ∉ Set.range (f ∘ Fin.succ ∘ j.succAbove) ∨
            e.1.2 ∉ Set.range (f ∘ Fin.succ ∘ j.succAbove) := by
        rcases hf0 with h1 | h2
        · exact Or.inl fun ⟨r, hr⟩ ↦
            Fin.succ_ne_zero (j.succAbove r) (hf (hr.trans h1))
        · exact Or.inr fun ⟨r, hr⟩ ↦
            Fin.succ_ne_zero (j.succAbove r) (hf (hr.trans h2))
      have hsub := degreeOf_pfaffian_submatrix_genericSkew_of_notMem
        (R := R) (f ∘ Fin.succ ∘ j.succAbove) e hnot
      rw [← hsub_eq] at hsub
      have hentry := degreeOf_genericSkewMatrix_le_one (R := R) e (f 0) (f j.succ)
      rw [submatrix_apply] at hmul₁ hmul₂ ⊢
      omega
    · rw [not_or] at hp
      have hentry : (((genericSkewMatrix R h).submatrix f f) 0 j.succ).degreeOf e = 0 := by
        rw [submatrix_apply]
        exact degreeOf_genericSkewMatrix_of_ne e (f 0) (f j.succ) hp
      have hf' : Function.Injective (f ∘ Fin.succ ∘ j.succAbove) :=
        hf.comp ((Fin.succ_injective _).comp (Fin.succAbove_right_injective))
      have hsub := degreeOf_pfaffian_submatrix_genericSkew_le_one (R := R) _ hf' e
      rw [← hsub_eq] at hsub
      omega

/-- If `i ∉ S.1` or `j ∉ S.1`, then `genericPrincipalSubPfaffian R h S` has degree `0` in the
indeterminate `X_{i, j}`. -/
theorem degreeOf_genericPrincipalSubPfaffian_of_notMem {R : Type*} [CommRing R] {h : ℕ}
    (S : EvenFinset h) (e : StrictUpperIdx h) (hnot : e.1.1 ∉ S.1 ∨ e.1.2 ∉ S.1) :
    (genericPrincipalSubPfaffian R h S).degreeOf e = 0 := by
  rw [genericPrincipalSubPfaffian_def, principalSubPfaffian_def]
  exact degreeOf_pfaffian_submatrix_genericSkew_of_notMem S.orderEmb e
    (by rwa [EvenFinset.range_orderEmb])

/-- Every generic principal sub-Pfaffian is multilinear: each indeterminate `e : StrictUpperIdx h`
appears with degree at most `1` in `genericPrincipalSubPfaffian R h S` over any commutative ring. -/
theorem degreeOf_genericPrincipalSubPfaffian_le_one {R : Type*} [CommRing R] {h : ℕ}
    (S : EvenFinset h) (e : StrictUpperIdx h) :
    (genericPrincipalSubPfaffian R h S).degreeOf e ≤ 1 := by
  rw [genericPrincipalSubPfaffian_def, principalSubPfaffian_def]
  exact degreeOf_pfaffian_submatrix_genericSkew_le_one S.orderEmb S.orderEmb.injective e

private theorem genericPrincipalSubPfaffian_ne_zero_of_card {R : Type*} [CommRing R]
    [Nontrivial R] {h : ℕ} :
    ∀ {k : ℕ} (S : EvenFinset h), S.1.card = 2 * k → genericPrincipalSubPfaffian R h S ≠ 0
  | 0, S, hcard => by
    have hS : S = EvenFinset.empty :=
      Subtype.ext (Finset.card_eq_zero.mp (by simpa using hcard))
    subst hS
    rw [genericPrincipalSubPfaffian_empty]
    exact one_ne_zero
  | k + 1, S, hcard => by
    let emb := S.1.orderEmbOfFin hcard
    let i := emb ⟨0, by omega⟩
    let j := emb ⟨1, by omega⟩
    have hij : i < j := emb.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have hi : i ∈ S.1 := Finset.orderEmbOfFin_mem S.1 hcard _
    have hj : j ∈ S.1 := Finset.orderEmbOfFin_mem S.1 hcard _
    have hcard' : (S.erasePair hi hj hij.ne).1.card = 2 * k := by
      rw [S.card_erasePair hi hj hij.ne, hcard]
      omega
    have hne := genericPrincipalSubPfaffian_ne_zero_of_card (R := R)
      (S.erasePair hi hj hij.ne) hcard'
    intro hzero
    have hp := congrArg (MvPolynomial.pderiv (⟨(i, j), hij⟩ : StrictUpperIdx h)) hzero
    rw [map_zero, pderiv_genericPrincipalSubPfaffian_of_mem S hij hi hj] at hp
    let d := (S.1.filter (· < j)).card - (S.1.filter (· < i)).card - 1
    have hq : genericPrincipalSubPfaffian R h (S.erasePair hi hj hij.ne) = 0 := by
      have hmul := congrArg ((-1 : MvPolynomial (StrictUpperIdx h) R) ^ d * ·) hp.symm
      rw [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul] at hmul
      exact hmul.symm
    exact hne hq

/-- Over any nontrivial commutative ring `R`, every generic principal sub-Pfaffian
`genericPrincipalSubPfaffian R h S` is nonzero. -/
theorem genericPrincipalSubPfaffian_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {h : ℕ}
    (S : EvenFinset h) :
    genericPrincipalSubPfaffian R h S ≠ 0 := by
  obtain ⟨k, hk⟩ := S.2
  exact genericPrincipalSubPfaffian_ne_zero_of_card S (hk.trans (two_mul k).symm)

/-- Over any nontrivial commutative ring `R`, if `e.1.1 ∈ S.1` and `e.1.2 ∈ S.1`, then
`genericPrincipalSubPfaffian R h S` has degree exactly `1` in `e`. -/
theorem degreeOf_genericPrincipalSubPfaffian_of_mem {R : Type*} [CommRing R] [Nontrivial R]
    {h : ℕ} (S : EvenFinset h) (e : StrictUpperIdx h)
    (hi : e.1.1 ∈ S.1) (hj : e.1.2 ∈ S.1) :
    (genericPrincipalSubPfaffian R h S).degreeOf e = 1 := by
  have hle := degreeOf_genericPrincipalSubPfaffian_le_one (R := R) S e
  have hne : (genericPrincipalSubPfaffian R h S).degreeOf e ≠ 0 := by
    intro h0
    have hnot_vars : e ∉ (genericPrincipalSubPfaffian R h S).vars := by
      rwa [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
    have hp0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot_vars
    have hp := pderiv_genericPrincipalSubPfaffian_of_mem (R := R) S e.2 hi hj
    change MvPolynomial.pderiv e (genericPrincipalSubPfaffian R h S) = _ at hp
    rw [hp0] at hp
    let d := (S.1.filter (· < e.1.2)).card - (S.1.filter (· < e.1.1)).card - 1
    have hmul := congrArg ((-1 : MvPolynomial (StrictUpperIdx h) R) ^ d * ·) hp.symm
    rw [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul] at hmul
    exact genericPrincipalSubPfaffian_ne_zero (R := R) (S.erasePair hi hj e.2.ne) hmul
  omega

private theorem eval_symplecticBlockDiag_genericPfaffian {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial.eval (strictUpperOfMatrix (symplecticBlockDiag m R))
        (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ) = 1 := by
  rw [eval_genericPrincipalSubPfaffian_strictUpperOfMatrix, principalSubPfaffian_univ,
    ← blockDiagSkew2_ones_eq_symplecticBlockDiag, pfaffian_blockDiagSkew2]
  simp

private theorem degreeOf_eq_zero_touching_of_factor {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} {g h : MvPolynomial (StrictUpperIdx (2 * m)) R}
    (hgh : genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ = g * h)
    (e : StrictUpperIdx (2 * m)) (hh0 : h.degreeOf e = 0)
    (e' : StrictUpperIdx (2 * m))
    (htouch : e'.1.1 = e.1.1 ∨ e'.1.2 = e.1.1 ∨ e'.1.1 = e.1.2 ∨ e'.1.2 = e.1.2) :
    h.degreeOf e' = 0 := by
  have hnot_vars : e ∉ h.vars := by
    rwa [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]
  have hph : MvPolynomial.pderiv e h = 0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot_vars
  let S := EvenFinset.univ.erasePair (EvenFinset.mem_univ e.1.1)
    (EvenFinset.mem_univ e.1.2) e.2.ne
  let d := ((EvenFinset.univ (m := m)).1.filter (· < e.1.2)).card -
    ((EvenFinset.univ (m := m)).1.filter (· < e.1.1)).card - 1
  have hp_pf : MvPolynomial.pderiv e (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ) =
      (-1 : MvPolynomial (StrictUpperIdx (2 * m)) R) ^ d *
        genericPrincipalSubPfaffian R (2 * m) S :=
    pderiv_genericPrincipalSubPfaffian_of_mem EvenFinset.univ e.2
      (EvenFinset.mem_univ e.1.1) (EvenFinset.mem_univ e.1.2)
  have hmul : genericPrincipalSubPfaffian R (2 * m) S =
      ((-1 : MvPolynomial (StrictUpperIdx (2 * m)) R) ^ d * MvPolynomial.pderiv e g) * h := by
    have hp := congrArg (MvPolynomial.pderiv e) hgh
    rw [hp_pf, MvPolynomial.pderiv_mul, hph, mul_zero, add_zero] at hp
    have hp' := congrArg ((-1 : MvPolynomial (StrictUpperIdx (2 * m)) R) ^ d * ·) hp
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      ← mul_assoc] at hp'
    exact hp'
  have hQ_ne : genericPrincipalSubPfaffian R (2 * m) S ≠ 0 :=
    genericPrincipalSubPfaffian_ne_zero S
  have hleft_ne :
      (-1 : MvPolynomial (StrictUpperIdx (2 * m)) R) ^ d * MvPolynomial.pderiv e g ≠ 0 :=
    left_ne_zero_of_mul (hmul ▸ hQ_ne)
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hmul ▸ hQ_ne)
  have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := e') hleft_ne hh_ne
  rw [← hmul] at hdeg_mul
  have hnot_mem : e'.1.1 ∉ S.1 ∨ e'.1.2 ∉ S.1 := by
    rcases htouch with h1 | h2 | h3 | h4
    · exact Or.inl (by simp [S, h1])
    · exact Or.inr (by simp [S, h2])
    · exact Or.inl (by simp [S, h3])
    · exact Or.inr (by simp [S, h4])
  have hQ_deg : (genericPrincipalSubPfaffian R (2 * m) S).degreeOf e' = 0 :=
    degreeOf_genericPrincipalSubPfaffian_of_notMem S e' hnot_mem
  omega

private theorem false_of_factor_genericPfaffian_univ {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : 1 ≤ m) {g h : MvPolynomial (StrictUpperIdx (2 * m)) R}
    (hgh : genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ = g * h)
    (hg_ne : g ≠ 0) (hh_ne : h ≠ 0) (hh_vars : h.vars.Nonempty)
    (hh0 : h.degreeOf ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩ = 0) :
    False := by
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let i1 : Fin (2 * m) := ⟨1, by omega⟩
  let e₀ : StrictUpperIdx (2 * m) := ⟨(i0, i1), by simp [Fin.lt_def, i0, i1]⟩
  obtain ⟨e₁, he₁⟩ := hh_vars
  have he₁_deg_ne : h.degreeOf e₁ ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp he₁
  have hnot_touch :
      ¬ (e₁.1.1 = i0 ∨ e₁.1.2 = i0 ∨ e₁.1.1 = i1 ∨ e₁.1.2 = i1) :=
    fun ht ↦ he₁_deg_ne (degreeOf_eq_zero_touching_of_factor hgh e₀ hh0 e₁ ht)
  push Not at hnot_touch
  have hpf_e₁ : (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ).degreeOf e₁ = 1 :=
    degreeOf_genericPrincipalSubPfaffian_of_mem EvenFinset.univ e₁
      (EvenFinset.mem_univ _) (EvenFinset.mem_univ _)
  have hgh_e₁ := MvPolynomial.degreeOf_mul_eq (n := e₁) hg_ne hh_ne
  rw [← hgh, hpf_e₁] at hgh_e₁
  have hg_e₁ : g.degreeOf e₁ = 0 := by omega
  have hi0_lt : i0 < e₁.1.1 := by
    rw [Fin.lt_def]
    have hne0 : (e₁.1.1 : ℕ) ≠ 0 := fun h0 ↦ hnot_touch.1 (Fin.ext h0)
    change 0 < (e₁.1.1 : ℕ)
    omega
  let e₂ : StrictUpperIdx (2 * m) := ⟨(i0, e₁.1.1), hi0_lt⟩
  have hg_e₂ : g.degreeOf e₂ = 0 :=
    degreeOf_eq_zero_touching_of_factor (mul_comm g h ▸ hgh) e₁ hg_e₁ e₂ (Or.inr (Or.inl rfl))
  have hh_e₂ : h.degreeOf e₂ = 0 :=
    degreeOf_eq_zero_touching_of_factor hgh e₀ hh0 e₂ (Or.inl rfl)
  have hpf_e₂ : (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ).degreeOf e₂ = 1 :=
    degreeOf_genericPrincipalSubPfaffian_of_mem EvenFinset.univ e₂
      (EvenFinset.mem_univ _) (EvenFinset.mem_univ _)
  have hgh_e₂ := MvPolynomial.degreeOf_mul_eq (n := e₂) hg_ne hh_ne
  rw [← hgh, hpf_e₂, hg_e₂, hh_e₂] at hgh_e₂
  omega

/-- **Irreducibility of the generic even-size Pfaffian**: over any integral domain `R`,
`genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ` is irreducible in
`MvPolynomial (StrictUpperIdx (2 * m)) R` for every `m ≥ 1`. -/
theorem irreducible_genericPrincipalSubPfaffian_univ {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : 1 ≤ m) :
    Irreducible (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ) := by
  have hnot_unit : ¬ IsUnit (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ) := by
    intro hu
    have heval :
        MvPolynomial.eval (0 : StrictUpperIdx (2 * m) → R)
          (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ) = 0 := by
      rw [eval_genericPrincipalSubPfaffian]
      have h0 : ofStrictUpper (0 : StrictUpperIdx (2 * m) → R) =
          (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) R) := by
        ext i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp
        · simp
        · simp
      have hne_empty : (EvenFinset.univ (m := m)) ≠ EvenFinset.empty := by
        intro hemp
        have hmem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ (EvenFinset.empty (h := 2 * m)).1 := by
          rw [← hemp]
          exact EvenFinset.mem_univ _
        simp at hmem
      rw [h0, principalSubPfaffian_zero, ite_eq_right hne_empty]
    exact not_isUnit_zero (heval ▸ hu.map (MvPolynomial.eval 0))
  refine ⟨hnot_unit, fun g h hgh ↦ ?_⟩
  let u₀ := strictUpperOfMatrix (symplecticBlockDiag m R)
  have heval1 : MvPolynomial.eval u₀ g * MvPolynomial.eval u₀ h = 1 := by
    rw [← map_mul, ← hgh, eval_symplecticBlockDiag_genericPfaffian]
  have hpf_ne : genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ ≠ 0 :=
    genericPrincipalSubPfaffian_ne_zero EvenFinset.univ
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hpf_ne)
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hpf_ne)
  by_cases hg_vars : g.vars.Nonempty
  · by_cases hh_vars : h.vars.Nonempty
    · let e₀ : StrictUpperIdx (2 * m) :=
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
      have hpf_e₀ : (genericPrincipalSubPfaffian R (2 * m) EvenFinset.univ).degreeOf e₀ = 1 :=
        degreeOf_genericPrincipalSubPfaffian_of_mem EvenFinset.univ e₀
          (EvenFinset.mem_univ _) (EvenFinset.mem_univ _)
      have hgh_e₀ := MvPolynomial.degreeOf_mul_eq (n := e₀) hg_ne hh_ne
      rw [← hgh] at hgh_e₀
      have hsum : g.degreeOf e₀ + h.degreeOf e₀ = 1 := hgh_e₀.symm.trans hpf_e₀
      have hcases : h.degreeOf e₀ = 0 ∨ g.degreeOf e₀ = 0 := by omega
      rcases hcases with hh0 | hg0
      · exact False.elim (false_of_factor_genericPfaffian_univ hm hgh hg_ne hh_ne hh_vars hh0)
      · exact False.elim (false_of_factor_genericPfaffian_univ hm (mul_comm g h ▸ hgh)
          hh_ne hg_ne hg_vars hg0)
    · right
      rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.vars_eq_empty_iff_eq_C] at hh_vars
      have hc : IsUnit (h.coeff 0) := by
        have hu : IsUnit (MvPolynomial.eval u₀ h) :=
          isUnit_iff_exists_inv.mpr ⟨MvPolynomial.eval u₀ g, (mul_comm _ _).trans heval1⟩
        rw [hh_vars, MvPolynomial.eval_C] at hu
        exact hu
      exact hh_vars ▸ hc.map MvPolynomial.C
  · left
    rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.vars_eq_empty_iff_eq_C] at hg_vars
    have hc : IsUnit (g.coeff 0) := by
      have hu : IsUnit (MvPolynomial.eval u₀ g) :=
        isUnit_iff_exists_inv.mpr ⟨MvPolynomial.eval u₀ h, heval1⟩
      rw [hg_vars, MvPolynomial.eval_C] at hu
      exact hu
    exact hg_vars ▸ hc.map MvPolynomial.C

/-! ### Boundary, Non-Domain, and Low-Dimensional Witnesses -/

/-- For `m = 0`, the generic `0 × 0` Pfaffian equals `1`, which is a unit and therefore not
irreducible (`1 ≤ m` cannot be dropped). -/
theorem not_irreducible_genericPrincipalSubPfaffian_zero {R : Type*} [CommRing R] :
    ¬ Irreducible (genericPrincipalSubPfaffian R (2 * 0) EvenFinset.univ) := by
  have huniv : (EvenFinset.univ (m := 0)) = EvenFinset.empty :=
    Subtype.ext (Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x)
  rw [huniv, genericPrincipalSubPfaffian_empty]
  exact fun h ↦ h.not_isUnit isUnit_one

/-- Over `ZMod 6` (not an integral domain) for `m = 1`, the generic `2 × 2` Pfaffian `X` factors
as `(2 * X + 3) * (3 * X + 2)` into non-units, showing `[IsDomain R]` cannot be dropped. -/
theorem not_irreducible_genericPrincipalSubPfaffian_zmod_six :
    ¬ Irreducible (genericPrincipalSubPfaffian (ZMod 6) (2 * 1) EvenFinset.univ) := by
  let e₀ : StrictUpperIdx (2 * 1) := ⟨(0, 1), by decide⟩
  have huniv :
      (EvenFinset.univ (m := 1)) = EvenFinset.pair (show (0 : Fin (2 * 1)) < 1 by decide) := by
    apply Subtype.ext
    ext x
    fin_cases x <;> simp
  rw [huniv, genericPrincipalSubPfaffian_pair]
  intro hirr
  let a : MvPolynomial (StrictUpperIdx (2 * 1)) (ZMod 6) := 2 * MvPolynomial.X e₀ + 3
  let b : MvPolynomial (StrictUpperIdx (2 * 1)) (ZMod 6) := 3 * MvPolynomial.X e₀ + 2
  have hfact : MvPolynomial.X e₀ = a * b := by
    have h6 : (6 : MvPolynomial (StrictUpperIdx (2 * 1)) (ZMod 6)) = 0 := by
      rw [← map_ofNat MvPolynomial.C 6]
      simp [show (6 : ZMod 6) = 0 by decide]
    have h13 : (13 : MvPolynomial (StrictUpperIdx (2 * 1)) (ZMod 6)) = 1 := by
      rw [← map_ofNat MvPolynomial.C 13]
      simp [show (13 : ZMod 6) = 1 by decide]
    calc MvPolynomial.X e₀
        = 0 * MvPolynomial.X e₀ ^ 2 + 1 * MvPolynomial.X e₀ + 0 := by ring
      _ = 6 * MvPolynomial.X e₀ ^ 2 + 13 * MvPolynomial.X e₀ + 6 := by rw [h6, h13]
      _ = a * b := by dsimp [a, b]; ring
  rcases hirr.isUnit_or_isUnit hfact with ha | hb
  · have ha0 : IsUnit (3 : ZMod 6) := by
      have h := ha.map (MvPolynomial.eval 0)
      have heva : MvPolynomial.eval 0 a = (3 : ZMod 6) := by
        dsimp [a]
        rw [map_add, map_mul, MvPolynomial.eval_X, map_ofNat, map_ofNat, Pi.zero_apply, mul_zero,
          zero_add]
      exact heva ▸ h
    exact (show ¬ IsUnit (3 : ZMod 6) by decide) ha0
  · have hb0 : IsUnit (2 : ZMod 6) := by
      have h := hb.map (MvPolynomial.eval 0)
      have hevb : MvPolynomial.eval 0 b = (2 : ZMod 6) := by
        dsimp [b]
        rw [map_add, map_mul, MvPolynomial.eval_X, map_ofNat, map_ofNat, Pi.zero_apply, mul_zero,
          zero_add]
      exact hevb ▸ h
    exact (show ¬ IsUnit (2 : ZMod 6) by decide) hb0

/-- Concrete `2 × 2` (`m = 1`) witness: over any integral domain `R`, the generic `2 × 2` Pfaffian
is irreducible. -/
theorem irreducible_genericPrincipalSubPfaffian_fin_two {R : Type*} [CommRing R] [IsDomain R] :
    Irreducible (genericPrincipalSubPfaffian R (2 * 1) EvenFinset.univ) :=
  irreducible_genericPrincipalSubPfaffian_univ (by omega)

/-- Concrete `4 × 4` (`m = 2`) witness: over any integral domain `R`, the generic `4 × 4` Pfaffian
is irreducible. -/
theorem irreducible_genericPrincipalSubPfaffian_fin_four {R : Type*} [CommRing R] [IsDomain R] :
    Irreducible (genericPrincipalSubPfaffian R (2 * 2) EvenFinset.univ) :=
  irreducible_genericPrincipalSubPfaffian_univ (by omega)

end GenericPfaffianIrreducibility

end Papers.arxiv_2603_21021
