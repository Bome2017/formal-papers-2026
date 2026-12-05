module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bhat, Enrico Carlini,
   Shreedevi K. Masuti, Ronnie Sebastian, "Waring rank of certain complete intersection forms",
   arXiv:2610.18346 (v1), https://arxiv.org/abs/2610.18346. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18346.CompleteIntersectionRank

import PaperLib.RingTheory.Regular.Permutability
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Apolar Annihilators and Waring Rank of Binary Binomial Forms

Section 4.1 of Bhat–Carlini–Masuti–Sebastian (`arXiv:2610.18346v1`): apolar annihilators and exact
Waring ranks of binary binomials $x_0^{a_0} x_1^{a_1} (x_0^{b_0} - x_1^{b_0})$ over fields of
characteristic zero.

## Main declarations

* `Papers.«arxiv-2610.18346».binaryBinomial`, `Papers.«arxiv-2610.18346».shibataV`,
  `Papers.«arxiv-2610.18346».shibataW`,
  `Papers.«arxiv-2610.18346».not_mem_apolarAnnihilator_unrescaled_shibataM_witness`,
  `Papers.«arxiv-2610.18346».shibataM`, `Papers.«arxiv-2610.18346».shibataP`,
  `Papers.«arxiv-2610.18346».shibataQ`, `Papers.«arxiv-2610.18346».squarefree_shibataM_iff`,
  `Papers.«arxiv-2610.18346».squarefree_shibataP`,
  `Papers.«arxiv-2610.18346».squarefree_shibataQ_iff`,
  `Papers.«arxiv-2610.18346».apolarAnnihilator_binaryBinomial`,
  `Papers.«arxiv-2610.18346».waringRank_binaryBinomial`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Section 4
  (`\label{sec:Rank of binomials}`):
  * `\label{Thm:Shibata}` (lines 379–395): `binaryBinomial`, `shibataV`, `shibataW`, `shibataM`,
    `shibataP`, `shibataQ`, `squarefree_shibataM_iff`, `squarefree_shibataP`,
    `squarefree_shibataQ_iff`, `apolarAnnihilator_binaryBinomial`.
  * `\label{Thm:Binary}` (lines 408–423): `waringRank_binaryBinomial`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open MvPolynomial Finset RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Binary differential calculus and Artinian complete-intersection annihilators -/

section BinaryCalculus

private noncomputable def exp2 (p q : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q

@[simp] private lemma exp2_zero (p q : ℕ) : exp2 p q 0 = p := by simp [exp2]
@[simp] private lemma exp2_one (p q : ℕ) : exp2 p q 1 = q := by simp [exp2]

private lemma exp2_sub (r s p q : ℕ) : exp2 r s - exp2 p q = exp2 (r - p) (s - q) :=
  Finsupp.ext fun j ↦ by fin_cases j <;> simp [exp2]

private lemma monomial_exp2 {R : Type*} [CommSemiring R] (p q : ℕ) (c : R) :
    monomial (exp2 p q) c = C c * X 0 ^ p * X 1 ^ q := by
  rw [exp2, ← monomial_zero', X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, zero_add, mul_one, mul_one]

private lemma multiFactorial_exp2 (p q : ℕ) :
    multiFactorial (exp2 p q) = p.factorial * q.factorial := by
  have hdisj : Disjoint (Finsupp.single (0 : Fin 2) p).support (Finsupp.single 1 q).support := by
    rw [Finset.disjoint_left]; intro i hi0 hi1
    have h0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hi0)
    have h1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hi1)
    omega
  rw [exp2, multiFactorial_def, Finsupp.prod_add_index_of_disjoint hdisj]
  simp [← multiFactorial_def]

private lemma diffOp_X0_pow_mul_X1_pow {K : Type*} [Field K] (p q r s : ℕ) :
    diffOp (X 0 ^ p * X 1 ^ q : MvPolynomial (Fin 2) K) (X 0 ^ r * X 1 ^ s) =
      if p ≤ r ∧ q ≤ s then
        C (((r.descFactorial p * s.descFactorial q : ℕ) : K)) * X 0 ^ (r - p) * X 1 ^ (s - q)
      else 0 := by
  have hL : (X 0 ^ p * X 1 ^ q : MvPolynomial (Fin 2) K) = monomial (exp2 p q) 1 := by
    rw [monomial_exp2, map_one, one_mul]
  have hR : (X 0 ^ r * X 1 ^ s : MvPolynomial (Fin 2) K) = monomial (exp2 r s) 1 := by
    rw [monomial_exp2, map_one, one_mul]
  rw [hL, hR, diffOp_monomial, one_smul, LinearMap.smul_apply, hasseDeriv_monomial,
    smul_monomial, nsmul_eq_mul, mul_one, multiFactorial_exp2, exp2_sub, monomial_exp2]
  have hprod : ((exp2 p q).prod fun j k ↦ (exp2 r s j).choose k) = r.choose p * s.choose q := by
    have hsub : (exp2 p q).support ⊆ ({0, 1} : Finset (Fin 2)) :=
      fun i _ ↦ by fin_cases i <;> simp
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ ↦ Nat.choose_zero_right _)]
    simp [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  rw [hprod]
  split_ifs with hpq
  · congr 1
    have h1 : p.factorial * r.choose p = r.descFactorial p := by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial r p)]
    have h2 : q.factorial * s.choose q = s.descFactorial q := by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial s q)]
    congr 1; congr 1; rw [← Nat.cast_mul]
    exact congrArg (Nat.cast : ℕ → K)
      (show p.factorial * q.factorial * (r.choose p * s.choose q) =
        r.descFactorial p * s.descFactorial q by
          calc p.factorial * q.factorial * (r.choose p * s.choose q)
              = (p.factorial * r.choose p) * (q.factorial * s.choose q) := by ring
            _ = r.descFactorial p * s.descFactorial q := by rw [h1, h2])
  · rw [not_and_or] at hpq
    rcases hpq with hpr | hqs
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hpr)]; simp
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hqs)]; simp

private lemma diffOp_C_mul_X0_pow_mul_X1_pow {K : Type*} [Field K] (c : K) (p q r s : ℕ) :
    diffOp (C c * X 0 ^ p * X 1 ^ q : MvPolynomial (Fin 2) K) (X 0 ^ r * X 1 ^ s) =
      if p ≤ r ∧ q ≤ s then
        C (c * ((r.descFactorial p * s.descFactorial q : ℕ) : K)) *
          X 0 ^ (r - p) * X 1 ^ (s - q)
      else 0 := by
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_X0_pow_mul_X1_pow]
  split_ifs <;> simp [smul_eq_C_mul, mul_assoc]

private lemma prime_X_mvPoly {K : Type*} [Field K] {σ : Type*} (i : σ) :
    Prime (X i : MvPolynomial σ K) := by
  classical
  rw [← Ideal.span_singleton_prime (X_ne_zero i)]
  have hker : Ideal.span ({X i} : Set (MvPolynomial σ K)) =
      RingHom.ker (aeval fun j : σ ↦ if hji : j = i then (0 : MvPolynomial {j // j ≠ i} K)
        else X ⟨j, hji⟩) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) fun p hp ↦ ?_
    · rintro _ rfl; simp
    · rw [RingHom.mem_ker] at hp
      have hsub : ∀ q : MvPolynomial σ K,
          q - aeval (fun j : σ ↦ if j = i then (0 : MvPolynomial σ K) else X j) q ∈
            Ideal.span ({X i} : Set (MvPolynomial σ K)) := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, show q₁ + q₂ - (aeval _ q₁ + aeval _ q₂) =
            (q₁ - aeval _ q₁) + (q₂ - aeval _ q₂) by ring]
          exact Ideal.add_mem _ ih₁ ih₂
        | mul_X q j ih =>
          rw [map_mul, aeval_X]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, mul_zero, sub_zero]
            exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
          · simp only [hji, ↓reduceIte, ← sub_mul]
            exact Ideal.mul_mem_right _ _ ih
      have haev0 : aeval (fun j : σ ↦ if j = i then (0 : MvPolynomial σ K) else X j) p = 0 := by
        let φ : MvPolynomial {j // j ≠ i} K →ₐ[K] MvPolynomial σ K := rename Subtype.val
        have hcomp : aeval (fun j : σ ↦ if j = i then (0 : MvPolynomial σ K) else X j) =
            φ.comp (aeval fun j : σ ↦ if hji : j = i then 0 else X ⟨j, hji⟩) := by
          ext j; simp only [AlgHom.comp_apply, aeval_X]; split_ifs <;> simp [φ]
        rw [hcomp, AlgHom.comp_apply, hp, map_zero]
      have hp_sub := hsub p
      rwa [haev0, sub_zero] at hp_sub
  rw [hker]
  exact RingHom.ker_isPrime _

private lemma squarefree_binomial_X0_X1 {K : Type*} [Field K] [CharZero K]
    {c₀ c₁ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Squarefree (C c₀ * X 0 ^ N - C c₁ * X 1 ^ N : MvPolynomial (Fin 2) K) := by
  let H : MvPolynomial (Fin 2) K := C c₀ * X 0 ^ N - C c₁ * X 1 ^ N
  have hH_hom : H.IsHomogeneous N :=
    ((isHomogeneous_X_pow 0 N).C_mul c₀).sub ((isHomogeneous_X_pow 1 N).C_mul c₁)
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have := congrArg (eval ![1, 0]) h0; simp [H, hc₀, zero_pow (by omega : N ≠ 0)] at this
  by_contra hnsq
  obtain ⟨dh, h, g, hh, hdh, hH_eq⟩ :=
    (not_squarefree_iff_exists_isHomogeneous_sq_mul hH_hom).mp hnsq
  have hh_ne : h ≠ 0 := by rintro rfl; simp [hH_eq] at hH_ne
  have hh_nu : ¬ IsUnit h := fun hu ↦ by
    obtain ⟨v, hv⟩ : h ∣ 1 := hu.dvd
    have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv
    have hdeg := totalDegree_mul_of_isDomain hh_ne hv_ne
    rw [← hv, totalDegree_one, hh.totalDegree hh_ne] at hdeg
    omega
  have hp0 : pderiv 0 H = C (c₀ * (N : K)) * X 0 ^ (N - 1) := by simp [H]; ring
  have hdiv0 : pderiv 0 H = h * (2 * pderiv 0 h * g + h * pderiv 0 g) := by
    rw [hH_eq, pderiv_mul, pderiv_pow]; ring
  have hc0N : IsUnit (C (c₀ * (N : K)) : MvPolynomial (Fin 2) K) :=
    (IsUnit.mk0 _ (mul_ne_zero hc₀ (Nat.cast_ne_zero.mpr (by omega : N ≠ 0)))).map C
  have h_dvd_pow : h ∣ (X 0 : MvPolynomial (Fin 2) K) ^ (N - 1) :=
    hc0N.dvd_mul_left.mp ⟨_, hp0.symm.trans hdiv0⟩
  obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hh_nu hh_ne
  have hr_X0 : r ∣ (X 0 : MvPolynomial (Fin 2) K) :=
    hr_irr.prime.dvd_of_dvd_pow (dvd_trans hr_dvd h_dvd_pow)
  have hX0_dvd_h : (X 0 : MvPolynomial (Fin 2) K) ∣ h := by
    rcases (prime_X_mvPoly 0).irreducible.dvd_iff.mp hr_X0 with hru | hass
    · exact absurd hru hr_irr.not_isUnit
    · exact dvd_trans hass.dvd hr_dvd
  obtain ⟨w, hw⟩ := dvd_trans hX0_dvd_h
    (hH_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self h (by decide : 2 ≠ 0)) g : h ∣ H)
  have hevH := congrArg (eval ![0, 1]) hw
  simp only [H, map_sub, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_pow (by omega : N ≠ 0), mul_zero, zero_sub, one_pow, mul_one] at hevH
  rw [zero_mul] at hevH; exact hc₁ (neg_eq_zero.mp hevH)

private lemma exists_X0_mul_of_X1_mul_eq_X0_mul {R : Type*} [CommRing R]
    {a b : MvPolynomial (Fin 2) R} (h : X 1 * a = X 0 * b) :
    ∃ c : MvPolynomial (Fin 2) R, a = X 0 * c := by
  classical
  have ha0 : ∀ e ∈ a.support, 1 ≤ e 0 := fun e he ↦ by
    by_contra h0
    have he0 : e 0 = 0 := by omega
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (e + Finsupp.single 1 1)) h
    rw [mul_comm (X 1), coeff_mul_X, coeff_mul] at hcoeff
    have hrhs : (∑ uv ∈ Finset.antidiagonal (e + Finsupp.single 1 1),
        (X 0 : MvPolynomial (Fin 2) R).coeff uv.1 * b.coeff uv.2) = 0 := by
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases huv1 : uv.1 = Finsupp.single 0 1
      · exfalso
        have hsum0 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) huv
        simp only [Finsupp.add_apply, huv1, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hsum0
        omega
      · simp [X, coeff_monomial, Ne.symm huv1]
    rw [hrhs] at hcoeff
    exact (mem_support_iff.mp he) hcoeff
  refine ⟨∑ e ∈ a.support, monomial (e - Finsupp.single 0 1) (a.coeff e), ?_⟩
  conv_lhs => rw [a.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : Finsupp.single (0 : Fin 2) 1 ≤ e := Finsupp.single_le_iff.mpr (ha0 e he)
  rw [X, mul_comm, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]

private lemma exists_X0_mul_of_not_exists_X0_mul {R : Type*} [CommRing R] [NoZeroDivisors R]
    {a g r : MvPolynomial (Fin 2) R} (h : a * g = X 0 * r) (hg : ¬ ∃ u, g = X 0 * u) :
    ∃ c : MvPolynomial (Fin 2) R, a = X 0 * c := by
  classical
  have hg_ex : ∃ e ∈ g.support, e 0 = 0 := by
    by_contra! hall
    apply hg
    refine ⟨∑ e ∈ g.support, monomial (e - Finsupp.single 0 1) (g.coeff e), ?_⟩
    conv_lhs => rw [g.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hle : Finsupp.single (0 : Fin 2) 1 ≤ e :=
      Finsupp.single_le_iff.mpr (by have := hall e he; omega)
    rw [X, mul_comm, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  let g0Support : Finset (Fin 2 →₀ ℕ) := g.support.filter fun e ↦ e 0 = 0
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image g0Support (fun e ↦ e 1)
    (let ⟨e, he, h0⟩ := hg_ex; ⟨e, Finset.mem_filter.mpr ⟨he, h0⟩⟩)
  have he₀_supp : e₀ ∈ g.support := (Finset.mem_filter.mp he₀_mem).1
  have he₀_zero : e₀ 0 = 0 := (Finset.mem_filter.mp he₀_mem).2
  have ha0 : ∀ e ∈ a.support, 1 ≤ e 0 := by
    by_contra! hall
    let a0Support : Finset (Fin 2 →₀ ℕ) := a.support.filter fun e ↦ e 0 = 0
    obtain ⟨ea, hea_mem, hea_min⟩ := Finset.exists_min_image a0Support (fun e ↦ e 1)
      (let ⟨e, he, h0⟩ := hall; ⟨e, Finset.mem_filter.mpr ⟨he, by omega⟩⟩)
    have hea_supp : ea ∈ a.support := (Finset.mem_filter.mp hea_mem).1
    have hea_zero : ea 0 = 0 := (Finset.mem_filter.mp hea_mem).2
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (ea + e₀)) h
    rw [coeff_mul] at hcoeff
    rw [Finset.sum_eq_single (ea, e₀)] at hcoeff
    · have hrhs : (X 0 * r).coeff (ea + e₀) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases huv1 : uv.1 = Finsupp.single 0 1
        · exfalso; have h0 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) huv
          simp only [Finsupp.add_apply, huv1, Finsupp.single_eq_same, hea_zero, he₀_zero] at h0
          omega
        · simp [X, coeff_monomial, Ne.symm huv1]
      rw [hrhs] at hcoeff
      exact mul_ne_zero (mem_support_iff.mp hea_supp) (mem_support_iff.mp he₀_supp) hcoeff
    · intro uv huv huv_ne
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu0 : a.coeff uv.1 = 0
      · rw [hu0, zero_mul]
      · by_cases hv0 : g.coeff uv.2 = 0
        · rw [hv0, mul_zero]
        · exfalso
          have hsum0 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) huv
          simp only [Finsupp.add_apply, hea_zero, he₀_zero, add_zero] at hsum0
          have hu_zero : uv.1 0 = 0 := by omega
          have hv_zero : uv.2 0 = 0 := by omega
          have hu_le := hea_min uv.1 (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hu0, hu_zero⟩)
          have hv_le := he₀_min uv.2 (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hv0, hv_zero⟩)
          have hsum1 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) huv
          simp only [Finsupp.add_apply] at hsum1
          apply huv_ne; ext j
          · fin_cases j <;> simp [hu_zero, hea_zero, show uv.1 1 = ea 1 by omega]
          · fin_cases j <;> simp [hv_zero, he₀_zero, show uv.2 1 = e₀ 1 by omega]
    · intro hnot; simp at hnot
  refine ⟨∑ e ∈ a.support, monomial (e - Finsupp.single 0 1) (a.coeff e), ?_⟩
  conv_lhs => rw [a.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : Finsupp.single (0 : Fin 2) 1 ≤ e := Finsupp.single_le_iff.mpr (ha0 e he)
  rw [X, mul_comm, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]

private lemma homogeneousComponent_mul_of_right_isHomogeneous {R : Type*} [CommRing R]
    {σ : Type*} {u g : MvPolynomial σ R} {d : ℕ} (hg : g.IsHomogeneous d) (m : ℕ) :
    homogeneousComponent m (u * g) =
      if d ≤ m then homogeneousComponent (m - d) u * g else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent u, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.range (u.totalDegree + 1),
      homogeneousComponent m (homogeneousComponent k u * g) =
        if k + d = m then homogeneousComponent k u * g else 0 := fun k _ ↦ by
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous k u).mul hg)]
    split_ifs with h1 h2 <;> first | rfl | omega
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hdm
  · by_cases hlt : m - d < u.totalDegree + 1
    · rw [Finset.sum_eq_single (m - d)]
      · rw [ite_eq_left (Nat.sub_add_cancel hdm)]
      · intro k _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have h0 : homogeneousComponent (m - d) u = 0 :=
        homogeneousComponent_eq_zero (m - d) u (by omega)
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [ite_eq_right (by omega)]
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

private lemma isSocle_zero_of_lt_fin2 {K : Type*} [Field K]
    {g₀ g₁ : MvPolynomial (Fin 2) K} {d₀ d₁ : ℕ}
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hreg : IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁])
    {p : MvPolynomial (Fin 2) K} {m : ℕ} (hp : p.IsHomogeneous m)
    (hm : m + 2 < d₀ + d₁)
    (h0 : X 0 * p ∈ Ideal.ofList [g₀, g₁])
    (h1 : X 1 * p ∈ Ideal.ofList [g₀, g₁]) :
    p ∈ Ideal.ofList [g₀, g₁] := by
  let I := Ideal.ofList [g₀, g₁]
  have hofFn : List.ofFn ![g₀, g₁] = [g₀, g₁] := by simp [List.ofFn_succ]
  have hpos := pos_deg_of_isRegular_mvPolynomial (hofFn ▸ hreg) (a := ![d₀, d₁]) fun i ↦ by
    fin_cases i
    · simpa using hg₀
    · simpa using hg₁
  have hg₀_ne : g₀ ≠ 0 := (hpos 0).1
  have hw_g₁ : IsSMulRegular (MvPolynomial (Fin 2) K ⧸ Ideal.span {g₀}) g₁ := by
    have hw := hreg.toIsWeaklyRegular.regular_mod_prev 1 (by simp)
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hw ⊢
    simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
      List.getElem_cons_zero] at hw
    have hI0 : Ideal.ofList [g₀] • (⊤ : Ideal (MvPolynomial (Fin 2) K)) = Ideal.span {g₀} := by
      simp [Ideal.ofList]
    simpa only [hI0] using hw
  have hmem_elim : ∀ {q : MvPolynomial (Fin 2) K}, q ∈ I →
      ∃ u₀ u₁ : MvPolynomial (Fin 2) K, q = u₀ * g₀ + u₁ * g₁ := by
    intro q hq
    have hsp : I = Ideal.span {g₀} ⊔ Ideal.span {g₁} := by simp [I, Ideal.ofList]
    rw [hsp] at hq
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hq
    obtain ⟨u₀, rfl⟩ := Ideal.mem_span_singleton.mp hx₀
    obtain ⟨u₁, rfl⟩ := Ideal.mem_span_singleton.mp hx₁
    exact ⟨u₀, u₁, by ring⟩
  obtain ⟨u₀, u₁, hu⟩ := hmem_elim h0
  obtain ⟨v₀, v₁, hv⟩ := hmem_elim h1
  have hp0_hom : (X 0 * p).IsHomogeneous (m + 1) := by
    simpa [add_comm] using (isHomogeneous_X K 0).mul hp
  have hp1_hom : (X 1 * p).IsHomogeneous (m + 1) := by
    simpa [add_comm] using (isHomogeneous_X K 1).mul hp
  set a₀ := if d₀ ≤ m + 1 then homogeneousComponent (m + 1 - d₀) u₀ else 0
  set a₁ := if d₁ ≤ m + 1 then homogeneousComponent (m + 1 - d₁) u₁ else 0
  set b₀ := if d₀ ≤ m + 1 then homogeneousComponent (m + 1 - d₀) v₀ else 0
  set b₁ := if d₁ ≤ m + 1 then homogeneousComponent (m + 1 - d₁) v₁ else 0
  have ha₁_hom : d₁ ≤ m + 1 → a₁.IsHomogeneous (m + 1 - d₁) := fun h ↦ by
    simp only [a₁, h, ↓reduceIte]; exact homogeneousComponent_isHomogeneous _ _
  have hb₁_hom : d₁ ≤ m + 1 → b₁.IsHomogeneous (m + 1 - d₁) := fun h ↦ by
    simp only [b₁, h, ↓reduceIte]; exact homogeneousComponent_isHomogeneous _ _
  have hX0p : X 0 * p = a₀ * g₀ + a₁ * g₁ := by
    have hcomp := congrArg (homogeneousComponent (m + 1)) hu
    rw [homogeneousComponent_eq_self hp0_hom, map_add,
      homogeneousComponent_mul_of_right_isHomogeneous hg₀,
      homogeneousComponent_mul_of_right_isHomogeneous hg₁] at hcomp
    dsimp only [a₀, a₁]; split_ifs at hcomp ⊢ <;> simpa using hcomp
  have hX1p : X 1 * p = b₀ * g₀ + b₁ * g₁ := by
    have hcomp := congrArg (homogeneousComponent (m + 1)) hv
    rw [homogeneousComponent_eq_self hp1_hom, map_add,
      homogeneousComponent_mul_of_right_isHomogeneous hg₀,
      homogeneousComponent_mul_of_right_isHomogeneous hg₁] at hcomp
    dsimp only [b₀, b₁]; split_ifs at hcomp ⊢ <;> simpa using hcomp
  have hsyz : (X 1 * a₁ - X 0 * b₁) * g₁ = -(X 1 * a₀ - X 0 * b₀) * g₀ := by
    calc (X 1 * a₁ - X 0 * b₁) * g₁
        = X 1 * (a₀ * g₀ + a₁ * g₁) - X 0 * (b₀ * g₀ + b₁ * g₁) -
            (X 1 * a₀ - X 0 * b₀) * g₀ := by ring
      _ = X 1 * (X 0 * p) - X 0 * (X 1 * p) - (X 1 * a₀ - X 0 * b₀) * g₀ := by
            rw [← hX0p, ← hX1p]
      _ = -(X 1 * a₀ - X 0 * b₀) * g₀ := by ring
  have hmem_g0 : X 1 * a₁ - X 0 * b₁ ∈ Ideal.span {g₀} := by
    refine (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.span {g₀}) g₁).mp hw_g₁ _ ?_
    rw [smul_eq_mul, mul_comm, hsyz]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g₀)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem_g0
  have hsyz1_zero : X 1 * a₁ - X 0 * b₁ = 0 := by
    by_cases hd1 : d₁ ≤ m + 1
    · have hhom1 : (X 1 * a₁ - X 0 * b₁).IsHomogeneous (m + 2 - d₁) := by
        have h1 := (isHomogeneous_X K 1).mul (ha₁_hom hd1)
        have h2 := (isHomogeneous_X K 0).mul (hb₁_hom hd1)
        rw [show 1 + (m + 1 - d₁) = m + 2 - d₁ by omega] at h1 h2
        exact h1.sub h2
      by_contra hne
      have hq_ne : q ≠ 0 := fun hq0 ↦ hne (by rw [hq, hq0, mul_zero])
      have hdeg := totalDegree_mul_of_isDomain hg₀_ne hq_ne
      rw [← hq, hhom1.totalDegree hne, hg₀.totalDegree hg₀_ne] at hdeg
      omega
    · simp [a₁, b₁, hd1]
  have hX1a1 : X 1 * a₁ = X 0 * b₁ := sub_eq_zero.mp hsyz1_zero
  obtain ⟨c₁, hc₁⟩ := exists_X0_mul_of_X1_mul_eq_X0_mul hX1a1
  have hb1_eq : b₁ = X 1 * c₁ :=
    mul_left_cancel₀ (X_ne_zero 0) (by rw [hc₁] at hX1a1; linear_combination hX1a1.symm)
  have hX0_sub : X 0 * (p - c₁ * g₁) = a₀ * g₀ := by rw [hc₁] at hX0p; linear_combination hX0p
  have hc₀ : ∃ c₀, a₀ = X 0 * c₀ := by
    by_cases hX0g0 : ∃ u₀', g₀ = X 0 * u₀'
    · obtain ⟨u₀', rfl⟩ := hX0g0
      have hu₀'_ne : u₀' ≠ 0 := right_ne_zero_of_mul hg₀_ne
      have hX1a0 : X 1 * a₀ = X 0 * b₀ := by
        have hstep1 : X 0 * (X 1 * (p - c₁ * g₁)) = X 0 * (b₀ * (X 0 * u₀')) := by
          rw [hb1_eq] at hX1p; linear_combination X 0 * hX1p
        have hstep2 := mul_left_cancel₀ (X_ne_zero 0) hstep1
        have h3 : X 0 * (X 1 * a₀ * u₀') = X 0 * (X 0 * b₀ * u₀') := by
          calc X 0 * (X 1 * a₀ * u₀')
              = X 1 * (a₀ * (X 0 * u₀')) := by ring
            _ = X 1 * (X 0 * (p - c₁ * g₁)) := by rw [← hX0_sub]
            _ = X 0 * (X 1 * (p - c₁ * g₁)) := by ring
            _ = X 0 * (b₀ * (X 0 * u₀')) := by rw [hstep2]
            _ = X 0 * (X 0 * b₀ * u₀') := by ring
        exact mul_right_cancel₀ hu₀'_ne (mul_left_cancel₀ (X_ne_zero 0) h3)
      exact exists_X0_mul_of_X1_mul_eq_X0_mul hX1a0
    · exact exists_X0_mul_of_not_exists_X0_mul hX0_sub.symm hX0g0
  obtain ⟨c₀, hc₀⟩ := hc₀
  have hp_eq : p = c₀ * g₀ + c₁ * g₁ :=
    mul_left_cancel₀ (X_ne_zero 0) (by rw [hc₀] at hX0_sub; linear_combination hX0_sub)
  have hsp : I = Ideal.span {g₀} ⊔ Ideal.span {g₁} := by simp [I, Ideal.ofList]
  dsimp only [I] at hsp
  rw [hsp, hp_eq]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨c₀, mul_comm _ _⟩)
    (Ideal.mem_span_singleton.mpr ⟨c₁, mul_comm _ _⟩)
private lemma exists_homog_mul_notMem_of_notMem_fin2 {K : Type*} [Field K]
    {g₀ g₁ : MvPolynomial (Fin 2) K} {d₀ d₁ : ℕ}
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hreg : IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁]) :
    ∀ (k m : ℕ) (p : MvPolynomial (Fin 2) K),
      p.IsHomogeneous m → m + k = d₀ + d₁ - 2 → p ∉ Ideal.ofList [g₀, g₁] →
      ∃ u : MvPolynomial (Fin 2) K, u.IsHomogeneous k ∧ u * p ∉ Ideal.ofList [g₀, g₁]
  | 0, m, p, _, _, hp => ⟨1, isHomogeneous_one (Fin 2) K, by simpa using hp⟩
  | k + 1, m, p, hp_hom, hmk, hp => by
    have hofFn : List.ofFn ![g₀, g₁] = [g₀, g₁] := by simp [List.ofFn_succ]
    have hpos := pos_deg_of_isRegular_mvPolynomial (hofFn ▸ hreg) (a := ![d₀, d₁]) fun i ↦ by
      fin_cases i
      · simpa using hg₀
      · simpa using hg₁
    have hd0 : 1 ≤ d₀ := (hpos 0).2
    have hd1 : 1 ≤ d₁ := (hpos 1).2
    have hlt : m + 2 < d₀ + d₁ := by omega
    have hnot_both : ¬ (X 0 * p ∈ Ideal.ofList [g₀, g₁] ∧ X 1 * p ∈ Ideal.ofList [g₀, g₁]) :=
      fun ⟨h0, h1⟩ ↦ hp (isSocle_zero_of_lt_fin2 hg₀ hg₁ hreg hp_hom hlt h0 h1)
    rw [not_and_or] at hnot_both
    rcases hnot_both with h0 | h1
    · obtain ⟨u, hu_hom, hu⟩ := exists_homog_mul_notMem_of_notMem_fin2 hg₀ hg₁ hreg k (m + 1)
        (X 0 * p) (by simpa [add_comm] using (isHomogeneous_X K 0).mul hp_hom) (by omega) h0
      exact ⟨u * X 0, by simpa using hu_hom.mul (isHomogeneous_X K 0), by rwa [mul_assoc]⟩
    · obtain ⟨u, hu_hom, hu⟩ := exists_homog_mul_notMem_of_notMem_fin2 hg₀ hg₁ hreg k (m + 1)
        (X 1 * p) (by simpa [add_comm] using (isHomogeneous_X K 1).mul hp_hom) (by omega) h1
      exact ⟨u * X 1, by simpa using hu_hom.mul (isHomogeneous_X K 1), by rwa [mul_assoc]⟩
private lemma apolarAnnihilator_eq_ofList_two_of_isRegular {K : Type*} [Field K] [CharZero K]
    {F g₀ g₁ : MvPolynomial (Fin 2) K} {d d₀ d₁ : ℕ}
    (hF : F.IsHomogeneous d) (hF_ne : F ≠ 0)
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hdeg : d₀ + d₁ = d + 2)
    (hreg : IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁])
    (hle : Ideal.ofList [g₀, g₁] ≤ apolarAnnihilator F) :
    apolarAnnihilator F = Ideal.ofList [g₀, g₁] := by
  let I := Ideal.ofList [g₀, g₁]
  let J := apolarAnnihilator F
  have hofFn : List.ofFn ![g₀, g₁] = [g₀, g₁] := by simp [List.ofFn_succ]
  have hpos := pos_deg_of_isRegular_mvPolynomial (hofFn ▸ hreg) (a := ![d₀, d₁]) fun i ↦ by
    fin_cases i
    · simpa using hg₀
    · simpa using hg₁
  have hd0 : 1 ≤ d₀ := (hpos 0).2
  have hd1 : 1 ≤ d₁ := (hpos 1).2
  have hhom_fn : ∀ i : Fin 2, (![g₀, g₁] i).IsHomogeneous (![d₀, d₁] i) := fun i ↦ by
    fin_cases i
    · simpa using hg₀
    · simpa using hg₁
  have hpos_fn : ∀ i : Fin 2, 1 ≤ ![d₀, d₁] i := fun i ↦ by
    fin_cases i
    · simpa using hd0
    · simpa using hd1
  have hdim_I_d : hilbertFun K 1 I d = 1 := by
    have hser :=
      hilbertSeries_completeIntersection (n := 1) (hofFn ▸ hreg).toIsWeaklyRegular hhom_fn
    rw [hofFn, Fin.prod_univ_two] at hser
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hser
    let P₀ : Polynomial ℤ := ∑ j ∈ Finset.range d₀, (Polynomial.X : Polynomial ℤ) ^ j
    let P₁ : Polynomial ℤ := ∑ j ∈ Finset.range d₁, (Polynomial.X : Polynomial ℤ) ^ j
    let G : PowerSeries ℤ := PowerSeries.mk fun _ ↦ (1 : ℤ)
    have hG_inv : G * (1 - PowerSeries.X) = 1 := by
      rw [mul_comm, sub_mul, one_mul]
      ext k; cases k with
      | zero => simp [G]
      | succ n => simp [G, PowerSeries.coeff_succ_X_mul]
    have hps_eq : PowerSeries.mk (fun m ↦ (hilbertFun K 1 I m : ℤ)) =
        ((P₀ * P₁ : Polynomial ℤ) : PowerSeries ℤ) := by
      have hg₀ : (1 - (PowerSeries.X : PowerSeries ℤ) ^ d₀) =
          (P₀ : PowerSeries ℤ) * (1 - PowerSeries.X) := by
        change _ = (Polynomial.coeToPowerSeries.ringHom P₀) * _
        simp only [P₀, map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_X]
        exact (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) d₀).symm
      have hg₁ : (1 - (PowerSeries.X : PowerSeries ℤ) ^ d₁) =
          (P₁ : PowerSeries ℤ) * (1 - PowerSeries.X) := by
        change _ = (Polynomial.coeToPowerSeries.ringHom P₁) * _
        simp only [P₁, map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_X]
        exact (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) d₁).symm
      calc PowerSeries.mk (fun m ↦ (hilbertFun K 1 I m : ℤ))
          = (PowerSeries.mk (fun m ↦ (hilbertFun K 1 I m : ℤ)) *
              (1 - PowerSeries.X) ^ (1 + 1)) * G ^ 2 := by
            calc _ = _ * (G * (1 - PowerSeries.X)) ^ 2 := by rw [hG_inv, one_pow, mul_one]
              _ = _ := by ring
        _ = ((1 - PowerSeries.X ^ d₀) * (1 - PowerSeries.X ^ d₁)) * G ^ 2 := by rw [hser]
        _ = ((P₀ * P₁ : Polynomial ℤ) : PowerSeries ℤ) * (G * (1 - PowerSeries.X)) ^ 2 := by
            rw [Polynomial.coe_mul, hg₀, hg₁]; ring
        _ = ((P₀ * P₁ : Polynomial ℤ) : PowerSeries ℤ) := by rw [hG_inv, one_pow, mul_one]
    have hcoeff_d := congrArg (PowerSeries.coeff d) hps_eq
    simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe] at hcoeff_d
    have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ) (k : ℕ),
        (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := fun s f k ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    have hP₀_c : P₀.coeff (d₀ - 1) = 1 := by
      simp [P₀, Polynomial.coeff_X_pow, show d₀ - 1 < d₀ by omega]
    have hP₁_c : P₁.coeff (d₁ - 1) = 1 := by
      simp [P₁, Polynomial.coeff_X_pow, show d₁ - 1 < d₁ by omega]
    have hd_split : d = (d₀ - 1) + (d₁ - 1) := by omega
    rw [hd_split, Polynomial.coeff_mul, Finset.sum_eq_single (d₀ - 1, d₁ - 1)] at hcoeff_d
    · rw [hP₀_c, hP₁_c, mul_one] at hcoeff_d
      rw [hd_split]
      exact_mod_cast hcoeff_d
    · intro uv huv hne
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : d₀ ≤ uv.1
      · have h0 : P₀.coeff uv.1 = 0 := by
          dsimp only [P₀]; rw [hcoeff_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj; rw [Polynomial.coeff_X_pow]; exact ite_eq_right (by omega)
        rw [h0, zero_mul]
      · have h1 : P₁.coeff uv.2 = 0 := by
          dsimp only [P₁]; rw [hcoeff_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj; rw [Polynomial.coeff_X_pow]
          exact ite_eq_right (by intro h; apply hne; ext <;> dsimp <;> omega)
        rw [h1, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr
        (rfl : (d₀ - 1) + (d₁ - 1) = (d₀ - 1) + (d₁ - 1))) hnot
  have hmem_of_h0 : ∀ {L : Ideal (MvPolynomial (Fin 2) K)} {m : ℕ} {q : MvPolynomial (Fin 2) K},
      hilbertFun K 1 L m = 0 → q.IsHomogeneous m → q ∈ L := by
    intro L m q hL0 hq_hom
    have h0' : Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 2) K) L m) = 0 := by
      rw [← hilbertFun_eq_finrank_quotientPiece]; exact hL0
    let π : homogeneousSubmodule (Fin 2) K m →ₗ[K]
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 2) K) L m :=
      { toFun := fun x ↦ ⟨Ideal.Quotient.mkₐ K L x.1,
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ L x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (Ideal.Quotient.mkₐ K L) c x.1) }
    have hfin : Module.Finite K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 2) K) L m) :=
      Module.Finite.of_surjective π fun ⟨y, hy⟩ ↦ by
        obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ L).mp hy
        exact ⟨⟨p, hp⟩, rfl⟩
    let v : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 2) K) L m :=
      π ⟨q, hq_hom⟩
    have hv0 : v = 0 := by
      by_contra hv_ne
      have hle1 := Submodule.finrank_le (Submodule.span K ({v} : Set _))
      rw [finrank_span_singleton hv_ne, h0'] at hle1; omega
    exact Ideal.Quotient.eq_zero_iff_mem.mp (Subtype.ext_iff.mp hv0)
  have hdim_d : hilbertFun K 1 I d = hilbertFun K 1 J d := by
    have hle_dim : hilbertFun K 1 J d ≤ 1 := (hilbertFun_anti hle d).trans_eq hdim_I_d
    have hpos_dim : 1 ≤ hilbertFun K 1 J d := by
      by_contra h0
      apply hF_ne
      refine eq_zero_of_forall_fischerBilin_eq_zero hF fun g hg ↦ ?_
      have hg_mem : g ∈ J := hmem_of_h0 (by omega) hg
      rw [← constantCoeff_diffOp_eq_fischerBilin, mem_apolarAnnihilator_iff.mp hg_mem, map_zero]
    omega
  refine le_antisymm (fun p hp ↦ ?_) hle
  rw [← sum_homogeneousComponent p]
  refine I.sum_mem fun m _ ↦ ?_
  let pm := homogeneousComponent m p
  have hpm_hom : pm.IsHomogeneous m := homogeneousComponent_isHomogeneous m p
  have hpm_J : pm ∈ J :=
    homogeneousComponent_mem_of_mem (isHomogeneous_apolarAnnihilator hF) hp m
  by_cases hmd : m ≤ d
  · by_contra hpm_not
    obtain ⟨u, hu_hom, hupm_not⟩ := exists_homog_mul_notMem_of_notMem_fin2 hg₀ hg₁ hreg (d - m) m
      pm hpm_hom (by omega) hpm_not
    have hupm_hom : (u * pm).IsHomogeneous d := by
      simpa [Nat.sub_add_cancel hmd] using hu_hom.mul hpm_hom
    exact hupm_not (mem_of_le_of_hilbertFun_eq hle hdim_d (J.mul_mem_left u hpm_J) hupm_hom)
  · have hzero : hilbertFun K 1 I m = 0 := by
      have h := hilbertFun_completeIntersection_artinian_eq_zero (n := 1)
        (hofFn ▸ hreg).toIsWeaklyRegular hhom_fn hpos_fn (m := m) (by simp; omega)
      rw [hofFn] at h; exact h
    exact hmem_of_h0 hzero hpm_hom

end BinaryCalculus

/-! ### 2. Binary binomial annihilators and Waring rank -/

section BinaryBinomial

/-- The binary binomial form `x_0^{a_0} x_1^{a_1} (x_0^{b_0} - x_1^{b_0})` in `R[x_0, x_1]`. -/
noncomputable def binaryBinomial {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    MvPolynomial (Fin 2) R :=
  X 0 ^ a₀ * X 1 ^ a₁ * (X 0 ^ b₀ - X 1 ^ b₀)

/-- Definitional expansion of `binaryBinomial`. -/
theorem binaryBinomial_def {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    binaryBinomial (R := R) a₀ a₁ b₀ = X 0 ^ a₀ * X 1 ^ a₁ * (X 0 ^ b₀ - X 1 ^ b₀) := rfl

/-- `binaryBinomial a₀ a₁ b₀` is homogeneous of degree `a₀ + a₁ + b₀`. -/
theorem isHomogeneous_binaryBinomial {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    (binaryBinomial (R := R) a₀ a₁ b₀).IsHomogeneous (a₀ + a₁ + b₀) :=
  ((isHomogeneous_X_pow 0 a₀).mul (isHomogeneous_X_pow 1 a₁)).mul
    ((isHomogeneous_X_pow 0 b₀).sub (isHomogeneous_X_pow 1 b₀))

private lemma binaryBinomial_eq_sub {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    binaryBinomial (R := R) a₀ a₁ b₀ =
      X 0 ^ (a₀ + b₀) * X 1 ^ a₁ - X 0 ^ a₀ * X 1 ^ (a₁ + b₀) := by
  rw [binaryBinomial_def, mul_sub, pow_add, pow_add]; ring
private lemma binaryBinomial_ne_zero {K : Type*} [Field K] {a₀ a₁ b₀ : ℕ} (hb₀ : 1 ≤ b₀) :
    binaryBinomial (R := K) a₀ a₁ b₀ ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (exp2 (a₀ + b₀) a₁)) h0
  rw [binaryBinomial_eq_sub] at hcoeff
  have ht1 : (X 0 ^ (a₀ + b₀) * X 1 ^ a₁ : MvPolynomial (Fin 2) K) =
      monomial (exp2 (a₀ + b₀) a₁) 1 := by rw [monomial_exp2, map_one, one_mul]
  have ht2 : (X 0 ^ a₀ * X 1 ^ (a₁ + b₀) : MvPolynomial (Fin 2) K) =
      monomial (exp2 a₀ (a₁ + b₀)) 1 := by rw [monomial_exp2, map_one, one_mul]
  have hne : exp2 a₀ (a₁ + b₀) ≠ exp2 (a₀ + b₀) a₁ := fun h ↦ by
    have := congrArg (· 0) h; simp at this; omega
  rw [ht1, ht2] at hcoeff
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_monomial, ↓reduceIte,
    hne, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sub_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- The least positive integer `i` with `a₀ + 1 ≤ i * b₀`, equal to `(a₀ + b₀) / b₀` (`b₀ ≥ 1`). -/
def shibataV (a₀ b₀ : ℕ) : ℕ := (a₀ + b₀) / b₀

/-- Definitional expansion of `shibataV`. -/
theorem shibataV_def (a₀ b₀ : ℕ) : shibataV a₀ b₀ = (a₀ + b₀) / b₀ := rfl

/-- The least positive integer `i` with `a₁ + 1 ≤ i * b₀`, equal to `(a₁ + b₀) / b₀` (`b₀ ≥ 1`). -/
def shibataW (a₁ b₀ : ℕ) : ℕ := (a₁ + b₀) / b₀

/-- Definitional expansion of `shibataW`. -/
theorem shibataW_def (a₁ b₀ : ℕ) : shibataW a₁ b₀ = (a₁ + b₀) / b₀ := rfl

private lemma shibataV_pos {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (a₀ : ℕ) : 1 ≤ shibataV a₀ b₀ := by
  rw [shibataV_def, Nat.le_div_iff_mul_le (by omega)]; omega
private lemma le_mul_shibataV {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (a₀ : ℕ) : a₀ + 1 ≤ shibataV a₀ b₀ * b₀ := by
  rw [shibataV_def]; have := Nat.mod_lt (a₀ + b₀) (by omega : 0 < b₀)
  have hdiv := Nat.div_add_mod (a₀ + b₀) b₀; rw [mul_comm b₀] at hdiv; omega
private lemma shibataV_sub_one_mul_le {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (a₀ : ℕ) :
    (shibataV a₀ b₀ - 1) * b₀ ≤ a₀ := by
  have hv := shibataV_pos hb₀ a₀; have hdiv := Nat.div_mul_le_self (a₀ + b₀) b₀
  rw [shibataV_def] at hv ⊢; rw [Nat.sub_mul, one_mul]; omega
private lemma shibataV_le_shibataW {a₀ a₁ b₀ : ℕ} (ha : a₀ ≤ a₁) :
    shibataV a₀ b₀ ≤ shibataW a₁ b₀ := Nat.div_le_div_right (by omega)
private lemma mul_shibataV_le_of_lt {a₀ a₁ b₀ : ℕ} (hb₀ : 1 ≤ b₀)
    (hvw : shibataV a₀ b₀ < shibataW a₁ b₀) : shibataV a₀ b₀ * b₀ ≤ a₁ :=
  (Nat.mul_le_mul_right b₀ (by omega : shibataV a₀ b₀ ≤ shibataW a₁ b₀ - 1)).trans
    (shibataV_sub_one_mul_le hb₀ a₁)
private lemma lt_mul_shibataV_of_eq {a₀ a₁ b₀ : ℕ} (hb₀ : 1 ≤ b₀)
    (hvw : shibataV a₀ b₀ = shibataW a₁ b₀) : a₁ < shibataV a₀ b₀ * b₀ := by
  have h : a₁ + 1 ≤ shibataW a₁ b₀ * b₀ := le_mul_shibataV hb₀ a₁; rw [← hvw] at h; omega

/-- **Erratum counterexample for unrescaled binary annihilator**: under partial-derivative
apolarity (`diffOp`), for `a₀ = 0`, `a₁ = 2`, `b₀ = 1` (`v = 1 < 3 = w`), the unrescaled
polynomial `X_1^3 + X_0 X_1^2` has `diffOp (X_1^3 + X_0 X_1^2) (x_1^2 (x_0 - x_1)) = -4 ≠ 0` and
therefore does not belong to `apolarAnnihilator (binaryBinomial (R := ℂ) 0 2 1)`. -/
theorem not_mem_apolarAnnihilator_unrescaled_shibataM_witness :
    (X 1 ^ 3 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ∉
      apolarAnnihilator (binaryBinomial (R := ℂ) 0 2 1) := by
  rw [mem_apolarAnnihilator_iff, binaryBinomial_eq_sub]
  simp only [pow_zero, one_mul, pow_one, zero_add, map_add, map_sub, LinearMap.add_apply]
  have h1 : diffOp (X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) (X 0 * X 1 ^ 2) = 0 := by
    have h := diffOp_X0_pow_mul_X1_pow (K := ℂ) 0 3 1 2
    rw [pow_zero, pow_one, one_mul] at h; exact h.trans (ite_eq_right (by omega))
  have h2 : diffOp (X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) (X 1 ^ 3) = 6 := by
    convert diffOp_X0_pow_mul_X1_pow (K := ℂ) 0 3 0 3 using 1
    · simp
    · rw [ite_eq_left ⟨le_rfl, le_rfl⟩]; norm_num; rw [map_ofNat]
  have h3 : diffOp (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) (X 0 * X 1 ^ 2) = 2 := by
    convert diffOp_X0_pow_mul_X1_pow (K := ℂ) 1 2 1 2 using 1
    · simp
    · rw [ite_eq_left ⟨le_rfl, le_rfl⟩]; norm_num; rw [map_ofNat]
  have h4 : diffOp (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) (X 1 ^ 3) = 0 := by
    have h := diffOp_X0_pow_mul_X1_pow (K := ℂ) 1 2 0 3
    rw [pow_zero, pow_one, one_mul] at h; exact h.trans (ite_eq_right (by omega))
  rw [h1, h2, h3, h4]
  norm_num

/-- Binomial scaling factor `C_0 = (a₀ + b₀).choose b₀`. -/
def shibataC0 (a₀ b₀ : ℕ) : ℕ := (a₀ + b₀).choose b₀
/-- Binomial scaling factor `C_1 = (a₁ + b₀).choose b₀`. -/
def shibataC1 (a₁ b₀ : ℕ) : ℕ := (a₁ + b₀).choose b₀
private lemma shibataC0_pos (a₀ b₀ : ℕ) : 0 < shibataC0 a₀ b₀ :=
  Nat.choose_pos (Nat.le_add_left b₀ a₀)
private lemma shibataC1_pos (a₁ b₀ : ℕ) : 0 < shibataC1 a₁ b₀ :=
  Nat.choose_pos (Nat.le_add_left b₀ a₁)
private lemma shibataC0_mul_factorial (a₀ b₀ : ℕ) :
    shibataC0 a₀ b₀ * (a₀.factorial * b₀.factorial) = (a₀ + b₀).factorial := by
  rw [shibataC0, ← mul_assoc]; exact Nat.add_choose_mul_factorial_mul_factorial a₀ b₀
private lemma shibataC1_mul_factorial (a₁ b₀ : ℕ) :
    shibataC1 a₁ b₀ * (a₁.factorial * b₀.factorial) = (a₁ + b₀).factorial := by
  rw [shibataC1, ← mul_assoc]; exact Nat.add_choose_mul_factorial_mul_factorial a₁ b₀

private noncomputable def shibataGeom {R : Type*} [CommRing R] (c₀ c₁ : R) (b₀ r : ℕ) :
    MvPolynomial (Fin 2) R :=
  ∑ i ∈ Finset.range (r + 1), C (c₁ ^ i * c₀ ^ (r - i)) * X 0 ^ (i * b₀) * X 1 ^ ((r - i) * b₀)

private lemma shibataGeom_mul_binomial {R : Type*} [CommRing R] (c₀ c₁ : R) (b₀ r : ℕ) :
    shibataGeom c₀ c₁ b₀ r * (C c₁ * X 0 ^ b₀ - C c₀ * X 1 ^ b₀) =
      C (c₁ ^ (r + 1)) * X 0 ^ ((r + 1) * b₀) - C (c₀ ^ (r + 1)) * X 1 ^ ((r + 1) * b₀) := by
  have ht1 : shibataGeom c₀ c₁ b₀ r * (C c₁ * X 0 ^ b₀) =
      ∑ i ∈ Finset.range (r + 1), C (c₁ ^ (i + 1) * c₀ ^ (r - i)) *
        X 0 ^ ((i + 1) * b₀) * X 1 ^ ((r - i) * b₀) := by
    simp only [shibataGeom, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_mul, one_mul, pow_add (X 0), pow_succ' c₁]; simp only [map_mul]; ring
  have ht2 : shibataGeom c₀ c₁ b₀ r * (C c₀ * X 1 ^ b₀) =
      ∑ i ∈ Finset.range (r + 1), C (c₁ ^ i * c₀ ^ (r + 1 - i)) *
        X 0 ^ (i * b₀) * X 1 ^ ((r + 1 - i) * b₀) := by
    simp only [shibataGeom, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    have hsub : r + 1 - i = (r - i) + 1 := by omega
    rw [hsub, Nat.add_mul, one_mul, pow_add (X 1), pow_succ' c₀]; simp only [map_mul]; ring
  rw [mul_sub, ht1, ht2, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, pow_zero, mul_one, zero_mul, Nat.sub_zero, map_pow, map_mul,
    map_one, Nat.succ_sub_succ_eq_sub]
  ring

private lemma eval_zero_one_shibataGeom {K : Type*} [Field K] {c₀ c₁ : K} {b₀ r : ℕ}
    (hb₀ : 1 ≤ b₀) : eval ![0, 1] (shibataGeom c₀ c₁ b₀ r) = c₀ ^ r := by
  simp only [shibataGeom, map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hne
    rw [zero_pow (Nat.mul_ne_zero hne (by omega)), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

private lemma eval_one_zero_shibataGeom {K : Type*} [Field K] {c₀ c₁ : K} {b₀ r : ℕ}
    (hb₀ : 1 ≤ b₀) : eval ![1, 0] (shibataGeom c₀ c₁ b₀ r) = c₁ ^ r := by
  simp only [shibataGeom, map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one]
  rw [Finset.sum_eq_single r]
  · simp
  · intro i hi hne; rw [Finset.mem_range] at hi
    rw [zero_pow (Nat.mul_ne_zero (by omega : r - i ≠ 0) (by omega)), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

private lemma squarefree_shibataGeom {K : Type*} [Field K] [CharZero K]
    {c₀ c₁ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (r : ℕ) :
    Squarefree (shibataGeom c₀ c₁ b₀ r) := by
  have hsqH := squarefree_binomial_X0_X1
    (pow_ne_zero (r + 1) hc₁) (pow_ne_zero (r + 1) hc₀)
    (N := (r + 1) * b₀) (Nat.mul_pos (Nat.succ_pos _) hb₀)
  intro q hq
  exact hsqH q (dvd_trans hq ⟨_, (shibataGeom_mul_binomial c₀ c₁ b₀ r).symm⟩)

/-- The rescaled Shibata polynomial `M` of degree `a₁ + 1` in `R[X_0, X_1]` (for `v < w`). -/
noncomputable def shibataM {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) : MvPolynomial (Fin 2) R :=
  let v := shibataV a₀ b₀
  ∑ i ∈ Finset.range (v + 1),
    C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (v - i) : ℕ) : R)) *
      X 0 ^ (i * b₀) * X 1 ^ (a₁ + 1 - i * b₀)

/-- Definitional expansion of `shibataM`. -/
theorem shibataM_def {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    shibataM (R := R) a₀ a₁ b₀ = ∑ i ∈ Finset.range (shibataV a₀ b₀ + 1),
      C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (shibataV a₀ b₀ - i) : ℕ) : R)) *
        X 0 ^ (i * b₀) * X 1 ^ (a₁ + 1 - i * b₀) := rfl

/-- The rescaled Shibata polynomial `P` of degree `v * b₀` in `R[X_0, X_1]` (for `v = w`). -/
noncomputable def shibataP {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) : MvPolynomial (Fin 2) R :=
  let v := shibataV a₀ b₀
  ∑ i ∈ Finset.range (v + 1),
    C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (v - i) : ℕ) : R)) *
      X 0 ^ (i * b₀) * X 1 ^ ((v - i) * b₀)

/-- Definitional expansion of `shibataP`. -/
theorem shibataP_def {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    shibataP (R := R) a₀ a₁ b₀ = ∑ i ∈ Finset.range (shibataV a₀ b₀ + 1),
      C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (shibataV a₀ b₀ - i) : ℕ) : R)) *
        X 0 ^ (i * b₀) * X 1 ^ ((shibataV a₀ b₀ - i) * b₀) := rfl

/-- The rescaled Shibata polynomial `Q` of degree `a₀ + a₁ + 2 - (v - 1) * b₀` (for `v = w`). -/
noncomputable def shibataQ {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) : MvPolynomial (Fin 2) R :=
  let v := shibataV a₀ b₀
  ∑ i ∈ Finset.range v,
    C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (v - 1 - i) : ℕ) : R)) *
      X 0 ^ (a₀ + 1 - (v - 1 - i) * b₀) * X 1 ^ (a₁ + 1 - i * b₀)

/-- Definitional expansion of `shibataQ`. -/
theorem shibataQ_def {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    shibataQ (R := R) a₀ a₁ b₀ = ∑ i ∈ Finset.range (shibataV a₀ b₀),
      C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (shibataV a₀ b₀ - 1 - i) : ℕ) : R)) *
        X 0 ^ (a₀ + 1 - (shibataV a₀ b₀ - 1 - i) * b₀) * X 1 ^ (a₁ + 1 - i * b₀) := rfl

private lemma shibataP_eq_shibataGeom {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    shibataP (R := R) a₀ a₁ b₀ =
      shibataGeom (shibataC0 a₀ b₀ : R) (shibataC1 a₁ b₀ : R) b₀ (shibataV a₀ b₀) := by
  rw [shibataP_def, shibataGeom]; simp [Nat.cast_mul, Nat.cast_pow]

private lemma shibataM_eq_X1_pow_mul {R : Type*} [CommRing R] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hvw : shibataV a₀ b₀ < shibataW a₁ b₀) :
    shibataM (R := R) a₀ a₁ b₀ =
      X 1 ^ (a₁ + 1 - shibataV a₀ b₀ * b₀) *
        shibataGeom (shibataC0 a₀ b₀ : R) (shibataC1 a₁ b₀ : R) b₀ (shibataV a₀ b₀) := by
  rw [← shibataP_eq_shibataGeom, shibataM_def, shibataP_def]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hv_le : shibataV a₀ b₀ * b₀ ≤ a₁ + 1 := (mul_shibataV_le_of_lt hb₀ hvw).trans (by omega)
  have hm : shibataV a₀ b₀ * b₀ = i * b₀ + (shibataV a₀ b₀ - i) * b₀ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  rw [show a₁ + 1 - i * b₀ = (a₁ + 1 - shibataV a₀ b₀ * b₀) + (shibataV a₀ b₀ - i) * b₀ by omega,
    pow_add (X 1)]; ring

private lemma shibataQ_eq_X0_X1_mul {R : Type*} [CommRing R] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) :
    shibataQ (R := R) a₀ a₁ b₀ =
      X 0 ^ (a₀ + 1 - (shibataV a₀ b₀ - 1) * b₀) *
      X 1 ^ (a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀) *
      shibataGeom (shibataC0 a₀ b₀ : R) (shibataC1 a₁ b₀ : R) b₀ (shibataV a₀ b₀ - 1) := by
  have hv := shibataV_pos hb₀ a₀
  have hv1 : shibataV a₀ b₀ - 1 + 1 = shibataV a₀ b₀ := by omega
  rw [shibataQ_def, shibataGeom, hv1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hle0 : (shibataV a₀ b₀ - 1) * b₀ ≤ a₀ := shibataV_sub_one_mul_le hb₀ a₀
  have hle1 : (shibataV a₀ b₀ - 1) * b₀ ≤ a₁ := hle0.trans ha
  have hm : (shibataV a₀ b₀ - 1) * b₀ = (shibataV a₀ b₀ - 1 - i) * b₀ + i * b₀ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h0 : a₀ + 1 - (shibataV a₀ b₀ - 1 - i) * b₀ =
      (a₀ + 1 - (shibataV a₀ b₀ - 1) * b₀) + i * b₀ := by omega
  have h1 : a₁ + 1 - i * b₀ =
      (a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀) + (shibataV a₀ b₀ - 1 - i) * b₀ := by omega
  rw [h0, h1, pow_add (X 0), pow_add (X 1), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; ring

private lemma isHomogeneous_shibataM {R : Type*} [CommRing R] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hvw : shibataV a₀ b₀ < shibataW a₁ b₀) :
    (shibataM (R := R) a₀ a₁ b₀).IsHomogeneous (a₁ + 1) := by
  rw [shibataM_def]
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hle : i * b₀ ≤ a₁ :=
    (Nat.mul_le_mul_right b₀ (by omega : i ≤ shibataV a₀ b₀)).trans (mul_shibataV_le_of_lt hb₀ hvw)
  convert ((isHomogeneous_X_pow (R := R) (0 : Fin 2) (i * b₀)).C_mul _).mul
    (isHomogeneous_X_pow (R := R) (1 : Fin 2) (a₁ + 1 - i * b₀)) using 1
  exact (Nat.add_sub_of_le (hle.trans (Nat.le_succ a₁))).symm

private lemma isHomogeneous_shibataP {R : Type*} [CommRing R] (a₀ a₁ b₀ : ℕ) :
    (shibataP (R := R) a₀ a₁ b₀).IsHomogeneous (shibataV a₀ b₀ * b₀) := by
  rw [shibataP_def]
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hdeg : i * b₀ + (shibataV a₀ b₀ - i) * b₀ = shibataV a₀ b₀ * b₀ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  exact hdeg ▸ ((isHomogeneous_X_pow (R := R) (0 : Fin 2) _).C_mul _).mul
    (isHomogeneous_X_pow (R := R) (1 : Fin 2) _)

private lemma isHomogeneous_shibataQ {R : Type*} [CommRing R] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) :
    (shibataQ (R := R) a₀ a₁ b₀).IsHomogeneous
      (a₀ + a₁ + 2 - (shibataV a₀ b₀ - 1) * b₀) := by
  rw [shibataQ_def]
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hle0 : (shibataV a₀ b₀ - 1 - i) * b₀ ≤ a₀ :=
    (Nat.mul_le_mul_right b₀ (by omega)).trans (shibataV_sub_one_mul_le hb₀ a₀)
  have hle1 : i * b₀ ≤ a₁ :=
    ((Nat.mul_le_mul_right b₀ (by omega)).trans (shibataV_sub_one_mul_le hb₀ a₀)).trans ha
  have hm : (shibataV a₀ b₀ - 1) * b₀ = (shibataV a₀ b₀ - 1 - i) * b₀ + i * b₀ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hdeg : (a₀ + 1 - (shibataV a₀ b₀ - 1 - i) * b₀) + (a₁ + 1 - i * b₀) =
      a₀ + a₁ + 2 - (shibataV a₀ b₀ - 1) * b₀ := by omega
  exact hdeg ▸ ((isHomogeneous_X_pow (R := R) (0 : Fin 2) _).C_mul _).mul
    (isHomogeneous_X_pow (R := R) (1 : Fin 2) _)

private lemma squarefree_X_pow_mul_of_not_dvd {K : Type*} [Field K]
    {P : MvPolynomial (Fin 2) K} (i : Fin 2) {e : ℕ} (he : e ≤ 1)
    (hP : Squarefree P) (hnot : ¬ X i ∣ P) :
    Squarefree (X i ^ e * P) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · simpa using hP
  · rw [pow_one]
    have hXi_p : Prime (X i : MvPolynomial (Fin 2) K) := prime_X_mvPoly i
    intro q ⟨u, hu⟩
    by_cases hqX : q ∣ X i
    · rcases hXi_p.irreducible.dvd_iff.mp hqX with hqu | hass
      · exact hqu
      · obtain ⟨w, hw⟩ := dvd_trans (mul_dvd_mul hass.dvd hass.dvd) (⟨u, hu⟩ : q * q ∣ X i * P)
        have hP_eq : P = X i * w :=
          mul_left_cancel₀ (a := X i) (b := P) (c := X i * w) (X_ne_zero i)
            (hw.trans (mul_assoc (X i) (X i) w))
        exact absurd ⟨w, hP_eq⟩ hnot
    · have hnot_Xi_q : ¬ (X i : MvPolynomial (Fin 2) K) ∣ q := fun ⟨w, hw⟩ ↦
        hnot ⟨w * w * u, mul_left_cancel₀ (X_ne_zero i) (by rw [hw] at hu; linear_combination hu)⟩
      rcases hXi_p.dvd_mul.mp (⟨P, hu.symm⟩ : X i ∣ q * q * u) with hq2 | ⟨v, rfl⟩
      · rcases hXi_p.dvd_mul.mp hq2 with hq1 | hq1 <;> exact absurd hq1 hnot_Xi_q
      · exact hP q ⟨v, mul_left_cancel₀ (X_ne_zero i) (by linear_combination hu)⟩

/-- `shibataP` is always squarefree over any field `K` of characteristic zero (`1 ≤ b₀`). -/
theorem squarefree_shibataP {K : Type*} [Field K] [CharZero K] {a₀ a₁ b₀ : ℕ} (hb₀ : 1 ≤ b₀) :
    Squarefree (shibataP (R := K) a₀ a₁ b₀) := by
  rw [shibataP_eq_shibataGeom]
  exact squarefree_shibataGeom (Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne')
    (Nat.cast_ne_zero.mpr (shibataC1_pos a₁ b₀).ne') hb₀ _

/-- When `v < w`, `shibataM` is squarefree iff `a₁ + 1 - v * b₀ ≤ 1`. -/
theorem squarefree_shibataM_iff {K : Type*} [Field K] [CharZero K] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hvw : shibataV a₀ b₀ < shibataW a₁ b₀) :
    Squarefree (shibataM (R := K) a₀ a₁ b₀) ↔ a₁ + 1 - shibataV a₀ b₀ * b₀ ≤ 1 := by
  rw [shibataM_eq_X1_pow_mul hb₀ hvw]
  refine ⟨fun hsq ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt
    have hdvd : (X 1 : MvPolynomial (Fin 2) K) * X 1 ∣
        X 1 ^ (a₁ + 1 - shibataV a₀ b₀ * b₀) *
          shibataGeom (shibataC0 a₀ b₀ : K) (shibataC1 a₁ b₀ : K) b₀ (shibataV a₀ b₀) := by
      refine dvd_mul_of_dvd_left ⟨X 1 ^ (a₁ + 1 - shibataV a₀ b₀ * b₀ - 2), ?_⟩ _
      rw [← pow_two, ← pow_add, show 2 + (a₁ + 1 - shibataV a₀ b₀ * b₀ - 2) =
        a₁ + 1 - shibataV a₀ b₀ * b₀ by omega]
    exact (prime_X_mvPoly 1).not_isUnit (hsq (X 1) hdvd)
  · refine squarefree_X_pow_mul_of_not_dvd 1 hle
      (squarefree_shibataGeom (Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne')
        (Nat.cast_ne_zero.mpr (shibataC1_pos a₁ b₀).ne') hb₀ _) fun ⟨u, hu⟩ ↦ ?_
    have hev := congrArg (eval ![1, 0]) hu
    simp only [map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul] at hev
    rw [eval_one_zero_shibataGeom hb₀] at hev
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (shibataC1_pos a₁ b₀).ne') hev

/-- When `a₀ ≤ a₁` and `1 ≤ b₀`, `shibataQ` is squarefree iff `a₁ + 1 - (v - 1) * b₀ ≤ 1`. -/
theorem squarefree_shibataQ_iff {K : Type*} [Field K] [CharZero K] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) :
    Squarefree (shibataQ (R := K) a₀ a₁ b₀) ↔
      a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ ≤ 1 := by
  rw [shibataQ_eq_X0_X1_mul hb₀ ha]
  have hv := shibataV_pos hb₀ a₀
  have hv1_le_a0 : (shibataV a₀ b₀ - 1) * b₀ ≤ a₀ := shibataV_sub_one_mul_le hb₀ a₀
  let Q₀ := shibataGeom (shibataC0 a₀ b₀ : K) (shibataC1 a₁ b₀ : K) b₀ (shibataV a₀ b₀ - 1)
  have hQ₀_sq : Squarefree Q₀ :=
    squarefree_shibataGeom (Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne')
      (Nat.cast_ne_zero.mpr (shibataC1_pos a₁ b₀).ne') hb₀ (shibataV a₀ b₀ - 1)
  have hnotX0 : ¬ (X 0 : MvPolynomial (Fin 2) K) ∣ Q₀ := by
    rintro ⟨u, hu⟩
    have hev := congrArg (eval ![0, 1]) hu
    simp only [map_mul, eval_X, Matrix.cons_val_zero, zero_mul] at hev
    rw [eval_zero_one_shibataGeom hb₀] at hev
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne') hev
  have hnotX1 : ¬ (X 1 : MvPolynomial (Fin 2) K) ∣ Q₀ := by
    rintro ⟨u, hu⟩
    have hev := congrArg (eval ![1, 0]) hu
    simp only [map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul] at hev
    rw [eval_one_zero_shibataGeom hb₀] at hev
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (shibataC1_pos a₁ b₀).ne') hev
  refine ⟨fun hsq ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt
    have hdvd : (X 1 : MvPolynomial (Fin 2) K) * X 1 ∣
        X 0 ^ (a₀ + 1 - (shibataV a₀ b₀ - 1) * b₀) *
          X 1 ^ (a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀) * Q₀ := by
      refine dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right ⟨X 1 ^ (a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ - 2), ?_⟩ _) _
      rw [← pow_two, ← pow_add,
        show 2 + (a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ - 2) =
          a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ by omega]
    exact (prime_X_mvPoly 1).not_isUnit (hsq (X 1) hdvd)
  · rw [mul_assoc]
    refine squarefree_X_pow_mul_of_not_dvd 0 (by omega)
      (squarefree_X_pow_mul_of_not_dvd 1 hle hQ₀_sq hnotX1) fun ⟨u, hu⟩ ↦ ?_
    have hev := congrArg (eval ![0, 1]) hu
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, one_mul, zero_mul] at hev
    rw [eval_zero_one_shibataGeom hb₀] at hev
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne') hev

private lemma descFactorial_mul_factorial_self {n k : ℕ} (hkn : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial,
    Nat.choose_mul_factorial_mul_factorial hkn]

private lemma shibata_factorial_step {a₀ a₁ b₀ p₀ q₀ p₁ q₁ : ℕ}
    (hp₀ : p₀ ≤ a₀ + b₀) (hq₀ : q₀ ≤ a₁) (hp₁ : p₁ ≤ a₀) (hq₁ : q₁ ≤ a₁ + b₀)
    (heq_p : a₀ + b₀ - p₀ = a₀ - p₁) (heq_q : a₁ - q₀ = a₁ + b₀ - q₁) :
    shibataC1 a₁ b₀ * ((a₀ + b₀).descFactorial p₀ * a₁.descFactorial q₀) =
      shibataC0 a₀ b₀ * (a₀.descFactorial p₁ * (a₁ + b₀).descFactorial q₁) := by
  have hd1 : (a₀ + b₀).descFactorial p₀ * (a₀ - p₁).factorial = (a₀ + b₀).factorial := by
    rw [← heq_p]; exact descFactorial_mul_factorial_self hp₀
  have hd2 : a₁.descFactorial q₀ * (a₁ - q₀).factorial = a₁.factorial :=
    descFactorial_mul_factorial_self hq₀
  have hd3 : a₀.descFactorial p₁ * (a₀ - p₁).factorial = a₀.factorial :=
    descFactorial_mul_factorial_self hp₁
  have hd4 : (a₁ + b₀).descFactorial q₁ * (a₁ - q₀).factorial = (a₁ + b₀).factorial := by
    rw [heq_q]; exact descFactorial_mul_factorial_self hq₁
  have hfac_pos : 0 < (a₀ - p₁).factorial * (a₁ - q₀).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  calc shibataC1 a₁ b₀ * ((a₀ + b₀).descFactorial p₀ * a₁.descFactorial q₀) *
        ((a₀ - p₁).factorial * (a₁ - q₀).factorial)
      = shibataC1 a₁ b₀ * ((a₀ + b₀).descFactorial p₀ * (a₀ - p₁).factorial) *
        (a₁.descFactorial q₀ * (a₁ - q₀).factorial) := by ring
    _ = (shibataC1 a₁ b₀ * a₁.factorial) * (a₀ + b₀).factorial := by rw [hd1, hd2]; ring
    _ = (shibataC1 a₁ b₀ * (a₁.factorial * b₀.factorial)) *
        (shibataC0 a₀ b₀ * a₀.factorial) := by
        have hc0 := shibataC0_mul_factorial a₀ b₀
        calc (shibataC1 a₁ b₀ * a₁.factorial) * (a₀ + b₀).factorial
            = (shibataC1 a₁ b₀ * a₁.factorial) *
              (shibataC0 a₀ b₀ * (a₀.factorial * b₀.factorial)) := by rw [hc0]
          _ = _ := by ring
    _ = shibataC0 a₀ b₀ * ((a₁ + b₀).factorial * a₀.factorial) := by
        rw [shibataC1_mul_factorial]; ring
    _ = shibataC0 a₀ b₀ * ((a₀.descFactorial p₁ * (a₀ - p₁).factorial) *
        ((a₁ + b₀).descFactorial q₁ * (a₁ - q₀).factorial)) := by rw [hd3, hd4]; ring
    _ = shibataC0 a₀ b₀ * (a₀.descFactorial p₁ * (a₁ + b₀).descFactorial q₁) *
        ((a₀ - p₁).factorial * (a₁ - q₀).factorial) := by ring

private lemma shibataSeries_mem_apolarAnnihilator {K : Type*} [Field K] {a₀ a₁ b₀ p₀ q₀ r : ℕ}
    (hr : 1 ≤ r)
    (hp_hi : a₀ < p₀ + r * b₀) (hp_lo : p₀ + (r - 1) * b₀ ≤ a₀)
    (hq_hi : a₁ < q₀ + r * b₀) (hq_lo : q₀ + (r - 1) * b₀ ≤ a₁) :
    (∑ i ∈ Finset.range (r + 1),
      C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (r - i) : ℕ) : K)) *
        X 0 ^ (p₀ + i * b₀) * X 1 ^ (q₀ + (r - i) * b₀)) ∈
      apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) := by
  rw [mem_apolarAnnihilator_iff, binaryBinomial_eq_sub, map_sum, LinearMap.sum_apply]
  have hr_sub : r * b₀ = (r - 1) * b₀ + b₀ := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.add_mul, one_mul]
  have hterm : ∀ i ∈ Finset.range (r + 1),
      diffOp (C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (r - i) : ℕ) : K)) *
        X 0 ^ (p₀ + i * b₀) * X 1 ^ (q₀ + (r - i) * b₀) : MvPolynomial (Fin 2) K)
        (X 0 ^ (a₀ + b₀) * X 1 ^ a₁ - X 0 ^ a₀ * X 1 ^ (a₁ + b₀)) =
      (if i = 0 then 0 else
        C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (r - i) *
          (a₀ + b₀).descFactorial (p₀ + i * b₀) * a₁.descFactorial (q₀ + (r - i) * b₀) : ℕ) : K)) *
          X 0 ^ (a₀ + b₀ - (p₀ + i * b₀)) * X 1 ^ (a₁ - (q₀ + (r - i) * b₀))) -
      (if i = r then 0 else
        C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (r - i) *
          a₀.descFactorial (p₀ + i * b₀) * (a₁ + b₀).descFactorial (q₀ + (r - i) * b₀) : ℕ) : K)) *
          X 0 ^ (a₀ - (p₀ + i * b₀)) * X 1 ^ (a₁ + b₀ - (q₀ + (r - i) * b₀))) := by
    intro i hi; rw [Finset.mem_range] at hi
    rw [map_sub, diffOp_C_mul_X0_pow_mul_X1_pow, diffOp_C_mul_X0_pow_mul_X1_pow]
    congr 1
    · by_cases hi0 : i = 0
      · subst hi0
        rw [ite_eq_left rfl, Nat.sub_zero, ite_eq_right (by omega)]
      · rw [ite_eq_right hi0]
        have hp_le : p₀ + i * b₀ ≤ a₀ + b₀ := by
          have : (i - 1) * b₀ ≤ (r - 1) * b₀ := Nat.mul_le_mul_right b₀ (by omega)
          have : i * b₀ = (i - 1) * b₀ + b₀ := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          omega
        have hq_le : q₀ + (r - i) * b₀ ≤ a₁ := by
          have : (r - i) * b₀ ≤ (r - 1) * b₀ := Nat.mul_le_mul_right b₀ (by omega)
          omega
        rw [ite_eq_left ⟨hp_le, hq_le⟩]; congr 1; congr 1; congr 1; simp only [Nat.cast_mul]; ring
    · by_cases hir : i = r
      · subst hir
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right hir]
        have hp_le : p₀ + i * b₀ ≤ a₀ := by
          have : i * b₀ ≤ (r - 1) * b₀ := Nat.mul_le_mul_right b₀ (by omega)
          omega
        have hq_le : q₀ + (r - i) * b₀ ≤ a₁ + b₀ := by
          have : (r - i - 1) * b₀ ≤ (r - 1) * b₀ := Nat.mul_le_mul_right b₀ (by omega)
          have : (r - i) * b₀ = (r - i - 1) * b₀ + b₀ := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          omega
        rw [ite_eq_left ⟨hp_le, hq_le⟩]; congr 1; congr 1; congr 1; simp only [Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j hj ↦ ?_); rw [Finset.mem_range] at hj
  have hj_le : j * b₀ ≤ (r - 1) * b₀ := Nat.mul_le_mul_right b₀ (by omega)
  have hrj_le : (r - (j + 1)) * b₀ ≤ (r - 1) * b₀ := Nat.mul_le_mul_right b₀ (by omega)
  have hrj_mul : (r - j) * b₀ = (r - (j + 1)) * b₀ + b₀ := by
    rw [show r - j = (r - (j + 1)) + 1 by omega, Nat.add_mul, one_mul]
  have hp_j1 : p₀ + (j + 1) * b₀ ≤ a₀ + b₀ := by rw [Nat.add_mul, one_mul]; omega
  have hq_j1 : q₀ + (r - (j + 1)) * b₀ ≤ a₁ := by omega
  have hp_j : p₀ + j * b₀ ≤ a₀ := by omega
  have hq_j : q₀ + (r - j) * b₀ ≤ a₁ + b₀ := by omega
  have hexp0 : a₀ + b₀ - (p₀ + (j + 1) * b₀) = a₀ - (p₀ + j * b₀) := by
    rw [Nat.add_mul, one_mul]; omega
  have hexp1 : a₁ - (q₀ + (r - (j + 1)) * b₀) = a₁ + b₀ - (q₀ + (r - j) * b₀) := by omega
  rw [hexp0, hexp1, ite_eq_right (by omega : j ≠ r)]; congr 1; congr 1; congr 1
  have hr_j : r - j = (r - (j + 1)) + 1 := by omega
  have hstep := shibata_factorial_step hp_j1 hq_j1 hp_j hq_j hexp0 hexp1
  have hpow0 : shibataC0 a₀ b₀ ^ (r - j) = shibataC0 a₀ b₀ ^ (r - (j + 1)) * shibataC0 a₀ b₀ := by
    rw [hr_j, pow_succ]
  have hnat : shibataC1 a₁ b₀ ^ (j + 1) * shibataC0 a₀ b₀ ^ (r - (j + 1)) *
      (a₀ + b₀).descFactorial (p₀ + (j + 1) * b₀) * a₁.descFactorial (q₀ + (r - (j + 1)) * b₀) =
      shibataC1 a₁ b₀ ^ j * shibataC0 a₀ b₀ ^ (r - j) *
      a₀.descFactorial (p₀ + j * b₀) * (a₁ + b₀).descFactorial (q₀ + (r - j) * b₀) := by
    rw [pow_succ (shibataC1 a₁ b₀), hpow0]
    linear_combination (shibataC1 a₁ b₀ ^ j * shibataC0 a₀ b₀ ^ (r - (j + 1))) * hstep
  exact congrArg Nat.cast hnat

private lemma shibataM_mem_apolarAnnihilator {K : Type*} [Field K] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hvw : shibataV a₀ b₀ < shibataW a₁ b₀) :
    shibataM (R := K) a₀ a₁ b₀ ∈ apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) := by
  have hv := shibataV_pos hb₀ a₀; have hv_le_a1 := mul_shibataV_le_of_lt hb₀ hvw
  have ha0_lt : a₀ < shibataV a₀ b₀ * b₀ := by have := le_mul_shibataV hb₀ a₀; omega
  have hv1_le_a0 := shibataV_sub_one_mul_le hb₀ a₀
  have hm_v : shibataV a₀ b₀ * b₀ = (shibataV a₀ b₀ - 1) * b₀ + b₀ := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h := shibataSeries_mem_apolarAnnihilator (K := K) (a₀ := a₀) (a₁ := a₁) (b₀ := b₀)
    (p₀ := 0) (q₀ := a₁ + 1 - shibataV a₀ b₀ * b₀) (r := shibataV a₀ b₀)
    hv (by omega) (by omega) (by omega) (by omega)
  have heq : shibataM (R := K) a₀ a₁ b₀ =
      ∑ i ∈ Finset.range (shibataV a₀ b₀ + 1),
        C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (shibataV a₀ b₀ - i) : ℕ) : K)) *
          X 0 ^ (0 + i * b₀) *
          X 1 ^ (a₁ + 1 - shibataV a₀ b₀ * b₀ + (shibataV a₀ b₀ - i) * b₀) := by
    rw [shibataM_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    have hm : shibataV a₀ b₀ * b₀ = i * b₀ + (shibataV a₀ b₀ - i) * b₀ := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    rw [zero_add, show a₁ + 1 - i * b₀ = a₁ + 1 - shibataV a₀ b₀ * b₀ + (shibataV a₀ b₀ - i) * b₀
      by omega]
  exact heq.symm ▸ h

private lemma shibataP_mem_apolarAnnihilator {K : Type*} [Field K] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) (hvw : shibataV a₀ b₀ = shibataW a₁ b₀) :
    shibataP (R := K) a₀ a₁ b₀ ∈ apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) := by
  have hv := shibataV_pos hb₀ a₀; have hv1_le_a0 := shibataV_sub_one_mul_le hb₀ a₀
  have ha1_lt := lt_mul_shibataV_of_eq hb₀ hvw
  simpa [shibataP_def] using shibataSeries_mem_apolarAnnihilator (K := K) (a₀ := a₀) (a₁ := a₁)
    (b₀ := b₀) (p₀ := 0) (q₀ := 0) (r := shibataV a₀ b₀)
    hv (by omega) (by omega) (by omega) (by omega)

private lemma shibataQ_mem_apolarAnnihilator {K : Type*} [Field K] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) (hvw : shibataV a₀ b₀ = shibataW a₁ b₀) :
    shibataQ (R := K) a₀ a₁ b₀ ∈ apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) := by
  have hv := shibataV_pos hb₀ a₀; have hv1_le_a0 := shibataV_sub_one_mul_le hb₀ a₀
  have ha0_lt := lt_of_le_of_lt ha (lt_mul_shibataV_of_eq hb₀ hvw)
  have ha1_lt := lt_mul_shibataV_of_eq hb₀ hvw
  by_cases hv2 : 2 ≤ shibataV a₀ b₀
  · have hm_v1 : (shibataV a₀ b₀ - 1) * b₀ = (shibataV a₀ b₀ - 1 - 1) * b₀ + b₀ := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have h := shibataSeries_mem_apolarAnnihilator (K := K) (a₀ := a₀) (a₁ := a₁) (b₀ := b₀)
      (p₀ := a₀ + 1 - (shibataV a₀ b₀ - 1) * b₀) (q₀ := a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀)
      (r := shibataV a₀ b₀ - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hrange : Finset.range (shibataV a₀ b₀) = Finset.range (shibataV a₀ b₀ - 1 + 1) :=
      congrArg Finset.range (by omega)
    have heq : shibataQ (R := K) a₀ a₁ b₀ =
        ∑ i ∈ Finset.range (shibataV a₀ b₀ - 1 + 1),
          C (((shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (shibataV a₀ b₀ - 1 - i) : ℕ) : K)) *
            X 0 ^ (a₀ + 1 - (shibataV a₀ b₀ - 1) * b₀ + i * b₀) *
            X 1 ^ (a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ + (shibataV a₀ b₀ - 1 - i) * b₀) := by
      rw [shibataQ_def, hrange]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      have hm : (shibataV a₀ b₀ - 1) * b₀ = (shibataV a₀ b₀ - 1 - i) * b₀ + i * b₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [show a₀ + 1 - (shibataV a₀ b₀ - 1 - i) * b₀ =
        a₀ + 1 - (shibataV a₀ b₀ - 1) * b₀ + i * b₀ by omega,
        show a₁ + 1 - i * b₀ = a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ + (shibataV a₀ b₀ - 1 - i) * b₀
          by omega]
    exact heq.symm ▸ h
  · have hv_eq1 : shibataV a₀ b₀ = 1 := by omega
    rw [mem_apolarAnnihilator_iff, shibataQ_def, binaryBinomial_eq_sub, hv_eq1]
    simp only [Nat.sub_self, zero_mul, Nat.sub_zero, Finset.range_one, Finset.sum_singleton,
      pow_zero, mul_one, Nat.cast_one, map_one, one_mul, map_sub]
    have h1 := diffOp_X0_pow_mul_X1_pow (K := K) (a₀ + 1) (a₁ + 1) (a₀ + b₀) a₁
    have h2 := diffOp_X0_pow_mul_X1_pow (K := K) (a₀ + 1) (a₁ + 1) a₀ (a₁ + b₀)
    rw [ite_eq_right (by omega)] at h1 h2; rw [h1, h2, sub_zero]

private lemma isRegular_fin2_of_coprime {K : Type*} [Field K]
    {g₀ g₁ : MvPolynomial (Fin 2) K} {d₀ d₁ : ℕ}
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁) (hg₀_ne : g₀ ≠ 0) (hg₁_ne : g₁ ≠ 0)
    (hcop : ∀ p : MvPolynomial (Fin 2) K, Irreducible p → p ∣ g₀ → p ∣ g₁ → False) :
    IsRegular (MvPolynomial (Fin 2) K) [g₀, g₁] := by
  let 𝒜 := homogeneousSubmodule (Fin 2) K
  have hpos : ∀ r ∈ [g₀, g₁], ∃ d ≥ 1, r ∈ 𝒜 d := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨d₀, hd₀, hg₀⟩
    · exact ⟨d₁, hd₁, hg₁⟩
  refine (isRegular_iff_isWeaklyRegular_of_gradedRing 𝒜 hpos).mpr ?_
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨fun a b h ↦ mul_left_cancel₀ hg₀_ne h, ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  have hmem : ∀ x : MvPolynomial (Fin 2) K,
      open Pointwise in
      x ∈ g₀ • (⊤ : Submodule (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) ↔ g₀ ∣ x := by
    intro x
    open Pointwise in
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, dvd_def]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩
  simp only [hmem]
  intro p ⟨q, hq⟩
  exact UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors
    (a := g₀) (b := g₁) (c := p) hg₀_ne (fun hr1 hr0 hr ↦ hcop _ hr.irreducible hr1 hr0)
    ⟨q, by rw [← smul_eq_mul, hq]⟩
private lemma monotone_pair {x y : ℕ} (h : x ≤ y) : Monotone ![x, y] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> simp [h]
private lemma isRegular_swap_fin2 {K : Type*} [Field K]
    {g₀ g₁ : MvPolynomial (Fin 2) K} {d₀ d₁ : ℕ}
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁)
    (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁)
    (hreg : IsRegular (MvPolynomial (Fin 2) K) (List.ofFn ![g₀, g₁])) :
    IsRegular (MvPolynomial (Fin 2) K) (List.ofFn ![g₁, g₀]) := by
  have hperm : (List.ofFn ![g₀, g₁]).Perm (List.ofFn ![g₁, g₀]) := by
    simp only [List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
    exact List.Perm.swap g₁ g₀ []
  exact hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin 2) K) hperm fun r hr ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; fin_cases i
    · exact ⟨d₀, hd₀, hg₀⟩
    · exact ⟨d₁, hd₁, hg₁⟩

private lemma isRegular_X0_pow_shibataM {K : Type*} [Field K] [CharZero K] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hvw : shibataV a₀ b₀ < shibataW a₁ b₀) :
    IsRegular (MvPolynomial (Fin 2) K) [X 0 ^ (a₀ + b₀ + 1), shibataM (R := K) a₀ a₁ b₀] := by
  have hM_ne : shibataM (R := K) a₀ a₁ b₀ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval ![0, 1]) h0
    rw [shibataM_eq_X1_pow_mul hb₀ hvw] at hev
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, one_mul, map_zero] at hev
    rw [eval_zero_one_shibataGeom hb₀] at hev
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne') hev
  refine isRegular_fin2_of_coprime (isHomogeneous_X_pow 0 (a₀ + b₀ + 1))
    (isHomogeneous_shibataM hb₀ hvw) (by omega) (by omega) (pow_ne_zero _ (X_ne_zero 0)) hM_ne
    fun q hq hq0 hq1 ↦ ?_
  have hX0_dvd_q : (X 0 : MvPolynomial (Fin 2) K) ∣ q := by
    rcases (prime_X_mvPoly 0).irreducible.dvd_iff.mp
      (hq.prime.dvd_of_dvd_pow hq0) with hqu | hass
    · exact absurd hqu hq.not_isUnit
    · exact hass.dvd
  obtain ⟨w, hw⟩ := dvd_trans hX0_dvd_q hq1
  have hev := congrArg (eval ![0, 1]) hw
  rw [shibataM_eq_X1_pow_mul hb₀ hvw] at hev
  simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, one_mul, zero_mul] at hev
  rw [eval_zero_one_shibataGeom hb₀] at hev
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne') hev

private lemma isRegular_shibataP_shibataQ {K : Type*} [Field K] [CharZero K] {a₀ a₁ b₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) (hvw : shibataV a₀ b₀ = shibataW a₁ b₀) :
    IsRegular (MvPolynomial (Fin 2) K)
      [shibataP (R := K) a₀ a₁ b₀, shibataQ (R := K) a₀ a₁ b₀] := by
  have hv := shibataV_pos hb₀ a₀; have hv1_le_a0 := shibataV_sub_one_mul_le hb₀ a₀
  have hc0 : (shibataC0 a₀ b₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (shibataC0_pos a₀ b₀).ne'
  have hc1 : (shibataC1 a₁ b₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (shibataC1_pos a₁ b₀).ne'
  have hP_ne : shibataP (R := K) a₀ a₁ b₀ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval ![0, 1]) h0
    rw [shibataP_eq_shibataGeom, eval_zero_one_shibataGeom hb₀, map_zero] at hev
    exact pow_ne_zero _ hc0 hev
  have hQ_ne : shibataQ (R := K) a₀ a₁ b₀ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval ![1, 1]) h0
    rw [shibataQ_eq_X0_X1_mul hb₀ ha] at hev
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, one_mul, mul_one, map_zero, shibataGeom, map_sum, eval_C] at hev
    have hpos : 0 < ∑ i ∈ Finset.range (shibataV a₀ b₀ - 1 + 1),
        shibataC1 a₁ b₀ ^ i * shibataC0 a₀ b₀ ^ (shibataV a₀ b₀ - 1 - i) :=
      Finset.sum_pos (fun i _ ↦ Nat.mul_pos (pow_pos (shibataC1_pos a₁ b₀) _)
        (pow_pos (shibataC0_pos a₀ b₀) _)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    norm_cast at hev; exact hpos.ne' hev
  refine isRegular_fin2_of_coprime (isHomogeneous_shibataP a₀ a₁ b₀)
    (isHomogeneous_shibataQ hb₀ ha) (Nat.mul_pos hv hb₀) (by omega) hP_ne hQ_ne
    fun q hq hqP hqQ ↦ ?_
  have hnot_X0_P : ¬ (X 0 : MvPolynomial (Fin 2) K) ∣ shibataP a₀ a₁ b₀ := fun ⟨u, hu⟩ ↦ by
    have hev := congrArg (eval ![0, 1]) hu
    rw [shibataP_eq_shibataGeom, eval_zero_one_shibataGeom hb₀, map_mul, eval_X,
      Matrix.cons_val_zero, zero_mul] at hev
    exact pow_ne_zero _ hc0 hev
  have hnot_X1_P : ¬ (X 1 : MvPolynomial (Fin 2) K) ∣ shibataP a₀ a₁ b₀ := fun ⟨u, hu⟩ ↦ by
    have hev := congrArg (eval ![1, 0]) hu
    rw [shibataP_eq_shibataGeom, eval_one_zero_shibataGeom hb₀, map_mul, eval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul] at hev
    exact pow_ne_zero _ hc1 hev
  have hq_not_X0 : ¬ q ∣ (X 0 : MvPolynomial (Fin 2) K) := fun hq0 ↦ by
    rcases (prime_X_mvPoly 0).irreducible.dvd_iff.mp hq0 with hqu | hass
    · exact hq.not_isUnit hqu
    · exact hnot_X0_P (dvd_trans hass.dvd hqP)
  have hq_not_X1 : ¬ q ∣ (X 1 : MvPolynomial (Fin 2) K) := fun hq1 ↦ by
    rcases (prime_X_mvPoly 1).irreducible.dvd_iff.mp hq1 with hqu | hass
    · exact hq.not_isUnit hqu
    · exact hnot_X1_P (dvd_trans hass.dvd hqP)
  rw [shibataQ_eq_X0_X1_mul hb₀ ha] at hqQ
  let c₀ : K := shibataC0 a₀ b₀; let c₁ : K := shibataC1 a₁ b₀
  let L : MvPolynomial (Fin 2) K := C c₁ * X 0 ^ b₀ - C c₀ * X 1 ^ b₀
  have hq_dvd_Q0 : q ∣ shibataGeom c₀ c₁ b₀ (shibataV a₀ b₀ - 1) := by
    rcases hq.prime.dvd_mul.mp hqQ with h01 | hQ0
    · rcases hq.prime.dvd_mul.mp h01 with h0 | h1
      · exact absurd (hq.prime.dvd_of_dvd_pow h0) hq_not_X0
      · exact absurd (hq.prime.dvd_of_dvd_pow h1) hq_not_X1
    · exact hQ0
  have hv1 : shibataV a₀ b₀ - 1 + 1 = shibataV a₀ b₀ := by omega
  have hq_dvd_H1 : q ∣ C (c₁ ^ (shibataV a₀ b₀ + 1)) * X 0 ^ ((shibataV a₀ b₀ + 1) * b₀) -
      C (c₀ ^ (shibataV a₀ b₀ + 1)) * X 1 ^ ((shibataV a₀ b₀ + 1) * b₀) := by
    rw [← shibataGeom_mul_binomial]
    exact dvd_mul_of_dvd_left (by simpa [shibataP_eq_shibataGeom] using hqP) _
  have hq_dvd_H0 : q ∣ C (c₁ ^ shibataV a₀ b₀) * X 0 ^ (shibataV a₀ b₀ * b₀) -
      C (c₀ ^ shibataV a₀ b₀) * X 1 ^ (shibataV a₀ b₀ * b₀) := by
    have hm := shibataGeom_mul_binomial c₀ c₁ b₀ (shibataV a₀ b₀ - 1)
    rw [hv1] at hm; rw [← hm]; exact dvd_mul_of_dvd_left hq_dvd_Q0 _
  have hid : (C (c₁ ^ (shibataV a₀ b₀ + 1)) * X 0 ^ ((shibataV a₀ b₀ + 1) * b₀) -
      C (c₀ ^ (shibataV a₀ b₀ + 1)) * X 1 ^ ((shibataV a₀ b₀ + 1) * b₀)) -
      (C c₀ * X 1 ^ b₀) * (C (c₁ ^ shibataV a₀ b₀) * X 0 ^ (shibataV a₀ b₀ * b₀) -
        C (c₀ ^ shibataV a₀ b₀) * X 1 ^ (shibataV a₀ b₀ * b₀)) =
      C (c₁ ^ shibataV a₀ b₀) * X 0 ^ (shibataV a₀ b₀ * b₀) * L := by
    have h1 : (shibataV a₀ b₀ + 1) * b₀ = shibataV a₀ b₀ * b₀ + b₀ := by rw [Nat.add_mul, one_mul]
    dsimp only [L]
    rw [h1, pow_add (X 0), pow_add (X 1), pow_succ c₁, pow_succ c₀, map_mul, map_mul]; ring
  have hq_dvd_L : q ∣ L := by
    have hq_dvd_prod : q ∣ C (c₁ ^ shibataV a₀ b₀) * X 0 ^ (shibataV a₀ b₀ * b₀) * L := by
      rw [← hid]; exact dvd_sub hq_dvd_H1 (dvd_mul_of_dvd_right hq_dvd_H0 _)
    rcases hq.prime.dvd_mul.mp hq_dvd_prod with h1 | hL
    · rcases hq.prime.dvd_mul.mp h1 with hc | hX0pow
      · exact absurd (isUnit_of_dvd_unit hc
          ((IsUnit.mk0 (c₁ ^ shibataV a₀ b₀) (pow_ne_zero _ hc1)).map C)) hq.not_isUnit
      · exact absurd (hq.prime.dvd_of_dvd_pow hX0pow) hq_not_X0
    · exact hL
  have hsqH1 := squarefree_binomial_X0_X1
    (pow_ne_zero (shibataV a₀ b₀ + 1) hc1) (pow_ne_zero (shibataV a₀ b₀ + 1) hc0)
    (N := (shibataV a₀ b₀ + 1) * b₀) (Nat.mul_pos (Nat.succ_pos _) hb₀)
  exact hq.not_isUnit (hsqH1 q (by
    rw [← shibataGeom_mul_binomial]
    exact mul_dvd_mul (by simpa [shibataP_eq_shibataGeom] using hqP) hq_dvd_L))

private lemma ideal_ofList_pair {R : Type*} [CommRing R] (a b : R) :
    Ideal.ofList [a, b] = Ideal.span {a, b} := by rw [Ideal.ofList]; congr 1; ext; simp

private lemma ideal_ofList_ofFn_pair {R : Type*} [CommRing R] (a b : R) :
    Ideal.ofList (List.ofFn ![a, b]) = Ideal.span {a, b} := by
  simp only [List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero]
  exact ideal_ofList_pair a b

/-- **Binary binomial apolar annihilator**: over a characteristic-zero field `K`, for
`F = x_0^{a_0} x_1^{a_1} (x_0^{b_0} - x_1^{b_0})` with `1 ≤ b₀` and `a₀ ≤ a₁`,
`F^⊥ = (X_0^{a_0 + b_0 + 1}, shibataM a₀ a₁ b₀)` if `v < w`, and
`F^⊥ = (shibataP a₀ a₁ b₀, shibataQ a₀ a₁ b₀)` if `v = w`. -/
theorem apolarAnnihilator_binaryBinomial {K : Type*} [Field K] [CharZero K]
    {a₀ a₁ b₀ : ℕ} (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) :
    apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) =
      if shibataV a₀ b₀ < shibataW a₁ b₀ then
        Ideal.span {X 0 ^ (a₀ + b₀ + 1), shibataM a₀ a₁ b₀}
      else
        Ideal.span {shibataP a₀ a₁ b₀, shibataQ a₀ a₁ b₀} := by
  have hF_hom := isHomogeneous_binaryBinomial (R := K) a₀ a₁ b₀
  have hF_ne := binaryBinomial_ne_zero (K := K) (a₀ := a₀) (a₁ := a₁) hb₀
  by_cases hvw : shibataV a₀ b₀ < shibataW a₁ b₀
  · rw [ite_eq_left hvw, ← ideal_ofList_pair]
    have hX0_mem : (X 0 ^ (a₀ + b₀ + 1) : MvPolynomial (Fin 2) K) ∈
        apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) := by
      rw [mem_apolarAnnihilator_iff, binaryBinomial_eq_sub, map_sub]
      have h1 := diffOp_X0_pow_mul_X1_pow (K := K) (a₀ + b₀ + 1) 0 (a₀ + b₀) a₁
      have h2 := diffOp_X0_pow_mul_X1_pow (K := K) (a₀ + b₀ + 1) 0 a₀ (a₁ + b₀)
      rw [pow_zero, mul_one, ite_eq_right (by omega)] at h1 h2; rw [h1, h2, sub_zero]
    exact apolarAnnihilator_eq_ofList_two_of_isRegular hF_hom hF_ne
      (isHomogeneous_X_pow 0 (a₀ + b₀ + 1)) (isHomogeneous_shibataM hb₀ hvw) (by omega)
      (isRegular_X0_pow_shibataM hb₀ hvw) (Ideal.span_le.mpr fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl; exacts [hX0_mem, shibataM_mem_apolarAnnihilator hb₀ hvw])
  · rw [ite_eq_right hvw, ← ideal_ofList_pair]
    have hvw_eq : shibataV a₀ b₀ = shibataW a₁ b₀ :=
      le_antisymm (shibataV_le_shibataW ha) (Nat.le_of_not_lt hvw)
    have hv := shibataV_pos hb₀ a₀; have hv1_le_a0 := shibataV_sub_one_mul_le hb₀ a₀
    have hdeg_sum : shibataV a₀ b₀ * b₀ + (a₀ + a₁ + 2 - (shibataV a₀ b₀ - 1) * b₀) =
        (a₀ + a₁ + b₀) + 2 := by
      have hm : shibataV a₀ b₀ * b₀ = (shibataV a₀ b₀ - 1) * b₀ + b₀ := by
        conv_lhs =>
          rw [show shibataV a₀ b₀ = (shibataV a₀ b₀ - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    exact apolarAnnihilator_eq_ofList_two_of_isRegular hF_hom hF_ne
      (isHomogeneous_shibataP a₀ a₁ b₀) (isHomogeneous_shibataQ hb₀ ha) hdeg_sum
      (isRegular_shibataP_shibataQ hb₀ ha hvw_eq) (Ideal.span_le.mpr fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [shibataP_mem_apolarAnnihilator hb₀ ha hvw_eq,
          shibataQ_mem_apolarAnnihilator hb₀ ha hvw_eq])

private lemma homog_pair {R : Type*} [CommRing R] {g₀ g₁ : MvPolynomial (Fin 2) R} {d₀ d₁ : ℕ}
    (hg₀ : g₀.IsHomogeneous d₀) (hg₁ : g₁.IsHomogeneous d₁) :
    ∀ i : Fin 2, (![g₀, g₁] i).IsHomogeneous (![d₀, d₁] i) := fun i ↦ by
  fin_cases i <;> simpa using ‹_›

/-- **Waring rank of binary binomials**: over an algebraically closed field `K` of characteristic
zero, for `F = x_0^{a_0} x_1^{a_1} (x_0^{b_0} - x_1^{b_0})` with `1 ≤ b₀` and `a₀ ≤ a₁`,
`waringRank F (a₀ + a₁ + b₀)` is given by the four-case classification in terms of
`v = shibataV a₀ b₀` and `w = shibataW a₁ b₀`. -/
theorem waringRank_binaryBinomial {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a₀ a₁ b₀ : ℕ} (hb₀ : 1 ≤ b₀) (ha : a₀ ≤ a₁) :
    waringRank (binaryBinomial (R := K) a₀ a₁ b₀) (a₀ + a₁ + b₀) =
      if shibataV a₀ b₀ < shibataW a₁ b₀ then
        if a₁ + 1 < a₀ + b₀ + 1 ∧ 2 ≤ a₁ + 1 - shibataV a₀ b₀ * b₀ then
          a₀ + b₀ + 1
        else
          a₁ + 1
      else
        if a₀ + a₁ + 2 - (shibataV a₀ b₀ - 1) * b₀ ≤ shibataV a₀ b₀ * b₀ ∧
            a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ ≤ 1 then
          a₀ + a₁ + 2 - (shibataV a₀ b₀ - 1) * b₀
        else
          shibataV a₀ b₀ * b₀ := by
  have hF_hom := isHomogeneous_binaryBinomial (R := K) a₀ a₁ b₀
  have hFperp := apolarAnnihilator_binaryBinomial (K := K) hb₀ ha
  by_cases hvw : shibataV a₀ b₀ < shibataW a₁ b₀
  · rw [ite_eq_left hvw] at hFperp ⊢
    let g₀ : MvPolynomial (Fin 2) K := X 0 ^ (a₀ + b₀ + 1); let g₁ := shibataM (R := K) a₀ a₁ b₀
    let d₀ : ℕ := a₀ + b₀ + 1; let d₁ : ℕ := a₁ + 1
    have hg₀_hom : g₀.IsHomogeneous d₀ := isHomogeneous_X_pow 0 d₀
    have hg₁_hom : g₁.IsHomogeneous d₁ := isHomogeneous_shibataM hb₀ hvw
    have hg₀_nsq : ¬ Squarefree g₀ := by
      rw [not_squarefree_iff_exists_isHomogeneous_sq_mul hg₀_hom]
      exact ⟨1, X 0, X 0 ^ (a₀ + b₀ - 1), isHomogeneous_X K 0, le_rfl, by
        dsimp only [g₀, d₀]; rw [← pow_add]; congr 1; omega⟩
    have hreg01 : IsRegular (MvPolynomial (Fin 2) K) (List.ofFn ![g₀, g₁]) := by
      simpa [List.ofFn_succ] using isRegular_X0_pow_shibataM (K := K) hb₀ hvw
    have hreg10 := isRegular_swap_fin2 hg₀_hom hg₁_hom (by omega) (by omega) hreg01
    have hFperp01 : apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) =
        Ideal.ofList (List.ofFn ![g₀, g₁]) := by rw [hFperp, ideal_ofList_ofFn_pair]
    have hFperp10 : apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) =
        Ideal.ofList (List.ofFn ![g₁, g₀]) := by rw [hFperp, ideal_ofList_ofFn_pair, Set.pair_comm]
    by_cases hcond : a₁ + 1 < a₀ + b₀ + 1 ∧ 2 ≤ a₁ + 1 - shibataV a₀ b₀ * b₀
    · rw [ite_eq_left hcond]
      have hg₁_nsq : ¬ Squarefree g₁ := by rw [squarefree_shibataM_iff hb₀ hvw]; omega
      simpa [Fin.prod_univ_one, d₀] using waringRank_eq_prod_of_completeIntersection (n := 1)
        hF_hom (homog_pair hg₁_hom hg₀_hom) (monotone_pair (by omega)) hreg10 hFperp10 (k := 0)
        hg₁_nsq (isReduced_proj_prefixHomogIdeal_zero (homog_pair hg₁_hom hg₀_hom) hreg10)
    · rw [ite_eq_right hcond]
      by_cases hd01 : a₀ + b₀ + 1 ≤ a₁ + 1
      · simpa [Fin.prod_univ_one, d₁] using waringRank_eq_prod_of_completeIntersection (n := 1)
          hF_hom (homog_pair hg₀_hom hg₁_hom) (monotone_pair hd01) hreg01 hFperp01 (k := 0)
          hg₀_nsq (isReduced_proj_prefixHomogIdeal_zero (homog_pair hg₀_hom hg₁_hom) hreg01)
      · have hg₁_sq : Squarefree g₁ := (squarefree_shibataM_iff hb₀ hvw).mpr (by omega)
        simpa [Fin.prod_univ_one, d₁] using waringRank_eq_prod_of_completeIntersection (n := 1)
          hF_hom (homog_pair hg₁_hom hg₀_hom) (monotone_pair (by omega)) hreg10 hFperp10 (k := 1)
          hg₀_nsq (isReduced_proj_prefixHomogIdeal_one_of_squarefree le_rfl
            (homog_pair hg₁_hom hg₀_hom) hreg10 hg₁_sq)
  · rw [ite_eq_right hvw] at hFperp ⊢
    have hvw_eq : shibataV a₀ b₀ = shibataW a₁ b₀ :=
      le_antisymm (shibataV_le_shibataW ha) (Nat.le_of_not_lt hvw)
    let P := shibataP (R := K) a₀ a₁ b₀; let Q := shibataQ (R := K) a₀ a₁ b₀
    let dP : ℕ := shibataV a₀ b₀ * b₀; let dQ : ℕ := a₀ + a₁ + 2 - (shibataV a₀ b₀ - 1) * b₀
    have hv := shibataV_pos hb₀ a₀; have hv1_le_a0 := shibataV_sub_one_mul_le hb₀ a₀
    have hP_hom : P.IsHomogeneous dP := isHomogeneous_shibataP a₀ a₁ b₀
    have hQ_hom : Q.IsHomogeneous dQ := isHomogeneous_shibataQ hb₀ ha
    have hregPQ : IsRegular (MvPolynomial (Fin 2) K) (List.ofFn ![P, Q]) := by
      simpa [List.ofFn_succ] using isRegular_shibataP_shibataQ (K := K) hb₀ ha hvw_eq
    have hregQP := isRegular_swap_fin2 hP_hom hQ_hom (Nat.mul_pos hv hb₀) (by omega) hregPQ
    have hFperpPQ := hFperp.trans (ideal_ofList_ofFn_pair P Q).symm
    have hFperpQP : apolarAnnihilator (binaryBinomial (R := K) a₀ a₁ b₀) =
        Ideal.ofList (List.ofFn ![Q, P]) := by rw [hFperp, ideal_ofList_ofFn_pair, Set.pair_comm]
    by_cases hcond : dQ ≤ dP ∧ a₁ + 1 - (shibataV a₀ b₀ - 1) * b₀ ≤ 1
    · rw [ite_eq_left hcond]; simpa [Fin.prod_univ_one, dQ] using
        waringRank_eq_prod_init_of_isReduced_prefix (n := 1) hF_hom (homog_pair hQ_hom hP_hom)
          (monotone_pair hcond.1) hregQP hFperpQP (isReduced_proj_prefixHomogIdeal_one_of_squarefree
            le_rfl (homog_pair hQ_hom hP_hom) hregQP
            ((squarefree_shibataQ_iff hb₀ ha).mpr hcond.2))
    · rw [ite_eq_right hcond]
      by_cases hdPQ : dP ≤ dQ
      · simpa [Fin.prod_univ_one, dP] using waringRank_eq_prod_init_of_isReduced_prefix (n := 1)
          hF_hom (homog_pair hP_hom hQ_hom) (monotone_pair hdPQ) hregPQ hFperpPQ
          (isReduced_proj_prefixHomogIdeal_one_of_squarefree le_rfl (homog_pair hP_hom hQ_hom)
            hregPQ (squarefree_shibataP hb₀))
      · have hQ_nsq : ¬ Squarefree Q := by rw [squarefree_shibataQ_iff hb₀ ha]; omega
        simpa [Fin.prod_univ_one, dP] using waringRank_eq_prod_of_completeIntersection (n := 1)
          hF_hom (homog_pair hQ_hom hP_hom) (monotone_pair (by omega)) hregQP hFperpQP (k := 0)
          hQ_nsq (isReduced_proj_prefixHomogIdeal_zero (homog_pair hQ_hom hP_hom) hregQP)
end BinaryBinomial
end Papers.arxiv_2610_18346
