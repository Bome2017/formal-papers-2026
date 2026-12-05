module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Xie, "Derivative and multiplicity loci
   of elementary symmetric polynomials in positive characteristic", arXiv:2610.00259,
   https://arxiv.org/abs/2610.00259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00259.Defs

import Mathlib.Data.Nat.Choose.Lucas

/-!
# Translation Stabilizer and Frobenius Normal Form (Section 5)

This module formalizes Section 5 of Ying Xie, *Derivative and multiplicity loci of elementary
symmetric polynomials in positive characteristic* (`arXiv:2610.00259`):

- Characteristic-$p$ binomial coefficient identities corresponding to
  $(1 - z)^{-L} = (1 - z^Q)^{-u}$ where $L = n - d + 1$, $Q = p^{v_p(L)}$, and $u = L / Q$.
- Evaluation of squarefree higher partial derivatives $\partial_I e_d$ on constant vectors and the
  scheme-theoretic equality $\mathcal{T} = Z_d(e_d)$ (`main.tex:550, 571-576`).
- Proposition 5.1 (`prop:stabilizer`, `main.tex:546-585`): functor-of-points classification,
  explicit defining ideals, and coordinate rings of $\mathcal{T} = Z_d(e_d)$ in positive
  characteristic ($Q \le d$ and $Q > d$) and in characteristic zero.
- The normal-form coordinate automorphism and Frobenius normal form (`eq:normal`,
  `main.tex:590-602`), with specializations for $Q > d$ and $Q = d$.
- Corollary 5.2 (`cor:gradientfibers`, `main.tex:604-619`): vanishing of gradient fibers off the
  zero-sum hyperplane and the affine-line product decomposition of gradient fibers when $Q \ge d$.
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial

/-! ## Part A: Binomial Identities in Characteristic $p$ -/

private theorem natCast_eq_of_intModEq {R : Type*} [CommRing R] {p m k : ℕ} [CharP R p]
    (h : (m : ℤ) ≡ (k : ℤ) [ZMOD (p : ℤ)]) : (m : R) = (k : R) := by
  rw [CharP.cast_eq_mod R p m, CharP.cast_eq_mod R p k, Int.natCast_modEq_iff.mp h]

private theorem add_mul_pow_div_pow_mod {p a i k r : ℕ} (hp : 0 < p) (hi : i < a) :
    (p ^ a * k + r) / p ^ i % p = r / p ^ i % p := by
  have hpow : p ^ a = p ^ i * (p * p ^ (a - 1 - i)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, mul_assoc, Nat.mul_add_div (Nat.pow_pos hp), mul_assoc, Nat.mul_add_mod]

private theorem exists_digit_lt_of_pos_lt_pow {p a r : ℕ} (hp : p.Prime)
    (hr0 : 0 < r) (hra : r < p ^ a) :
    ∃ i < a, (r - 1) / p ^ i % p < r / p ^ i % p := by
  let j := padicValNat p r
  have hj_dvd : p ^ j ∣ r := by
    change p ^ padicValNat p r ∣ r
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p r
  have hj_lt : j < a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    (lt_of_le_of_lt (Nat.le_of_dvd hr0 hj_dvd) hra)
  have hr_eq : p ^ j * (r / p ^ j) = r := Nat.mul_div_cancel' hj_dvd
  have hq_pos : 0 < r / p ^ j := Nat.div_pos (Nat.le_of_dvd hr0 hj_dvd) (Nat.pow_pos hp.pos)
  have hnot_dvd : ¬ p ∣ r / p ^ j := by
    intro h
    have hmul : p ^ (padicValNat p r + 1) ∣ r := by
      rw [pow_succ, show p ^ padicValNat p r = p ^ j from rfl, ← hr_eq]
      exact mul_dvd_mul_left _ h
    rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity hp.ne_one hr0.ne'] at hmul
    omega
  have hd_pos : 0 < r / p ^ j % p :=
    Nat.pos_of_ne_zero fun h => hnot_dvd (Nat.dvd_of_mod_eq_zero h)
  have hd_lt : r / p ^ j % p < p := Nat.mod_lt _ hp.pos
  have hsub_div : (r - 1) / p ^ j = r / p ^ j - 1 := by
    have h1 : r - 1 = p ^ j * (r / p ^ j - 1) + (p ^ j - 1) := by
      have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
      have : p ^ j * (r / p ^ j - 1) + p ^ j = p ^ j * (r / p ^ j) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
      omega
    rw [h1, Nat.mul_add_div (Nat.pow_pos hp.pos),
      Nat.div_eq_of_lt (Nat.sub_lt (Nat.pow_pos hp.pos) Nat.one_pos), add_zero]
  have hsub_mod : (r / p ^ j - 1) % p = r / p ^ j % p - 1 := by
    have hdiv : r / p ^ j = p * (r / p ^ j / p) + r / p ^ j % p :=
      (Nat.div_add_mod (r / p ^ j) p).symm
    have h2 : r / p ^ j - 1 = p * (r / p ^ j / p) + (r / p ^ j % p - 1) := by omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨j, hj_lt, by rw [hsub_div, hsub_mod]; omega⟩

/-- If $1 \le h$ and $Q \nmid h$, then $\binom{L + h - 1}{h} = 0$ in any commutative ring of
characteristic $p$ (`main.tex:561-566`). -/
theorem choose_add_sub_one_eq_zero_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [hp : Fact p.Prime] (n d : ℕ) {h : ℕ} (hh : 1 ≤ h) (hndvd : ¬ paramQ p n d ∣ h) :
    ((Nat.choose (paramL n d + h - 1) h : ℕ) : R) = 0 := by
  let a := padicValNat p (paramL n d)
  let Q := paramQ p n d
  let u := paramL n d / Q
  have hQ_eq : Q = p ^ a := paramQ_def p n d
  have hL : paramL n d = Q * u := (paramQ_mul_div_eq_paramL p n d).symm
  have hr_pos : 0 < h % Q := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : h % Q < p ^ a := by rw [← hQ_eq]; exact Nat.mod_lt h (paramQ_pos hp.out.pos n d)
  obtain ⟨j, hj_lt, hj_digit⟩ := exists_digit_lt_of_pos_lt_pow hp.out hr_pos hr_lt
  have hdecomp_h : h = p ^ a * (h / Q) + h % Q := by
    rw [← hQ_eq]; exact (Nat.div_add_mod h Q).symm
  have hdecomp_num : paramL n d + h - 1 = p ^ a * (u + h / Q) + (h % Q - 1) := by
    have hsum : paramL n d + h = p ^ a * (u + h / Q) + h % Q := by
      have hL' : paramL n d = p ^ a * u := by rw [hL, hQ_eq]
      calc paramL n d + h = p ^ a * u + (p ^ a * (h / Q) + h % Q) := by
            rw [hL']; exact congrArg (p ^ a * u + ·) hdecomp_h
        _ = p ^ a * (u + h / Q) + h % Q := by ring
    omega
  have hd1 : (paramL n d + h - 1) / p ^ j % p = (h % Q - 1) / p ^ j % p := by
    rw [hdecomp_num, add_mul_pow_div_pow_mod hp.out.pos hj_lt]
  have hd2 : h / p ^ j % p = (h % Q) / p ^ j % p := by
    conv_lhs => rw [hdecomp_h]
    exact add_mul_pow_div_pow_mod hp.out.pos hj_lt
  have hmod := Choose.choose_modEq_choose_mul_prod_range_choose
    (n := paramL n d + h - 1) (k := h) (p := p) a
  have hprod_zero :
      ∏ i ∈ Finset.range a,
        Nat.choose ((paramL n d + h - 1) / p ^ i % p) (h / p ^ i % p) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hj_lt) ?_
    rw [hd1, hd2]
    exact Nat.choose_eq_zero_of_lt hj_digit
  rw [hprod_zero, Nat.cast_zero, mul_zero] at hmod
  simpa using natCast_eq_of_intModEq (R := R) (k := 0) hmod

/-- For every $b \ge 0$, $\binom{L + bQ - 1}{bQ} = \binom{u + b - 1}{b}$ in any commutative ring
of characteristic $p$, where $u = L / Q$ (`main.tex:561-566, 593-595`). -/
theorem choose_add_sub_one_mul_paramQ_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [hp : Fact p.Prime] (n d b : ℕ) :
    ((Nat.choose (paramL n d + b * paramQ p n d - 1) (b * paramQ p n d) : ℕ) : R) =
      ((Nat.choose (paramL n d / paramQ p n d + b - 1) b : ℕ) : R) := by
  cases b with
  | zero => simp
  | succ b =>
    let a := padicValNat p (paramL n d)
    let Q := paramQ p n d
    let u := paramL n d / Q
    have hQ_eq : Q = p ^ a := paramQ_def p n d
    have hQ_pos : 0 < Q := paramQ_pos hp.out.pos n d
    have hL : paramL n d = Q * u := (paramQ_mul_div_eq_paramL p n d).symm
    have hu_pos : 0 < u :=
      Nat.div_pos (Nat.le_of_dvd (paramL_pos n d) (paramQ_dvd_paramL p n d)) hQ_pos
    have hdiv_den : (b + 1) * Q / p ^ a = b + 1 := by rw [← hQ_eq, Nat.mul_div_cancel _ hQ_pos]
    have hdiv_num : (paramL n d + (b + 1) * Q - 1) / p ^ a = u + (b + 1) - 1 := by
      have hdecomp : paramL n d + (b + 1) * Q - 1 = Q * (u + b) + (Q - 1) := by
        rw [hL]; have : Q * u + (b + 1) * Q = Q * (u + b) + Q := by ring
        omega
      rw [hdecomp, ← hQ_eq, Nat.mul_add_div hQ_pos,
        Nat.div_eq_of_lt (Nat.sub_lt hQ_pos Nat.one_pos), add_zero]
      omega
    have hprod_one :
        ∏ i ∈ Finset.range a,
          Nat.choose ((paramL n d + (b + 1) * Q - 1) / p ^ i % p)
            (((b + 1) * Q) / p ^ i % p) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have h1 : (b + 1) * Q = p ^ a * (b + 1) + 0 := by rw [← hQ_eq, mul_comm, add_zero]
      rw [h1, add_mul_pow_div_pow_mod hp.out.pos (Finset.mem_range.mp hi)]
      simp
    have hmod := Choose.choose_modEq_choose_mul_prod_range_choose
      (n := paramL n d + (b + 1) * Q - 1) (k := (b + 1) * Q) (p := p) a
    rw [hdiv_num, hdiv_den, hprod_one, Nat.cast_one, mul_one] at hmod
    exact natCast_eq_of_intModEq (R := R) hmod

/-- The leading binomial coefficient $\binom{L + Q - 1}{Q} = u = L / Q$ is nonzero in any field
of characteristic $p$ (`main.tex:565-566`). -/
theorem choose_add_sub_one_paramQ_ne_zero {K : Type*} [Field K] {p : ℕ} [CharP K p]
    [hp : Fact p.Prime] (n d : ℕ) :
    ((Nat.choose (paramL n d + paramQ p n d - 1) (paramQ p n d) : ℕ) : K) ≠ 0 := by
  have h1 := choose_add_sub_one_mul_paramQ_charP (R := K) (p := p) n d 1
  simp only [one_mul, Nat.add_sub_cancel, Nat.choose_one_right] at h1
  rw [h1]
  exact fun h0 => not_dvd_paramL_div_paramQ hp.out n d ((CharP.cast_eq_zero_iff K p _).mp h0)

/-! ## Part B: Derivatives on Constant Vectors and Proposition 5.1 -/

private theorem aeval_vanish_span_iff {σ K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (S : Set (MvPolynomial σ K)) (v : σ → A) :
    (∀ f ∈ Ideal.span S, MvPolynomial.aeval v f = 0) ↔ ∀ f ∈ S, MvPolynomial.aeval v f = 0 :=
  ⟨fun h f hf => h f (Ideal.subset_span hf), fun h _ hf =>
    (Ideal.span_le.mpr (fun g hg => h g hg) :
      Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval v : MvPolynomial σ K →ₐ[K] A).toRingHom) hf⟩

/-- Evaluation of $\partial_I e_d$ at a constant vector $(t, \ldots, t)$ equals
$\binom{n - |I|}{d - |I|} t^{d - |I|}$ whenever $|I| \le d$ (`main.tex:557-560`). -/
theorem eval_pderivFinset_esymm_const {A : Type*} [CommRing A] {n d : ℕ}
    {I : Finset (Fin n)} (hI : I.card ≤ d) (t : A) :
    MvPolynomial.eval (fun _ : Fin n => t) (pderivFinset I (MvPolynomial.esymm (Fin n) A d)) =
      (Nat.choose (n - I.card) (d - I.card) : A) * t ^ (d - I.card) := by
  rw [pderivFinset_esymm_of_le hI, esymmSubset_def, map_sum]
  have hterm : ∀ J ∈ Iᶜ.powersetCard (d - I.card),
      MvPolynomial.eval (fun _ : Fin n => t)
        (∏ i ∈ J, (MvPolynomial.X i : MvPolynomial (Fin n) A)) = t ^ (d - I.card) := by
    intro J hJ
    rw [map_prod]
    simp only [MvPolynomial.eval_X, Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]

/-- A vector $v \in A^n$ lies in the translation stabilizer $\mathcal{T}(A)$ if and only if
$(\partial_I e_d)(v) = 0$ for every $I \subseteq [n]$ with $|I| < d$ (`main.tex:571-576`). -/
theorem mem_translationStabilizer_iff_eval_pderivFinset {A : Type*} [CommRing A]
    {n d : ℕ} {v : Fin n → A} :
    v ∈ translationStabilizer A n d ↔
      ∀ I : Finset (Fin n), I.card < d →
        MvPolynomial.eval v (pderivFinset I (MvPolynomial.esymm (Fin n) A d)) = 0 := by
  rw [mem_translationStabilizer_iff]
  have hzero : MvPolynomial.taylor (0 : Fin n → A) (MvPolynomial.esymm (Fin n) A d) =
      MvPolynomial.esymm (Fin n) A d := by
    simp [MvPolynomial.taylor_apply, MvPolynomial.aeval_X_left]
  have heq : MvPolynomial.taylor v (MvPolynomial.esymm (Fin n) A d) =
      MvPolynomial.esymm (Fin n) A d ↔
      ∀ u : Fin n →₀ ℕ,
        (MvPolynomial.taylor v (MvPolynomial.esymm (Fin n) A d)).coeff u =
          (MvPolynomial.taylor (0 : Fin n → A) (MvPolynomial.esymm (Fin n) A d)).coeff u := by
    rw [hzero, MvPolynomial.ext_iff]
  rw [heq]
  have heval0 : ∀ I : Finset (Fin n), I.card < d →
      MvPolynomial.eval (0 : Fin n → A) (pderivFinset I (MvPolynomial.esymm (Fin n) A d)) = 0 := by
    intro I hI
    have h0 := eval_pderivFinset_esymm_const (A := A) (I := I) hI.le (0 : A)
    rwa [zero_pow (by omega), mul_zero] at h0
  constructor
  · intro h I hI
    let u : Fin n →₀ ℕ := ∑ i ∈ I, Finsupp.single i 1
    have hu_apply : ∀ i, u i = if i ∈ I then 1 else 0 := fun i => by
      simp [u, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
    have hu1 : ∀ i, u i ≤ 1 := fun i => by rw [hu_apply]; split_ifs <;> omega
    have hsupp : u.support = I := by ext i; simp [Finsupp.mem_support_iff, hu_apply]
    have hcoeff := h u
    rw [coeff_taylor_esymm, coeff_taylor_esymm] at hcoeff
    simp only [hu1, hsupp, implies_true, ↓reduceIte] at hcoeff
    exact hcoeff.trans (heval0 I hI)
  · intro h u
    rw [coeff_taylor_esymm, coeff_taylor_esymm]
    split_ifs with hu
    · by_cases hlt : u.support.card < d
      · rw [h u.support hlt, heval0 u.support hlt]
      · by_cases heq_c : u.support.card = d
        · rw [pderivFinset_esymm_of_le heq_c.le, heq_c, Nat.sub_self, esymmSubset_zero,
            map_one, map_one]
        · rw [pderivFinset_esymm_of_gt (by omega), map_zero, map_zero]
    · rfl

/-- Scheme-theoretic equality $\mathcal{T} = Z_d(e_d)$ via the functor of points: for every
$K$-algebra $A$ and $v \in A^n$, $v \in \mathcal{T}(A)$ iff $v$ annihilates the defining ideal
`multIdeal K n d d` of $Z_d(e_d)$ (`main.tex:550, 571-576`). -/
theorem mem_translationStabilizer_iff_mem_zeroLocus_multIdeal {K A : Type*} [CommRing K]
    [CommRing A] [Algebra K A] {n d : ℕ} {v : Fin n → A} :
    v ∈ translationStabilizer A n d ↔
      ∀ f ∈ multIdeal K n d d, MvPolynomial.aeval v f = 0 := by
  rw [mem_translationStabilizer_iff_eval_pderivFinset, multIdeal_def, aeval_vanish_span_iff]
  have hmap : ∀ I : Finset (Fin n),
      MvPolynomial.eval v (pderivFinset I (MvPolynomial.esymm (Fin n) A d)) =
        MvPolynomial.aeval v (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) := fun I => by
    rw [← esymmSubset_univ A, ← esymmSubset_map (algebraMap K A), esymmSubset_univ K,
      pderivFinset_map, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  simp_rw [hmap]
  exact ⟨by rintro h _ ⟨I, hI, rfl⟩; exact h I hI, fun h I hI => h _ ⟨I, hI, rfl⟩⟩

private theorem X_sub_X_mem_multIdeal {K : Type*} [CommRing K] {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) (i j : Fin n) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) K) ∈ multIdeal K n d d := by
  by_cases hij : i = j
  · subst hij; rw [sub_self]; exact Ideal.zero_mem _
  · let S : Finset (Fin n) := (Finset.univ.erase j).erase i
    have hScard : S.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (s := S) (n := d - 2) (by omega)
    have hiT : i ∉ T := fun h => (Finset.notMem_erase i _) (hTS h)
    have hjT : j ∉ T := fun h => (Finset.notMem_erase j _) (Finset.erase_subset i _ (hTS h))
    have hdiff := pderivFinset_insert_sub_pderivFinset_insert (R := K) (T := T)
      hjT hiT (Ne.symm hij) (d := d) (by omega)
    have hcard_ji : (insert j (insert i T)).card = d := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hij, hjT]),
        Finset.card_insert_of_notMem hiT, hTcard]
      omega
    rw [pderivFinset_esymm_of_le hcard_ji.le, hcard_ji, Nat.sub_self,
      esymmSubset_zero, mul_one] at hdiff
    rw [← hdiff]
    refine Ideal.sub_mem _ ?_ ?_
    · rw [multIdeal_def]
      exact Ideal.subset_span ⟨insert j T, by rw [Finset.card_insert_of_notMem hjT, hTcard]; omega,
        rfl⟩
    · rw [multIdeal_def]
      exact Ideal.subset_span ⟨insert i T, by rw [Finset.card_insert_of_notMem hiT, hTcard]; omega,
        rfl⟩

private theorem sub_aeval_const_mem_diagIdeal {K : Type*} [CommRing K] {n : ℕ} (j₀ : Fin n)
    (f : MvPolynomial (Fin n) K) :
    f - MvPolynomial.aeval (fun _ : Fin n => (MvPolynomial.X j₀ : MvPolynomial (Fin n) K)) f ∈
      Ideal.span { g | ∃ i : Fin n, g = MvPolynomial.X i - MvPolynomial.X j₀ } := by
  let J : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span { g | ∃ i : Fin n, g = MvPolynomial.X i - MvPolynomial.X j₀ }
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hcomp : Ideal.Quotient.mkₐ K J =
      (Ideal.Quotient.mkₐ K J).comp
        (MvPolynomial.aeval (fun _ : Fin n => (MvPolynomial.X j₀ : MvPolynomial (Fin n) K))) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  exact AlgHom.congr_fun hcomp f

private theorem diagIdeal_eq_castSucc {K : Type*} [CommRing K] (m : ℕ) :
    Ideal.span { g : MvPolynomial (Fin (m + 1)) K |
      ∃ i : Fin (m + 1), g = MvPolynomial.X i - MvPolynomial.X (Fin.last m) } =
    Ideal.span { g : MvPolynomial (Fin (m + 1)) K |
      ∃ i : Fin m, g = MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) } := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact Fin.lastCases (by rw [sub_self]; exact Ideal.zero_mem _)
      (fun k => Ideal.subset_span ⟨k, rfl⟩) i
  · exact Ideal.span_mono fun _ ⟨k, h⟩ => ⟨k.castSucc, h⟩

private theorem pderivFinset_esymm_sub_const_mem_diagIdeal {K : Type*} [CommRing K]
    {n d : ℕ} (hdn : d ≤ n) (j₀ : Fin n) {I : Finset (Fin n)} (hI : I.card < d) :
    pderivFinset I (MvPolynomial.esymm (Fin n) K d) -
      MvPolynomial.C ((Nat.choose (paramL n d + (d - I.card) - 1) (d - I.card) : ℕ) : K) *
        (MvPolynomial.X j₀) ^ (d - I.card) ∈
      Ideal.span { g | ∃ i : Fin n, g = MvPolynomial.X i - MvPolynomial.X j₀ } := by
  have hsub := sub_aeval_const_mem_diagIdeal j₀
    (pderivFinset I (MvPolynomial.esymm (Fin n) K d))
  have heval :
      MvPolynomial.aeval (fun _ : Fin n => (MvPolynomial.X j₀ : MvPolynomial (Fin n) K))
        (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) =
      MvPolynomial.C ((Nat.choose (paramL n d + (d - I.card) - 1) (d - I.card) : ℕ) : K) *
        (MvPolynomial.X j₀) ^ (d - I.card) := by
    have hmap : MvPolynomial.eval (fun _ : Fin n => (MvPolynomial.X j₀ : MvPolynomial (Fin n) K))
        (pderivFinset I (MvPolynomial.esymm (Fin n) (MvPolynomial (Fin n) K) d)) =
        MvPolynomial.aeval (fun _ : Fin n => (MvPolynomial.X j₀ : MvPolynomial (Fin n) K))
          (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) := by
      rw [← esymmSubset_univ (MvPolynomial (Fin n) K), ← esymmSubset_map MvPolynomial.C,
        esymmSubset_univ K, pderivFinset_map, MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl
    rw [← hmap, eval_pderivFinset_esymm_const (A := MvPolynomial (Fin n) K) hI.le
      (MvPolynomial.X j₀)]
    have hidx : n - I.card = paramL n d + (d - I.card) - 1 := by rw [paramL_def]; omega
    rw [hidx, map_natCast]
  rwa [heval] at hsub

private theorem ker_aeval_zero_eq_span_X {K : Type*} [CommRing K] (n : ℕ) :
    RingHom.ker (MvPolynomial.aeval (0 : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] K).toRingHom =
      Ideal.span { f | ∃ i : Fin n, f = MvPolynomial.X i } := by
  let φ : MvPolynomial (Fin n) K →ₐ[K] K := MvPolynomial.aeval (0 : Fin n → K)
  let J : Ideal (MvPolynomial (Fin n) K) := Ideal.span { g | ∃ i : Fin n, g = MvPolynomial.X i }
  apply le_antisymm
  · intro f hf
    have hdiff : f - MvPolynomial.C (φ f) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hcomp : Ideal.Quotient.mkₐ K J =
          (Ideal.Quotient.mkₐ K J).comp ((Algebra.ofId K (MvPolynomial (Fin n) K)).comp φ) := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, Pi.zero_apply, map_zero,
          Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      exact AlgHom.congr_fun hcomp f
    have hf0 : φ f = 0 := hf
    simpa [hf0] using hdiff
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp

/-- Explicit defining ideal of $Z_d(e_d)$ in characteristic $p$ when $Q \le d$:
$(x_1 - x_n, \ldots, x_{n-1} - x_n, x_n^Q)$ (`main.tex:578-585`). -/
theorem multIdeal_top_eq_charP_le {K : Type*} [Field K] {p m d : ℕ} [CharP K p]
    [hp : Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1) (hQ : paramQ p (m + 1) d ≤ d) :
    multIdeal K (m + 1) d d =
      Ideal.span ({ f | ∃ i : Fin m,
          f = MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) } ∪
        { (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^
            paramQ p (m + 1) d }) := by
  let Sdiag : Set (MvPolynomial (Fin (m + 1)) K) :=
    { f | ∃ i : Fin m, f = MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) }
  let Q := paramQ p (m + 1) d
  let J := Ideal.span (Sdiag ∪ { MvPolynomial.X (Fin.last m) ^ Q })
  apply le_antisymm
  · rw [multIdeal_def, Ideal.span_le]
    rintro f ⟨I, hI, rfl⟩
    have hmem := pderivFinset_esymm_sub_const_mem_diagIdeal (K := K) hdn (Fin.last m) hI
    rw [diagIdeal_eq_castSucc] at hmem
    have hmemJ : pderivFinset I (MvPolynomial.esymm (Fin (m + 1)) K d) -
        MvPolynomial.C ((Nat.choose (paramL (m + 1) d + (d - I.card) - 1) (d - I.card) : ℕ) : K) *
          (MvPolynomial.X (Fin.last m)) ^ (d - I.card) ∈ J :=
      Ideal.span_mono (Set.subset_union_left : Sdiag ⊆ Sdiag ∪ _) hmem
    have hterm :
        MvPolynomial.C ((Nat.choose (paramL (m + 1) d + (d - I.card) - 1) (d - I.card) : ℕ) : K) *
          (MvPolynomial.X (Fin.last m)) ^ (d - I.card) ∈ J := by
      by_cases hdvd : Q ∣ (d - I.card)
      · have hle : Q ≤ d - I.card := Nat.le_of_dvd (by omega) hdvd
        have hpow : (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ (d - I.card) =
            MvPolynomial.X (Fin.last m) ^ (d - I.card - Q) *
              MvPolynomial.X (Fin.last m) ^ Q := by rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, ← mul_assoc]
        exact Ideal.mul_mem_left J _ (Ideal.subset_span (Set.mem_union_right _ rfl))
      · rw [choose_add_sub_one_eq_zero_charP (R := K) (p := p) (m + 1) d (by omega) hdvd,
          map_zero, zero_mul]
        exact Ideal.zero_mem J
    have hadd := Ideal.add_mem J hmemJ hterm
    rwa [sub_add_cancel] at hadd
  · rw [Ideal.span_le]
    rintro f (⟨i, rfl⟩ | rfl)
    · exact X_sub_X_mem_multIdeal hd hdn i.castSucc (Fin.last m)
    · have hQ_pos : 0 < Q := paramQ_pos hp.out.pos (m + 1) d
      obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (m + 1)))) (n := d - Q) (by simp; omega)
      have hIlt : I.card < d := by omega
      have hmem := pderivFinset_esymm_sub_const_mem_diagIdeal (K := K) hdn (Fin.last m) hIlt
      rw [diagIdeal_eq_castSucc, show d - I.card = Q by omega] at hmem
      have hdiag_le : Ideal.span Sdiag ≤ multIdeal K (m + 1) d d :=
        Ideal.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ X_sub_X_mem_multIdeal hd hdn i.castSucc (Fin.last m)
      have hpderiv_mem : pderivFinset I (MvPolynomial.esymm (Fin (m + 1)) K d) ∈
          multIdeal K (m + 1) d d := by rw [multIdeal_def]; exact Ideal.subset_span ⟨I, hIlt, rfl⟩
      have hmul_mem :
          MvPolynomial.C ((Nat.choose (paramL (m + 1) d + Q - 1) Q : ℕ) : K) *
            (MvPolynomial.X (Fin.last m)) ^ Q ∈ multIdeal K (m + 1) d d := by
        simpa using Ideal.sub_mem _ hpderiv_mem (hdiag_le hmem)
      have hc_ne := choose_add_sub_one_paramQ_ne_zero (K := K) (p := p) (m + 1) d
      have hscaled := Ideal.mul_mem_left (multIdeal K (m + 1) d d)
        (MvPolynomial.C ((Nat.choose (paramL (m + 1) d + Q - 1) Q : ℕ) : K)⁻¹) hmul_mem
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hscaled

/-- Explicit defining ideal of $Z_d(e_d)$ in characteristic $p$ when $Q > d$:
$(x_1 - x_n, \ldots, x_{n-1} - x_n)$ (`main.tex:578-585`). -/
theorem multIdeal_top_eq_charP_gt {K : Type*} [Field K] {p m d : ℕ} [CharP K p]
    [Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1) (hQ : d < paramQ p (m + 1) d) :
    multIdeal K (m + 1) d d =
      Ideal.span { f | ∃ i : Fin m,
        f = MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) } := by
  apply le_antisymm
  · rw [multIdeal_def, Ideal.span_le]
    rintro f ⟨I, hI, rfl⟩
    have hmem := pderivFinset_esymm_sub_const_mem_diagIdeal (K := K) hdn (Fin.last m) hI
    rw [diagIdeal_eq_castSucc] at hmem
    have hndvd : ¬ paramQ p (m + 1) d ∣ (d - I.card) := fun hdvd =>
      absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    rwa [choose_add_sub_one_eq_zero_charP (R := K) (p := p) (m + 1) d (by omega) hndvd,
      map_zero, zero_mul, sub_zero] at hmem
  · exact Ideal.span_le.mpr fun _ ⟨i, hi⟩ =>
      hi ▸ X_sub_X_mem_multIdeal hd hdn i.castSucc (Fin.last m)

/-- Explicit defining ideal of $Z_d(e_d)$ in characteristic zero:
$(x_1, \ldots, x_n)$ (`main.tex:549-550, 568-569`). -/
theorem multIdeal_top_eq_charZero {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) :
    multIdeal K n d d = Ideal.span { f | ∃ i : Fin n, f = MvPolynomial.X i } := by
  apply le_antisymm
  · rw [← ker_aeval_zero_eq_span_X (K := K) n, multIdeal_def, Ideal.span_le]
    rintro _ ⟨I, hI, rfl⟩
    change MvPolynomial.aeval (0 : Fin n → K) (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) = 0
    rw [MvPolynomial.aeval_eq_eval]
    have h0 := eval_pderivFinset_esymm_const (A := K) hI.le (0 : K)
    rwa [zero_pow (by omega), mul_zero] at h0
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := d - 1) (by simp; omega)
    have hIlt : I.card < d := by omega
    have hmem := pderivFinset_esymm_sub_const_mem_diagIdeal (K := K) hdn j hIlt
    rw [show d - I.card = 1 by omega, Nat.add_sub_cancel, Nat.choose_one_right, pow_one] at hmem
    have hdiag_le :
        Ideal.span { g : MvPolynomial (Fin n) K |
          ∃ i : Fin n, g = MvPolynomial.X i - MvPolynomial.X j } ≤ multIdeal K n d d :=
      Ideal.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ X_sub_X_mem_multIdeal hd hdn i j
    have hpderiv_mem : pderivFinset I (MvPolynomial.esymm (Fin n) K d) ∈
        multIdeal K n d d := by rw [multIdeal_def]; exact Ideal.subset_span ⟨I, hIlt, rfl⟩
    have hmul_mem : MvPolynomial.C ((paramL n d : ℕ) : K) * MvPolynomial.X j ∈
        multIdeal K n d d := by simpa using Ideal.sub_mem _ hpderiv_mem (hdiag_le hmem)
    have hL_ne : ((paramL n d : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (paramL_ne_zero n d)
    have hscaled := Ideal.mul_mem_left (multIdeal K n d d)
      (MvPolynomial.C ((paramL n d : ℕ) : K)⁻¹) hmul_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hL_ne, map_one, one_mul] at hscaled

/-- Proposition 5.1 (`prop:stabilizer`, characteristic $p$, $Q \le d$): the translation stabilizer
$\mathcal{T}(A)$ is the diagonal copy of $\alpha_Q(A)$ (`main.tex:546-550`). -/
theorem mem_translationStabilizer_iff_charP_le {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] {p n d : ℕ} [CharP K p] [Fact p.Prime]
    (hd : 2 ≤ d) (hdn : d ≤ n) (hQ : paramQ p n d ≤ d) {v : Fin n → A} :
    v ∈ translationStabilizer A n d ↔
      (∀ i j : Fin n, v i = v j) ∧ ∀ i : Fin n, v i ^ paramQ p n d = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mem_translationStabilizer_iff_mem_zeroLocus_multIdeal (K := K),
    multIdeal_top_eq_charP_le (K := K) (p := p) hd hdn hQ, aeval_vanish_span_iff]
  constructor
  · intro h
    have hall : ∀ i : Fin (m + 1), v i = v (Fin.last m) := Fin.lastCases rfl fun i =>
      sub_eq_zero.mp (by simpa using h _ (Set.mem_union_left _ ⟨i, rfl⟩))
    have hpow : v (Fin.last m) ^ paramQ p (m + 1) d = 0 := by
      simpa using h _ (Set.mem_union_right _ rfl)
    exact ⟨fun i j => by rw [hall i, hall j], fun i => by rw [hall i, hpow]⟩
  · rintro ⟨heq, hpow⟩ _ (⟨i, rfl⟩ | rfl)
    · simp [heq i.castSucc (Fin.last m)]
    · simp [hpow (Fin.last m)]

/-- Proposition 5.1 (`prop:stabilizer`, characteristic $p$, $Q > d$): the translation stabilizer
$\mathcal{T}(A)$ is the diagonal copy of $\mathbb{G}_a(A)$ (`main.tex:546-550`). -/
theorem mem_translationStabilizer_iff_charP_gt {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] {p n d : ℕ} [CharP K p] [Fact p.Prime]
    (hd : 2 ≤ d) (hdn : d ≤ n) (hQ : d < paramQ p n d) {v : Fin n → A} :
    v ∈ translationStabilizer A n d ↔ ∀ i j : Fin n, v i = v j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mem_translationStabilizer_iff_mem_zeroLocus_multIdeal (K := K),
    multIdeal_top_eq_charP_gt (K := K) (p := p) hd hdn hQ, aeval_vanish_span_iff]
  constructor
  · intro h
    have hall : ∀ i : Fin (m + 1), v i = v (Fin.last m) := Fin.lastCases rfl fun i =>
      sub_eq_zero.mp (by simpa using h _ ⟨i, rfl⟩)
    exact fun i j => by rw [hall i, hall j]
  · rintro h _ ⟨i, rfl⟩
    simp [h i.castSucc (Fin.last m)]

/-- Proposition 5.1 (`prop:stabilizer`, characteristic zero): the translation stabilizer
$\mathcal{T}(A)$ is the reduced origin (`main.tex:549-550`). -/
theorem mem_translationStabilizer_iff_charZero {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [CharZero K] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) {v : Fin n → A} :
    v ∈ translationStabilizer A n d ↔ v = 0 := by
  rw [mem_translationStabilizer_iff_mem_zeroLocus_multIdeal (K := K),
    multIdeal_top_eq_charZero (K := K) hd hdn, aeval_vanish_span_iff]
  exact ⟨fun h => funext fun i => by simpa using h _ ⟨i, rfl⟩,
    by rintro rfl _ ⟨i, rfl⟩; simp⟩

private theorem aeval_const_poly_surj (K : Type*) [CommRing K] (m : ℕ) :
    Function.Surjective (MvPolynomial.aeval
      (fun _ : Fin (m + 1) => (Polynomial.X : Polynomial K)) :
      MvPolynomial (Fin (m + 1)) K →ₐ[K] Polynomial K) := by
  intro q
  refine ⟨Polynomial.aeval (MvPolynomial.X (Fin.last m)) q, ?_⟩
  have hcomp : (MvPolynomial.aeval (fun _ : Fin (m + 1) => (Polynomial.X : Polynomial K))).comp
      (Polynomial.aeval (MvPolynomial.X (Fin.last m))) = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext; simp
  exact AlgHom.congr_fun hcomp q

private theorem aeval_last_comp_const_poly (K : Type*) [CommRing K] (m : ℕ)
    (f : MvPolynomial (Fin (m + 1)) K) :
    Polynomial.aeval (MvPolynomial.X (Fin.last m))
        (MvPolynomial.aeval (fun _ : Fin (m + 1) => (Polynomial.X : Polynomial K)) f) =
      MvPolynomial.aeval (fun _ : Fin (m + 1) =>
        (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K)) f := by
  have hcomp :
      (Polynomial.aeval (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K)).comp
        (MvPolynomial.aeval (fun _ : Fin (m + 1) => (Polynomial.X : Polynomial K))) =
      MvPolynomial.aeval (fun _ : Fin (m + 1) =>
        (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K)) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  exact AlgHom.congr_fun hcomp f

/-- Coordinate ring of $Z_d(e_d) = \mathcal{T}$ in characteristic $p$ when $Q \le d$:
$K[x_1, \ldots, x_{m+1}] / I(Z_d) \cong K[t] / (t^Q)$ (`main.tex:547-550, 581-582`). -/
noncomputable def coordRing_multIdeal_top_equiv_charP_le (K : Type*) [Field K] {p m d : ℕ}
    [CharP K p] [Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1)
    (hQ : paramQ p (m + 1) d ≤ d) :
    (MvPolynomial (Fin (m + 1)) K ⧸ multIdeal K (m + 1) d d) ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span { (Polynomial.X : Polynomial K) ^ paramQ p (m + 1) d }) := by
  let Q := paramQ p (m + 1) d
  let φ : MvPolynomial (Fin (m + 1)) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun _ : Fin (m + 1) => (Polynomial.X : Polynomial K))
  let π : Polynomial K →ₐ[K] Polynomial K ⧸ Ideal.span { (Polynomial.X : Polynomial K) ^ Q } :=
    Ideal.Quotient.mkₐ K _
  let Φ := π.comp φ
  have hker : multIdeal K (m + 1) d d = RingHom.ker Φ.toRingHom := by
    rw [multIdeal_top_eq_charP_le (K := K) (p := p) hd hdn hQ]
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ (⟨i, rfl⟩ | rfl)
      · change Φ (MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m)) = 0; simp [Φ, φ, π]
      · change π (φ (MvPolynomial.X (Fin.last m) ^ Q)) = 0
        simp only [map_pow, φ, MvPolynomial.aeval_X, π, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    · intro f hf
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf) with ⟨g, hg⟩
      change φ f = (Polynomial.X : Polynomial K) ^ Q * g at hg
      have h1 : Polynomial.aeval (MvPolynomial.X (Fin.last m)) (φ f) ∈
          Ideal.span ({ f : MvPolynomial (Fin (m + 1)) K | ∃ i : Fin m,
              f = MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) } ∪
            { MvPolynomial.X (Fin.last m) ^ Q }) := by
        rw [hg, map_mul, map_pow, Polynomial.aeval_X]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_union_right _ rfl))
      have h2 := sub_aeval_const_mem_diagIdeal (Fin.last m) f
      rw [diagIdeal_eq_castSucc, ← aeval_last_comp_const_poly K m f] at h2
      have hadd := Ideal.add_mem _ (Ideal.span_mono Set.subset_union_left h2) h1
      rwa [sub_add_cancel] at hadd
  exact (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (aeval_const_poly_surj K m)))

/-- Coordinate ring of $Z_d(e_d) = \mathcal{T}$ in characteristic $p$ when $Q > d$:
$K[x_1, \ldots, x_{m+1}] / I(Z_d) \cong K[t]$ (`main.tex:548-550, 583`). -/
noncomputable def coordRing_multIdeal_top_equiv_charP_gt (K : Type*) [Field K] {p m d : ℕ}
    [CharP K p] [Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1)
    (hQ : d < paramQ p (m + 1) d) :
    (MvPolynomial (Fin (m + 1)) K ⧸ multIdeal K (m + 1) d d) ≃ₐ[K] Polynomial K := by
  let φ : MvPolynomial (Fin (m + 1)) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun _ : Fin (m + 1) => (Polynomial.X : Polynomial K))
  have hker : multIdeal K (m + 1) d d = RingHom.ker φ.toRingHom := by
    rw [multIdeal_top_eq_charP_gt (K := K) (p := p) hd hdn hQ]
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp [φ]
    · intro f hf
      have hf0 : φ f = 0 := hf
      have h2 := sub_aeval_const_mem_diagIdeal (Fin.last m) f
      rwa [diagIdeal_eq_castSucc, ← aeval_last_comp_const_poly K m f, hf0, map_zero,
        sub_zero] at h2
  exact (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (aeval_const_poly_surj K m))

/-- Coordinate ring of $Z_d(e_d) = \mathcal{T}$ in characteristic zero:
$K[x_1, \ldots, x_n] / I(Z_d) \cong K$ (`main.tex:549-550`). -/
noncomputable def coordRing_multIdeal_top_equiv_charZero (K : Type*) [Field K] [CharZero K]
    {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    (MvPolynomial (Fin n) K ⧸ multIdeal K n d d) ≃ₐ[K] K := by
  let φ : MvPolynomial (Fin n) K →ₐ[K] K := MvPolynomial.aeval (0 : Fin n → K)
  have hker : multIdeal K n d d = RingHom.ker φ.toRingHom := by
    rw [multIdeal_top_eq_charZero (K := K) hd hdn, ker_aeval_zero_eq_span_X]
  exact (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := φ) fun c => ⟨MvPolynomial.C c, by simp [φ]⟩)

/-! ## Part C: Frobenius Normal Form and Corollary 5.2 -/

/-- The coordinate-change automorphism on $K[x_1, \ldots, x_{m+1}]$ sending
$x_i \mapsto x_i - x_{m+1}$ for $i < m + 1$ and $x_{m+1} \mapsto x_{m+1}$, with inverse
$x_i \mapsto x_i + x_{m+1}$ and $x_{m+1} \mapsto x_{m+1}$ (`main.tex:590-591`). -/
noncomputable def normalFormCoord (K : Type*) [CommRing K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Fin.lastCases (MvPolynomial.X (Fin.last m))
      fun i : Fin m => MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m)))
    (MvPolynomial.aeval (Fin.lastCases (MvPolynomial.X (Fin.last m))
      fun i : Fin m => MvPolynomial.X i.castSucc + MvPolynomial.X (Fin.last m)))
    (by apply MvPolynomial.algHom_ext; refine Fin.lastCases (by simp) fun i => by simp)
    (by apply MvPolynomial.algHom_ext; refine Fin.lastCases (by simp) fun i => by simp)

@[simp]
theorem normalFormCoord_X_castSucc {K : Type*} [CommRing K] {m : ℕ} (i : Fin m) :
    normalFormCoord K m (MvPolynomial.X i.castSucc) =
      MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) := by simp [normalFormCoord]

@[simp]
theorem normalFormCoord_X_last {K : Type*} [CommRing K] (m : ℕ) :
    normalFormCoord K m (MvPolynomial.X (Fin.last m)) = MvPolynomial.X (Fin.last m) := by
  simp [normalFormCoord]

@[simp]
theorem normalFormCoord_symm_X_castSucc {K : Type*} [CommRing K] {m : ℕ} (i : Fin m) :
    (normalFormCoord K m).symm (MvPolynomial.X i.castSucc) =
      MvPolynomial.X i.castSucc + MvPolynomial.X (Fin.last m) := by simp [normalFormCoord]

@[simp]
theorem normalFormCoord_symm_X_last {K : Type*} [CommRing K] (m : ℕ) :
    (normalFormCoord K m).symm (MvPolynomial.X (Fin.last m)) = MvPolynomial.X (Fin.last m) := by
  simp [normalFormCoord]

private theorem esymm_translation_expansion {R : Type*} [CommRing R] {m d : ℕ} :
    let z : Fin m → MvPolynomial (Fin (m + 1)) R :=
      fun i => MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m)
    let t : MvPolynomial (Fin (m + 1)) R := MvPolynomial.X (Fin.last m)
    MvPolynomial.esymm (Fin (m + 1)) R d =
      ∑ h ∈ Finset.range (d + 1),
        ((Nat.choose (m + 1 - (d - h)) h : ℕ) : MvPolynomial (Fin (m + 1)) R) * t ^ h *
          MvPolynomial.aeval z (MvPolynomial.esymm (Fin m) R (d - h)) := by
  intro z t
  let A := MvPolynomial (Fin (m + 1)) R
  let w : Fin (m + 1) → A := Fin.lastCases 0 z
  have hX : ∀ j : Fin (m + 1), (MvPolynomial.X j : A) = w j + t :=
    Fin.lastCases (by simp [w, t]) (fun i => by simp [w, z, t, sub_add_cancel])
  have hlhs : MvPolynomial.esymm (Fin (m + 1)) R d =
      MvPolynomial.eval w (MvPolynomial.taylor (fun _ : Fin (m + 1) => t)
        (MvPolynomial.esymm (Fin (m + 1)) A d)) := by
    rw [MvPolynomial.taylor_apply, ← esymmSubset_univ A, ← esymmSubset_univ R,
      esymmSubset_def, esymmSubset_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [hX j]
  rw [hlhs, taylor_esymm_eq_sum (R := A) (fun _ : Fin (m + 1) => t) d, map_sum]
  have hterm : ∀ I : Finset (Fin (m + 1)),
      MvPolynomial.eval w
        (MvPolynomial.C (MvPolynomial.eval (fun _ : Fin (m + 1) => t)
          (pderivFinset I (MvPolynomial.esymm (Fin (m + 1)) A d))) *
          ∏ i ∈ I, MvPolynomial.X i) =
      MvPolynomial.eval (fun _ : Fin (m + 1) => t)
        (pderivFinset I (MvPolynomial.esymm (Fin (m + 1)) A d)) * ∏ i ∈ I, w i := fun I => by
    simp [map_mul, map_prod]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun I : Finset (Fin (m + 1)) => I.card ≤ d ∧ Fin.last m ∉ I)]
  have hzero :
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (m + 1)) => ¬ (I.card ≤ d ∧ Fin.last m ∉ I)),
        MvPolynomial.eval (fun _ : Fin (m + 1) => t)
          (pderivFinset I (MvPolynomial.esymm (Fin (m + 1)) A d)) * ∏ i ∈ I, w i = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    have hnot := (Finset.mem_filter.mp hI).2
    by_cases hle : I.card ≤ d
    · have hmem : Fin.last m ∈ I := by tauto
      rw [Finset.prod_eq_zero hmem (by simp [w]), mul_zero]
    · rw [pderivFinset_esymm_of_gt (by omega), map_zero, zero_mul]
  rw [hzero, add_zero]
  have hrhs :
      ∑ h ∈ Finset.range (d + 1),
        ((Nat.choose (m + 1 - (d - h)) h : ℕ) : A) * t ^ h *
          MvPolynomial.aeval z (MvPolynomial.esymm (Fin m) R (d - h)) =
      ∑ p ∈ (Finset.range (d + 1)).sigma
          (fun h => (Finset.univ : Finset (Fin m)).powersetCard (d - h)),
        ((Nat.choose (m + 1 - (d - p.1)) p.1 : ℕ) : A) * t ^ p.1 * ∏ i ∈ p.2, z i := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← esymmSubset_univ, esymmSubset_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I' _ => ?_
    simp [map_prod]
  rw [hrhs]
  refine Finset.sum_nbij'
    (fun I => ⟨d - I.card, I.preimage Fin.castSucc (Fin.castSucc_injective m).injOn⟩)
    (fun p => p.2.map Fin.castSuccEmb)
    ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rcases (Finset.mem_filter.mp hI).2 with ⟨hle, hlast⟩
    have hmap : (I.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).map Fin.castSuccEmb =
        I := by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
        Fin.lastCases (fun h => absurd h hlast) (fun i hi => ⟨i, hi, rfl⟩) x⟩
    have hpc : (I.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).card = I.card := by
      rw [← Finset.card_map Fin.castSuccEmb, hmap]
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨by omega, Finset.subset_univ _, by omega⟩
  · rintro ⟨h, I'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map, Finset.mem_map,
      Fin.castSuccEmb_apply, not_exists, not_and]
    exact ⟨by omega, fun i _ => Fin.castSucc_ne_last i⟩
  · intro I hI
    have hlast := (Finset.mem_filter.mp hI).2.2
    ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
      Fin.lastCases (fun h => absurd h hlast) (fun i hi => ⟨i, hi, rfl⟩) x⟩
  · rintro ⟨h, I'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hp
    refine Sigma.ext (by dsimp only; rw [Finset.card_map, hp.2.2]; omega) (heq_of_eq ?_)
    ext i; simp
  · intro I hI
    rcases (Finset.mem_filter.mp hI).2 with ⟨hle, hlast⟩
    rw [eval_pderivFinset_esymm_const (A := A) hle t, show d - (d - I.card) = I.card by omega]
    congr 1
    have hmap : (I.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).map Fin.castSuccEmb =
        I := by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
        Fin.lastCases (fun h => absurd h hlast) (fun i hi => ⟨i, hi, rfl⟩) x⟩
    conv_lhs => rw [← hmap]
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => by simp [w]

/-- Frobenius normal form (`eq:normal`, `main.tex:592-596`): in characteristic $p$, with
$z_i = x_i - x_{m+1}$ ($i < m+1$), $t = x_{m+1}$, $Q = p^{v_p(L)}$, and $u = L / Q$,
$e_d(x) = \sum_{b=0}^{\lfloor d / Q \rfloor} \binom{u + b - 1}{b} t^{b Q} e_{d - b Q}(z)$. -/
theorem esymm_frobenius_normal_form {K : Type*} [CommRing K] {p m d : ℕ} [CharP K p]
    [hp : Fact p.Prime] (hdn : d ≤ m + 1) :
    let Q := paramQ p (m + 1) d
    let u := paramL (m + 1) d / Q
    let z : Fin m → MvPolynomial (Fin (m + 1)) K :=
      fun i => MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m)
    let t : MvPolynomial (Fin (m + 1)) K := MvPolynomial.X (Fin.last m)
    MvPolynomial.esymm (Fin (m + 1)) K d =
      ∑ b ∈ Finset.range (d / Q + 1),
        ((Nat.choose (u + b - 1) b : ℕ) : MvPolynomial (Fin (m + 1)) K) * t ^ (b * Q) *
          MvPolynomial.aeval z (MvPolynomial.esymm (Fin m) K (d - b * Q)) := by
  intro Q u z t
  rw [esymm_translation_expansion (R := K) (m := m) (d := d)]
  have hQ_pos : 0 < Q := paramQ_pos hp.out.pos (m + 1) d
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun h => Q ∣ h)]
  have hzero :
      ∑ h ∈ (Finset.range (d + 1)).filter (fun h => ¬ Q ∣ h),
        ((Nat.choose (m + 1 - (d - h)) h : ℕ) : MvPolynomial (Fin (m + 1)) K) * t ^ h *
          MvPolynomial.aeval z (MvPolynomial.esymm (Fin m) K (d - h)) = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    have hndvd : ¬ Q ∣ h := (Finset.mem_filter.mp hh).2
    have hlt : h ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
    have hpos : 1 ≤ h := by
      by_contra h0; have h0' : h = 0 := by omega
      exact hndvd (h0' ▸ dvd_zero Q)
    have hidx : m + 1 - (d - h) = paramL (m + 1) d + h - 1 := by rw [paramL_def]; omega
    rw [hidx, choose_add_sub_one_eq_zero_charP (R := MvPolynomial (Fin (m + 1)) K) (p := p)
      (m + 1) d hpos hndvd, zero_mul, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_nbij' (fun h => h / Q) (fun b => b * Q) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_range] at hh ⊢
    exact Nat.lt_succ_iff.mpr (Nat.div_le_div_right (Nat.lt_succ_iff.mp hh.1))
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨Nat.lt_succ_iff.mpr
      ((Nat.mul_le_mul_right Q (Nat.lt_succ_iff.mp hb)).trans (Nat.div_mul_le_self d Q)),
      dvd_mul_left Q b⟩
  · intro h hh; exact Nat.div_mul_cancel (Finset.mem_filter.mp hh).2
  · intro b _; exact Nat.mul_div_cancel b hQ_pos
  · intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hrange, hdvd⟩
    have hle : h ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange)
    have hmul : h / Q * Q = h := Nat.div_mul_cancel hdvd
    rw [hmul]
    congr 2
    by_cases h0 : h = 0
    · subst h0; simp
    · have hidx : m + 1 - (d - h) = paramL (m + 1) d + h - 1 := by rw [paramL_def]; omega
      rw [hidx]
      have hch := choose_add_sub_one_mul_paramQ_charP (R := MvPolynomial (Fin (m + 1)) K)
        (p := p) (m + 1) d (h / Q)
      rwa [show h / Q * paramQ p (m + 1) d = h from hmul] at hch

/-- Specialization of the Frobenius normal form when $Q > d$: $e_d(x) = e_d(z)$ is independent of
$t = x_{m+1}$ (`main.tex:597-598`). -/
theorem esymm_eq_of_paramQ_gt {K : Type*} [CommRing K] {p m d : ℕ} [CharP K p]
    [Fact p.Prime] (hdn : d ≤ m + 1) (hQ : d < paramQ p (m + 1) d) :
    MvPolynomial.esymm (Fin (m + 1)) K d =
      MvPolynomial.aeval
        (fun i : Fin m => (MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) :
          MvPolynomial (Fin (m + 1)) K))
        (MvPolynomial.esymm (Fin m) K d) := by
  have h := esymm_frobenius_normal_form (K := K) (p := p) (m := m) (d := d) hdn
  dsimp only at h
  rw [Nat.div_eq_of_lt hQ] at h
  simpa using h

/-- Specialization of the Frobenius normal form when $Q = d$:
$e_d(x) = e_d(z) + u \cdot t^d$ where $u = L / Q$ (`main.tex:598-599`). -/
theorem esymm_eq_of_paramQ_eq {K : Type*} [CommRing K] {p m d : ℕ} [CharP K p]
    [hp : Fact p.Prime] (hdn : d ≤ m + 1) (hQ : paramQ p (m + 1) d = d) :
    MvPolynomial.esymm (Fin (m + 1)) K d =
      MvPolynomial.aeval
        (fun i : Fin m => (MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) :
          MvPolynomial (Fin (m + 1)) K))
        (MvPolynomial.esymm (Fin m) K d) +
      (((paramL (m + 1) d / paramQ p (m + 1) d : ℕ) : K) •
        (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ d) := by
  have h := esymm_frobenius_normal_form (K := K) (p := p) (m := m) (d := d) hdn
  dsimp only at h
  have hd_pos : 0 < d := hQ ▸ paramQ_pos hp.out.pos (m + 1) d
  rw [hQ, Nat.div_self hd_pos, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [hQ, Algebra.smul_def, map_natCast] using h

private theorem pderiv_castSucc_aeval_diff {K : Type*} [CommRing K] {m : ℕ} (i : Fin m)
    (f : MvPolynomial (Fin m) K) :
    let z : Fin m → MvPolynomial (Fin (m + 1)) K :=
      fun k => MvPolynomial.X k.castSucc - MvPolynomial.X (Fin.last m)
    MvPolynomial.pderiv i.castSucc (MvPolynomial.aeval z f) =
      MvPolynomial.aeval z (MvPolynomial.pderiv i f) := by
  intro z
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | mul_X f k ih =>
    simp only [map_mul, Derivation.leibniz, ih, MvPolynomial.aeval_X, z,
      map_sub, MvPolynomial.pderiv_X, smul_eq_mul,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, sub_zero]
    by_cases hik : k = i
    · subst hik; simp
    · simp [Pi.single_eq_of_ne hik,
        Pi.single_eq_of_ne (fun h => hik (Fin.castSucc_injective m h))]

private theorem pderiv_last_aeval_diff {K : Type*} [CommRing K] {m : ℕ}
    (f : MvPolynomial (Fin m) K) :
    let z : Fin m → MvPolynomial (Fin (m + 1)) K :=
      fun k => MvPolynomial.X k.castSucc - MvPolynomial.X (Fin.last m)
    MvPolynomial.pderiv (Fin.last m) (MvPolynomial.aeval z f) =
      - ∑ i : Fin m, MvPolynomial.aeval z (MvPolynomial.pderiv i f) := by
  intro z
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g ihf ihg => simp only [map_add, ihf, ihg, Finset.sum_add_distrib, neg_add]
  | mul_X f k ih =>
    simp only [map_add, map_mul, Derivation.leibniz, ih, MvPolynomial.aeval_X, z,
      map_sub, MvPolynomial.pderiv_X, smul_eq_mul,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last k), Pi.single_eq_same, zero_sub,
      Pi.single_apply, apply_ite (MvPolynomial.aeval z), map_one, map_zero]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdelta : ∑ i : Fin m, (if k = i then (1 : MvPolynomial (Fin (m + 1)) K) else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    rw [hdelta, mul_one]
    ring

/-- Gradient identity when $Q \ge d$ (`main.tex:611-616`): $\partial_i e_d(x) = (\partial_i e_d)(z)$
for $i < m + 1$, and $\partial_{m+1} e_d(x) = - \sum_{i < m} (\partial_i e_d)(z)$. -/
theorem pderiv_esymm_of_paramQ_ge {K : Type*} [CommRing K] {p m d : ℕ} [CharP K p]
    [Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1) (hQ : d ≤ paramQ p (m + 1) d) :
    let z : Fin m → MvPolynomial (Fin (m + 1)) K :=
      fun k => MvPolynomial.X k.castSucc - MvPolynomial.X (Fin.last m)
    (∀ i : Fin m,
      MvPolynomial.pderiv i.castSucc (MvPolynomial.esymm (Fin (m + 1)) K d) =
        MvPolynomial.aeval z (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d))) ∧
    MvPolynomial.pderiv (Fin.last m) (MvPolynomial.esymm (Fin (m + 1)) K d) =
      - ∑ i : Fin m,
          MvPolynomial.aeval z (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d)) := by
  intro z
  rcases hQ.lt_or_eq with hlt | heq
  · rw [esymm_eq_of_paramQ_gt (K := K) (p := p) hdn hlt]
    exact ⟨fun i => pderiv_castSucc_aeval_diff i _, pderiv_last_aeval_diff _⟩
  · rw [esymm_eq_of_paramQ_eq (K := K) (p := p) hdn heq.symm]
    have hd_char : (d : MvPolynomial (Fin (m + 1)) K) = 0 := by
      have hp_dvd_d : p ∣ d := by
        rw [heq, paramQ_def]
        have ha_pos : 0 < padicValNat p (paramL (m + 1) d) := by
          by_contra h0
          have ha0 : padicValNat p (paramL (m + 1) d) = 0 := by omega
          have hQ1 : paramQ p (m + 1) d = 1 := by simp [paramQ_def, ha0]
          omega
        exact dvd_pow_self p ha_pos.ne'
      exact (CharP.cast_eq_zero_iff (MvPolynomial (Fin (m + 1)) K) p d).mpr hp_dvd_d
    have hpow_castSucc : ∀ i : Fin m,
        MvPolynomial.pderiv i.castSucc
          ((MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ d) = 0 := fun i => by
      simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]
    have hpow_last :
        MvPolynomial.pderiv (Fin.last m)
          ((MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ d) = 0 := by
      rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
        nsmul_eq_mul, hd_char, zero_mul]
    constructor
    · intro i
      rw [map_add, Algebra.smul_def, Derivation.leibniz, hpow_castSucc i]
      simpa using pderiv_castSucc_aeval_diff i (MvPolynomial.esymm (Fin m) K d)
    · rw [map_add, Algebra.smul_def, Derivation.leibniz, hpow_last]
      simpa using pderiv_last_aeval_diff (MvPolynomial.esymm (Fin m) K d)

/-- Corollary 5.2 (`cor:gradientfibers`, off-hyperplane emptiness, `main.tex:608`): when $Q \ge d$
and $\sum_i a_i \ne 0$, the gradient fiber ideal over $a$ is the unit ideal $\top$. -/
theorem gradientFiberIdeal_eq_top_of_sum_ne_zero {K : Type*} [Field K] {p m d : ℕ} [CharP K p]
    [Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1) (hQ : d ≤ paramQ p (m + 1) d)
    {a : Fin (m + 1) → K} (hsum : ∑ i : Fin (m + 1), a i ≠ 0) :
    gradientFiberIdeal K (m + 1) d a = ⊤ := by
  have hpderiv := pderiv_esymm_of_paramQ_ge (K := K) (p := p) hd hdn hQ
  have hsum_mem :
      ∑ j : Fin (m + 1),
        (MvPolynomial.pderiv j (MvPolynomial.esymm (Fin (m + 1)) K d) - MvPolynomial.C (a j)) ∈
      gradientFiberIdeal K (m + 1) d a :=
    Ideal.sum_mem _ fun j _ => by rw [gradientFiberIdeal_def]; exact Ideal.subset_span ⟨j, rfl⟩
  have hgrad_zero :
      ∑ j : Fin (m + 1), MvPolynomial.pderiv j (MvPolynomial.esymm (Fin (m + 1)) K d) = 0 := by
    rw [Fin.sum_univ_castSucc, hpderiv.2]; simp_rw [hpderiv.1]; exact add_neg_cancel _
  rw [Finset.sum_sub_distrib, hgrad_zero, zero_sub, ← map_sum] at hsum_mem
  have hneg := neg_mem hsum_mem
  rw [neg_neg] at hneg
  have h1 := Ideal.mul_mem_left _ (MvPolynomial.C (∑ j : Fin (m + 1), a j)⁻¹) hneg
  rw [← map_mul, inv_mul_cancel₀ hsum, map_one] at h1
  exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one

/-- Corollary 5.2 (`cor:gradientfibers`, off-hyperplane zero locus, `main.tex:608`): when $Q \ge d$
and $\sum_i a_i \ne 0$, the gradient fiber over $a$ in $\mathbb{A}^{m+1}_K$ is empty. -/
theorem zeroLocus_gradientFiberIdeal_eq_empty_of_sum_ne_zero {K : Type*} [Field K] {p m d : ℕ}
    [CharP K p] [Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1) (hQ : d ≤ paramQ p (m + 1) d)
    {a : Fin (m + 1) → K} (hsum : ∑ i : Fin (m + 1), a i ≠ 0) :
    MvPolynomial.zeroLocus K (gradientFiberIdeal K (m + 1) d a) = ∅ := by
  rw [gradientFiberIdeal_eq_top_of_sum_ne_zero (K := K) (p := p) hd hdn hQ hsum]
  exact MvPolynomial.zeroLocus_top

private noncomputable def normalFormPolyEquiv (K : Type*) [CommRing K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin m) K) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Fin.lastCases (Polynomial.X : Polynomial (MvPolynomial (Fin m) K))
      fun i : Fin m => Polynomial.C (MvPolynomial.X i) + Polynomial.X))
    (Polynomial.aevalTower
      (MvPolynomial.aeval (fun i : Fin m =>
        (MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m) :
          MvPolynomial (Fin (m + 1)) K)))
      (MvPolynomial.X (Fin.last m)))
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; simp
      · simp)
    (by
      apply MvPolynomial.algHom_ext
      refine Fin.lastCases (by simp) fun i => by simp)

/-- Corollary 5.2 (`cor:gradientfibers`, scheme-theoretic product, `main.tex:604-619`): when
$Q \ge d$ and $\sum_i a_i = 0$, the coordinate ring of the gradient fiber of $e_d$ over $a$ is
isomorphic as a $K$-algebra to the polynomial ring in one variable over the coordinate ring of the
$(m)$-variable gradient fiber over $(a_1, \ldots, a_m)$. -/
noncomputable def gradientFiber_quotient_equiv (K : Type*) [CommRing K] {p m d : ℕ} [CharP K p]
    [Fact p.Prime] (hd : 2 ≤ d) (hdn : d ≤ m + 1) (hQ : d ≤ paramQ p (m + 1) d)
    (a : Fin (m + 1) → K) (hsum : ∑ i : Fin (m + 1), a i = 0) :
    (MvPolynomial (Fin (m + 1)) K ⧸ gradientFiberIdeal K (m + 1) d a) ≃ₐ[K]
      Polynomial
        (MvPolynomial (Fin m) K ⧸ gradientFiberIdeal K m d (fun i => a i.castSucc)) := by
  let a' : Fin m → K := fun i => a i.castSucc
  let z : Fin m → MvPolynomial (Fin (m + 1)) K :=
    fun i => MvPolynomial.X i.castSucc - MvPolynomial.X (Fin.last m)
  let I_n := gradientFiberIdeal K (m + 1) d a
  let I_m := gradientFiberIdeal K m d a'
  let e := normalFormPolyEquiv K m
  let π : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K ⧸ I_m := Ideal.Quotient.mkₐ K I_m
  let Φ : MvPolynomial (Fin (m + 1)) K →ₐ[K] Polynomial (MvPolynomial (Fin m) K ⧸ I_m) :=
    (Polynomial.mapAlgHom π).comp e.toAlgHom
  have he_aeval : ∀ g : MvPolynomial (Fin m) K, e (MvPolynomial.aeval z g) = Polynomial.C g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp [e, normalFormPolyEquiv]
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X g k ih =>
      rw [map_mul, map_mul, ih]
      simp [e, normalFormPolyEquiv, z]
  have he_symm_C : ∀ g : MvPolynomial (Fin m) K,
      e.symm (Polynomial.C g) = MvPolynomial.aeval z g :=
    fun g => by rw [← he_aeval g, AlgEquiv.symm_apply_apply]
  have hpderiv := pderiv_esymm_of_paramQ_ge (K := K) (p := p) hd hdn hQ
  have hΦ_surj : Function.Surjective Φ :=
    (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp e.surjective
  have hker : I_n = RingHom.ker Φ.toRingHom := by
    apply le_antisymm
    · rw [show I_n = gradientFiberIdeal K (m + 1) d a from rfl, gradientFiberIdeal_def,
        Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hgen : ∀ i : Fin m,
          Φ (MvPolynomial.aeval z
            (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d) - MvPolynomial.C (a' i))) =
            0 := fun i => by
        change Polynomial.map π.toRingHom (e (MvPolynomial.aeval z _)) = 0
        rw [he_aeval, Polynomial.map_C]
        have hmem : MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d) -
            MvPolynomial.C (a' i) ∈ I_m := by
          rw [show I_m = gradientFiberIdeal K m d a' from rfl, gradientFiberIdeal_def]
          exact Ideal.subset_span ⟨i, rfl⟩
        rw [show π.toRingHom _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      refine Fin.lastCases ?_ ?_ j
      · have hlast_a : a (Fin.last m) = - ∑ i : Fin m, a i.castSucc := by
          rw [Fin.sum_univ_castSucc] at hsum; exact eq_neg_of_add_eq_zero_right hsum
        have hlast_eq :
            MvPolynomial.pderiv (Fin.last m) (MvPolynomial.esymm (Fin (m + 1)) K d) -
              MvPolynomial.C (a (Fin.last m)) =
            - ∑ i : Fin m,
                MvPolynomial.aeval z
                  (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d) -
                    MvPolynomial.C (a' i)) := by
          rw [hpderiv.2, hlast_a, map_neg, map_sum, sub_neg_eq_add]
          simp only [map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Finset.sum_sub_distrib, neg_sub, a']
          abel
        change Φ (MvPolynomial.pderiv (Fin.last m) (MvPolynomial.esymm (Fin (m + 1)) K d) -
          MvPolynomial.C (a (Fin.last m))) = 0
        rw [hlast_eq, map_neg, map_sum, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ => hgen i
      · intro i
        change Φ (MvPolynomial.pderiv i.castSucc (MvPolynomial.esymm (Fin (m + 1)) K d) -
          MvPolynomial.C (a i.castSucc)) = 0
        have heq_i :
            MvPolynomial.pderiv i.castSucc (MvPolynomial.esymm (Fin (m + 1)) K d) -
              MvPolynomial.C (a i.castSucc) =
            MvPolynomial.aeval z
              (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d) - MvPolynomial.C (a' i)) := by
          rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hpderiv.1 i]
        rw [heq_i]
        exact hgen i
    · intro f hf
      have hmap_Im : ∀ g ∈ I_m, MvPolynomial.aeval z g ∈ I_n := by
        intro g hg
        have hle : I_m ≤ I_n.comap (MvPolynomial.aeval z).toRingHom := by
          rw [show I_m = gradientFiberIdeal K m d a' from rfl, gradientFiberIdeal_def,
            Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          change MvPolynomial.aeval z
            (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d) - MvPolynomial.C (a' i)) ∈ I_n
          rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hpderiv.1 i,
            show I_n = gradientFiberIdeal K (m + 1) d a from rfl, gradientFiberIdeal_def]
          exact Ideal.subset_span ⟨i.castSucc, rfl⟩
        exact hle hg
      let P : Polynomial (MvPolynomial (Fin m) K) := e f
      have hP0 : Polynomial.map π.toRingHom P = 0 := hf
      have hcoeff : ∀ k : ℕ, P.coeff k ∈ I_m := fun k => by
        have hk : (Polynomial.map π.toRingHom P).coeff k = 0 := by
          rw [hP0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map] at hk
        exact Ideal.Quotient.eq_zero_iff_mem.mp hk
      rw [(AlgEquiv.symm_apply_apply e f).symm]
      change e.symm P ∈ I_n
      rw [P.as_sum_support_C_mul_X_pow, map_sum]
      refine Ideal.sum_mem I_n fun k _ => ?_
      rw [map_mul, he_symm_C]
      exact Ideal.mul_mem_right _ I_n (hmap_Im (P.coeff k) (hcoeff k))
  exact (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective hΦ_surj)

/-- Corollary 5.2 (`cor:gradientfibers`, $A$-point product, `main.tex:604-619`): for every
$K$-algebra $A$, when $Q \ge d$ and $\sum_i a_i = 0$, the $A$-points of the gradient fiber of
$e_d$ over $a$ are in canonical bijection with $A$ times the $A$-points of the $(m)$-variable
gradient fiber over $(a_1, \ldots, a_m)$, via $(t, z) \mapsto (z_1 + t, \ldots, z_m + t, t)$. -/
def gradientFiberPoints_equiv {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {p m d : ℕ} [CharP K p] [Fact p.Prime]
    (hd : 2 ≤ d) (hdn : d ≤ m + 1) (hQ : d ≤ paramQ p (m + 1) d)
    (a : Fin (m + 1) → K) (hsum : ∑ i : Fin (m + 1), a i = 0) :
    { x : Fin (m + 1) → A // ∀ j : Fin (m + 1),
        MvPolynomial.aeval x (MvPolynomial.pderiv j (MvPolynomial.esymm (Fin (m + 1)) K d)) =
          algebraMap K A (a j) } ≃
    A × { z : Fin m → A // ∀ i : Fin m,
        MvPolynomial.aeval z (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d)) =
          algebraMap K A (a i.castSucc) } where
  toFun x :=
    (x.1 (Fin.last m),
      ⟨fun i => x.1 i.castSucc - x.1 (Fin.last m), fun i => by
        have hpderiv := pderiv_esymm_of_paramQ_ge (K := K) (p := p) hd hdn hQ
        have hcomp :
            MvPolynomial.aeval (fun k : Fin m => x.1 k.castSucc - x.1 (Fin.last m)) =
              (MvPolynomial.aeval x.1).comp
                (MvPolynomial.aeval (fun k : Fin m =>
                  (MvPolynomial.X k.castSucc - MvPolynomial.X (Fin.last m) :
                    MvPolynomial (Fin (m + 1)) K))) := by
          apply MvPolynomial.algHom_ext; intro k; simp
        rw [hcomp, AlgHom.comp_apply, ← hpderiv.1 i]
        exact x.2 i.castSucc⟩)
  invFun tz :=
    ⟨Fin.lastCases tz.1 (fun i => tz.2.1 i + tz.1), fun j => by
      have hpderiv := pderiv_esymm_of_paramQ_ge (K := K) (p := p) hd hdn hQ
      have hcomp :
          (MvPolynomial.aeval (Fin.lastCases tz.1 (fun i : Fin m => tz.2.1 i + tz.1))).comp
            (MvPolynomial.aeval (fun k : Fin m =>
              (MvPolynomial.X k.castSucc - MvPolynomial.X (Fin.last m) :
                MvPolynomial (Fin (m + 1)) K))) = MvPolynomial.aeval tz.2.1 := by
        apply MvPolynomial.algHom_ext; intro k; simp
      refine Fin.lastCases ?_ (fun i => by
        rw [hpderiv.1 i]; exact (AlgHom.congr_fun hcomp _).trans (tz.2.2 i)) j
      rw [hpderiv.2, map_neg, map_sum]
      have hterm : ∀ i : Fin m,
          MvPolynomial.aeval (Fin.lastCases tz.1 (fun k : Fin m => tz.2.1 k + tz.1))
            (MvPolynomial.aeval (fun k : Fin m =>
              (MvPolynomial.X k.castSucc - MvPolynomial.X (Fin.last m) :
                MvPolynomial (Fin (m + 1)) K))
              (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) K d))) =
          algebraMap K A (a i.castSucc) := fun i =>
        (AlgHom.congr_fun hcomp _).trans (tz.2.2 i)
      simp_rw [hterm]
      rw [← map_sum, ← map_neg]
      congr 1
      rw [Fin.sum_univ_castSucc] at hsum
      exact (eq_neg_of_add_eq_zero_right hsum).symm⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    dsimp only
    refine Fin.lastCases ?_ ?_ j
    · exact Fin.lastCases_last
    · intro i
      rw [Fin.lastCases_castSucc, sub_add_cancel]
  right_inv tz := by
    rcases tz with ⟨t, ⟨z, hz⟩⟩
    apply Prod.ext
    · dsimp only
      exact Fin.lastCases_last
    · apply Subtype.ext
      funext i
      dsimp only
      rw [Fin.lastCases_castSucc, Fin.lastCases_last, add_sub_cancel_right]

end Papers.arxiv_2610_00259
