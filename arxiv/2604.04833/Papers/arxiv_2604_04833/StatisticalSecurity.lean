module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Cryptanalysis of the
   Legendre Pseudorandom Function over Extension Fields", arXiv:2604.04833 (v3),
   https://arxiv.org/abs/2604.04833. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.QuadraticWeilBound
public import Papers.arxiv_2604_04833.Encoding

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Pseudorandomness, the Extension Field Weil Bound, and Statistical Indistinguishability

This module formalizes Subsection 2.2 of Daksh Pandey's *Cryptanalysis of the Legendre PRF over
Extension Fields* (`arXiv:2604.04833v3`, `main.tex`, lines 103–125)
under standard Lean axioms: the extension-field Weil bound, exact single-bit balance and least
period $p^r$ of `counterKeystream`, statistical indistinguishability over query windows, affine
subspaces, and sequential sliding windows for all $r, l \ge 1$, plus $\mathbb{F}_9$ and
$\mathbb{F}_{27}$ witnesses.

## Main declarations

- **Weil bound**: `erratum_lemma_weil_not_isSquare_counterexample`,
  `sum_genLegendre_eval_eq_sum_filter_ne_zero`, `weil_bound_genLegendre`, `weil_bound_extField`,
  `weil_bound_extField_of_squarefree`, `weil_bound_extField_of_monic_not_isSquare`,
  `sum_genLegendre_eq_zero`, `sum_genLegendre_add_key_eq_zero`.
- **Balance & period**: `card_prfBit_eq_zero`, `card_prfBit_eq_one`, `card_counterKeystream_bit`,
  `counterKeystream_least_period_eq_pow`.
- **Statistical indistinguishability**: `windowPatternCount`, `encodedWindowPatternCount`,
  `encodedWindowPatternCount_eq_windowPatternCount`, `bitSign`,
  `windowIndicator_eq_prod_of_ne_zero`, `statistical_indistinguishability_field`,
  `statistical_indistinguishability_affineSubspace`, `statistical_indistinguishability_extField`,
  `statistical_indistinguishability_relFreq`, `counterSlidingPatternCount`,
  `statistical_indistinguishability_counter_deg_one`,
  `statistical_indistinguishability_counter_deg_two`,
  `statistical_indistinguishability_counter_of_le_prime`, `counterSlidingPatternCount_le_one_of_le`,
  `statistical_indistinguishability_counter`, `statisticalSecurity_F9_witness`,
  `irreducible_X_cube_add_two_X_add_one_zmod3`, `statisticalSecurity_F27_witness`.

## Source correspondence

- Lemma 1 (`\label{lemma:weil}`, `main.tex:106-112`): `weil_bound_*`, `sum_genLegendre_*`.
- Theorem 1 (`main.tex:116-125`): `windowPatternCount`, `statistical_indistinguishability_*`,
  `counterSlidingPatternCount*`.

## Formalization notes

- **Lemma 1 (`\label{lemma:weil}`, `main.tex:107`, `arXiv:2604.04833v3`)**: Excluding only
  squares in $\mathbb{F}_{p^r}[T]$ omits scalar multiples $c g^2$ ($c \notin (\mathbb{F}_{p^r})
  ^2$), where $|\sum_A L(c A^2)| = p^r - 1 > \sqrt{p^r}$
  (`erratum_lemma_weil_not_isSquare_counterexample`: $(x + 1) T^2$ over $\mathbb{F}_9$ gives $3 <
  |-8|$). Adding $f \neq c g^2$, squarefreeness, or monicity restores the bound; all Theorem 1
  polynomials are monic and squarefree.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_04833

open scoped Papers.arxiv_2604_04833

/-! ### 1. Extension Field Weil Bound and Scalar-Square Sharpness -/

section WeilBound

private lemma ringChar_extField_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {I : (ZMod p)[X]}
    [Fact (Irreducible I)] : ringChar (ExtField p I) ≠ 2 := by
  rw [ringChar.eq (ExtField p I) p]; exact hp2

/-- Concrete counterexample over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ showing that
$f(T) = (x + 1) T^2$ is not a square in $\mathbb{F}_9[T]$ yet its generalized Legendre sum $-8$
strictly exceeds $(d - 1)\sqrt{3^2} = 3$. -/
theorem erratum_lemma_weil_not_isSquare_counterexample :
    let f : (ExtField 3 (X ^ 2 + 1))[X] := C (extGen 3 + 1) * X ^ 2
    f.natDegree = 2 ∧ ¬ IsSquare f ∧
      (∑ A : ExtField 3 (X ^ 2 + 1), genLegendre (ExtField 3 (X ^ 2 + 1)) (f.eval A)) = -8 ∧
      ((f.natDegree : ℝ) - 1) * Real.sqrt (3 ^ 2 : ℝ) <
        |∑ A : ExtField 3 (X ^ 2 + 1),
          (genLegendre (ExtField 3 (X ^ 2 + 1)) (f.eval A) : ℝ)| := by
  intro f
  classical
  have hL := genLegendre_F9_extGen_add_one
  have hc : ¬ IsSquare (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) :=
    (genLegendre_eq_neg_one_iff (ExtField 3 (X ^ 2 + 1)) (extGen 3 + 1)).mp hL
  have hsharp := FiniteField.lt_abs_sum_quadraticChar_C_mul_X_sq_of_not_isSquare
    (ringChar_extField_ne_two (by decide)) hc
  have hsum : (∑ A : ExtField 3 (X ^ 2 + 1), genLegendre (ExtField 3 (X ^ 2 + 1)) (f.eval A)) =
      -8 := by
    dsimp only [f]; simp_rw [genLegendre_def]
    rw [FiniteField.sum_quadraticChar_C_mul_X_sq, card_extField_F9, ← genLegendre_def, hL]; norm_num
  have hlt := hsharp.2; simp_rw [← genLegendre_def] at hlt
  rw [card_extField_F9, show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num] at hlt
  exact ⟨by dsimp only [f]; rw [natDegree_C_mul fun h ↦ hc (by rw [h]; exact IsSquare.zero),
    natDegree_X_pow], hsharp.1, hsum, hlt⟩

/-- Root-exclusion identity: zeros of $f$ contribute $0$ to the generalized Legendre sum, and any
nonzero $f \in F[X]$ has at most $\deg f$ roots in $F$. -/
theorem sum_genLegendre_eval_eq_sum_filter_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (f : F[X]) :
    (∑ A : F, genLegendre F (f.eval A)) =
        (∑ A ∈ Finset.univ.filter (fun A : F ↦ f.eval A ≠ 0), genLegendre F (f.eval A)) ∧
      (f ≠ 0 → (Finset.univ.filter (fun A : F ↦ f.eval A = 0)).card ≤ f.natDegree) :=
  ⟨(Finset.sum_subset (Finset.filter_subset _ _) fun A _ hA ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hA
      rw [hA, genLegendre_zero]).symm,
    fun hf ↦ (Finset.card_le_card (t := f.roots.toFinset) fun A hA ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]; exact (Finset.mem_filter.mp hA).2).trans
      ((Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f))⟩

/-- Hasse--Weil quadratic character-sum bound for `genLegendre` over any finite field $F$ of odd
characteristic for polynomials $f \in F[X]$ of degree $\ge 1$ not of the form $c g^2$. -/
theorem weil_bound_genLegendre {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2)
    {f : F[X]} (hd : 1 ≤ f.natDegree) (hnsq : ¬ ∃ (c : F) (g : F[X]), f = C c * g ^ 2) :
    |∑ A : F, (genLegendre F (f.eval A) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  simp_rw [genLegendre_def]
  exact FiniteField.abs_sum_quadraticChar_eval_le_of_not_exists_eq_C_mul_sq hchar hd hnsq

private lemma weil_bound_genLegendre_of_squarefree {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |∑ A : F, (genLegendre F (f.eval A) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  simp_rw [genLegendre_def]
  exact FiniteField.abs_sum_quadraticChar_eval_le_of_squarefree hchar hsf hd

section ExtFieldWeil
variable {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]

/-- **Weil Bound over $\mathbb{F}_{p^r}$**: for odd prime $p$, irreducible $I$ of degree $r$, and
$f \in \mathbb{F}_{p^r}[X]$ of degree $d \ge 1$ not of the form $c g^2$,
$\left|\sum_{A \in \mathbb{F}_{p^r}} L(f(A))\right| \le (d - 1)\sqrt{p^r}$. -/
theorem weil_bound_extField (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    {f : (ExtField p I)[X]} (hd : 1 ≤ f.natDegree)
    (hnsq : ¬ ∃ (c : ExtField p I) (g : (ExtField p I)[X]), f = C c * g ^ 2) :
    |∑ A : ExtField p I, (genLegendre (ExtField p I) (f.eval A) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (p ^ r) := by
  simpa [card_extField Fact.out hr] using
    weil_bound_genLegendre (ringChar_extField_ne_two hp2) hd hnsq

/-- Squarefree specialization of the Weil bound over $\mathbb{F}_{p^r}$ for $\deg f \ge 1$. -/
theorem weil_bound_extField_of_squarefree (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    {f : (ExtField p I)[X]} (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |∑ A : ExtField p I, (genLegendre (ExtField p I) (f.eval A) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (p ^ r) := by
  simpa [card_extField Fact.out hr] using
    weil_bound_genLegendre_of_squarefree (ringChar_extField_ne_two hp2) hsf hd

/-- Monic non-square specialization of the Weil bound over $\mathbb{F}_{p^r}$ for $\deg f \ge 1$. -/
theorem weil_bound_extField_of_monic_not_isSquare (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    {f : (ExtField p I)[X]} (hmon : f.Monic) (hd : 1 ≤ f.natDegree) (hnsq : ¬ IsSquare f) :
    |∑ A : ExtField p I, (genLegendre (ExtField p I) (f.eval A) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (p ^ r) := by
  classical
  simp_rw [genLegendre_def]
  simpa [card_extField Fact.out hr] using
    FiniteField.abs_sum_quadraticChar_eval_le_of_monic_not_isSquare (ringChar_extField_ne_two hp2)
      hmon hd hnsq

private lemma sum_genLegendre_eq_zero_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) : (∑ A : F, genLegendre F A) = 0 := by
  classical
  simp_rw [genLegendre_def]
  exact quadraticChar_sum_zero hchar

/-- Exact character orthogonality over $\mathbb{F}_{p^r}$ ($p \neq 2$):
$\sum_{A \in \mathbb{F}_{p^r}} L(A) = 0$. -/
theorem sum_genLegendre_eq_zero (hp2 : p ≠ 2) :
    (∑ A : ExtField p I, genLegendre (ExtField p I) A) = 0 :=
  sum_genLegendre_eq_zero_of_ringChar_ne_two (ringChar_extField_ne_two hp2)

/-- Exact degree-$1$ character orthogonality for the shifted PRF input $A \mapsto A + K$ over
$\mathbb{F}_{p^r}$ ($p \neq 2$): $\sum_{A \in \mathbb{F}_{p^r}} L(A + K) = 0$. -/
theorem sum_genLegendre_add_key_eq_zero (hp2 : p ≠ 2) (K : ExtField p I) :
    (∑ A : ExtField p I, genLegendre (ExtField p I) (A + K)) = 0 := by
  rw [Fintype.sum_equiv (Equiv.addRight K) (fun A ↦ genLegendre (ExtField p I) (A + K))
    (genLegendre (ExtField p I)) fun _ ↦ rfl]
  exact sum_genLegendre_eq_zero I hp2

end ExtFieldWeil
end WeilBound

/-! ### 2. Exact Single-Bit Balance and Exact Minimal Period of `counterKeystream` -/

section BalanceAndMinimalPeriod

private lemma card_prfBit_field {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) :
    (Finset.univ.filter (fun A : F ↦ prfBit F A = 0)).card = (Fintype.card F + 1) / 2 ∧
      (Finset.univ.filter (fun A : F ↦ prfBit F A = 1)).card = (Fintype.card F - 1) / 2 := by
  classical
  set N₀ := (Finset.univ.filter (fun A : F ↦ prfBit F A = 0)).card
  set N₁ := (Finset.univ.filter (fun A : F ↦ prfBit F A = 1)).card
  have hpart : N₀ + N₁ = Fintype.card F := by
    simpa [N₀, N₁, show Finset.univ.filter (fun A : F ↦ ¬ prfBit F A = 0) = Finset.univ.filter
      (fun A : F ↦ prfBit F A = 1) by ext A; simp [prfBit_ne_zero_iff]] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun A : F ↦ prfBit F A = 0)
  have hsum : (∑ A : F, (genLegendre F A + if A = 0 then (1 : ℤ) else 0)) =
      ∑ A : F, (1 - 2 * if prfBit F A = 1 then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun A _ ↦ by
      rcases genLegendre_values F A with h | h | h
      · rw [(genLegendre_eq_zero_iff F A).mp h]; simp
      · have h0 : A ≠ 0 := fun h0 ↦ by simp [h0] at h
        simp [h, h0, (prfBit_eq_zero_iff F A).mpr (Or.inr h)]
      · simp [h, show A ≠ 0 from fun h0 ↦ by simp [h0] at h, (prfBit_eq_one_iff F A).mpr h]
  rw [Finset.sum_add_distrib, sum_genLegendre_eq_zero_of_ringChar_ne_two hchar, zero_add,
    Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ ↦ (1 : ℤ)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole] at hsum
  change 1 = (Fintype.card F : ℤ) - 2 * (N₁ : ℤ) at hsum
  have := Fintype.card_pos (α := F); omega

private lemma card_filter_equiv_iff {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a ↔ Q (e a)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ by simpa [← hPQ a] using ha)
    (fun _ _ _ _ h ↦ e.injective h) fun b hb ↦ ⟨e.symm b,
      by simpa [hPQ (e.symm b), e.apply_symm_apply] using hb, e.apply_symm_apply b⟩

private lemma sum_indicator_periodic_mul {f : ℕ → Fin 2} {T : ℕ} (hper : Function.Periodic f T)
    (q : ℕ) : (∑ n ∈ Finset.range (q * T), if f n = 1 then 1 else 0) =
      q * ∑ n ∈ Finset.range T, if f n = 1 then 1 else 0 := by
  have hmul : ∀ m j : ℕ, f (m * T + j) = f j := fun m j ↦ by
    induction m with | zero => simp | succ m ih => rw [Nat.succ_mul, add_right_comm, hper, ih]
  induction q with | zero => simp | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [hmul q j])

variable {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]

/-- Over $\mathbb{F}_{p^r}$ ($p \neq 2$), exactly $(p^r + 1) / 2$ field elements map to `0`. -/
theorem card_prfBit_eq_zero (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r) :
    (Finset.univ.filter (fun A : ExtField p I ↦ prfBit (ExtField p I) A = 0)).card =
      (p ^ r + 1) / 2 := by
  rw [(card_prfBit_field (ringChar_extField_ne_two hp2)).1, card_extField Fact.out hr]

/-- Over $\mathbb{F}_{p^r}$ ($p \neq 2$), exactly $(p^r - 1) / 2$ field elements map to `1`. -/
theorem card_prfBit_eq_one (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r) :
    (Finset.univ.filter (fun A : ExtField p I ↦ prfBit (ExtField p I) A = 1)).card =
      (p ^ r - 1) / 2 := by
  rw [(card_prfBit_field (ringChar_extField_ne_two hp2)).2, card_extField Fact.out hr]

/-- Exact single-bit frequency of `counterKeystream` across one full cycle $\mathrm{Fin}(p^r)$:
`0` occurs $(p^r + 1) / 2$ times and `1` occurs $(p^r - 1) / 2$ times for every key $K$. -/
theorem card_counterKeystream_bit (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) (b : Fin 2) :
    (Finset.univ.filter (fun n : Fin (p ^ r) ↦ counterKeystream p I r K (n : ℕ) = b)).card =
      if b = 0 then (p ^ r + 1) / 2 else (p ^ r - 1) / 2 := by
  rw [card_filter_equiv_iff
    ((Equiv.ofBijective _ (polyEncode_bijective_fin I hr)).trans (Equiv.addRight K))
    _ (fun A ↦ prfBit (ExtField p I) A = b) fun _ ↦ by
      rw [counterKeystream_def, legendrePRF_def]; rfl]
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
    simp [card_prfBit_eq_zero I hp2 hr, card_prfBit_eq_one I hp2 hr]

/-- **Exact Least Positive Period of `counterKeystream`**: for any odd prime $p$, irreducible $I$
of degree $r$, and secret key $K \in \mathbb{F}_{p^r}$, every positive period $T$ of
`counterKeystream p I r K` satisfies $p^r \le T$ (hence $T = p^r$ whenever $T \le p^r$). -/
theorem counterKeystream_least_period_eq_pow (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {T : ℕ} (hT_pos : 0 < T)
    (hper : Function.Periodic (counterKeystream p I r K) T) :
    p ^ r ≤ T ∧ (T ≤ p ^ r → T = p ^ r) := by
  have hge : p ^ r ≤ T := by
    classical
    by_contra hlt; push Not at hlt
    have hp : p.Prime := Fact.out
    have hr_pos : 0 < r := hr ▸ (Fact.out : Irreducible I).natDegree_pos
    have hex : ∃ t, 0 < t ∧ Function.Periodic (counterKeystream p I r K) t := ⟨T, hT_pos, hper⟩
    set T₀ := Nat.find hex; have hT₀ := Nat.find_spec hex
    have hT₀_lt : T₀ < p ^ r := lt_of_le_of_lt (Nat.find_min' hex ⟨hT_pos, hper⟩) hlt
    obtain ⟨m, hm_eq⟩ := (counterKeystream_period_dvd I K hT₀.1 hT₀.2
      fun _ h1 h2 ↦ Nat.find_min' hex ⟨h1, h2⟩).1
    have hq_prime : m.minFac.Prime :=
      Nat.minFac_prime (fun h1 ↦ by rw [h1, mul_one] at hm_eq; omega)
    have hp_dvd_m : p ∣ m := ((Nat.dvd_prime hp).mp (hq_prime.dvd_of_dvd_pow
      (dvd_trans (Nat.minFac_dvd m) ⟨T₀, by rw [mul_comm, ← hm_eq]⟩))).resolve_left
        hq_prime.ne_one ▸ Nat.minFac_dvd m
    have hcount : (∑ n ∈ Finset.range (p ^ r),
        if counterKeystream p I r K n = 1 then 1 else 0) = (p ^ r - 1) / 2 := by
      rw [← Fin.sum_univ_eq_sum_range _ (p ^ r)]
      have hc := card_counterKeystream_bit I hp2 hr K 1
      simp only [Fin.one_eq_zero_iff] at hc; simpa [Finset.sum_boole] using hc
    have hp_even : p ∣ 2 * ((p ^ r - 1) / 2) := dvd_mul_of_dvd_right (dvd_trans hp_dvd_m ⟨_, by
      rw [← hcount, ← show m * T₀ = p ^ r by rw [mul_comm, ← hm_eq]]
      exact sum_indicator_periodic_mul hT₀.2 m⟩) 2
    have heven : 2 * ((p ^ r - 1) / 2) + 1 = p ^ r := by
      obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := r); omega
    have hpow : p ∣ p ^ r := dvd_pow_self p hr_pos.ne'
    rw [← heven] at hpow; exact hp.not_dvd_one ((Nat.dvd_add_right hp_even).mp hpow)
  exact ⟨hge, fun hle ↦ le_antisymm hle hge⟩

end BalanceAndMinimalPeriod

/-! ### 3. Statistical Indistinguishability over $\mathbb{F}_{p^r}$ -/

section StatisticalIndistinguishability

/-- Occurrence count $N_l$ of an $l$-bit pattern $b$ across shifts $(A + \delta_t)_{t < l}$ in
$F$. -/
noncomputable def windowPatternCount (F : Type*) [Field F] [Fintype F] (K : F) {l : ℕ}
    (δ : Fin l → F) (b : Fin l → Fin 2) : ℕ :=
  (Finset.univ.filter (fun A : F ↦ ∀ t : Fin l, legendrePRF F K (A + δ t) = b t)).card

/-- Unfolding lemma for `windowPatternCount`. -/
theorem windowPatternCount_def (F : Type*) [Field F] [Fintype F] (K : F) {l : ℕ}
    (δ : Fin l → F) (b : Fin l → Fin 2) : windowPatternCount F K δ b =
      (Finset.univ.filter (fun A : F ↦ ∀ t : Fin l, legendrePRF F K (A + δ t) = b t)).card := by rfl

/-- Occurrence count of an $l$-bit pattern $b$ over $n \in \mathrm{Fin}(p^r)$ with offsets
$\delta$. -/
noncomputable def encodedWindowPatternCount (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) {l : ℕ}
    (δ : Fin l → ExtField p I) (b : Fin l → Fin 2) : ℕ :=
  (Finset.univ.filter (fun n : Fin (p ^ r) ↦
    ∀ t : Fin l, legendrePRF (ExtField p I) K (polyEncode p I r (n : ℕ) + δ t) = b t)).card

/-- Unfolding lemma for `encodedWindowPatternCount`. -/
theorem encodedWindowPatternCount_def (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) {l : ℕ}
    (δ : Fin l → ExtField p I) (b : Fin l → Fin 2) : encodedWindowPatternCount p I r K δ b =
      (Finset.univ.filter (fun n : Fin (p ^ r) ↦ ∀ t : Fin l,
        legendrePRF (ExtField p I) K (polyEncode p I r (n : ℕ) + δ t) = b t)).card := by rfl

/-- Bijectivity of `polyEncode` on $\mathrm{Fin}(p^r)$ identifies `encodedWindowPatternCount`
with `windowPatternCount` on $\mathbb{F}_{p^r}$. -/
theorem encodedWindowPatternCount_eq_windowPatternCount {p : ℕ} [Fact p.Prime]
    (I : (ZMod p)[X]) [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {l : ℕ} (δ : Fin l → ExtField p I) (b : Fin l → Fin 2) :
    encodedWindowPatternCount p I r K δ b = windowPatternCount (ExtField p I) K δ b :=
  card_filter_equiv_iff (Equiv.ofBijective _ (polyEncode_bijective_fin I hr)) _ _ fun _ ↦ Iff.rfl

/-- Sign encoding $\{0, 1\} \to \{+1, -1\} \subset \mathbb{R}$ mapping `0` to $+1$ and `1` to
$-1$. -/
def bitSign (u : Fin 2) : ℝ := if u = 0 then 1 else -1

/-- Unfolding lemma for `bitSign`. -/
theorem bitSign_def (u : Fin 2) : bitSign u = if u = 0 then 1 else -1 := by rfl

@[simp] theorem bitSign_zero : bitSign 0 = 1 := by rfl
@[simp] theorem bitSign_one : bitSign 1 = -1 := by rfl

private lemma abs_bitSign (u : Fin 2) : |bitSign u| = 1 := by
  rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;> simp

private lemma abs_sub_le_add {a m b c d : ℝ} (h1 : |a - m| ≤ c) (h2 : |m - b| ≤ d) :
    |a - b| ≤ c + d :=
  (show a - b = (a - m) + (m - b) by ring) ▸ (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma abs_sub_le_of_nonneg_le {a b c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ c) (hb0 : 0 ≤ b)
    (hb : b ≤ c) : |a - b| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sum_sub_sum_le_of_eq_outside {α : Type*} [Fintype α]
    (B : Finset α) (f g : α → ℝ) (c : ℝ) (hout : ∀ a, a ∉ B → f a = g a)
    (hin : ∀ a ∈ B, |f a - g a| ≤ c) : |(∑ a : α, f a) - ∑ a : α, g a| ≤ (B.card : ℝ) * c := by
  rw [show (∑ a : α, f a) - ∑ a : α, g a = ∑ a ∈ B, (f a - g a) by
    rw [← Finset.sum_sub_distrib]; symm
    exact Finset.sum_subset (Finset.subset_univ B) fun a _ ha ↦ by rw [hout a ha, sub_self]]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hin).trans (by simp))

private lemma sum_subset_card_tot (l : ℕ) :
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin l))).erase ∅, (T.card : ℝ)) =
      (l : ℝ) * ((2 : ℝ) ^ l / 2) := by
  have hc : (∑ T : Finset (Fin l), (Tᶜ.card : ℝ)) = ∑ T : Finset (Fin l), (T.card : ℝ) :=
    Fintype.sum_equiv (Function.Involutive.toPerm _ compl_involutive) _ _ fun _ ↦ rfl
  have ha : ∀ T : Finset (Fin l), (T.card : ℝ) + (Tᶜ.card : ℝ) = l := fun T ↦ by
    rw [Finset.card_compl, Fintype.card_fin]
    exact_mod_cast Nat.add_sub_of_le (by simpa using Finset.card_le_univ T)
  have hs : (∑ T : Finset (Fin l), ((T.card : ℝ) + (Tᶜ.card : ℝ))) = (2 : ℝ) ^ l * l := by
    simp [ha, mul_comm]
  rw [Finset.sum_add_distrib, hc] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin l))), Finset.card_empty,
    Nat.cast_zero, zero_add] at hs; linarith

private lemma sum_subset_card_sub_one (l : ℕ) :
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin l))).erase ∅, ((T.card : ℝ) - 1)) =
      (l : ℝ) * ((2 : ℝ) ^ l / 2) - ((2 : ℝ) ^ l - 1) := by
  rw [Finset.sum_sub_distrib, sum_subset_card_tot, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_sub (Nat.one_le_pow l 2 (by omega)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]

section FieldWindowBounds
variable {F : Type*} [Field F] [Fintype F]

private lemma charFactor_of_ne_zero (u : Fin 2) {x : F} (hx : x ≠ 0) :
    (1 + bitSign u * (genLegendre F x : ℝ)) / 2 = if prfBit F x = u then 1 else 0 := by
  rcases genLegendre_values F x with h | h | h
  · exact absurd ((genLegendre_eq_zero_iff F x).mp h) hx
  · have hb := (prfBit_eq_zero_iff F x).mpr (Or.inr h)
    rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;> norm_num [h, hb]
  · have hb := (prfBit_eq_one_iff F x).mpr h
    rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;> norm_num [h, hb]

private lemma charFactor_bounds (u : Fin 2) (x : F) :
    0 ≤ (1 + bitSign u * (genLegendre F x : ℝ)) / 2 ∧
      (1 + bitSign u * (genLegendre F x : ℝ)) / 2 ≤ 1 := by
  rcases genLegendre_values F x with h | h | h <;>
    rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl <;> norm_num [h]

/-- Exact indicator representation of an $l$-bit Legendre PRF pattern at any query $A \in F$
avoiding the $l$ zero-crossings $A + K + \delta_t = 0$. -/
theorem windowIndicator_eq_prod_of_ne_zero (K : F) {l : ℕ} (δ : Fin l → F) (b : Fin l → Fin 2)
    {A : F} (hA : ∀ t : Fin l, A + K + δ t ≠ 0) :
    (if ∀ t : Fin l, legendrePRF F K (A + δ t) = b t then (1 : ℝ) else 0) =
      ∏ t : Fin l, (1 + bitSign (b t) * (genLegendre F (A + K + δ t) : ℝ)) / 2 := by
  simp_rw [fun t : Fin l ↦ show (1 + bitSign (b t) * (genLegendre F (A + K + δ t) : ℝ)) / 2 =
      if legendrePRF F K (A + δ t) = b t then 1 else 0 by
    rw [charFactor_of_ne_zero (b t) (hA t), legendrePRF_def, add_right_comm A (δ t) K]]
  by_cases h : ∀ t : Fin l, legendrePRF F K (A + δ t) = b t; · simp [h]
  · simp only [h, ↓reduceIte]; push Not at h; obtain ⟨t₀, ht₀⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm

private lemma abs_windowIndicator_sub_prod_le_half (K : F) {l : ℕ} {δ : Fin l → F}
    (hinj : Function.Injective δ) (b : Fin l → Fin 2) (A : F) :
    |(if ∀ t : Fin l, legendrePRF F K (A + δ t) = b t then (1 : ℝ) else 0) -
        ∏ t : Fin l, (1 + bitSign (b t) * (genLegendre F (A + K + δ t) : ℝ)) / 2| ≤ 1 / 2 := by
  let fac : Fin l → ℝ := fun t ↦ (1 + bitSign (b t) * (genLegendre F (A + K + δ t) : ℝ)) / 2
  by_cases hgood : ∀ t : Fin l, A + K + δ t ≠ 0
  · rw [windowIndicator_eq_prod_of_ne_zero K δ b hgood]; norm_num
  · push Not at hgood; obtain ⟨t₀, ht₀⟩ := hgood
    change |(if ∀ t : Fin l, legendrePRF F K (A + δ t) = b t then (1 : ℝ) else 0) -
      ∏ t : Fin l, fac t| ≤ 1 / 2
    rw [← Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ t₀),
      show fac t₀ = 1 / 2 by simp [fac, ht₀]]
    by_cases hall : ∀ t : Fin l, legendrePRF F K (A + δ t) = b t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, Finset.prod_eq_one fun t ht ↦ by
        have hx : A + K + δ t ≠ 0 := fun hz ↦
          hinj.ne (Finset.ne_of_mem_erase ht) (by linear_combination hz - ht₀)
        simp only [fac, charFactor_of_ne_zero (b t) hx, ← add_right_comm A (δ t) K,
          ← legendrePRF_def, hall t, ↓reduceIte]]; norm_num
    · have := Finset.prod_nonneg (s := Finset.univ.erase t₀) fun t _ ↦
        (charFactor_bounds (b t) (A + K + δ t)).1
      have := Finset.prod_le_one₀ (s := Finset.univ.erase t₀)
        (fun t _ ↦ (charFactor_bounds (b t) (A + K + δ t)).1)
        (fun t _ ↦ (charFactor_bounds (b t) (A + K + δ t)).2)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall, zero_sub, abs_neg,
        abs_of_nonneg (by linarith)]; linarith

private lemma genLegendre_prod {ι : Type*} (s : Finset ι) (g : ι → F) :
    genLegendre F (∏ i ∈ s, g i) = ∏ i ∈ s, genLegendre F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, genLegendre_mul, ih, Finset.prod_insert ha]

private lemma abs_subset_charSum_le (hchar : ringChar F ≠ 2) (K : F) {l : ℕ} {δ : Fin l → F}
    (hinj : Function.Injective δ) {T : Finset (Fin l)} (hT : T.Nonempty) :
    |∑ A : F, ∏ t ∈ T, (genLegendre F (A + K + δ t) : ℝ)| ≤
      ((T.card : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  let fT : F[X] := ∏ t ∈ T, (X + C (K + δ t))
  have hsf : Squarefree fT := Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij ↦ by
      have hu : IsUnit (-(K + δ i) - -(K + δ j)) :=
        isUnit_iff_ne_zero.mpr fun h0 ↦ hinj.ne hij (by linear_combination -h0)
      simpa [sub_eq_add_neg] using (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hu).isRelPrime)
    fun i _ ↦ (by simp [sub_eq_add_neg] : (X + C (K + δ i) : F[X]) = X - C (-(K + δ i))) ▸
      (Polynomial.irreducible_X_sub_C (-(K + δ i))).squarefree
  have hdeg : fT.natDegree = T.card := by
    rw [Polynomial.natDegree_prod_of_monic T _ fun t _ ↦ Polynomial.monic_X_add_C (K + δ t)]
    simp_rw [Polynomial.natDegree_X_add_C]; simp
  simp_rw [← (fun A : F ↦ by
    rw [show fT.eval A = ∏ t ∈ T, (A + K + δ t) by simp [fT, Polynomial.eval_prod, add_assoc],
      genLegendre_prod, Int.cast_prod] : ∀ A : F,
      (genLegendre F (fT.eval A) : ℝ) = ∏ t ∈ T, (genLegendre F (A + K + δ t) : ℝ))]
  simpa [hdeg] using weil_bound_genLegendre_of_squarefree hchar hsf (hdeg ▸ hT.card_pos)

private lemma abs_filter_window_sub_le {S : Type*} [Fintype S] (g : S → F)
    (hg : Function.Injective g) (K : F) {l : ℕ} {δ : Fin l → F} (hinj : Function.Injective δ)
    (b : Fin l → Fin 2) (bound : Finset (Fin l) → ℝ)
    (hbound : ∀ T ∈ (Finset.univ : Finset (Finset (Fin l))).erase ∅,
      |∑ a : S, ∏ t ∈ T, (genLegendre F (g a + K + δ t) : ℝ)| ≤ bound T) :
    |((Finset.univ.filter (fun a : S ↦ ∀ t : Fin l, legendrePRF F K (g a + δ t) = b t)).card :
        ℝ) - (Fintype.card S : ℝ) / (2 : ℝ) ^ l| ≤
      (1 / (2 : ℝ) ^ l) * ∑ T ∈ (Finset.univ : Finset (Finset (Fin l))).erase ∅, bound T +
        (l : ℝ) / 2 := by
  classical
  let prd : S → ℝ := fun a ↦
    ∏ t : Fin l, (1 + bitSign (b t) * (genLegendre F (g a + K + δ t) : ℝ)) / 2
  set E : Finset (Finset (Fin l)) := (Finset.univ : Finset (Finset (Fin l))).erase ∅
  let B : Finset S := Finset.univ.filter (fun a : S ↦ ∃ t : Fin l, g a + K + δ t = 0)
  have hB : B.card ≤ l := by
    rw [← Finset.card_image_of_injective B hg]
    refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin l)).image fun t ↦ -K - δ t)
      fun x hx ↦ ?_).trans (Finset.card_image_le.trans (by simp))
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨t, ht⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, by linear_combination -ht⟩
  have hzero : |((Finset.univ.filter (fun a : S ↦
      ∀ t : Fin l, legendrePRF F K (g a + δ t) = b t)).card : ℝ) - ∑ a : S, prd a| ≤
      (l : ℝ) / 2 := by
    rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have : (B.card : ℝ) ≤ l := Nat.cast_le.mpr hB
    exact (abs_sum_sub_sum_le_of_eq_outside B _ _ (1 / 2)
      (fun a haB ↦ windowIndicator_eq_prod_of_ne_zero K δ b
        fun t ht0 ↦ haB (Finset.mem_filter.mpr ⟨Finset.mem_univ a, t, ht0⟩))
      fun a _ ↦ abs_windowIndicator_sub_prod_le_half K hinj b (g a)).trans (by linarith)
  have hexp : (∑ a : S, prd a) = (Fintype.card S : ℝ) / (2 : ℝ) ^ l + (1 / (2 : ℝ) ^ l) *
      ∑ T ∈ E, (∏ t ∈ T, bitSign (b t)) * ∑ a : S, ∏ t ∈ T, (genLegendre F (g a + K +
        δ t) : ℝ) := by
    simp_rw [fun a : S ↦ show prd a = (1 / (2 : ℝ) ^ l) * ∑ T : Finset (Fin l),
        (∏ t ∈ T, bitSign (b t)) * ∏ t ∈ T, (genLegendre F (g a + K + δ t) : ℝ) by
      simp only [prd, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [div_eq_inv_mul, ← one_div, Finset.prod_one_add, Finset.powerset_univ]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib)]
    rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin l))) _ (Finset.mem_univ ∅),
      mul_add]; congr 1; simp [div_eq_inv_mul]
  have hrem : |(∑ a : S, prd a) - (Fintype.card S : ℝ) / (2 : ℝ) ^ l| ≤
      (1 / (2 : ℝ) ^ l) * ∑ T ∈ E, bound T := by
    rw [hexp, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun T hT ↦ ?_)) (by positivity)
    rw [abs_mul, Finset.abs_prod]; simpa [abs_bitSign] using hbound T hT
  exact (abs_sub_le_add hzero hrem).trans_eq (add_comm _ _)

/-- Statistical indistinguishability over any finite field $F$ of odd characteristic: proves both
the sharp Weil-plus-root error bound $(l / 2 - 1 + 2^{-l})\sqrt{|F|} + l / 2$ and the clean
uniform bound $l\sqrt{|F|}$ for any $l$ distinct offsets $\delta$ and $l$-bit pattern $b$. -/
theorem statistical_indistinguishability_field (hchar : ringChar F ≠ 2) (K : F) {l : ℕ}
    {δ : Fin l → F} (hinj : Function.Injective δ) (b : Fin l → Fin 2) :
    |(windowPatternCount F K δ b : ℝ) - (Fintype.card F : ℝ) / (2 : ℝ) ^ l| ≤
        ((l : ℝ) / 2 - 1 + 1 / (2 : ℝ) ^ l) * Real.sqrt (Fintype.card F) + (l : ℝ) / 2 ∧
      |(windowPatternCount F K δ b : ℝ) - (Fintype.card F : ℝ) / (2 : ℝ) ^ l| ≤
        (l : ℝ) * Real.sqrt (Fintype.card F) := by
  have hmain := abs_filter_window_sub_le id Function.injective_id K hinj b
    (fun T ↦ ((T.card : ℝ) - 1) * Real.sqrt (Fintype.card F)) fun T hT ↦
      abs_subset_charSum_le hchar K hinj
        (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT))
  rw [show (1 / (2 : ℝ) ^ l) * ∑ T ∈ (Finset.univ : Finset (Finset (Fin l))).erase ∅,
      ((T.card : ℝ) - 1) * Real.sqrt (Fintype.card F) =
      ((l : ℝ) / 2 - 1 + 1 / (2 : ℝ) ^ l) * Real.sqrt (Fintype.card F) by
    rw [← Finset.sum_mul, ← mul_assoc, sum_subset_card_sub_one]; field_simp; ring] at hmain
  simp only [id_eq] at hmain; rw [← windowPatternCount_def] at hmain
  have := div_le_one_of_le₀ (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ l) (by positivity)
  have := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card F)
  exact ⟨hmain, hmain.trans (by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])⟩

end FieldWindowBounds

section MooreHelpers

private lemma trace_pow_prime {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (x : F) :
    Algebra.trace (ZMod p) F (x ^ p) = Algebra.trace (ZMod p) F x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [← show (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) x = x ^ p by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card], Algebra.trace_eq_of_algEquiv]

private lemma trace_pow_prime_pow {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (k : ℕ) (x : F) :
    Algebra.trace (ZMod p) F (x ^ p ^ k) = Algebra.trace (ZMod p) F x := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, pow_mul, trace_pow_prime, ih]

private lemma trace_dual_repr {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (W : Submodule (ZMod p) F) {s : ℕ}
    (hs : Module.finrank (ZMod p) (F ⧸ W) = s) :
    ∃ c : Fin s → F, LinearIndependent (ZMod p) c ∧
      ∀ x : F, x ∈ W ↔ ∀ i : Fin s, Algebra.trace (ZMod p) F (c i * x) = 0 := by
  let trMap : F →ₗ[ZMod p] Module.Dual (ZMod p) F :=
    { toFun := fun c ↦
        { toFun := fun x ↦ Algebra.trace (ZMod p) F (c * x)
          map_add' := fun x y ↦ by rw [mul_add, map_add]
          map_smul' := fun a x ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' := fun c₁ c₂ ↦ by ext x; simp [add_mul, map_add]
      map_smul' := fun a c ↦ by ext x; simp [map_smul] }
  obtain ⟨b₀, hb₀⟩ := DFunLike.ne_iff.mp (Algebra.trace_ne_zero (ZMod p) F)
  have hinj : Function.Injective trMap := LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr
    fun c hc ↦ by_contra fun hc0 ↦ hb₀ <| by
      simpa [trMap, mul_inv_cancel_left₀ hc0] using DFunLike.congr_fun hc (c⁻¹ * b₀)
  let eDual : F ≃ₗ[ZMod p] Module.Dual (ZMod p) F := LinearEquiv.ofBijective trMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ZMod p) (V := F)).symm).mp hinj⟩
  let b := Module.finBasisOfFinrankEq (ZMod p) (F ⧸ W) hs
  let ℓ : Fin s → Module.Dual (ZMod p) F := fun i ↦ (b.coord i).comp W.mkQ
  refine ⟨fun i ↦ eDual.symm (ℓ i),
    (eDual.symm.toLinearMap.linearIndependent_iff (LinearEquiv.ker eDual.symm)).mpr
      (Fintype.linearIndependent_iff.mpr fun a ha j ↦ by
        obtain ⟨y, hy⟩ := Submodule.mkQ_surjective W (b j)
        simpa [ℓ, hy, Finsupp.single_apply] using DFunLike.congr_fun ha y), fun x ↦ ?_⟩
  change x ∈ W ↔ ∀ i : Fin s, (eDual (eDual.symm (ℓ i))) x = 0
  simp_rw [LinearEquiv.apply_symm_apply]
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · simp [ℓ, LinearMap.mem_ker.mp ((Submodule.ker_mkQ W).symm ▸ hx)]
  · rw [← Submodule.ker_mkQ W, LinearMap.mem_ker]
    exact b.repr.injective (Finsupp.ext fun i ↦ by simpa [ℓ] using hx i)

private noncomputable def pPolyLinearMap {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {ι : Type*} (s : Finset ι) (a : ι → F) (e : ι → ℕ) : F →ₗ[ZMod p] F where
  toFun x := (∑ j ∈ s, C (a j) * X ^ p ^ e j).eval x
  map_add' x y := by
    have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
    have : ExpChar F p := ExpChar.prime Fact.out
    simp only [Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_pow_char_pow, mul_add]
  map_smul' c x := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    simp only [Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.smul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card_pow, mul_left_comm,
        ← Algebra.smul_def]

private lemma coeff_pPoly_sum {F : Type*} [CommSemiring F] {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (a : ι → F) {e : ι → ℕ} (he : Function.Injective e) {j₀ : ι} (hj₀ : j₀ ∈ s) :
    (∑ j ∈ s, C (a j) * X ^ p ^ e j).coeff (p ^ e j₀) = a j₀ := by
  simp only [Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (he (Nat.pow_right_injective hp.one_lt h.symm)) hj) (fun h ↦ absurd hj₀ h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma moore_submatrix_trivial {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [ExpChar F p] [PerfectRing F p] [Algebra (ZMod p) F] {s : ℕ} {c : Fin s → F}
    (hc : LinearIndependent (ZMod p) c) {w : Fin s → F}
    (hw : ∀ i : Fin s, ∑ j : Fin s, ((frobeniusEquiv F p).symm^[(j : ℕ)] (c i)) * w j = 0) :
    w = 0 := by
  classical
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact Subsingleton.elim w 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  by_contra hw0; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw0
  have hpow : ∀ i : Fin (m + 1),
      ∑ j : Fin (m + 1), w j ^ p ^ m * (c i) ^ p ^ (m - (j : ℕ)) = 0 := fun i ↦ by
    have h0 := congrArg (iterateFrobenius F p m) (hw i); rw [map_zero, map_sum] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, mul_comm _ (w j ^ p ^ m)]
    congr 1
    have hm_eq : p ^ m = p ^ (j : ℕ) * p ^ (m - (j : ℕ)) := by
      rw [← pow_add]; congr 1; have := j.isLt; omega
    rw [hm_eq, pow_mul, iterate_frobeniusEquiv_symm_pow_p_pow]
  let Q : F[X] := ∑ j : Fin (m + 1), C (w j ^ p ^ m) * X ^ p ^ (m - (j : ℕ))
  let fQ := pPolyLinearMap (p := p) Finset.univ (fun j : Fin (m + 1) ↦ w j ^ p ^ m)
    (fun j ↦ m - (j : ℕ))
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hj₀ <| eq_zero_of_pow_eq_zero <| by
    have hc := coeff_pPoly_sum (F := F) hp Finset.univ (fun j : Fin (m + 1) ↦ w j ^ p ^ m)
      (e := fun j : Fin (m + 1) ↦ m - (j : ℕ))
      (fun a b (h : m - (a : ℕ) = m - (b : ℕ)) ↦
        Fin.ext (by have := a.isLt; have := b.isLt; omega)) (Finset.mem_univ j₀)
    change Q.coeff (p ^ (m - (j₀ : ℕ))) = w j₀ ^ p ^ m at hc
    rw [hQ0, coeff_zero] at hc; exact hc.symm
  have hQ_deg : Q.natDegree ≤ p ^ m := natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right hp.pos (Nat.sub_le m _))
  let φ : (Fin (m + 1) → ZMod p) → F := fun α ↦ ∑ i : Fin (m + 1), α i • c i
  have hφ_inj : Function.Injective φ := fun α β h ↦ funext fun i ↦ sub_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp hc (α - β) (by
      simpa only [φ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] using sub_eq_zero.mpr h) i
  have hle := (Finset.card_le_card ((Finset.image_subset_iff (s := Finset.univ) (f := φ)).mpr
    fun α _ ↦ Multiset.mem_toFinset.mpr ((mem_roots hQ_ne).mpr <| by
      change fQ (∑ i : Fin (m + 1), α i • c i) = 0; rw [map_sum, Finset.sum_eq_zero]
      exact fun i _ ↦ by rw [map_smul, show fQ (c i) = 0 by
        simpa [fQ, pPolyLinearMap, Polynomial.eval_finsetSum] using hpow i, smul_zero]))).trans
    ((Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hQ_deg))
  rw [Finset.card_image_of_injective Finset.univ hφ_inj, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin] at hle
  exact absurd (hle : p ^ (m + 1) ≤ p ^ m)
    (Nat.not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self m)))

end MooreHelpers

section AffineWindowBounds
variable {F : Type*} [Field F] [Fintype F]

private lemma exists_moore_surj_poly {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (W : Submodule (ZMod p) F) [DecidablePred (· ∈ W)] (hW_top : W ≠ ⊤) :
    ∃ (s : ℕ) (P : F[X]) (u₀ : F), 1 ≤ s ∧ u₀ ≠ 0 ∧ P.natDegree = p ^ s ∧ P.derivative = C u₀ ∧
      ∀ φ : F → ℝ, (∑ z : F, φ (P.eval z)) = (p ^ s : ℝ) * ∑ w : W, φ (w : F) := by
  classical
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have : ExpChar F p := ExpChar.prime hp
  have : PerfectRing F p := PerfectRing.ofFiniteOfIsReduced p F
  set s := Module.finrank (ZMod p) (F ⧸ W)
  have : Nontrivial (F ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW_top
  have hs_pos : 1 ≤ s := Module.finrank_pos; obtain ⟨c, hc_ind, hc_mem⟩ := trace_dual_repr W rfl
  let T : (Fin (s + 1) → F) →ₗ[F] (Fin s → F) :=
    { toFun := fun u i ↦ ∑ j : Fin (s + 1), ((frobeniusEquiv F p).symm^[(j : ℕ)] (c i)) * u j
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_eq_card_basis (Pi.basisFun F (Fin s)),
      Module.finrank_eq_card_basis (Pi.basisFun F (Fin (s + 1)))]; simp)
  obtain ⟨u, hu_ker, hu0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hTu : ∀ i : Fin s,
      ∑ j : Fin (s + 1), ((frobeniusEquiv F p).symm^[(j : ℕ)] (c i)) * u j = 0 :=
    fun i ↦ congrFun (LinearMap.mem_ker.mp hu_ker) i
  have hus : u ⟨s, Nat.lt_succ_self s⟩ ≠ 0 := fun h0 ↦ hu0 <| by
    have hz := moore_submatrix_trivial (w := fun k : Fin s ↦ u k.castSucc) hc_ind fun i ↦ by
      have hi := hTu i; rw [Fin.sum_univ_castSucc] at hi
      simp only [Fin.val_castSucc, show u (Fin.last s) = 0 from h0, mul_zero, add_zero] at hi
      exact hi
    ext j; exact Fin.lastCases h0 (fun k ↦ congrFun hz k) j
  have hu_zero : u 0 ≠ 0 := fun h0 ↦ hu0 <| by
    have hz := moore_submatrix_trivial (w := fun k : Fin s ↦ u k.succ ^ p) hc_ind fun i ↦ by
      have hi := hTu i; rw [Fin.sum_univ_succ, Fin.val_zero, Function.iterate_zero, id_eq, h0,
        mul_zero, zero_add] at hi
      have hfp := congrArg (frobeniusEquiv F p) hi; rw [map_zero, map_sum] at hfp
      exact (Finset.sum_congr rfl fun j _ ↦ by
        simp only [map_mul, Fin.val_succ, Function.iterate_succ_apply',
          RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def]).trans hfp
    exact funext (Fin.cases h0 fun k ↦ eq_zero_of_pow_eq_zero (congrFun hz k))
  let P : F[X] := ∑ j : Fin (s + 1), C (u j ^ p ^ (j : ℕ)) * X ^ p ^ (j : ℕ)
  have hP_coeff : P.coeff (p ^ s) = u ⟨s, Nat.lt_succ_self s⟩ ^ p ^ s :=
    coeff_pPoly_sum (F := F) hp Finset.univ (fun j ↦ u j ^ p ^ (j : ℕ)) Fin.val_injective
      (Finset.mem_univ ⟨s, Nat.lt_succ_self s⟩)
  have hP_ne : P ≠ 0 :=
    fun h0 ↦ hus (eq_zero_of_pow_eq_zero (by rwa [h0, coeff_zero, eq_comm] at hP_coeff))
  have hP_deg : P.natDegree = p ^ s := le_antisymm (natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right hp.pos (by omega)))
    (le_natDegree_of_ne_zero (hP_coeff.symm ▸ pow_ne_zero _ hus))
  have hP_deriv : P.derivative = C (u 0) := by
    rw [derivative_sum, Fin.sum_univ_succ]
    have h0 : derivative (C (u 0 ^ p ^ (0 : ℕ)) * X ^ p ^ (0 : ℕ)) = C (u 0) := by simp
    have hk : ∀ k : Fin s, derivative (C (u k.succ ^ p ^ (k.succ : ℕ)) *
        X ^ p ^ (k.succ : ℕ)) = 0 := fun k ↦ by
      rw [derivative_C_mul_X_pow, Fin.val_succ, pow_succ', Nat.cast_mul, CharP.cast_eq_zero]; simp
    simp only [Fin.val_zero, h0, hk, Finset.sum_const_zero, add_zero]
  have hP_mem : ∀ z : F, P.eval z ∈ W := fun z ↦ (hc_mem (P.eval z)).mpr fun i ↦ by
    have hmul : c i * P.eval z = ∑ j : Fin (s + 1),
        (((frobeniusEquiv F p).symm^[(j : ℕ)] (c i)) * u j * z) ^ p ^ (j : ℕ) := by
      simp only [P, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_pow, mul_pow, iterate_frobeniusEquiv_symm_pow_p_pow, mul_assoc]
    rw [hmul, map_sum]; simp_rw [trace_pow_prime_pow]
    rw [← map_sum, ← Finset.sum_mul, hTu i, zero_mul, map_zero]
  let fP := pPolyLinearMap (p := p) Finset.univ (fun j : Fin (s + 1) ↦ u j ^ p ^ (j : ℕ)) Fin.val
  let L : F →ₗ[ZMod p] W := fP.codRestrict W hP_mem
  have hker_le : Fintype.card (LinearMap.ker L) ≤ p ^ s :=
    (Fintype.card_le_of_injective (fun z : LinearMap.ker L ↦ (⟨(z : F), Multiset.mem_toFinset.mpr
        ((mem_roots hP_ne).mpr (congrArg Subtype.val z.2))⟩ : P.roots.toFinset))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : P.roots.toFinset → F) h)).trans <| by
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg.le)
  have hker_dim_le : Module.finrank (ZMod p) (LinearMap.ker L) ≤ s := (Nat.pow_le_pow_iff_right
    hp.one_lt).mp (by rwa [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hker_le)
  have := Submodule.finrank_le L.range; have := L.finrank_range_add_finrank_ker
  have := Submodule.finrank_quotient_add_finrank W
  have hsurj : Function.Surjective L :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  have hker_card : Fintype.card (LinearMap.ker L) = p ^ s := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
      show Module.finrank (ZMod p) (LinearMap.ker L) = s by omega]
  let s₀ : W → F := Function.surjInv hsurj
  have hL_eq : ∀ (w : W) (k : LinearMap.ker L), L (s₀ w + (k : F)) = w := fun w k ↦ by
    rw [map_add, Function.surjInv_eq hsurj, show L (k : F) = 0 from k.2, add_zero]
  let e : W × LinearMap.ker L ≃ F :=
    ⟨fun x ↦ s₀ x.1 + (x.2 : F), fun z ↦ ⟨L z, ⟨z - s₀ (L z), by
        rw [LinearMap.mem_ker, map_sub, Function.surjInv_eq hsurj, sub_self]⟩⟩,
     fun ⟨w, k⟩ ↦ Prod.ext (hL_eq w k)
       (Subtype.ext (by dsimp; rw [hL_eq w k, add_sub_cancel_left])), fun z ↦ by dsimp; ring⟩
  refine ⟨s, P, u 0, hs_pos, hu_zero, hP_deg, hP_deriv, fun φ ↦ ?_⟩
  rw [← Fintype.sum_equiv e (fun x ↦ φ (x.1 : F)) (fun z ↦ φ (P.eval z)) fun ⟨w, k⟩ ↦
      congrArg φ (congrArg Subtype.val (hL_eq w k)).symm, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, hker_card, nsmul_eq_mul, Nat.cast_pow,
    ← Finset.mul_sum]

/-- **Affine-Subspace Statistical Indistinguishability**: over any finite field $F$ of odd
characteristic with base prime field $\mathbb{F}_p$, for any $a_0 \in F$,
$\mathbb{F}_p$-subspace $W \subseteq F$, secret key $K \in F$, $l$ distinct offsets $\delta$,
and $l$-bit pattern $b$, the occurrence count on the affine subspace $a_0 + W$ deviates from
$|W| / 2^l$ by at most $l\sqrt{|F|}$. -/
theorem statistical_indistinguishability_affineSubspace {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (hchar : ringChar F ≠ 2) (a₀ : F) (W : Submodule (ZMod p) F)
    [DecidablePred (· ∈ W)] (K : F) {l : ℕ} {δ : Fin l → F} (hinj : Function.Injective δ)
    (b : Fin l → Fin 2) :
    |((Finset.univ.filter (fun A : F ↦
        A - a₀ ∈ W ∧ ∀ t : Fin l, legendrePRF F K (A + δ t) = b t)).card : ℝ) -
      (Fintype.card W : ℝ) / (2 : ℝ) ^ l| ≤ (l : ℝ) * Real.sqrt (Fintype.card F) := by
  by_cases hW_top : W = ⊤
  · subst hW_top
    rw [show (Finset.univ.filter (fun A : F ↦ A - a₀ ∈ (⊤ : Submodule (ZMod p) F) ∧
        ∀ t : Fin l, legendrePRF F K (A + δ t) = b t)).card = windowPatternCount F K δ b by
      rw [windowPatternCount_def]; congr 1; ext A; simp,
      show Fintype.card (⊤ : Submodule (ZMod p) F) = Fintype.card F from
        Fintype.card_congr (Submodule.topEquiv (R := ZMod p) (M := F)).toEquiv]
    exact (statistical_indistinguishability_field hchar K hinj b).2
  · obtain ⟨s, P, u₀, _, hu₀, hP_deg, hP_deriv, hsum_eq⟩ := exists_moore_surj_poly W hW_top
    have hp : p.Prime := Fact.out; have hps_pos_nat : 0 < p ^ s := pow_pos hp.pos s
    have hps_pos : (0 : ℝ) < (p ^ s : ℝ) := by exact_mod_cast hps_pos_nat
    have hcard_bij : (Finset.univ.filter (fun A : F ↦ A - a₀ ∈ W ∧
        ∀ t : Fin l, legendrePRF F K (A + δ t) = b t)).card = (Finset.univ.filter (fun w : W ↦
        ∀ t : Fin l, legendrePRF F K (a₀ + (w : F) + δ t) = b t)).card :=
      Finset.card_bij (fun A hA ↦ ⟨A - a₀, (Finset.mem_filter.mp hA).2.1⟩)
        (fun A hA ↦ by simpa [add_sub_cancel] using (Finset.mem_filter.mp hA).2.2)
        (fun _ _ _ _ h ↦ sub_left_injective (congrArg Subtype.val h)) fun w hw ↦ ⟨a₀ + (w : F),
          by simpa [add_sub_cancel_left, w.2] using (Finset.mem_filter.mp hw).2,
          Subtype.ext (add_sub_cancel_left a₀ (w : F))⟩
    have hmain := abs_filter_window_sub_le (fun w : W ↦ a₀ + (w : F))
      (fun _ _ h ↦ Subtype.ext (add_right_injective a₀ h)) K hinj b
      (fun T ↦ (T.card : ℝ) * Real.sqrt (Fintype.card F)) fun T hT ↦ by
      have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
      let G : F[X] := ∏ t ∈ T, (P + C (a₀ + K + δ t))
      have hsf : Squarefree G := (separable_prod' (fun t₁ _ t₂ _ hij ↦
        ⟨C (δ t₁ - δ t₂)⁻¹, -C (δ t₁ - δ t₂)⁻¹, by
          rw [show C (δ t₁ - δ t₂)⁻¹ * (P + C (a₀ + K + δ t₁)) + (-C (δ t₁ - δ t₂)⁻¹) *
            (P + C (a₀ + K + δ t₂)) = C ((δ t₁ - δ t₂)⁻¹ * (δ t₁ - δ t₂)) by simp [C_sub]; ring,
            inv_mul_cancel₀ (sub_ne_zero.mpr (hinj.ne hij)), C_1]⟩)
        fun _ _ ↦ (separable_def' _).mpr ⟨0, C u₀⁻¹, by
          rw [zero_mul, zero_add, derivative_add, derivative_C, add_zero, hP_deriv,
            ← C_mul, inv_mul_cancel₀ hu₀, C_1]⟩).squarefree
      have hfac_deg : ∀ t : Fin l, (P + C (a₀ + K + δ t)).natDegree = p ^ s := fun t ↦ by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [hP_deg] using hps_pos_nat), hP_deg]
      have hG_deg : G.natDegree = T.card * p ^ s := by
        rw [Polynomial.natDegree_prod T _ fun t _ h0 ↦ by
          have := hfac_deg t; rw [h0, natDegree_zero] at this; omega]
        simp_rw [hfac_deg, Finset.sum_const, smul_eq_mul]
      have hweil := weil_bound_genLegendre_of_squarefree hchar hsf
        (hG_deg ▸ Nat.mul_pos hTne.card_pos hps_pos_nat)
      have heval : (∑ z : F, (genLegendre F (G.eval z) : ℝ)) =
          (p ^ s : ℝ) * ∑ w : W, ∏ t ∈ T, (genLegendre F (a₀ + (w : F) + K + δ t) : ℝ) := by
        simp_rw [show ∀ z : F, (genLegendre F (G.eval z) : ℝ) =
            ∏ t ∈ T, (genLegendre F (a₀ + P.eval z + K + δ t) : ℝ) from fun z ↦ by
          rw [show G.eval z = ∏ t ∈ T, (a₀ + P.eval z + K + δ t) by
            simp only [G, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C]
            exact Finset.prod_congr rfl fun t _ ↦ by ring,
            genLegendre_prod, Int.cast_prod]]
        exact hsum_eq fun y ↦ ∏ t ∈ T, (genLegendre F (a₀ + y + K + δ t) : ℝ)
      rw [heval, abs_mul, abs_of_pos hps_pos, hG_deg, Nat.cast_mul, Nat.cast_pow] at hweil
      exact le_of_mul_le_mul_left (hweil.trans (by nlinarith [Real.sqrt_nonneg (Fintype.card F)]))
        hps_pos
    rw [← hcard_bij, show (1 / (2 : ℝ) ^ l) * ∑ T ∈ (Finset.univ : Finset (Finset (Fin l))).erase ∅,
        (T.card : ℝ) * Real.sqrt (Fintype.card F) = ((l : ℝ) / 2) * Real.sqrt (Fintype.card F) by
      rw [← Finset.sum_mul, ← mul_assoc, sum_subset_card_tot]; field_simp] at hmain
    have := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card F)
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
end AffineWindowBounds

/-- Occurrence count of an $l$-bit pattern $b$ among sequential sliding windows
$(S(n), \dots, S(n + l - 1))$ of `counterKeystream p I r K` for $n \in \mathrm{Fin}(p^r)$. -/
noncomputable def counterSlidingPatternCount (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) (l : ℕ) (b : Fin l → Fin 2) : ℕ :=
  (Finset.univ.filter (fun n : Fin (p ^ r) ↦
    ∀ t : Fin l, counterKeystream p I r K ((n : ℕ) + (t : ℕ)) = b t)).card

/-- Unfolding lemma for `counterSlidingPatternCount`. -/
theorem counterSlidingPatternCount_def (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) (l : ℕ) (b : Fin l → Fin 2) :
    counterSlidingPatternCount p I r K l b = (Finset.univ.filter (fun n : Fin (p ^ r) ↦
      ∀ t : Fin l, counterKeystream p I r K ((n : ℕ) + (t : ℕ)) = b t)).card := by rfl

section ExtFieldWindowBounds
variable {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]

/-- **Statistical Indistinguishability over $\mathbb{F}_{p^r}$**: for any odd prime $p$,
irreducible $I$ of degree $r$, key $K \in \mathbb{F}_{p^r}$, $l$ distinct offsets, and $l$-bit
pattern $b$, the pattern count over $\mathrm{Fin}(p^r)$ deviates from $p^r / 2^l$ by at most
$l\sqrt{p^r}$. -/
theorem statistical_indistinguishability_extField (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {l : ℕ} {δ : Fin l → ExtField p I} (hinj : Function.Injective δ)
    (b : Fin l → Fin 2) :
    |(encodedWindowPatternCount p I r K δ b : ℝ) - (p ^ r : ℝ) / (2 : ℝ) ^ l| ≤
      (l : ℝ) * Real.sqrt (p ^ r) := by
  rw [encodedWindowPatternCount_eq_windowPatternCount I hr]
  have h := (statistical_indistinguishability_field (ringChar_extField_ne_two hp2) K hinj b).2
  rwa [card_extField Fact.out hr, Nat.cast_pow] at h

/-- Relative-frequency statistical indistinguishability over $\mathbb{F}_{p^r}$: the empirical
probability $N_l / p^r$ deviates from $2^{-l}$ by at most $l / \sqrt{p^r}$. -/
theorem statistical_indistinguishability_relFreq (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {l : ℕ} {δ : Fin l → ExtField p I} (hinj : Function.Injective δ)
    (b : Fin l → Fin 2) :
    |(encodedWindowPatternCount p I r K δ b : ℝ) / (p ^ r : ℝ) - 1 / (2 : ℝ) ^ l| ≤
      (l : ℝ) / Real.sqrt (p ^ r) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p ^ r : ℝ) := by positivity
  have hs : (0 : ℝ) < Real.sqrt (p ^ r) := Real.sqrt_pos.mpr hq
  rw [show (encodedWindowPatternCount p I r K δ b : ℝ) / (p ^ r : ℝ) - 1 / (2 : ℝ) ^ l =
      ((encodedWindowPatternCount p I r K δ b : ℝ) - (p ^ r : ℝ) / (2 : ℝ) ^ l) / (p ^ r : ℝ)
      by field_simp [hq.ne'], abs_div, abs_of_pos hq]
  refine (div_le_div_of_nonneg_right
    (statistical_indistinguishability_extField I hp2 hr K hinj b) hq.le).trans_eq ?_
  rw [div_eq_div_iff hq.ne' hs.ne', mul_assoc, Real.mul_self_sqrt hq.le]

private lemma injective_natCast_fin_extField {l : ℕ} (hl : l ≤ p) :
    Function.Injective (fun t : Fin l ↦ ((t : ℕ) : ExtField p I)) := fun t₁ t₂ h ↦ Fin.ext <| by
  have hz : ((t₁ : ℕ) : ZMod p) = ((t₂ : ℕ) : ZMod p) :=
    (RingHom.injective (algebraMap (ZMod p) (ExtField p I))) (by simpa only [map_natCast] using h)
  have hv := congrArg ZMod.val hz
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le t₁.isLt hl),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le t₂.isLt hl)] at hv

/-- Sequential counter-mode sliding-window bound for degree $r = 1$ ($\mathbb{F}_p$): for any
window length $l \le p$ and $l$-bit pattern $b$, the sequential sliding-window count deviates from
$p / 2^l$ by at most $l\sqrt{p}$. -/
theorem statistical_indistinguishability_counter_deg_one (hp2 : p ≠ 2) (hr : I.natDegree = 1)
    (K : ExtField p I) {l : ℕ} (hl : l ≤ p) (b : Fin l → Fin 2) :
    |(counterSlidingPatternCount p I 1 K l b : ℝ) - (p : ℝ) / (2 : ℝ) ^ l| ≤
      (l : ℝ) * Real.sqrt p := by
  let δ : Fin l → ExtField p I := fun t ↦ ((t : ℕ) : ExtField p I)
  rw [show counterSlidingPatternCount p I 1 K l b = encodedWindowPatternCount p I 1 K δ b from
    congrArg Finset.card (Finset.filter_congr fun n _ ↦ forall_congr' fun t ↦ by
      simp only [counterKeystream_def, polyEncode_deg_one, Nat.cast_add, map_add, map_natCast, δ])]
  simpa [pow_one] using statistical_indistinguishability_extField I hp2 hr K
    (injective_natCast_fin_extField I hl) b

private lemma polyEncode_mul_pow_add {r : ℕ} (hr : I.natDegree = r) {s q a : ℕ} (ha : a < p ^ s) :
    polyEncode p I r (p ^ s * q + a) = polyEncode p I r (p ^ s * q) + polyEncode p I r a := by
  have hp : p.Prime := Fact.out; refine extField_ext_coeff Fact.out hr fun i ↦ ?_
  rw [extCoeff_add, extCoeff_polyEncode, extCoeff_polyEncode, extCoeff_polyEncode]
  by_cases hi : (i : ℕ) < s
  · rw [← basePDigit_mod_pow hi (n := p ^ s * q), Nat.mul_mod_right, basePDigit_zero_arg,
      Nat.cast_zero, zero_add, ← basePDigit_mod_pow hi (n := p ^ s * q + a), Nat.mul_add_mod,
      Nat.mod_eq_of_lt ha]
  · push Not at hi
    rw [show (i : ℕ) = s + ((i : ℕ) - s) by omega, basePDigit_def, basePDigit_def,
      basePDigit_def, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.mul_add_div (pow_pos hp.pos s), Nat.div_eq_of_lt ha, add_zero,
      Nat.mul_div_right _ (pow_pos hp.pos s), Nat.zero_div, Nat.zero_mod, Nat.cast_zero, add_zero]

private lemma polyEncode_add_of_mod_add_lt {r : ℕ} (hr : I.natDegree = r) {n m : ℕ}
    (hcarry : n % p + m < p) :
    polyEncode p I r (n + m) = polyEncode p I r n + ((m : ℕ) : ExtField p I) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos; have hI : Irreducible I := Fact.out
  have hs : n + m = (n % p + m) + p * (n / p) := by have := Nat.div_add_mod n p; omega
  refine extField_ext_coeff hI hr fun i ↦ ?_
  rw [extCoeff_polyEncode hI hr, extCoeff_add, extCoeff_polyEncode hI hr,
    ← map_natCast (algebraMap (ZMod p) (ExtField p I)) m, extCoeff_algebraMap]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · simp [hi, basePDigit_def, hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcarry]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    simp [hk, basePDigit_def, pow_succ', ← Nat.div_div_eq_div_mul, hs, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hcarry]

private lemma card_fin_mod_eq {p r m n₀ : ℕ} (hp : 0 < p) (hm : m ≤ r) (hn₀ : n₀ < p ^ m) :
    (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ m = n₀)).card = p ^ (r - m) := by
  rw [← Fintype.card_fin (p ^ (r - m)), ← Finset.card_univ]
  refine Finset.card_bij (fun n _ ↦ ⟨(n : ℕ) / p ^ m, Nat.div_lt_of_lt_mul
      (by rw [← pow_add, Nat.add_sub_cancel' hm]; exact n.isLt)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun n₁ h₁ n₂ h₂ h ↦ Fin.ext <| by
      have hdiv : (n₁ : ℕ) / p ^ m = (n₂ : ℕ) / p ^ m := congrArg Fin.val h
      rw [← Nat.div_add_mod (n₁ : ℕ) (p ^ m), ← Nat.div_add_mod (n₂ : ℕ) (p ^ m),
        (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2, hdiv])
    fun q _ ↦ ⟨⟨p ^ m * (q : ℕ) + n₀, by
      have := Nat.pow_add p m (r - m); rw [Nat.add_sub_cancel' hm] at this; nlinarith [q.isLt]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn₀]⟩,
      Fin.ext (by simp [Nat.mul_add_div (pow_pos hp m), Nat.div_eq_of_lt hn₀])⟩

private lemma card_filter_split_mod_Ico {N M a : ℕ} (hM : 0 < M) (_ha : a ≤ M) (P : Fin N → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun n : Fin N ↦ (n : ℕ) % M < a ∧ P n)).card + ∑ d ∈ Finset.Ico a M,
          (Finset.univ.filter (fun n : Fin N ↦ (n : ℕ) % M = d ∧ P n)).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (fun n : Fin N ↦ (n : ℕ) % M < a)
      (s := Finset.univ.filter P),
    show (Finset.univ.filter P).filter (fun n : Fin N ↦ (n : ℕ) % M < a) =
      Finset.univ.filter (fun n : Fin N ↦ (n : ℕ) % M < a ∧ P n) by ext; simp [and_comm],
    show (Finset.univ.filter P).filter (fun n : Fin N ↦ ¬ ((n : ℕ) % M < a)) =
      (Finset.Ico a M).biUnion (fun d ↦ Finset.univ.filter (fun n : Fin N ↦
        (n : ℕ) % M = d ∧ P n)) by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Ico, not_lt]
      exact ⟨fun ⟨hP, hge⟩ ↦ ⟨(n : ℕ) % M, ⟨hge, Nat.mod_lt _ hM⟩, rfl, hP⟩,
        fun ⟨_, ⟨hge, _⟩, heq, hP⟩ ↦ ⟨hP, heq ▸ hge⟩⟩,
    Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun n h1 h2 ↦
      hne (((Finset.mem_filter.mp h1).2.1).symm.trans (Finset.mem_filter.mp h2).2.1)]

private lemma card_filter_eq_sum_mod {N M : ℕ} (hM : 0 < M) (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ d ∈ Finset.range M,
      (Finset.univ.filter (fun n : Fin N ↦ (n : ℕ) % M = d ∧ P n)).card := by
  simpa [Nat.Ico_zero_eq_range] using card_filter_split_mod_Ico hM (Nat.zero_le M) P

private abbrev seqPred (r : ℕ) (K : ExtField p I) {l : ℕ} (b : Fin l → Fin 2)
    (n : Fin (p ^ r)) : Prop := ∀ t : Fin l, counterKeystream p I r K ((n : ℕ) + (t : ℕ)) = b t

private abbrev encPred (r : ℕ) (K : ExtField p I) {l : ℕ} (δ : Fin l → ExtField p I)
    (b : Fin l → Fin 2) (n : Fin (p ^ r)) : Prop :=
  ∀ t : Fin l, legendrePRF (ExtField p I) K (polyEncode p I r (n : ℕ) + δ t) = b t

private lemma counter_sub_encoded_eq_sum_Ico {r : ℕ} (hr : I.natDegree = r) (K : ExtField p I)
    {l : ℕ} (hl_pos : 1 ≤ l) (b : Fin l → Fin 2) :
    (counterSlidingPatternCount p I r K l b : ℝ) -
      (encodedWindowPatternCount p I r K (fun t : Fin l ↦ ((t : ℕ) : ExtField p I)) b : ℝ) =
      ∑ d₀ ∈ Finset.Ico (p - (l - 1)) p,
        (((Finset.univ.filter (fun n : Fin (p ^ r) ↦
            (n : ℕ) % p = d₀ ∧ seqPred I r K b n)).card : ℝ) -
         ((Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p = d₀ ∧
            encPred I r K (fun t : Fin l ↦ ((t : ℕ) : ExtField p I)) b n)).card : ℝ)) := by
  classical
  have hp : p.Prime := Fact.out
  let P := seqPred I r K b; let Q := encPred I r K (fun t : Fin l ↦ ((t : ℕ) : ExtField p I)) b
  change ((Finset.univ.filter P).card : ℝ) - ((Finset.univ.filter Q).card : ℝ) = _
  rw [card_filter_split_mod_Ico hp.pos (Nat.sub_le p (l - 1)) P,
    card_filter_split_mod_Ico hp.pos (Nat.sub_le p (l - 1)) Q,
    show (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p < p - (l - 1) ∧ P n)).card =
        (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p < p - (l - 1) ∧ Q n)).card by
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hlt ↦ forall_congr' fun t ↦ by
        rw [counterKeystream_def, polyEncode_add_of_mod_add_lt I hr (by have := t.isLt; omega)],
    Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_sub_distrib]

/-- Sequential counter-mode sliding-window bound for degree $r = 2$ ($\mathbb{F}_{p^2}$): for
$1 \le l \le p$, carry-free windows agree with scalar offsets up to at most $(l - 1) p$
carry-crossing indices, giving $\left|N_l^{\mathrm{seq}} - p^2 / 2^l\right| \le
(2l - 1)\sqrt{p^2}$. -/
theorem statistical_indistinguishability_counter_deg_two (hp2 : p ≠ 2) (hr : I.natDegree = 2)
    (K : ExtField p I) {l : ℕ} (hl_pos : 1 ≤ l) (hl : l ≤ p) (b : Fin l → Fin 2) :
    |(counterSlidingPatternCount p I 2 K l b : ℝ) - (p ^ 2 : ℝ) / (2 : ℝ) ^ l| ≤
      (2 * (l : ℝ) - 1) * Real.sqrt (p ^ 2) := by
  classical
  have hp : p.Prime := Fact.out
  let δ : Fin l → ExtField p I := fun t ↦ ((t : ℕ) : ExtField p I)
  have hdiff : |(counterSlidingPatternCount p I 2 K l b : ℝ) -
      (encodedWindowPatternCount p I 2 K δ b : ℝ)| ≤ ((l : ℝ) - 1) * (p : ℝ) := by
    rw [counter_sub_encoded_eq_sum_Ico I hr K hl_pos b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d₀ hd₀ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Nat.card_Ico, show p - (p - (l - 1)) = l - 1 by omega,
        nsmul_eq_mul, Nat.cast_sub hl_pos, Nat.cast_one]))
    have hle (R : Fin (p ^ 2) → Prop) [DecidablePred R] :
        ((Finset.univ.filter (fun n : Fin (p ^ 2) ↦ (n : ℕ) % p = d₀ ∧ R n)).card : ℝ) ≤ p := by
      have hd₀_lt : d₀ < p ^ 1 := by simpa [pow_one] using (Finset.mem_Ico.mp hd₀).2
      have hmod := card_fin_mod_eq hp.pos (by decide : 1 ≤ 2) hd₀_lt
      rw [show 2 - 1 = 1 by decide, pow_one] at hmod
      refine Nat.cast_le.mpr ((Finset.card_le_card fun n hn ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2.1⟩).trans_eq hmod)
    exact abs_sub_le_of_nonneg_le (Nat.cast_nonneg _) (hle _) (Nat.cast_nonneg _) (hle _)
  have henc := statistical_indistinguishability_extField I hp2 hr K
    (injective_natCast_fin_extField I hl) b
  rw [Real.sqrt_sq (Nat.cast_nonneg p)] at henc ⊢
  exact (abs_sub_le_add hdiff henc).trans_eq (by ring)

private noncomputable def lowZeroSubmodule {r : ℕ} (hr : I.natDegree = r) (s : ℕ) :
    Submodule (ZMod p) (ExtField p I) where
  carrier := {A : ExtField p I | ∀ j : Fin r, (j : ℕ) < s → extCoeff Fact.out hr A j = 0}
  zero_mem' j _ := extCoeff_zero Fact.out hr j
  add_mem' hA hB j hj := by rw [extCoeff_add, hA j hj, hB j hj, add_zero]
  smul_mem' c A hA j hj := by rw [extCoeff_smul, hA j hj, mul_zero]

private lemma mem_lowZeroSubmodule_polyEncode_iff {r : ℕ} (hr : I.natDegree = r) {s : ℕ}
    (hs : s ≤ r) {n₀ : ℕ} (hn₀ : n₀ < p ^ s) (n : Fin (p ^ r)) :
    polyEncode p I r (n : ℕ) - polyEncode p I r n₀ ∈ lowZeroSubmodule I hr s ↔
      (n : ℕ) % p ^ s = n₀ := by
  have hp : p.Prime := Fact.out
  change (∀ j : Fin r, (j : ℕ) < s →
    extCoeff Fact.out hr (polyEncode p I r (n : ℕ) - polyEncode p I r n₀) j = 0) ↔
    (n : ℕ) % p ^ s = n₀
  rw [show ((n : ℕ) % p ^ s = n₀) ↔ ((n : ℕ) % p ^ s = n₀ % p ^ s) by rw [Nat.mod_eq_of_lt hn₀],
    ← basePDigit_eq_iff_mod_eq p s (n : ℕ) n₀]
  simp only [extCoeff_sub, extCoeff_polyEncode, sub_eq_zero]
  refine ⟨fun h j ↦ ?_, fun h j hj ↦ congrArg (fun x : ℕ ↦ (x : ZMod p)) (h ⟨(j : ℕ), hj⟩)⟩
  have h0 := congrArg ZMod.val (h ⟨(j : ℕ), lt_of_lt_of_le j.isLt hs⟩ j.isLt)
  rwa [ZMod.val_natCast_of_lt (basePDigit_lt hp.pos _ _),
    ZMod.val_natCast_of_lt (basePDigit_lt hp.pos _ _)] at h0

private lemma card_lowZeroSubmodule {r : ℕ} (hr : I.natDegree = r) {s : ℕ} (hs : s ≤ r)
    [DecidablePred (· ∈ lowZeroSubmodule I hr s)] :
    Fintype.card (lowZeroSubmodule I hr s) = p ^ (r - s) := by
  have hp : p.Prime := Fact.out
  rw [Fintype.card_subtype, ← card_filter_equiv_iff
    (Equiv.ofBijective _ (polyEncode_bijective_fin I hr))
    (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ s = 0) (fun A ↦ A ∈ lowZeroSubmodule I hr s)
    fun n ↦ by simpa [polyEncode_zero] using
      (mem_lowZeroSubmodule_polyEncode_iff I hr hs (pow_pos hp.pos s) n).symm]
  exact card_fin_mod_eq hp.pos hs (pow_pos hp.pos s)

private lemma seqAffStrip_bound (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r) (K : ExtField p I)
    {l s n₀ : ℕ} (hs : s ≤ r) (hn₀ : n₀ < p ^ s) {δ : Fin l → ExtField p I}
    (hinj : Function.Injective δ) (b : Fin l → Fin 2) :
    |((Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ s = n₀ ∧ encPred I r K δ b n)).card : ℝ) -
      (p ^ (r - s) : ℝ) / (2 : ℝ) ^ l| ≤ (l : ℝ) * Real.sqrt (p ^ r) := by
  classical
  let W := lowZeroSubmodule I hr s
  have h := statistical_indistinguishability_affineSubspace (ringChar_extField_ne_two hp2)
    (polyEncode p I r n₀) W K hinj b
  rwa [← card_filter_equiv_iff (Equiv.ofBijective _ (polyEncode_bijective_fin I hr))
    (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ s = n₀ ∧ encPred I r K δ b n)
    (fun A : ExtField p I ↦ A - polyEncode p I r n₀ ∈ W ∧
      ∀ t : Fin l, legendrePRF (ExtField p I) K (A + δ t) = b t)
    fun n ↦ and_congr (mem_lowZeroSubmodule_polyEncode_iff I hr hs hn₀ n).symm Iff.rfl,
    card_lowZeroSubmodule I hr hs, card_extField Fact.out hr, Nat.cast_pow, Nat.cast_pow] at h

private lemma polyEncode_add_eq_sub_of_mod {r : ℕ} (hr : I.natDegree = r) {s n n₀ t : ℕ}
    (hn₀ : n₀ < p ^ s) (ht : t < p ^ s) (hn : n % p ^ s = n₀)
    (hq : (n / p ^ s) % p < p - 1 ∨ n₀ + t < p ^ s) :
    polyEncode p I r (n + t) =
      polyEncode p I r n + (polyEncode p I r (n₀ + t) - polyEncode p I r n₀) := by
  have hp : p.Prime := Fact.out; have hps : 0 < p ^ s := pow_pos hp.pos s
  have hns : n = p ^ s * (n / p ^ s) + n₀ := by have := Nat.div_add_mod n (p ^ s); omega
  by_cases hlt : n₀ + t < p ^ s
  · rw [show n + t = p ^ s * (n / p ^ s) + (n₀ + t) by omega, polyEncode_mul_pow_add I hr hlt]
    conv_rhs => rw [hns, polyEncode_mul_pow_add I hr hn₀]; ring
  · have hds := hq.resolve_right hlt; let u := n₀ + t - p ^ s; have hu : u < p ^ s := by omega
    have hstep : polyEncode p I r (p ^ s * (n / p ^ s + 1)) =
        polyEncode p I r (p ^ s * (n / p ^ s)) + polyEncode p I r (p ^ s) := by
      refine extField_ext_coeff Fact.out hr fun i ↦ ?_
      rw [extCoeff_add, extCoeff_polyEncode, extCoeff_polyEncode, extCoeff_polyEncode]
      rcases lt_trichotomy (i : ℕ) s with hi | hi | hi
      · have hz : ∀ m : ℕ, basePDigit p (i : ℕ) (p ^ s * m) = 0 := fun m ↦ by
          rw [← basePDigit_mod_pow hi, Nat.mul_mod_right, basePDigit_zero_arg]
        rw [hz, hz, show basePDigit p (i : ℕ) (p ^ s) = 0 by simpa using hz 1, Nat.cast_zero,
          add_zero]
      · simp [hi, basePDigit_def, Nat.mul_div_right _ hps, Nat.div_self hps,
          Nat.mod_eq_of_lt hp.one_lt, show (n / p ^ s + 1) % p = (n / p ^ s) % p + 1 by
            rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : (n / p ^ s) % p + 1 < p)]]
      · set k := (i : ℕ) - (s + 1); have hi_eq : (i : ℕ) = s + 1 + k := by omega
        have hdiv : (n / p ^ s + 1) / p = (n / p ^ s) / p := by
          rw [show n / p ^ s + 1 = p * ((n / p ^ s) / p) + ((n / p ^ s) % p + 1) by
            have := Nat.div_add_mod (n / p ^ s) p; omega, Nat.mul_add_div hp.pos,
            Nat.div_eq_of_lt (by omega : (n / p ^ s) % p + 1 < p), add_zero]
        rw [hi_eq]; simp only [basePDigit_def, pow_add, pow_succ, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_right _ hps, hdiv, Nat.div_self hps, Nat.div_eq_of_lt hp.one_lt,
          Nat.zero_div, Nat.zero_mod, Nat.cast_zero, add_zero]
    rw [show n + t = p ^ s * (n / p ^ s + 1) + u by rw [mul_add_one]; omega,
      polyEncode_mul_pow_add I hr hu, hstep]
    conv_rhs => rw [show n₀ + t = p ^ s * 1 + u by omega, polyEncode_mul_pow_add I hr hu, mul_one,
      hns, polyEncode_mul_pow_add I hr hn₀]; ring

private lemma injective_polyEncode_offset {r l m₀ : ℕ} (hr : I.natDegree = r)
    (hm : m₀ + l ≤ p ^ r) :
    Function.Injective (fun t : Fin l ↦ polyEncode p I r (m₀ + (t : ℕ)) - polyEncode p I r m₀) :=
  fun t₁ t₂ h ↦ Fin.ext <| by
    have := polyEncode_injOn_Iio Fact.out hr (by have := t₁.isLt; omega : m₀ + (t₁ : ℕ) < p ^ r)
      (by have := t₂.isLt; omega : m₀ + (t₂ : ℕ) < p ^ r) (by linear_combination h); omega

private lemma pow_succ_sub_pow {p k s : ℕ} (hp : p.Prime) (hks : k ≤ s) :
    p ^ (s + 1) - p ^ k = (p ^ s - p ^ k) + p ^ s * (p - 1) := by
  have := Nat.pow_le_pow_right hp.pos hks
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [pow_succ, Nat.mul_succ, Nat.succ_sub_one]; omega

private lemma card_mod_split_pow {p r k s d₀ : ℕ} (hp : p.Prime) (hks : k ≤ s) (hd₀ : d₀ < p ^ k)
    (R : Fin (p ^ r) → Prop) [DecidablePred R] :
    (Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ s = d₀ + (p ^ s - p ^ k) ∧ R n)).card =
      (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ s = d₀ + (p ^ s - p ^ k) ∧
          (n : ℕ) % p ^ (s + 1) ≠ d₀ + (p ^ (s + 1) - p ^ k) ∧ R n)).card +
      (Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ (s + 1) = d₀ + (p ^ (s + 1) - p ^ k) ∧ R n)).card := by
  classical
  have hpks : p ^ k ≤ p ^ s := Nat.pow_le_pow_right hp.pos hks
  let n₀ := d₀ + (p ^ s - p ^ k); let n₁ := d₀ + (p ^ (s + 1) - p ^ k)
  rw [← Finset.card_filter_add_card_filter_not (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ (s + 1) ≠ n₁)]
  refine congrArg₂ (· + ·) (congrArg Finset.card (by
      ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto))
    (congrArg Finset.card (by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      refine ⟨fun ⟨⟨_, hR⟩, h⟩ ↦ ⟨h, hR⟩, fun ⟨h, hR⟩ ↦ ⟨⟨?_, hR⟩, h⟩⟩
      have hn₁ : n₁ = n₀ + p ^ s * (p - 1) := by dsimp [n₁, n₀]; rw [pow_succ_sub_pow hp hks]; omega
      rw [← Nat.mod_mod_of_dvd (n : ℕ) (pow_dvd_pow p (Nat.le_succ s)), h,
        show d₀ + (p ^ (s + 1) - p ^ k) = n₁ from rfl, hn₁, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : n₀ < p ^ s)]))

private lemma carryCrossing_strip_bound (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {l k m d₀ : ℕ} (hkm : k ≤ m) (hmr : m < r) (hr2m : r ≤ 2 * m)
    (hd₀ : d₀ < p ^ k) (hl : l ≤ p ^ k) (b : Fin l → Fin 2) :
    |((Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ k = d₀ ∧ seqPred I r K b n)).card : ℝ) -
      (p ^ (r - k) : ℝ) / (2 : ℝ) ^ l| ≤
      (2 * ((m - k : ℕ) : ℝ) * (l : ℝ) + 1) * Real.sqrt (p ^ r) := by
  classical
  have hp : p.Prime := Fact.out; let P := seqPred I r K b
  let Cseq : ℕ → ℕ := fun s ↦
    (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ s = d₀ + (p ^ s - p ^ k) ∧ P n)).card
  have hstep : ∀ s : ℕ, k ≤ s → s < m → |(Cseq s : ℝ) - (Cseq (s + 1) : ℝ) -
      ((p ^ (r - s) : ℝ) - (p ^ (r - (s + 1)) : ℝ)) / (2 : ℝ) ^ l| ≤
      2 * (l : ℝ) * Real.sqrt (p ^ r) := fun s hks hsm ↦ by
    have hsr : s < r := lt_trans hsm hmr
    have hpks : p ^ k ≤ p ^ s := Nat.pow_le_pow_right hp.pos hks
    let n₀ := d₀ + (p ^ s - p ^ k); let n₁ := d₀ + (p ^ (s + 1) - p ^ k)
    let δ : Fin l → ExtField p I := fun t ↦ polyEncode p I r (n₀ + (t : ℕ)) - polyEncode p I r n₀
    let Q := encPred I r K δ b
    have hdiff_eq : (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ s = n₀ ∧
        (n : ℕ) % p ^ (s + 1) ≠ n₁ ∧ P n)).card = (Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ s = n₀ ∧ (n : ℕ) % p ^ (s + 1) ≠ n₁ ∧ Q n)).card :=
      congrArg Finset.card <| Finset.filter_congr fun n _ ↦
        and_congr_right fun hn0 ↦ and_congr_right fun hn1 ↦ by
          have hds : ((n : ℕ) / p ^ s) % p < p - 1 := by
            have := Nat.mod_lt ((n : ℕ) / p ^ s) hp.pos; have hsub := pow_succ_sub_pow hp hks
            by_contra hge; exact hn1 (by
              rw [pow_succ, Nat.mod_mul, hn0, show ((n : ℕ) / p ^ s) % p = p - 1 by omega]
              dsimp [n₁]; omega)
          exact forall_congr' fun t ↦ by rw [counterKeystream_def,
            polyEncode_add_eq_sub_of_mod I hr (by omega : n₀ < p ^ s) (by omega) hn0 (Or.inl hds)]
    have hP := card_mod_split_pow hp hks hd₀ P; have hQ := card_mod_split_pow hp hks hd₀ Q
    have hAB_nat : Cseq s + (Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ (s + 1) = n₁ ∧ Q n)).card = Cseq (s + 1) +
        (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ s = n₀ ∧ Q n)).card := by
      dsimp only [n₀, n₁, Cseq] at hP hQ hdiff_eq ⊢; omega
    have h2s : 2 * p ^ s ≤ p ^ (s + 1) := (pow_succ' p s).symm ▸ Nat.mul_le_mul_right _ hp.two_le
    have hsr_pow : p ^ (s + 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
    have hinjδ := injective_polyEncode_offset I hr (by omega : n₀ + l ≤ p ^ r)
    have hA := seqAffStrip_bound I hp2 hr K hsr.le (by omega : n₀ < p ^ s) hinjδ b
    have hpk1 : p ^ k ≤ p ^ (s + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hB := seqAffStrip_bound I hp2 hr K hsr (by omega : n₁ < p ^ (s + 1)) hinjδ b
    have hAB_r := congrArg ((↑) : ℕ → ℝ) hAB_nat; push_cast at hAB_r
    rw [sub_div]; rw [abs_le] at hA hB ⊢; constructor <;> linarith
  have htail : |(Cseq m : ℝ) - (p ^ (r - m) : ℝ) / (2 : ℝ) ^ l| ≤ Real.sqrt (p ^ r) := by
    have hc : (Cseq m : ℝ) ≤ (p ^ (r - m) : ℝ) := by
      have hcard : Cseq m ≤ (Finset.univ.filter fun n : Fin (p ^ r) ↦
          (n : ℕ) % p ^ m = d₀ + (p ^ m - p ^ k)).card :=
        Finset.card_le_card fun n hn ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2.1⟩
      exact_mod_cast hcard.trans_eq (card_fin_mod_eq hp.pos hmr.le
        (by have := Nat.pow_le_pow_right hp.pos hkm; omega))
    have hs : (p ^ (r - m) : ℝ) ≤ Real.sqrt (p ^ r) := (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt <| by exact_mod_cast (show (p ^ (r - m)) ^ 2 ≤ p ^ r by
        rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right hp.pos (by omega)))
    exact abs_sub_le_of_nonneg_le (Nat.cast_nonneg _) (hc.trans hs) (by positivity)
      ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hs)
  let f : ℕ → ℝ := fun j ↦ (Cseq (k + j) : ℝ) - (p ^ (r - (k + j)) : ℝ) / (2 : ℝ) ^ l
  have htel : |f 0 - f (m - k)| ≤ ((m - k : ℕ) : ℝ) * (2 * (l : ℝ) * Real.sqrt (p ^ r)) := by
    rw [← Finset.sum_range_sub' f (m - k)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    rw [show f j - f (j + 1) = (Cseq (k + j) : ℝ) - (Cseq (k + j + 1) : ℝ) -
      ((p ^ (r - (k + j)) : ℝ) - (p ^ (r - (k + j + 1)) : ℝ)) / (2 : ℝ) ^ l by dsimp [f]; ring]
    exact hstep (k + j) (by omega) (by have := Finset.mem_range.mp hj; omega)
  have hfm : |f (m - k) - 0| ≤ Real.sqrt (p ^ r) := by
    simpa [f, Nat.add_sub_cancel' hkm, sub_zero] using htail
  simpa [f, Cseq] using (abs_sub_le_add htel hfm).trans_eq (by ring)

/-- **Sequential Counter-Mode Statistical Indistinguishability** for window lengths $1 \le l \le p$
and arbitrary extension degree $r \ge 1$: for any odd prime $p$, irreducible $I$ of degree $r$,
and secret key $K \in \mathbb{F}_{p^r}$, the sequential sliding-window count deviates from
$p^r / 2^l$ by at most $\bigl(l + (l - 1)(r l + 1)\bigr)\sqrt{p^r}$. -/
theorem statistical_indistinguishability_counter_of_le_prime (hp2 : p ≠ 2) {r : ℕ}
    (hr : I.natDegree = r) (K : ExtField p I) {l : ℕ} (hl_pos : 1 ≤ l) (hl : l ≤ p)
    (b : Fin l → Fin 2) :
    |(counterSlidingPatternCount p I r K l b : ℝ) - (p ^ r : ℝ) / (2 : ℝ) ^ l| ≤
      ((l : ℝ) + ((l : ℝ) - 1) * ((r : ℝ) * (l : ℝ) + 1)) * Real.sqrt (p ^ r) := by
  have hsqrt_nn : 0 ≤ Real.sqrt (p ^ r : ℝ) := Real.sqrt_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hl_pos)
  rcases Nat.lt_trichotomy r 2 with hr1 | rfl | hr3
  · obtain rfl : r = 1 := by have := hr ▸ (Fact.out : Irreducible I).natDegree_pos; omega
    have h1 := statistical_indistinguishability_counter_deg_one I hp2 hr K hl b
    rw [pow_one]; norm_num at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg (p : ℝ)))
  · have h2 := statistical_indistinguishability_counter_deg_two I hp2 hr K hl_pos hl b
    norm_num at h2 ⊢; exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg p))
  · classical
    let δ : Fin l → ExtField p I := fun t ↦ ((t : ℕ) : ExtField p I)
    have hinj := injective_natCast_fin_extField I hl
    have hdiff : |(counterSlidingPatternCount p I r K l b : ℝ) -
        (encodedWindowPatternCount p I r K δ b : ℝ)| ≤
        ((l : ℝ) - 1) * ((r : ℝ) * (l : ℝ) + 1) * Real.sqrt (p ^ r) := by
      rw [counter_sub_encoded_eq_sum_Ico I hr K hl_pos b]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d₀ hd₀ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, show p - (p - (l - 1)) = l - 1 by omega,
          nsmul_eq_mul, Nat.cast_sub hl_pos, Nat.cast_one, mul_assoc]))
      have hd₀_lt : d₀ < p ^ 1 := by simpa using (Finset.mem_Ico.mp hd₀).2
      have hP := carryCrossing_strip_bound I hp2 hr K (k := 1) (m := (r + 1) / 2)
        (by omega) (by omega) (by omega) hd₀_lt (by simpa using hl) b
      have hQ := seqAffStrip_bound I hp2 hr K (s := 1) (by omega) hd₀_lt hinj b
      simp only [pow_one] at hP hQ
      have : 2 * ((((r + 1) / 2 - 1 : ℕ) : ℝ)) + 1 ≤ (r : ℝ) := by
        exact_mod_cast (by omega : 2 * ((r + 1) / 2 - 1) + 1 ≤ r)
      rw [abs_le] at hP hQ ⊢; constructor <;> nlinarith
    exact (abs_sub_le_add hdiff
      (statistical_indistinguishability_extField I hp2 hr K hinj b)).trans_eq (by ring)

/-- For window lengths $l \ge p^r$, every $l$-bit sequential pattern occurs at most once across
one period $\mathrm{Fin}(p^r)$ of `counterKeystream`, because two occurrences would induce a
strictly smaller positive period than $p^r$. -/
theorem counterSlidingPatternCount_le_one_of_le (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {l : ℕ} (hl : p ^ r ≤ l) (b : Fin l → Fin 2) :
    counterSlidingPatternCount p I r K l b ≤ 1 := by
  rw [counterSlidingPatternCount_def, Finset.card_le_one]; intro n₁ hn₁ n₂ hn₂
  wlog hlt : (n₁ : ℕ) < (n₂ : ℕ) with H
  · exact (not_lt.mp hlt).eq_or_lt.elim (fun h ↦ Fin.ext h.symm)
      fun h ↦ (H I hp2 hr K hl b n₂ hn₂ n₁ hn₁ h).symm
  exfalso
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hn₁_lt := n₁.isLt; have hn₂_lt := n₂.isLt
  have ha := (Finset.mem_filter.mp hn₁).2; have hb₁ := (Finset.mem_filter.mp hn₂).2
  have hper : Function.Periodic (counterKeystream p I r K) ((n₂ : ℕ) - (n₁ : ℕ)) := fun x ↦ by
    set t₀ := (x % p ^ r + p ^ r - (n₁ : ℕ)) % p ^ r
    let t : Fin l := ⟨t₀, lt_of_lt_of_le (Nat.mod_lt _ hpr) hl⟩
    have hm1 : ((n₁ : ℕ) + t₀) % p ^ r = x % p ^ r := by
      have hle : (n₁ : ℕ) ≤ x % p ^ r + p ^ r := le_trans hn₁_lt.le (Nat.le_add_left _ _)
      dsimp [t₀]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hle,
        Nat.add_mod_right, Nat.mod_mod]
    have hm2 : ((n₂ : ℕ) + t₀) % p ^ r = (x + ((n₂ : ℕ) - (n₁ : ℕ))) % p ^ r := by
      rw [show (n₂ : ℕ) + t₀ = (n₁ : ℕ) + t₀ + ((n₂ : ℕ) - (n₁ : ℕ)) by omega,
        Nat.add_mod, hm1, ← Nat.add_mod]
    rw [← counterKeystream_mod p I r K _, ← hm2, counterKeystream_mod, hb₁ t, ← ha t,
      ← counterKeystream_mod, hm1, counterKeystream_mod]
  have := (counterKeystream_least_period_eq_pow I hp2 hr K (by omega : 0 < (n₂ : ℕ) - (n₁ : ℕ))
    hper).1; omega

private lemma seqNonCarry_strip_bound (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {l k d₀ : ℕ} (hkr : k ≤ r) (hd₀ : d₀ < p ^ k) (hnc : d₀ + l ≤ p ^ k)
    (b : Fin l → Fin 2) :
    |((Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ k = d₀ ∧ seqPred I r K b n)).card : ℝ) -
      (p ^ (r - k) : ℝ) / (2 : ℝ) ^ l| ≤ (l : ℝ) * Real.sqrt (p ^ r) := by
  have hp : p.Prime := Fact.out
  let δ : Fin l → ExtField p I := fun t ↦ polyEncode p I r (d₀ + (t : ℕ)) - polyEncode p I r d₀
  rw [show (Finset.univ.filter (fun n : Fin (p ^ r) ↦ (n : ℕ) % p ^ k = d₀ ∧
        seqPred I r K b n)).card = (Finset.univ.filter (fun n : Fin (p ^ r) ↦
        (n : ℕ) % p ^ k = d₀ ∧ encPred I r K δ b n)).card from congrArg Finset.card
      (Finset.filter_congr fun n _ ↦ and_congr_right fun hn ↦ forall_congr' fun t ↦ by
        rw [counterKeystream_def, polyEncode_add_eq_sub_of_mod I hr hd₀
          (by have := t.isLt; omega : (t : ℕ) < p ^ k) hn (Or.inr (by have := t.isLt; omega))])]
  exact seqAffStrip_bound I hp2 hr K hkr hd₀
    (injective_polyEncode_offset I hr (hnc.trans (Nat.pow_le_pow_right hp.pos hkr))) b

/-- **Unconditional Sequential Counter-Mode Statistical Indistinguishability** over
$\mathbb{F}_{p^r}$ for all $r \ge 1$ and all window lengths $l \ge 1$. -/
theorem statistical_indistinguishability_counter (hp2 : p ≠ 2) {r : ℕ} (hr : I.natDegree = r)
    (K : ExtField p I) {l : ℕ} (hl_pos : 1 ≤ l) (b : Fin l → Fin 2) :
    |(counterSlidingPatternCount p I r K l b : ℝ) - (p ^ r : ℝ) / (2 : ℝ) ^ l| ≤
      ((l : ℝ) + ((l : ℝ) - 1) * ((r : ℝ) * (l : ℝ) + 1) +
        if l ≤ p then 0 else (p : ℝ) * (l : ℝ) ^ 2) * Real.sqrt (p ^ r) := by
  by_cases hlp : l ≤ p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlp h, add_zero]
    exact statistical_indistinguishability_counter_of_le_prime I hp2 hr K hl_pos hlp b
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlp]
    have hp : p.Prime := Fact.out; have := hp.two_le
    have hsqrt_nn : 0 ≤ Real.sqrt (p ^ r : ℝ) := Real.sqrt_nonneg _
    have hsqrt1 : 1 ≤ Real.sqrt (p ^ r : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_pow r p hp.pos)
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hl1 : (0 : ℝ) ≤ (l : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hl_pos)
    by_cases hpr_le : p ^ r ≤ l
    · have : 0 ≤ ((l : ℝ) - 1) * ((r : ℝ) * (l : ℝ) + 1) + (p : ℝ) * (l : ℝ) ^ 2 := by positivity
      exact (abs_sub_le_of_nonneg_le (Nat.cast_nonneg _)
        (by exact_mod_cast counterSlidingPatternCount_le_one_of_le I hp2 hr K hpr_le b)
        (by positivity) (div_le_one_of_le₀
          (by exact_mod_cast hpr_le.trans Nat.lt_two_pow_self.le) (by positivity))).trans
        (hsqrt1.trans (by nlinarith))
    · set k := Nat.clog p l; have hpk_ge : l ≤ p ^ k := Nat.le_pow_clog hp.one_lt l
      have hk1 : 1 ≤ k := Nat.clog_pos hp.one_lt (by omega)
      have hpk_lt : p ^ k < p * l :=
        (show p ^ k = p * p ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk1]) ▸
          Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self p (by omega : 1 < l)) hp.pos
      by_cases hr2k : r ≤ 2 * k
      · have habs : |(counterSlidingPatternCount p I r K l b : ℝ) - (p ^ r : ℝ) / (2 : ℝ) ^ l| ≤
            (p ^ r : ℝ) := abs_sub_le_of_nonneg_le (Nat.cast_nonneg _)
          (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)) (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
        have hpr_le_pk2 : p ^ r ≤ (p ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right hp.pos hr2k
        have hsq : Real.sqrt (p ^ r : ℝ) ≤ (p : ℝ) * (l : ℝ) := Real.sqrt_le_iff.mpr
          ⟨by positivity, by exact_mod_cast hpr_le_pk2.trans (Nat.pow_le_pow_left hpk_lt.le 2)⟩
        have h1 : (p ^ r : ℝ) ≤ ((p : ℝ) * (l : ℝ)) * Real.sqrt (p ^ r : ℝ) := by
          nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ p ^ r)]
        have : 0 ≤ (l : ℝ) + ((l : ℝ) - 1) * ((r : ℝ) * (l : ℝ) + 1) := by positivity
        exact habs.trans (h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_nn))
      · set m := (r + 1) / 2; have h2kr : 2 * k < r := lt_of_not_ge hr2k
        classical
        let P := seqPred I r K b
        rw [counterSlidingPatternCount_def, card_filter_eq_sum_mod (pow_pos hp.pos k) P,
          Nat.cast_sum, show (p ^ r : ℝ) / (2 : ℝ) ^ l = ∑ _d₀ ∈ Finset.range (p ^ k),
            (p ^ (r - k) : ℝ) / (2 : ℝ) ^ l by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc]; congr 1
              exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' (by omega)] :
                p ^ r = p ^ k * p ^ (r - k)), ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun d₀ ↦
          ((l : ℝ) + if p ^ k - (l - 1) ≤ d₀ then (r : ℝ) * (l : ℝ) + 1 else 0) *
            Real.sqrt (p ^ r)) fun d₀ hd₀ ↦ ?_).trans ?_)
        · have hd₀_lt : d₀ < p ^ k := Finset.mem_range.mp hd₀
          by_cases hnc : d₀ + l ≤ p ^ k
          · rw [ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
            exact seqNonCarry_strip_bound I hp2 hr K (by omega) hd₀_lt hnc b
          · rw [ite_eq_left_iff.mpr fun h ↦ by omega]
            have hcc := carryCrossing_strip_bound I hp2 hr K (m := m) (by omega) (by omega)
              (by omega) hd₀_lt hpk_ge b
            have : 2 * ((m - k : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 * (m - k) ≤ r)
            exact hcc.trans (mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_nn)
        · rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.sum_filter, show (Finset.range (p ^ k)).filter (fun d₀ ↦
              p ^ k - (l - 1) ≤ d₀) = Finset.Ico (p ^ k - (l - 1)) (p ^ k) by
                ext d₀; simp [Finset.mem_Ico, and_comm],
            Finset.sum_const, Nat.card_Ico, show p ^ k - (p ^ k - (l - 1)) = l - 1 by omega,
            nsmul_eq_mul, Nat.cast_sub hl_pos, Nat.cast_one]
          push_cast; have : (p : ℝ) ^ k ≤ (p : ℝ) * (l : ℝ) := by exact_mod_cast hpk_lt.le
          exact mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_nn

end ExtFieldWindowBounds
end StatisticalIndistinguishability

/-! ### 4. Non-Degenerate Witnesses over $\mathbb{F}_9$ and $\mathbb{F}_{27}$ -/

section WitnessF9

/-- Non-degenerate witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ with non-prime-field
secret key $K = x$: verifies exact character orthogonality, exact single-bit keystream balance
($5$ zeros and $4$ ones), exact minimal period $9$, and positive occurrence $1 \le N_2(b) \le 4$
for every $2$-bit pattern $b$ along the genuine extension-field offset $(0, x)$. -/
theorem statisticalSecurity_F9_witness :
    let K : ExtField 3 (X ^ 2 + 1) := extGen 3
    let δ : Fin 2 → ExtField 3 (X ^ 2 + 1) := fun i ↦ if (i : ℕ) = 0 then 0 else extGen 3
    K ∉ Set.range (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1))) ∧
      (∑ A : ExtField 3 (X ^ 2 + 1), genLegendre (ExtField 3 (X ^ 2 + 1)) (A + K)) = 0 ∧
      (Finset.univ.filter (fun n : Fin (3 ^ 2) ↦
        counterKeystream 3 (X ^ 2 + 1) 2 K (n : ℕ) = 0)).card = 5 ∧
      (Finset.univ.filter (fun n : Fin (3 ^ 2) ↦
        counterKeystream 3 (X ^ 2 + 1) 2 K (n : ℕ) = 1)).card = 4 ∧
      (∀ T : ℕ, 0 < T → Function.Periodic (counterKeystream 3 (X ^ 2 + 1) 2 K) T → 9 ≤ T) ∧
      (∀ b : Fin 2 → Fin 2, 1 ≤ encodedWindowPatternCount 3 (X ^ 2 + 1) 2 K δ b ∧
          encodedWindowPatternCount 3 (X ^ 2 + 1) 2 K δ b ≤ 4) ∧ (∀ b : Fin 2 → Fin 2,
        |(counterSlidingPatternCount 3 (X ^ 2 + 1) 2 K 2 b : ℝ) - 9 / 4| ≤ 9) := by
  intro K δ; have hp2 : (3 : ℕ) ≠ 2 := by decide
  have hr : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := natDegree_X_sq_add_one_zmod3
  have hx0 : (extGen 3 : ExtField 3 (X ^ 2 + 1)) ≠ 0 :=
    fun h0 ↦ extGen_F9_not_mem_primeSubfield ⟨0, by rw [map_zero, h0]⟩
  have hinj : Function.Injective δ := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [δ]
  refine ⟨extGen_F9_not_mem_primeSubfield, sum_genLegendre_add_key_eq_zero (X ^ 2 + 1) hp2 K,
    by simpa using card_counterKeystream_bit (X ^ 2 + 1) hp2 hr K 0,
    by simpa using card_counterKeystream_bit (X ^ 2 + 1) hp2 hr K 1,
    fun _ hT hper ↦ (counterKeystream_least_period_eq_pow (X ^ 2 + 1) hp2 hr K hT hper).1,
    fun b ↦ ?_, fun b ↦ ?_⟩
  · have hs := (statistical_indistinguishability_field (ringChar_extField_ne_two hp2) K hinj b).1
    rw [← encodedWindowPatternCount_eq_windowPatternCount (X ^ 2 + 1) hr, card_extField_F9,
      show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
    norm_num at hs; have ⟨hlo, hhi⟩ := abs_le.mp hs
    exact ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at hlo; linarith,
      by exact_mod_cast (by linarith : (encodedWindowPatternCount 3 (X ^ 2 + 1) 2 K δ b : ℝ) ≤ 4)⟩
  · have hs := statistical_indistinguishability_counter_deg_two (X ^ 2 + 1) hp2 hr K
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) b
    norm_num at hs; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
    norm_num at hs; exact hs
end WitnessF9

section WitnessF27

/-- The polynomial $x^3 + 2x + 1 \in \mathbb{F}_3[x]$ has degree $3$. -/
theorem natDegree_X_cube_add_two_X_add_one_zmod3 :
    (X ^ 3 + 2 * X + 1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!

/-- The polynomial $x^3 + 2x + 1$ is irreducible over $\mathbb{F}_3$ (having degree $3$ and no
roots in $\mathbb{F}_3$). -/
theorem irreducible_X_cube_add_two_X_add_one_zmod3 :
    Irreducible (X ^ 3 + 2 * X + 1 : (ZMod 3)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [Finset.mem_Icc, natDegree_X_cube_add_two_X_add_one_zmod3]; decide) fun x hx ↦ ?_
  rw [Polynomial.IsRoot, eval_add, eval_add, eval_pow, eval_mul, eval_X, eval_ofNat, eval_one] at hx
  fin_cases x <;> revert hx <;> decide

/-- Scoped `Fact` witness that $x^3 + 2x + 1$ is irreducible over $\mathbb{F}_3$. -/
scoped instance instFactIrreducibleXCubeAddTwoXAddOneZMod3 :
    Fact (Irreducible (X ^ 3 + 2 * X + 1 : (ZMod 3)[X])) :=
  ⟨irreducible_X_cube_add_two_X_add_one_zmod3⟩

/-- Non-degenerate $r = 3$ witness over $\mathbb{F}_{27} = \mathbb{F}_3[x]/(x^3 + 2x + 1)$ with
non-prime-field secret key $K = x$: verifies cardinality $27$, exact minimal period $27$, and
both the $l \le p$ and unconditional ($l > p$) general-$r$ counter-mode bounds. -/
theorem statisticalSecurity_F27_witness :
    let K : ExtField 3 (X ^ 3 + 2 * X + 1) := extGen 3
    K ∉ Set.range (algebraMap (ZMod 3) (ExtField 3 (X ^ 3 + 2 * X + 1))) ∧
      Fintype.card (ExtField 3 (X ^ 3 + 2 * X + 1)) = 27 ∧ (∀ T : ℕ, 0 < T →
        Function.Periodic (counterKeystream 3 (X ^ 3 + 2 * X + 1) 3 K) T → 27 ≤ T) ∧
      (∀ b : Fin 2 → Fin 2, |(counterSlidingPatternCount 3 (X ^ 3 + 2 * X + 1) 3 K 2 b : ℝ) -
          27 / 4| ≤ 9 * Real.sqrt 27) ∧
      (∀ b : Fin 4 → Fin 2, |(counterSlidingPatternCount 3 (X ^ 3 + 2 * X + 1) 3 K 4 b : ℝ) -
          27 / 16| ≤ 91 * Real.sqrt 27) := by
  intro K; have hp2 : (3 : ℕ) ≠ 2 := by decide
  have hr := natDegree_X_cube_add_two_X_add_one_zmod3
  refine ⟨fun ⟨c, hc⟩ ↦ by
      have h := congrArg
        (extCoeff irreducible_X_cube_add_two_X_add_one_zmod3 hr · ⟨1, by decide⟩) hc
      simp [K, extCoeff_algebraMap,
        extCoeff_extGen irreducible_X_cube_add_two_X_add_one_zmod3 hr (by decide)] at h,
    by rw [card_extField irreducible_X_cube_add_two_X_add_one_zmod3 hr]; norm_num,
    fun _ hT hper ↦ by simpa using (counterKeystream_least_period_eq_pow _ hp2 hr K hT hper).1,
    fun b ↦ by
      have h := statistical_indistinguishability_counter_of_le_prime _ hp2 hr K
        (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) b
      norm_num at h ⊢; exact h,
    fun b ↦ by
      have h := statistical_indistinguishability_counter _ hp2 hr K (by decide : 1 ≤ 4) b
      norm_num at h ⊢; exact h⟩
end WitnessF27
end Papers.arxiv_2604_04833
