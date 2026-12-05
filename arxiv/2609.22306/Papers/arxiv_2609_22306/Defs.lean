module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amerah M. Dibagulun, Charles B. Montero,
   Mahid M. Mangontarum, "On the Unified Generalized $q$-Stirling Matrices and Their Matrix
   Decompositions", arXiv:2609.22306 (v1), https://arxiv.org/abs/2609.22306v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions for Unified Generalized $q$-Stirling Matrices

This module defines the real-parameter $q$-bracket, the generalized $q$-factorial polynomials and
sequences, a constructive polynomial-basis coordinate extractor `polyBasisCoeff`, the
exponential-type Stirling numbers, the unified generalized $q$-Stirling numbers
$\sigma^1[n,k;\alpha,\beta,\gamma]_q$ and $\sigma^2[n,k;\alpha,\beta,\gamma]_q$, the infinite
lower-triangular unified generalized $q$-Stirling matrices $\sigma^1_{\alpha,\beta,\gamma}$ and
$\sigma^2_{\alpha,\beta,\gamma}$ on `Matrix ℕ ℕ ℝ`, and the translated $q$-Whitney numbers of the
first and second kinds.

## Main declarations

- `Papers.arxiv_2609_22306.qBracket`: the real-parameter $q$-integer $[x]_q = (q^x - 1)/(q - 1)$.
- `Papers.arxiv_2609_22306.genQFactorialPoly`, `Papers.arxiv_2609_22306.genQFactorial`,
  `Papers.arxiv_2609_22306.genQFactorialVec`: generalized $q$-factorials $\langle u \mid
  [\alpha]_q \rangle_n$ as polynomials, scalars, and infinite vectors `ℕ → ℝ`.
- `Papers.arxiv_2609_22306.polyBasisCoeff`: constructive coordinate extraction in any polynomial
  basis $\{P_k\}_{k \ge 0}$ with $\deg P_k = k$ and nonzero leading coefficient.
- `Papers.arxiv_2609_22306.expFactorialPoly`, `Papers.arxiv_2609_22306.expStirling`:
  exponential-type factorials and Stirling numbers $S[n,k;a,b,c]$.
- `Papers.arxiv_2609_22306.sigmaOne`, `Papers.arxiv_2609_22306.sigmaTwo`: unified generalized
  $q$-Stirling numbers $\sigma^1[n,k;\alpha,\beta,\gamma]_q$ and
  $\sigma^2[n,k;\alpha,\beta,\gamma]_q$.
- `Papers.arxiv_2609_22306.sigmaOneMatrix`, `Papers.arxiv_2609_22306.sigmaTwoMatrix`: unified
  generalized $q$-Stirling matrices $\sigma^1_{\alpha,\beta,\gamma}$ and
  $\sigma^2_{\alpha,\beta,\gamma}$ in `Matrix ℕ ℕ ℝ`.
- `Papers.arxiv_2609_22306.transQWhitneyPoly`, `Papers.arxiv_2609_22306.transQWhitneyFirst`,
  `Papers.arxiv_2609_22306.transQWhitneySecond`: translated $q$-Whitney numbers
  $w^1_{(\alpha)}[n,k]_q$ and $w^2_{(\alpha)}[n,k]_q$.

## Source correspondence

Compiled source
`On_the_Unified_Generalized__q_-Stirling_Matrices_and_Their_Matrix_Decompositions.tex`
(`arXiv:2609.22306v1`):
- Real-parameter $q$-bracket: lines 174–175 and 236–240 (`qBracket`).
- Exponential-type factorials and Stirling numbers: Equations `\eqref{etS1}`–`\eqref{etS2}`
  (lines 201–214, `expFactorialPoly`, `expStirling`).
- Unified generalized $q$-Stirling numbers: Equation `\eqref{corq1}` and unnumbered display
  (lines 194–200, `sigmaOne`, `sigmaTwo`).
- Generalized $q$-factorial: line 243 (`genQFactorial`, `genQFactorialPoly`).
- Unified generalized $q$-Stirling matrices: Definition `\label{defnmajor}` (lines 278–280,
  `sigmaOneMatrix`, `sigmaTwoMatrix`) and generalized $q$-factorial column vector
  `\eqref{result3}`–`\eqref{result4}` (line 318, `genQFactorialVec`).
- Translated $q$-Whitney numbers of the first and second kinds: Equations
  `\eqref{transqfirst}`–`\eqref{transqsecond}` (lines 368–373, `transQWhitneyFirst`,
  `transQWhitneySecond`).

## Formalization Notes

None in the definitions below; see `README.md#formalization-notes` for two minor typographical
discrepancies in the
introductory background formulas quoted from Corcino et al. (2006).
-/

public section

namespace Papers.arxiv_2609_22306

open Polynomial

/-! ### 1. Real-Parameter $q$-Bracket -/

/-- The real-parameter $q$-bracket $[x]_q = (q^x - 1) / (q - 1)$ for $q, x \in \mathbb{R}$. -/
@[expose] noncomputable def qBracket (q x : ℝ) : ℝ :=
  (q ^ x - 1) / (q - 1)

/-- Unfolding formula for `qBracket`. -/
theorem qBracket_def (q x : ℝ) : qBracket q x = (q ^ x - 1) / (q - 1) :=
  rfl

/-- At $x = 0$, the $q$-bracket vanishes: $[0]_q = 0$. -/
@[simp]
theorem qBracket_zero (q : ℝ) : qBracket q 0 = 0 := by
  simp [qBracket_def]

/-- At $x = 1$ with $q \neq 1$, the $q$-bracket equals $1$: $[1]_q = 1$. -/
@[simp]
theorem qBracket_one {q : ℝ} (hq : q ≠ 1) : qBracket q 1 = 1 := by
  rw [qBracket_def, Real.rpow_one, div_self (sub_ne_zero.mpr hq)]

/-- For $n \in \mathbb{N}$ and $q \neq 1$, `qBracket q n` agrees with `QAnalogue.qInt q n`. -/
theorem qBracket_natCast_eq_qInt {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    qBracket q (n : ℝ) = QAnalogue.qInt q n := by
  rw [qBracket_def, Real.rpow_natCast]
  exact div_eq_of_eq_mul (sub_ne_zero.mpr hq) (QAnalogue.qInt_mul_sub_one q n).symm

/-- Difference of two $q$-brackets: $[t]_q - [s]_q = (q^t - q^s) / (q - 1)$. -/
theorem qBracket_sub_qBracket (q t s : ℝ) :
    qBracket q t - qBracket q s = (q ^ t - q ^ s) / (q - 1) := by
  simp only [qBracket_def]
  ring

/-- Shift identity $[t]_q - [s]_q = q^s [t - s]_q$ for $q > 0$. -/
theorem qBracket_sub_eq_rpow_mul {q : ℝ} (hq : 0 < q) (t s : ℝ) :
    qBracket q t - qBracket q s = q ^ s * qBracket q (t - s) := by
  rw [qBracket_sub_qBracket, qBracket_def, mul_div_assoc', mul_sub, mul_one,
    ← Real.rpow_add hq, add_sub_cancel]

/-- Injectivity of `t ↦ [t]_q` on `ℝ` when `0 < q` and `q ≠ 1`. -/
theorem qBracket_injective {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    Function.Injective (qBracket q) := by
  intro t₁ t₂ h
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hrpow : q ^ t₁ = q ^ t₂ := by
    have := congrArg (fun z ↦ z * (q - 1) + 1) h
    simpa [qBracket_def, div_mul_cancel₀ _ hsub] using this
  have hlog : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1
  have hmul : t₁ * Real.log q = t₂ * Real.log q := by
    simpa [Real.log_rpow hq0] using congrArg Real.log hrpow
  exact mul_right_cancel₀ hlog hmul

/-- The range of `t ↦ [t]_q` is infinite when `0 < q` and `q ≠ 1`. -/
theorem infinite_range_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    (Set.range (qBracket q)).Infinite :=
  Set.infinite_range_of_injective (qBracket_injective hq0 hq1)

/-! ### 2. Generalized $q$-Factorials -/

/-- The generalized $q$-factorial polynomial $\prod_{j=0}^{n-1} (X - [\alpha j]_q) \in
\mathbb{R}[X]$. -/
@[expose] noncomputable def genQFactorialPoly (q α : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range n, (X - C (qBracket q (α * (j : ℝ))))

/-- Unfolding formula for `genQFactorialPoly`. -/
theorem genQFactorialPoly_def (q α : ℝ) (n : ℕ) :
    genQFactorialPoly q α n = ∏ j ∈ Finset.range n, (X - C (qBracket q (α * (j : ℝ)))) :=
  rfl

/-- At $n = 0$, `genQFactorialPoly q α 0 = 1`. -/
@[simp]
theorem genQFactorialPoly_zero (q α : ℝ) : genQFactorialPoly q α 0 = 1 := by
  simp [genQFactorialPoly_def]

/-- Successor formula for `genQFactorialPoly`. -/
theorem genQFactorialPoly_succ (q α : ℝ) (n : ℕ) :
    genQFactorialPoly q α (n + 1) =
      genQFactorialPoly q α n * (X - C (qBracket q (α * (n : ℝ)))) := by
  simp [genQFactorialPoly_def, Finset.prod_range_succ]

/-- `genQFactorialPoly q α n` is monic. -/
theorem monic_genQFactorialPoly (q α : ℝ) (n : ℕ) : (genQFactorialPoly q α n).Monic := by
  unfold genQFactorialPoly
  exact monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _

/-- `genQFactorialPoly q α n` has degree `n`. -/
@[simp]
theorem natDegree_genQFactorialPoly (q α : ℝ) (n : ℕ) :
    (genQFactorialPoly q α n).natDegree = n := by
  rw [genQFactorialPoly_def, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Leading (`n`-th) coefficient of `genQFactorialPoly q α n` is `1`. -/
@[simp]
theorem coeff_genQFactorialPoly_self (q α : ℝ) (n : ℕ) :
    (genQFactorialPoly q α n).coeff n = 1 := by
  have h := (monic_genQFactorialPoly q α n).leadingCoeff
  rwa [leadingCoeff, natDegree_genQFactorialPoly] at h

/-- At $\alpha = 0$, `genQFactorialPoly q 0 n = X ^ n`. -/
@[simp]
theorem genQFactorialPoly_zero_param (q : ℝ) (n : ℕ) :
    genQFactorialPoly q 0 n = X ^ n := by
  simp [genQFactorialPoly_def]

/-- The generalized $q$-factorial $\langle u \mid [\alpha]_q \rangle_n = \prod_{j=0}^{n-1}
(u - [\alpha j]_q)$. -/
@[expose] noncomputable def genQFactorial (q α u : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (u - qBracket q (α * (j : ℝ)))

/-- Unfolding formula for `genQFactorial`. -/
theorem genQFactorial_def (q α u : ℝ) (n : ℕ) :
    genQFactorial q α u n = ∏ j ∈ Finset.range n, (u - qBracket q (α * (j : ℝ))) :=
  rfl

/-- At $n = 0$, `genQFactorial q α u 0 = 1`. -/
@[simp]
theorem genQFactorial_zero (q α u : ℝ) : genQFactorial q α u 0 = 1 := by
  simp [genQFactorial_def]

/-- Evaluating `genQFactorialPoly q α n` at `u` gives `genQFactorial q α u n`. -/
@[simp]
theorem eval_genQFactorialPoly (q α u : ℝ) (n : ℕ) :
    (genQFactorialPoly q α n).eval u = genQFactorial q α u n := by
  simp [genQFactorialPoly_def, genQFactorial_def, eval_prod]

/-- At $\alpha = 0$, `genQFactorial q 0 u n = u ^ n`. -/
@[simp]
theorem genQFactorial_zero_param (q u : ℝ) (n : ℕ) :
    genQFactorial q 0 u n = u ^ n := by
  rw [← eval_genQFactorialPoly, genQFactorialPoly_zero_param, eval_pow, eval_X]

/-- Relating $\langle [t]_q \mid [\alpha]_q \rangle_n$ to $\prod_{j=0}^{n-1} [t - \alpha j]_q$. -/
theorem genQFactorial_qBracket_eq_rpow_mul_prod {q : ℝ} (hq : 0 < q) (α t : ℝ) (n : ℕ) :
    genQFactorial q α (qBracket q t) n =
      q ^ (α * (n.choose 2 : ℝ)) *
        ∏ j ∈ Finset.range n, qBracket q (t - α * (j : ℝ)) := by
  rw [genQFactorial_def]
  have hterm :
      ∏ j ∈ Finset.range n, (qBracket q t - qBracket q (α * (j : ℝ))) =
        (∏ j ∈ Finset.range n, q ^ (α * (j : ℝ))) *
          ∏ j ∈ Finset.range n, qBracket q (t - α * (j : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ qBracket_sub_eq_rpow_mul hq t (α * (j : ℝ))
  rw [hterm, ← Real.rpow_sum_of_pos hq]
  congr 2
  rw [← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]

/-! ### 3. Constructive Polynomial-Basis Coordinate Extraction -/

/-- Recursive coordinate extraction up to degree bound `m` in a polynomial sequence `P`. -/
noncomputable def polyBasisDecomp (P : ℕ → ℝ[X]) : ℕ → ℝ[X] → ℕ → ℝ
  | 0, f, k => if k = 0 then f.coeff 0 / (P 0).coeff 0 else 0
  | m + 1, f, k =>
      let c := f.coeff (m + 1) / (P (m + 1)).coeff (m + 1)
      if k = m + 1 then c else polyBasisDecomp P m (f - C c * P (m + 1)) k

/-- Coordinate of `P k` in the expansion of `f` in a polynomial basis `{P_j}_{j ≥ 0}` with
`deg P_j = j` and `(P_j).coeff j ≠ 0`. -/
noncomputable def polyBasisCoeff (P : ℕ → ℝ[X]) (f : ℝ[X]) (k : ℕ) : ℝ :=
  polyBasisDecomp P f.natDegree f k

private lemma coeff_gt_zero_of_natDegree_le {f : ℝ[X]} {m j : ℕ}
    (hf : f.natDegree ≤ m) (hj : m < j) : f.coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hj)

private lemma polyBasisDecomp_eq_zero_of_gt {P : ℕ → ℝ[X]} :
    ∀ (m : ℕ) (f : ℝ[X]) {k : ℕ}, m < k → polyBasisDecomp P m f k = 0
  | 0, f, k, hk => by
      simp [polyBasisDecomp, Nat.ne_of_gt hk]
  | m + 1, f, k, hk => by
      simp [polyBasisDecomp, Nat.ne_of_gt hk,
        polyBasisDecomp_eq_zero_of_gt m _ (Nat.lt_of_succ_lt hk)]

/-- For `f.natDegree < k`, `polyBasisCoeff P f k = 0`. -/
theorem polyBasisCoeff_eq_zero_of_natDegree_lt (P : ℕ → ℝ[X]) (f : ℝ[X]) {k : ℕ}
    (hk : f.natDegree < k) : polyBasisCoeff P f k = 0 :=
  polyBasisDecomp_eq_zero_of_gt f.natDegree f hk

private lemma natDegree_sub_leading_le {P : ℕ → ℝ[X]} {f : ℝ[X]} {m : ℕ}
    (hdeg : (P (m + 1)).natDegree = m + 1) (hlead : (P (m + 1)).coeff (m + 1) ≠ 0)
    (hf : f.natDegree ≤ m + 1) :
    (f - C (f.coeff (m + 1) / (P (m + 1)).coeff (m + 1)) * P (m + 1)).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_sub, coeff_C_mul]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hgt
  · rw [div_mul_cancel₀ _ hlead, sub_self]
  · rw [coeff_gt_zero_of_natDegree_le hf hgt,
      coeff_gt_zero_of_natDegree_le (le_of_eq hdeg) hgt, mul_zero, sub_zero]

private lemma polyBasisDecomp_spec {P : ℕ → ℝ[X]} :
    ∀ (m : ℕ) (f : ℝ[X]),
      (∀ j ≤ m, (P j).natDegree = j ∧ (P j).coeff j ≠ 0) →
      f.natDegree ≤ m →
      f = ∑ k ∈ Finset.range (m + 1), C (polyBasisDecomp P m f k) * P k
  | 0, f, hP, hf => by
      obtain ⟨hdeg0, hlead0⟩ := hP 0 (le_refl 0)
      rw [Finset.sum_range_one]
      simp only [polyBasisDecomp, ↓reduceIte]
      ext j
      rw [coeff_C_mul]
      cases j with
      | zero => rw [div_mul_cancel₀ _ hlead0]
      | succ j =>
          rw [coeff_gt_zero_of_natDegree_le hf (Nat.zero_lt_succ j),
            coeff_gt_zero_of_natDegree_le (le_of_eq hdeg0) (Nat.zero_lt_succ j), mul_zero]
  | m + 1, f, hP, hf => by
      obtain ⟨hdeg, hlead⟩ := hP (m + 1) (le_refl (m + 1))
      set c := f.coeff (m + 1) / (P (m + 1)).coeff (m + 1)
      set f' := f - C c * P (m + 1)
      have hf' : f'.natDegree ≤ m := natDegree_sub_leading_le hdeg hlead hf
      have ih := polyBasisDecomp_spec m f' (fun j hj ↦ hP j (Nat.le_succ_of_le hj)) hf'
      rw [Finset.sum_range_succ]
      have hsum :
          ∑ x ∈ Finset.range (m + 1), C (polyBasisDecomp P (m + 1) f x) * P x =
            ∑ x ∈ Finset.range (m + 1), C (polyBasisDecomp P m f' x) * P x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxne : x ≠ m + 1 := Nat.ne_of_lt (Finset.mem_range.mp hx)
        simp [polyBasisDecomp, hxne, c, f']
      rw [hsum, ← ih]
      simp [polyBasisDecomp, c, f']

/-- Expansion of any polynomial `f` of degree `≤ n` in the polynomial basis `{P_k}_{k ≥ 0}`. -/
theorem eq_sum_polyBasisCoeff {P : ℕ → ℝ[X]} {f : ℝ[X]} {n : ℕ}
    (hP : ∀ j ≤ n, (P j).natDegree = j ∧ (P j).coeff j ≠ 0) (hf : f.natDegree ≤ n) :
    f = ∑ k ∈ Finset.range (n + 1), C (polyBasisCoeff P f k) * P k := by
  have h0 := polyBasisDecomp_spec f.natDegree f
    (fun j hj ↦ hP j (le_trans hj hf)) (le_refl f.natDegree)
  conv_lhs => rw [h0]
  refine Finset.sum_subset (M := ℝ[X]) (Finset.range_mono (Nat.succ_le_succ hf)) fun k _ hk ↦ ?_
  have hlt : f.natDegree < k :=
    Nat.not_le.mp (fun hle ↦ hk (Finset.mem_range.mpr (Nat.succ_le_succ hle)))
  rw [polyBasisDecomp_eq_zero_of_gt f.natDegree f hlt, map_zero, zero_mul]

/-- Linear independence of a polynomial sequence `{P_j}` with `deg P_j = j` and
`(P_j).coeff j ≠ 0`. -/
theorem eq_zero_of_sum_C_mul_eq_zero {P : ℕ → ℝ[X]} {n : ℕ} {d : ℕ → ℝ}
    (hP : ∀ j ≤ n, (P j).natDegree = j ∧ (P j).coeff j ≠ 0)
    (hsum : ∑ k ∈ Finset.range (n + 1), C (d k) * P k = 0) :
    ∀ k ≤ n, d k = 0 := by
  have hdown : ∀ r : ℕ, ∀ k ≤ n, n - r ≤ k → d k = 0 := by
    intro r
    induction r with
    | zero =>
        intro k hkn hnk
        have hkeq : k = n := le_antisymm hkn (by simpa using hnk)
        subst hkeq
        obtain ⟨_, hlead⟩ := hP k (le_refl k)
        have hc : (lcoeff ℝ k) (∑ j ∈ Finset.range (k + 1), C (d j) * P j) = 0 := by
          rw [hsum, map_zero]
        rw [map_sum, Finset.sum_eq_single k] at hc
        · simp only [lcoeff_apply, coeff_C_mul] at hc
          exact (mul_eq_zero.mp hc).resolve_right hlead
        · intro j hj hjk
          have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
          obtain ⟨hdegj, _⟩ := hP j (le_of_lt hjlt)
          simp only [lcoeff_apply, coeff_C_mul]
          rw [coeff_eq_zero_of_natDegree_lt (by omega : (P j).natDegree < k), mul_zero]
        · intro hkmem
          exact False.elim (hkmem (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    | succ r ih =>
        intro k hkn hnk
        by_cases hgt : n - r ≤ k
        · exact ih k hkn hgt
        · obtain ⟨_, hlead⟩ := hP k hkn
          have hc : (lcoeff ℝ k) (∑ j ∈ Finset.range (n + 1), C (d j) * P j) = 0 := by
            rw [hsum, map_zero]
          rw [map_sum, Finset.sum_eq_single k] at hc
          · simp only [lcoeff_apply, coeff_C_mul] at hc
            exact (mul_eq_zero.mp hc).resolve_right hlead
          · intro j hj hjk
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [lcoeff_apply, coeff_C_mul]
            rcases lt_or_gt_of_ne hjk with hjlt | hjgt
            · obtain ⟨hdegj, _⟩ := hP j hjn
              rw [coeff_eq_zero_of_natDegree_lt (by omega : (P j).natDegree < k), mul_zero]
            · have hdj : d j = 0 := ih j hjn (by omega)
              rw [hdj, zero_mul]
          · intro hkmem
            exact False.elim (hkmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
  intro k hkn
  exact hdown n k hkn (by omega)

/-- Uniqueness of coordinates in a polynomial basis `{P_k}_{k ≥ 0}`. -/
theorem polyBasisCoeff_eq_of_eq {P : ℕ → ℝ[X]} {n : ℕ} {c : ℕ → ℝ}
    (hP : ∀ j ≤ n, (P j).natDegree = j ∧ (P j).coeff j ≠ 0) :
    ∀ k ≤ n, polyBasisCoeff P (∑ j ∈ Finset.range (n + 1), C (c j) * P j) k = c k := by
  set f := ∑ j ∈ Finset.range (n + 1), C (c j) * P j
  have hfdeg : f.natDegree ≤ n := by
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun j hj ↦ ?_⟩
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hdegj, _⟩ := hP j hjn
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [hdegj]
    exact hjn
  have hexp := eq_sum_polyBasisCoeff hP hfdeg
  have hdiff : ∑ j ∈ Finset.range (n + 1), C (polyBasisCoeff P f j - c j) * P j = 0 := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hexp, f, sub_self]
  intro k hkn
  exact sub_eq_zero.mp (eq_zero_of_sum_C_mul_eq_zero hP hdiff k hkn)

/-! ### 4. Exponential-Type Stirling Numbers & Unified Generalized $q$-Stirling Matrices -/

/-- The shifted exponential factorial polynomial $\prod_{j=0}^{k-1} (X - c - b^j) \in
\mathbb{R}[X]$. -/
@[expose] noncomputable def expFactorialPoly (b c : ℝ) (k : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range k, (X - C (c + b ^ j))

/-- Unfolding formula for `expFactorialPoly`. -/
theorem expFactorialPoly_def (b c : ℝ) (k : ℕ) :
    expFactorialPoly b c k = ∏ j ∈ Finset.range k, (X - C (c + b ^ j)) :=
  rfl

/-- `expFactorialPoly b c k` is monic. -/
theorem monic_expFactorialPoly (b c : ℝ) (k : ℕ) : (expFactorialPoly b c k).Monic := by
  unfold expFactorialPoly
  exact monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _

/-- `expFactorialPoly b c k` has degree `k`. -/
@[simp]
theorem natDegree_expFactorialPoly (b c : ℝ) (k : ℕ) :
    (expFactorialPoly b c k).natDegree = k := by
  rw [expFactorialPoly_def, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Leading (`k`-th) coefficient of `expFactorialPoly b c k` is `1`. -/
@[simp]
theorem coeff_expFactorialPoly_self (b c : ℝ) (k : ℕ) :
    (expFactorialPoly b c k).coeff k = 1 := by
  have h := (monic_expFactorialPoly b c k).leadingCoeff
  rwa [leadingCoeff, natDegree_expFactorialPoly] at h

/-- The exponential-type Stirling numbers $S[n, k; a, b, c]$ defined by
$\prod_{j=0}^{n-1} (t - a^j) = \sum_{k=0}^n S[n, k; a, b, c] \prod_{j=0}^{k-1} (t - c - b^j)$,
vanishing for $k > n$. -/
noncomputable def expStirling (a b c : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then polyBasisCoeff (expFactorialPoly b c) (expFactorialPoly a 0 n) k else 0

/-- For `n < k`, `expStirling a b c n k = 0`. -/
theorem expStirling_of_lt (a b c : ℝ) {n k : ℕ} (h : n < k) : expStirling a b c n k = 0 := by
  simp [expStirling, not_le.mpr h]

/-- Defining polynomial identity `\eqref{etS1}`–`\eqref{etS2}` for `expStirling`. -/
theorem expFactorialPoly_eq_sum_expStirling (a b c : ℝ) (n : ℕ) :
    expFactorialPoly a 0 n =
      ∑ k ∈ Finset.range (n + 1), C (expStirling a b c n k) * expFactorialPoly b c k := by
  have h0 := eq_sum_polyBasisCoeff (P := expFactorialPoly b c) (f := expFactorialPoly a 0 n)
    (fun j _ ↦ ⟨natDegree_expFactorialPoly b c j, by simp⟩)
    (le_of_eq (natDegree_expFactorialPoly a 0 n))
  rw [h0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [expStirling, hkn]

/-- Scalar evaluation of `\eqref{etS1}`–`\eqref{etS2}` at any `t : ℝ`. -/
theorem prod_sub_pow_eq_sum_expStirling (a b c t : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (t - a ^ j) =
      ∑ k ∈ Finset.range (n + 1),
        expStirling a b c n k * ∏ j ∈ Finset.range k, (t - c - b ^ j) := by
  have h := congrArg (evalRingHom t) (expFactorialPoly_eq_sum_expStirling a b c n)
  rw [map_sum] at h
  simpa [expFactorialPoly_def, eval_prod, sub_sub] using h

/-- Unified generalized $q$-Stirling numbers of the first kind
$\sigma^1[n, k; \alpha, \beta, \gamma]_q = S[n, k; q^\alpha, q^\beta, q^\gamma - 1] (q - 1)^{k - n}$
(zero for $k > n$). -/
noncomputable def sigmaOne (q α β γ : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    expStirling (q ^ α) (q ^ β) (q ^ γ - 1) n k * (q - 1) ^ ((k : ℤ) - (n : ℤ))
  else 0

/-- Unified generalized $q$-Stirling numbers of the second kind
$\sigma^2[n, k; \alpha, \beta, \gamma]_q = S[n, k; q^\beta, q^\alpha, 1 - q^\gamma] (q - 1)^{k - n}$
(zero for $k > n$). -/
noncomputable def sigmaTwo (q α β γ : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    expStirling (q ^ β) (q ^ α) (1 - q ^ γ) n k * (q - 1) ^ ((k : ℤ) - (n : ℤ))
  else 0

/-- Evaluation of `sigmaOne` on and below the diagonal (`k ≤ n`). -/
@[simp]
theorem sigmaOne_of_le (q α β γ : ℝ) {n k : ℕ} (h : k ≤ n) :
    sigmaOne q α β γ n k =
      expStirling (q ^ α) (q ^ β) (q ^ γ - 1) n k * (q - 1) ^ ((k : ℤ) - (n : ℤ)) := by
  simp [sigmaOne, h]

/-- Evaluation of `sigmaTwo` on and below the diagonal (`k ≤ n`). -/
@[simp]
theorem sigmaTwo_of_le (q α β γ : ℝ) {n k : ℕ} (h : k ≤ n) :
    sigmaTwo q α β γ n k =
      expStirling (q ^ β) (q ^ α) (1 - q ^ γ) n k * (q - 1) ^ ((k : ℤ) - (n : ℤ)) := by
  simp [sigmaTwo, h]

/-- Vanishing of `sigmaOne` above the diagonal (`n < k`). -/
@[simp]
theorem sigmaOne_of_gt (q α β γ : ℝ) {n k : ℕ} (h : n < k) : sigmaOne q α β γ n k = 0 := by
  simp [sigmaOne, not_le.mpr h]

/-- Vanishing of `sigmaTwo` above the diagonal (`n < k`). -/
@[simp]
theorem sigmaTwo_of_gt (q α β γ : ℝ) {n k : ℕ} (h : n < k) : sigmaTwo q α β γ n k = 0 := by
  simp [sigmaTwo, not_le.mpr h]

/-- Definition 2.2: The unified generalized $q$-Stirling matrix
$\sigma^1_{\alpha,\beta,\gamma} \in \mathrm{Matrix}\; \mathbb{N}\; \mathbb{N}\; \mathbb{R}$. -/
@[expose] noncomputable def sigmaOneMatrix (q α β γ : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of (sigmaOne q α β γ)

/-- Definition 2.2: The unified generalized $q$-Stirling matrix
$\sigma^2_{\alpha,\beta,\gamma} \in \mathrm{Matrix}\; \mathbb{N}\; \mathbb{N}\; \mathbb{R}$. -/
@[expose] noncomputable def sigmaTwoMatrix (q α β γ : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of (sigmaTwo q α β γ)

/-- Entry evaluation of `sigmaOneMatrix`. -/
@[simp]
theorem sigmaOneMatrix_apply (q α β γ : ℝ) (n k : ℕ) :
    sigmaOneMatrix q α β γ n k = sigmaOne q α β γ n k :=
  rfl

/-- Entry evaluation of `sigmaTwoMatrix`. -/
@[simp]
theorem sigmaTwoMatrix_apply (q α β γ : ℝ) (n k : ℕ) :
    sigmaTwoMatrix q α β γ n k = sigmaTwo q α β γ n k :=
  rfl

/-- Infinite column vector
$\mathbf{v}_\alpha(u) = (1, u, \langle u \mid [\alpha]_q \rangle_2, \ldots)^T$ in `ℕ → ℝ`. -/
@[expose] noncomputable def genQFactorialVec (q α u : ℝ) : ℕ → ℝ :=
  fun n ↦ genQFactorial q α u n

/-- Entry evaluation of `genQFactorialVec`. -/
@[simp]
theorem genQFactorialVec_apply (q α u : ℝ) (n : ℕ) :
    genQFactorialVec q α u n = genQFactorial q α u n :=
  rfl

/-! ### 5. Translated $q$-Whitney Numbers -/

/-- The translated $q$-Whitney polynomial
$\prod_{i=0}^{n-1} q^{-i\alpha} (X - [i\alpha]_q) \in \mathbb{R}[X]$, whose evaluation at $[x]_q$
equals $\prod_{i=0}^{n-1} [x - i\alpha]_q$. -/
@[expose] noncomputable def transQWhitneyPoly (q α : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.range n, C (q ^ (-(α * (i : ℝ)))) * (X - C (qBracket q (α * (i : ℝ))))

/-- Unfolding formula for `transQWhitneyPoly`. -/
theorem transQWhitneyPoly_def (q α : ℝ) (n : ℕ) :
    transQWhitneyPoly q α n =
      ∏ i ∈ Finset.range n, C (q ^ (-(α * (i : ℝ)))) * (X - C (qBracket q (α * (i : ℝ)))) :=
  rfl

/-- `transQWhitneyPoly q α n` equals `C (q ^ (-(α * n.choose 2))) * genQFactorialPoly q α n`
for `0 < q`. -/
theorem transQWhitneyPoly_eq_C_mul_genQFactorialPoly {q : ℝ} (hq : 0 < q) (α : ℝ) (n : ℕ) :
    transQWhitneyPoly q α n =
      C (q ^ (-(α * (n.choose 2 : ℝ)))) * genQFactorialPoly q α n := by
  rw [transQWhitneyPoly_def, genQFactorialPoly_def, Finset.prod_mul_distrib]
  congr 1
  rw [← map_prod, ← Real.rpow_sum_of_pos hq]
  congr 2
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_range_id,
    Nat.choose_two_right]

/-- Degree of `transQWhitneyPoly q α n` is `n` for `0 < q`. -/
@[simp]
theorem natDegree_transQWhitneyPoly {q : ℝ} (hq : 0 < q) (α : ℝ) (n : ℕ) :
    (transQWhitneyPoly q α n).natDegree = n := by
  rw [transQWhitneyPoly_eq_C_mul_genQFactorialPoly hq,
    natDegree_C_mul (Real.rpow_pos_of_pos hq _).ne', natDegree_genQFactorialPoly]

/-- Leading (`n`-th) coefficient of `transQWhitneyPoly q α n` is nonzero for `0 < q`. -/
theorem coeff_transQWhitneyPoly_self_ne_zero {q : ℝ} (hq : 0 < q) (α : ℝ) (n : ℕ) :
    (transQWhitneyPoly q α n).coeff n ≠ 0 := by
  rw [transQWhitneyPoly_eq_C_mul_genQFactorialPoly hq, coeff_C_mul, coeff_genQFactorialPoly_self,
    mul_one]
  exact (Real.rpow_pos_of_pos hq _).ne'

/-- Evaluating `transQWhitneyPoly q α n` at `[x]_q` gives $\prod_{i=0}^{n-1} [x - i\alpha]_q$
for `0 < q`. -/
theorem eval_transQWhitneyPoly_qBracket {q : ℝ} (hq : 0 < q) (α x : ℝ) (n : ℕ) :
    (transQWhitneyPoly q α n).eval (qBracket q x) =
      ∏ i ∈ Finset.range n, qBracket q (x - α * (i : ℝ)) := by
  rw [transQWhitneyPoly_eq_C_mul_genQFactorialPoly hq, eval_mul, eval_C, eval_genQFactorialPoly,
    genQFactorial_qBracket_eq_rpow_mul_prod hq, ← mul_assoc, ← Real.rpow_add hq,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Translated $q$-Whitney numbers of the first kind $w^1_{(\alpha)}[n, k]_q$
(Equation `\eqref{transqfirst}`), zero for $k > n$. -/
noncomputable def transQWhitneyFirst (q α : ℝ) (n k : ℕ) : ℝ :=
  (transQWhitneyPoly q α n).coeff k

/-- Unfolding formula for `transQWhitneyFirst`. -/
theorem transQWhitneyFirst_def (q α : ℝ) (n k : ℕ) :
    transQWhitneyFirst q α n k = (transQWhitneyPoly q α n).coeff k := by
  unfold transQWhitneyFirst
  rfl

/-- Translated $q$-Whitney numbers of the second kind $w^2_{(\alpha)}[n, k]_q$
(Equation `\eqref{transqsecond}`), zero for $k > n$. -/
noncomputable def transQWhitneySecond (q α : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then polyBasisCoeff (transQWhitneyPoly q α) (X ^ n) k else 0

/-- Evaluation of `transQWhitneySecond` for `k ≤ n`. -/
@[simp]
theorem transQWhitneySecond_of_le (q α : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    transQWhitneySecond q α n k = polyBasisCoeff (transQWhitneyPoly q α) (X ^ n) k := by
  simp [transQWhitneySecond, hkn]

/-- Vanishing of `transQWhitneySecond` for `n < k`. -/
@[simp]
theorem transQWhitneySecond_of_gt (q α : ℝ) {n k : ℕ} (hlt : n < k) :
    transQWhitneySecond q α n k = 0 := by
  simp [transQWhitneySecond, not_le.mpr hlt]

/-- Defining relation `\eqref{transqfirst}` for `transQWhitneyFirst`. -/
theorem prod_qBracket_sub_eq_sum_transQWhitneyFirst {q : ℝ} (hq : 0 < q) (α x : ℝ) (n : ℕ) :
    ∏ i ∈ Finset.range n, qBracket q (x - α * (i : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), transQWhitneyFirst q α n k * (qBracket q x) ^ k := by
  rw [← eval_transQWhitneyPoly_qBracket hq,
    as_sum_range' (transQWhitneyPoly q α n) (n + 1)
      (Nat.lt_succ_of_le (le_of_eq (natDegree_transQWhitneyPoly hq α n)))]
  change evalRingHom (qBracket q x) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [transQWhitneyFirst]

/-- Defining relation `\eqref{transqsecond}` for `transQWhitneySecond`. -/
theorem qBracket_pow_eq_sum_transQWhitneySecond {q : ℝ} (hq : 0 < q) (α x : ℝ) (n : ℕ) :
    (qBracket q x) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        transQWhitneySecond q α n k * ∏ i ∈ Finset.range k, qBracket q (x - α * (i : ℝ)) := by
  have h0 := eq_sum_polyBasisCoeff (P := transQWhitneyPoly q α) (f := (X : ℝ[X]) ^ n)
    (fun j _ ↦ ⟨natDegree_transQWhitneyPoly hq α j, coeff_transQWhitneyPoly_self_ne_zero hq α j⟩)
    (natDegree_X_pow_le n)
  have heval := congrArg (evalRingHom (qBracket q x)) h0
  rw [map_sum] at heval
  simp only [coe_evalRingHom, eval_pow, eval_X] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [transQWhitneySecond, hkn, eval_transQWhitneyPoly_qBracket hq]

end Papers.arxiv_2609_22306
