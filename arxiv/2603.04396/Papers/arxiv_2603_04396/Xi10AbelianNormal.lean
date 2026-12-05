module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Abelian-normal decimal
   expansions", arXiv:2603.04396 (v2), https://arxiv.org/abs/2603.04396. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04396.Xi10Polynomials
public import Papers.arxiv_2603_04396.Xi10Averaging
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Abelian Normality of `Ξ₁₀` in Base `10`

Proof of the abelian-normality half of Theorem 1 in Section 2 of
John M. Campbell, *Abelian-normal decimal expansions* (`arXiv:2603.04396v2`,
`PureAbelianV446.tex`, lines 261–351), inside `namespace Papers.arxiv_2603_04396` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Four parity regimes for `wordMonomial (List.infSlice xi10Digits (2 * i + p) m)`
   (`\eqref{oddstartevenlength}`–`\eqref{evenstartoddlength}`)**:
   `wordMonomial_infSlice_xi10Digits_even_even`,
   `wordMonomial_infSlice_xi10Digits_even_odd`,
   `wordMonomial_infSlice_xi10Digits_odd_even`, and
   `wordMonomial_infSlice_xi10Digits_odd_odd`.
2. **Finite window-polynomial averages over `Fin s → Fin 100`**:
   `avg_windowPoly_even_even`, `avg_windowPoly_even_odd`, `avg_windowPoly_odd_even`, and
   `avg_windowPoly_odd_odd`, matching `polyQ ^ r`, `polyQ ^ r * polyP1`,
   `polyP2 * polyQ ^ r * polyP1`, and `polyP2 * polyQ ^ r` and hence `polyS ^ m`.
3. **Coefficientwise Cesàro convergence (`\eqref{allstartpositions}`)**:
   `tendsto_coeff_even_avg`, `tendsto_coeff_odd_avg`, and
   `tendsto_coeff_avg_wordMonomial_xi10Digits`.
4. **Abelian normality of `xi10Digits` and `xi10Const`**:
   `isAbelianNormal_xi10Digits` and `isAbelianNormalInBase_xi10Const`.
-/

public section

namespace Papers.arxiv_2603_04396

open List MvPolynomial

/-! ### 1. Word-Monomial Parity Factorizations -/

section ParityFactorizations

/-- Word monomial of an even-start, even-length slice `List.infSlice xi10Digits (2 * i) (2 * r)`
(`\eqref{oddstartevenlength}` in 1-based indexing). -/
theorem wordMonomial_infSlice_xi10Digits_even_even (i r : ℕ) :
    wordMonomial (List.infSlice xi10Digits (2 * i) (2 * r)) =
      ∏ t : Fin r,
        (MvPolynomial.X (phi1 (c100Digits (i + (t : ℕ)))) : MvPolynomial (Fin 10) ℝ) *
          MvPolynomial.X (phi2 (c100Digits (i + (t : ℕ)))) := by
  induction r with
  | zero =>
    simp [List.infSlice_zero_right]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, List.infSlice_add, wordMonomial_append, ih,
      Fin.prod_univ_castSucc]
    congr 1
    rw [show (2 : ℕ) = 1 + 1 by rfl, List.infSlice_add, List.infSlice_one, List.infSlice_one,
      wordMonomial_append, wordMonomial_singleton, wordMonomial_singleton,
      show 2 * i + 2 * r = 2 * (i + r) by omega,
      show 2 * (i + r) + 1 = 2 * (i + r) + 1 by rfl,
      xi10Digits_two_mul, xi10Digits_two_mul_add_one]
    rfl

/-- Word monomial of an even-start, odd-length slice
`List.infSlice xi10Digits (2 * i) (2 * r + 1)`. -/
theorem wordMonomial_infSlice_xi10Digits_even_odd (i r : ℕ) :
    wordMonomial (List.infSlice xi10Digits (2 * i) (2 * r + 1)) =
      (∏ t : Fin r,
        (MvPolynomial.X (phi1 (c100Digits (i + (t : ℕ)))) : MvPolynomial (Fin 10) ℝ) *
          MvPolynomial.X (phi2 (c100Digits (i + (t : ℕ))))) *
        MvPolynomial.X (phi1 (c100Digits (i + r))) := by
  rw [List.infSlice_add, wordMonomial_append, wordMonomial_infSlice_xi10Digits_even_even,
    List.infSlice_one, wordMonomial_singleton, show 2 * i + 2 * r = 2 * (i + r) by omega,
    xi10Digits_two_mul]

/-- Word monomial of an odd-start, positive-even-length slice
`List.infSlice xi10Digits (2 * i + 1) (2 * (r + 1))`. -/
theorem wordMonomial_infSlice_xi10Digits_odd_even (i r : ℕ) :
    wordMonomial (List.infSlice xi10Digits (2 * i + 1) (2 * (r + 1))) =
      (MvPolynomial.X (phi2 (c100Digits i)) : MvPolynomial (Fin 10) ℝ) *
        (∏ t : Fin r,
          (MvPolynomial.X (phi1 (c100Digits (i + 1 + (t : ℕ)))) : MvPolynomial (Fin 10) ℝ) *
            MvPolynomial.X (phi2 (c100Digits (i + 1 + (t : ℕ))))) *
        MvPolynomial.X (phi1 (c100Digits (i + r + 1))) := by
  rw [show 2 * (r + 1) = 1 + (2 * r + 1) by omega, List.infSlice_add, wordMonomial_append,
    List.infSlice_one, wordMonomial_singleton, xi10Digits_two_mul_add_one,
    show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
    wordMonomial_infSlice_xi10Digits_even_odd (i + 1) r,
    show i + 1 + r = i + r + 1 by omega, mul_assoc]

/-- Word monomial of an odd-start, odd-length slice
`List.infSlice xi10Digits (2 * i + 1) (2 * r + 1)` (`\eqref{evenstartoddlength}` in 1-based
indexing). -/
theorem wordMonomial_infSlice_xi10Digits_odd_odd (i r : ℕ) :
    wordMonomial (List.infSlice xi10Digits (2 * i + 1) (2 * r + 1)) =
      (MvPolynomial.X (phi2 (c100Digits i)) : MvPolynomial (Fin 10) ℝ) *
        ∏ t : Fin r,
          (MvPolynomial.X (phi1 (c100Digits (i + 1 + (t : ℕ)))) : MvPolynomial (Fin 10) ℝ) *
            MvPolynomial.X (phi2 (c100Digits (i + 1 + (t : ℕ)))) := by
  rw [show 2 * r + 1 = 1 + 2 * r by omega, List.infSlice_add, wordMonomial_append,
    List.infSlice_one, wordMonomial_singleton, xi10Digits_two_mul_add_one,
    show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
    wordMonomial_infSlice_xi10Digits_even_even (i + 1) r]

end ParityFactorizations

/-! ### 2. Window Polynomial Averages over `Fin s → Fin 100` -/

section WindowPolynomialAverages

private lemma prod_fin_add_one {M : Type*} [CommMonoid M] (r : ℕ)
    (a b : M) (f : Fin (r + 1) → M)
    (hf_lt : ∀ t : Fin r, f t.castSucc = a)
    (hf_last : f (Fin.last r) = b) :
    (∏ t : Fin (r + 1), f t) = a ^ r * b := by
  rw [Fin.prod_univ_castSucc, hf_last]
  congr 1
  calc
    ∏ t : Fin r, f t.castSucc = ∏ _t : Fin r, a := Finset.prod_congr rfl fun t _ ↦ hf_lt t
    _ = a ^ r := by simp

private lemma prod_fin_add_two {M : Type*} [CommMonoid M] (r : ℕ)
    (a b c : M) (f : Fin (r + 2) → M)
    (hf_zero : f 0 = a)
    (hf_mid : ∀ t : Fin r, f t.succ.castSucc = b)
    (hf_last : f (Fin.last (r + 1)) = c) :
    (∏ t : Fin (r + 2), f t) = a * b ^ r * c := by
  rw [Fin.prod_univ_succ, hf_zero, Fin.prod_univ_castSucc, Fin.succ_last, hf_last, mul_assoc]
  congr 1
  congr 1
  calc
    ∏ t : Fin r, f t.succ.castSucc = ∏ _t : Fin r, b :=
      Finset.prod_congr rfl fun t _ ↦ hf_mid t
    _ = b ^ r := by simp

private lemma prod_fin_succ_head {M : Type*} [CommMonoid M] (r : ℕ)
    (a b : M) (f : Fin (r + 1) → M)
    (hf_zero : f 0 = a)
    (hf_succ : ∀ t : Fin r, f t.succ = b) :
    (∏ t : Fin (r + 1), f t) = a * b ^ r := by
  rw [Fin.prod_univ_succ, hf_zero]
  congr 1
  calc
    ∏ t : Fin r, f t.succ = ∏ _t : Fin r, b := Finset.prod_congr rfl fun t _ ↦ hf_succ t
    _ = b ^ r := by simp

/-- Window polynomial average over `Fin r → Fin 100` for even-start, even-length slices
equals `polyQ ^ r`. -/
theorem avg_windowPoly_even_even (r : ℕ) :
    (1 / (100 : ℝ) ^ r) •
        ∑ u : Fin r → Fin 100,
          ∏ t : Fin r,
            (MvPolynomial.X (phi1 (u t)) : MvPolynomial (Fin 10) ℝ) *
              MvPolynomial.X (phi2 (u t)) =
      polyQ ^ r := by
  have hsum :
      (∑ u : Fin r → Fin 100,
          ∏ t : Fin r,
            (MvPolynomial.X (phi1 (u t)) : MvPolynomial (Fin 10) ℝ) *
              MvPolynomial.X (phi2 (u t))) =
        (∑ v : Fin 100,
          (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v)) ^ r := by
    rw [← Fintype.prod_sum (fun (_t : Fin r) (v : Fin 100) ↦
      (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v))]
    simp
  rw [hsum, polyQ_def, smul_pow, one_div_pow]

/-- Window polynomial average over `Fin (r + 1) → Fin 100` for even-start, odd-length slices
equals `polyQ ^ r * polyP1`. -/
theorem avg_windowPoly_even_odd (r : ℕ) :
    (1 / (100 : ℝ) ^ (r + 1)) •
        ∑ u : Fin (r + 1) → Fin 100,
          (∏ t : Fin r,
            (MvPolynomial.X (phi1 (u t.castSucc)) : MvPolynomial (Fin 10) ℝ) *
              MvPolynomial.X (phi2 (u t.castSucc))) *
            MvPolynomial.X (phi1 (u (Fin.last r))) =
      polyQ ^ r * polyP1 := by
  let g : Fin (r + 1) → Fin 100 → MvPolynomial (Fin 10) ℝ :=
    fun t v ↦
      if t.1 < r then
        (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v)
      else MvPolynomial.X (phi1 v)
  have hprod :
      ∀ u : Fin (r + 1) → Fin 100,
        ((∏ t : Fin r,
            (MvPolynomial.X (phi1 (u t.castSucc)) : MvPolynomial (Fin 10) ℝ) *
              MvPolynomial.X (phi2 (u t.castSucc))) *
          MvPolynomial.X (phi1 (u (Fin.last r)))) =
          ∏ t : Fin (r + 1), g t (u t) := by
    intro u
    rw [Fin.prod_univ_castSucc]
    have hlast : g (Fin.last r) (u (Fin.last r)) = MvPolynomial.X (phi1 (u (Fin.last r))) := by
      simp [g]
    rw [hlast]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [g, t.isLt]
  have hsum :
      (∑ u : Fin (r + 1) → Fin 100, ∏ t : Fin (r + 1), g t (u t)) =
        (∑ v : Fin 100,
            (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v)) ^ r *
          ∑ v : Fin 100, MvPolynomial.X (phi1 v) := by
    rw [← Fintype.prod_sum g]
    refine prod_fin_add_one r _ _ _ (fun t ↦ ?_) ?_
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [g, t.isLt]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [g]
  simp_rw [hprod]
  rw [hsum, polyQ_def, polyP1_def, smul_pow, smul_mul_smul_comm]
  congr 1
  rw [← pow_succ, one_div_pow]

/-- Window polynomial average over `Fin (r + 2) → Fin 100` for odd-start, even-length slices
equals `polyP2 * polyQ ^ r * polyP1`. -/
theorem avg_windowPoly_odd_even (r : ℕ) :
    (1 / (100 : ℝ) ^ (r + 2)) •
        ∑ u : Fin (r + 2) → Fin 100,
          (MvPolynomial.X (phi2 (u 0)) : MvPolynomial (Fin 10) ℝ) *
            (∏ t : Fin r,
              (MvPolynomial.X (phi1 (u t.succ.castSucc)) : MvPolynomial (Fin 10) ℝ) *
                MvPolynomial.X (phi2 (u t.succ.castSucc))) *
            MvPolynomial.X (phi1 (u (Fin.last (r + 1)))) =
      polyP2 * polyQ ^ r * polyP1 := by
  let g : Fin (r + 2) → Fin 100 → MvPolynomial (Fin 10) ℝ :=
    fun t v ↦
      if t.1 = 0 then MvPolynomial.X (phi2 v)
      else if t.1 = r + 1 then MvPolynomial.X (phi1 v)
      else (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v)
  have hg_mid :
      ∀ t : Fin r, ∀ v : Fin 100,
        g t.succ.castSucc v =
          (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v) := by
    intro t v
    have ht0 : (t.succ.castSucc : Fin (r + 2)).1 ≠ 0 := by simp
    have htlast : (t.succ.castSucc : Fin (r + 2)).1 ≠ r + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    simp only [g]
    rw [ite_eq_right_iff.mpr (fun h ↦ (ht0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (htlast h).elim)]
  have hprod :
      ∀ u : Fin (r + 2) → Fin 100,
        (MvPolynomial.X (phi2 (u 0)) : MvPolynomial (Fin 10) ℝ) *
            (∏ t : Fin r,
              (MvPolynomial.X (phi1 (u t.succ.castSucc)) : MvPolynomial (Fin 10) ℝ) *
                MvPolynomial.X (phi2 (u t.succ.castSucc))) *
            MvPolynomial.X (phi1 (u (Fin.last (r + 1)))) =
          ∏ t : Fin (r + 2), g t (u t) := by
    intro u
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, Fin.succ_last, mul_assoc]
    have h0 : g 0 (u 0) = MvPolynomial.X (phi2 (u 0)) := by simp [g]
    have hlast :
        g (Fin.last (r + 1)) (u (Fin.last (r + 1))) =
          MvPolynomial.X (phi1 (u (Fin.last (r + 1)))) := by
      simp [g]
    rw [h0, hlast]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    exact (hg_mid t (u t.succ.castSucc)).symm
  have hsum :
      (∑ u : Fin (r + 2) → Fin 100, ∏ t : Fin (r + 2), g t (u t)) =
        (∑ v : Fin 100, MvPolynomial.X (phi2 v)) *
          (∑ v : Fin 100,
            (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v)) ^ r *
          ∑ v : Fin 100, MvPolynomial.X (phi1 v) := by
    rw [← Fintype.prod_sum g]
    refine prod_fin_add_two r _ _ _ _ ?_ (fun t ↦ ?_) ?_
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [g]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact hg_mid t v
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [g]
  simp_rw [hprod]
  rw [hsum, polyP2_def, polyQ_def, polyP1_def, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  rw [← pow_succ', ← pow_succ, one_div_pow]

/-- Window polynomial average over `Fin (r + 1) → Fin 100` for odd-start, odd-length slices
equals `polyP2 * polyQ ^ r`. -/
theorem avg_windowPoly_odd_odd (r : ℕ) :
    (1 / (100 : ℝ) ^ (r + 1)) •
        ∑ u : Fin (r + 1) → Fin 100,
          (MvPolynomial.X (phi2 (u 0)) : MvPolynomial (Fin 10) ℝ) *
            ∏ t : Fin r,
              (MvPolynomial.X (phi1 (u t.succ)) : MvPolynomial (Fin 10) ℝ) *
                MvPolynomial.X (phi2 (u t.succ)) =
      polyP2 * polyQ ^ r := by
  let g : Fin (r + 1) → Fin 100 → MvPolynomial (Fin 10) ℝ :=
    fun t v ↦
      if t.1 = 0 then MvPolynomial.X (phi2 v)
      else (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v)
  have hprod :
      ∀ u : Fin (r + 1) → Fin 100,
        (MvPolynomial.X (phi2 (u 0)) : MvPolynomial (Fin 10) ℝ) *
            (∏ t : Fin r,
              (MvPolynomial.X (phi1 (u t.succ)) : MvPolynomial (Fin 10) ℝ) *
                MvPolynomial.X (phi2 (u t.succ))) =
          ∏ t : Fin (r + 1), g t (u t) := by
    intro u
    rw [Fin.prod_univ_succ]
    have h0 : g 0 (u 0) = MvPolynomial.X (phi2 (u 0)) := by simp [g]
    rw [h0]
    congr 1
  have hsum :
      (∑ u : Fin (r + 1) → Fin 100, ∏ t : Fin (r + 1), g t (u t)) =
        (∑ v : Fin 100, MvPolynomial.X (phi2 v)) *
          (∑ v : Fin 100,
            (MvPolynomial.X (phi1 v) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 v)) ^ r := by
    rw [← Fintype.prod_sum g]
    refine prod_fin_succ_head r _ _ _ ?_ (fun t ↦ ?_)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [g]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [g]
  simp_rw [hprod]
  rw [hsum, polyP2_def, polyQ_def, smul_pow, smul_mul_smul_comm]
  congr 1
  rw [← pow_succ', one_div_pow]

end WindowPolynomialAverages

/-! ### 3. Coefficientwise Cesàro Convergence (`\eqref{allstartpositions}`) -/

section CoefficientLimits

private lemma tendsto_coeff_of_windowPoly
    (s : ℕ) (hs : 1 ≤ s) (p m : ℕ)
    (W : (Fin s → Fin 100) → MvPolynomial (Fin 10) ℝ)
    (hmatch : ∀ i : ℕ,
      W (fun t : Fin s ↦ c100Digits (i + (t : ℕ))) =
        wordMonomial (List.infSlice xi10Digits (2 * i + p) m))
    (havg : (1 / (100 : ℝ) ^ s) • ∑ u : Fin s → Fin 100, W u = polyS ^ m)
    (k : Fin 10 →₀ ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) *
          ∑ i ∈ Finset.range N,
            (wordMonomial (List.infSlice xi10Digits (2 * i + p) m)).coeff k)
      Filter.atTop (nhds ((polyS ^ m).coeff k)) := by
  have hlim := tendsto_c100Digits_window_avg s hs fun u ↦ (W u).coeff k
  have htarget :
      (1 / (100 : ℝ) ^ s) * ∑ u : Fin s → Fin 100, (W u).coeff k = (polyS ^ m).coeff k := by
    rw [← MvPolynomial.coeff_sum, ← smul_eq_mul, ← MvPolynomial.coeff_smul, havg]
  rw [htarget] at hlim
  refine hlim.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hmatch i]

/-- Coefficientwise Cesàro limit over even starting positions `2 * i` for every `m ≥ 1`
(`\eqref{oddstartevenlength}` and its odd-length companion). -/
theorem tendsto_coeff_even_avg (m : ℕ) (hm : 1 ≤ m) (k : Fin 10 →₀ ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) *
          ∑ i ∈ Finset.range N,
            (wordMonomial (List.infSlice xi10Digits (2 * i) m)).coeff k)
      Filter.atTop (nhds ((polyS ^ m).coeff k)) := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr : 1 ≤ r := by omega
    rw [show r + r = 2 * r by omega]
    let W : (Fin r → Fin 100) → MvPolynomial (Fin 10) ℝ :=
      fun u ↦ ∏ t : Fin r,
        (MvPolynomial.X (phi1 (u t)) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 (u t))
    refine tendsto_coeff_of_windowPoly r hr 0 (2 * r) W (fun i ↦ ?_) ?_ k
    · dsimp only [W]
      exact (wordMonomial_infSlice_xi10Digits_even_even i r).symm
    · rw [avg_windowPoly_even_even r, polyQ_eq_polyS_sq, ← pow_mul]
  · let W : (Fin (r + 1) → Fin 100) → MvPolynomial (Fin 10) ℝ :=
      fun u ↦
        (∏ t : Fin r,
          (MvPolynomial.X (phi1 (u t.castSucc)) : MvPolynomial (Fin 10) ℝ) *
            MvPolynomial.X (phi2 (u t.castSucc))) *
          MvPolynomial.X (phi1 (u (Fin.last r)))
    refine tendsto_coeff_of_windowPoly (r + 1) (by omega) 0 (2 * r + 1) W (fun i ↦ ?_) ?_ k
    · dsimp only [W]
      simp only [Fin.val_castSucc, Fin.val_last]
      exact (wordMonomial_infSlice_xi10Digits_even_odd i r).symm
    · rw [avg_windowPoly_even_odd r, polyQ_eq_polyS_sq, polyP1_eq_polyS, ← pow_mul, ← pow_succ]

/-- Coefficientwise Cesàro limit over odd starting positions `2 * i + 1` for every `m ≥ 1`
(`\eqref{evenstartoddlength}` and its even-length companion). -/
theorem tendsto_coeff_odd_avg (m : ℕ) (hm : 1 ≤ m) (k : Fin 10 →₀ ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) *
          ∑ i ∈ Finset.range N,
            (wordMonomial (List.infSlice xi10Digits (2 * i + 1) m)).coeff k)
      Filter.atTop (nhds ((polyS ^ m).coeff k)) := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases r with _ | r
    · omega
    rw [show r + 1 + (r + 1) = 2 * (r + 1) by omega]
    let W : (Fin (r + 2) → Fin 100) → MvPolynomial (Fin 10) ℝ :=
      fun u ↦
        (MvPolynomial.X (phi2 (u 0)) : MvPolynomial (Fin 10) ℝ) *
          (∏ t : Fin r,
            (MvPolynomial.X (phi1 (u t.succ.castSucc)) : MvPolynomial (Fin 10) ℝ) *
              MvPolynomial.X (phi2 (u t.succ.castSucc))) *
          MvPolynomial.X (phi1 (u (Fin.last (r + 1))))
    refine tendsto_coeff_of_windowPoly (r + 2) (by omega) 1 (2 * (r + 1)) W (fun i ↦ ?_) ?_ k
    · rw [wordMonomial_infSlice_xi10Digits_odd_even i r]
      dsimp only [W]
      simp only [Fin.val_zero, add_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
        show ∀ t : Fin r, i + (t.1 + 1) = i + 1 + t.1 by intro t; omega,
        show i + (r + 1) = i + r + 1 by omega]
    · rw [avg_windowPoly_odd_even r, polyP2_eq_polyS, polyQ_eq_polyS_sq, polyP1_eq_polyS,
        ← pow_mul]
      ring
  · let W : (Fin (r + 1) → Fin 100) → MvPolynomial (Fin 10) ℝ :=
      fun u ↦
        (MvPolynomial.X (phi2 (u 0)) : MvPolynomial (Fin 10) ℝ) *
          ∏ t : Fin r,
            (MvPolynomial.X (phi1 (u t.succ)) : MvPolynomial (Fin 10) ℝ) *
              MvPolynomial.X (phi2 (u t.succ))
    refine tendsto_coeff_of_windowPoly (r + 1) (by omega) 1 (2 * r + 1) W (fun i ↦ ?_) ?_ k
    · rw [wordMonomial_infSlice_xi10Digits_odd_odd i r]
      dsimp only [W]
      simp only [Fin.val_zero, add_zero, Fin.val_succ,
        show ∀ t : Fin r, i + (t.1 + 1) = i + 1 + t.1 by intro t; omega]
    · rw [avg_windowPoly_odd_odd r, polyP2_eq_polyS, polyQ_eq_polyS_sq, ← pow_mul, ← pow_succ']

/-- Full-horizon coefficientwise Cesàro limit (`\eqref{allstartpositions}`): for every `m ≥ 1`
and exponent `k : Fin 10 →₀ ℕ`, the `[z^k]`-coefficient of
`(1 / n) • ∑ j ∈ range (n + 1 - m), M(x_j ⋯ x_{j+m-1}; z)` converges to `[z^k] S(z)^m`. -/
theorem tendsto_coeff_avg_wordMonomial_xi10Digits (m : ℕ) (hm : 1 ≤ m) (k : Fin 10 →₀ ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((1 / (n : ℝ)) •
          ∑ j ∈ Finset.range (n + 1 - m),
            wordMonomial (List.infSlice xi10Digits j m)).coeff k)
      Filter.atTop (nhds ((polyS ^ m).coeff k)) := by
  have hcomb :=
    tendsto_sum_range_sub_of_evenOdd m
      (f := fun j : ℕ ↦ (wordMonomial (List.infSlice xi10Digits j m)).coeff k)
      (tendsto_coeff_even_avg m hm k) (tendsto_coeff_odd_avg m hm k)
  rw [show (1 / 2 : ℝ) * (polyS ^ m).coeff k + (1 / 2 : ℝ) * (polyS ^ m).coeff k =
      (polyS ^ m).coeff k by ring] at hcomb
  refine hcomb.congr fun n ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]

end CoefficientLimits

/-! ### 4. Abelian Normality of `xi10Digits` and `xi10Const` -/

section AbelianNormalityTheorem

/-- Normalized abelian block-count limit for `xi10Digits`: for every nonempty decimal block `E`,
`(1 / |[E]_~|) * (abelianWordCount E (infPrefix xi10Digits n) / n)` tends to `1 / 10 ^ E.length`. -/
theorem isAbelianNormal_xi10Digits : IsAbelianNormal xi10Digits := by
  intro E hE
  have hlen : 1 ≤ E.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hE)
  have hcoeff := tendsto_coeff_avg_wordMonomial_xi10Digits E.length hlen E.abelianVector
  rw [coeff_polyS_pow_eq_pureWeight E] at hcoeff
  have hdiv :
      Filter.Tendsto
        (fun n : ℕ ↦ (abelianWordCount E (List.infPrefix xi10Digits n) : ℝ) / (n : ℝ))
        Filter.atTop (nhds ((pureWeight E : ℝ) / (10 : ℝ) ^ E.length)) := by
    refine hcoeff.congr fun n ↦ ?_
    exact coeff_avg_wordMonomial_eq_abelianWordCount_div hlen xi10Digits n
  have hmul := (tendsto_const_nhds (x := 1 / (pureWeight E : ℝ))).mul hdiv
  have hw_ne : (pureWeight E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pureWeight_pos E).ne'
  have hlim_eq :
      (1 / (pureWeight E : ℝ)) * ((pureWeight E : ℝ) / (10 : ℝ) ^ E.length) =
        1 / (10 : ℝ) ^ E.length := by
    field_simp
  rwa [hlim_eq] at hmul

/-- `Ξ₁₀` is abelian-normal in base `10` (abelian-normality half of Theorem 1). -/
theorem isAbelianNormalInBase_xi10Const : IsAbelianNormalInBase 10 xi10Const := by
  rw [isAbelianNormalInBase_iff_isAbelianNormal]
  refine ⟨by decide, xi10Const_pos, ?_⟩
  rw [digits_fract_xi10Const]
  exact isAbelianNormal_xi10Digits

end AbelianNormalityTheorem

end Papers.arxiv_2603_04396
