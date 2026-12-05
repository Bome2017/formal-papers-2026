module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07822.BivariateCalculus

import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Main Generating Function for Reciprocal Binomial Coefficients

Formalization of Section 3.1 of Dmitry Kruchinin and Vladimir Kruchinin, *"A Family of Generating
Functions for Reciprocal Binomial Coefficients and Its Applications"* (`arXiv:2602.07822`,
`ReciprecalBinomial_26_AAM_v3_engl.tex`), covering:
1. Prudnikov's alternating binomial sum `\eqref{LidenPrudnik}`;
2. The auxiliary bivariate series $F_{\mathrm{aux}}(x, y) = \sum_{n \ge 0, k \ge 1} \frac{k}{n + k}
   x^n y^k$ and its rational-logarithmic closed form;
3. The main theorem `\eqref{Lgf77}` identifying the closed-form rational-logarithmic generating
   series $A(x, y)$ via composition with the signed Pascal Riordan array;
4. Explicit formal counterexamples to the source Riordan sign and argument-order typos in
   lines 183 and 285.

## Main declarations

- **Prudnikov identity & auxiliary series (Section 3.1)**:
  `Papers.arxiv_2602_07822.prudnikov_identity`, `recipBinom_add_zero`,
  `Papers.arxiv_2602_07822.auxF`, `auxF_def`, `bivCoeff_auxF`, `auxF_subst_zero_X`,
  `auxF_denom_mul_eq`.
- **Main theorem (Section 3.1, `\eqref{Lgf77}`)**:
  `Papers.arxiv_2602_07822.signedPascalRiordan`, `entry_signedPascalRiordan`,
  `Papers.arxiv_2602_07822.negInvPascalRiordan`, `entry_negInvPascalRiordan`,
  `Papers.arxiv_2602_07822.genFunA`, `genFunA_def`, `genFunA_eq_riordan_comp`,
  `bivCoeff_genFunA`.
- **Compiled-source discrepancy disproofs**:
  `erratum_negInvPascal_entry_zero_zero`, `erratum_printed_riordan_comp_ne`,
  `erratum_printed_riordan_comp_swapped_ne`.

## Source correspondence

Corresponds to `ReciprecalBinomial_26_AAM_v3_engl.tex`,
Section 3.1:
- `\eqref{LidenPrudnik}`: `prudnikov_identity`;
- Auxiliary $F(x, y)$ (lines 187, 268, 276): `auxF`, `auxF_denom_mul_eq`, `auxF_subst_zero_X`;
- Main Theorem `\eqref{Lgf77}`: `genFunA`, `genFunA_eq_riordan_comp`, `bivCoeff_genFunA`.
(Analytic integral evaluation of $F(x, y)$ on $|x| < 1, |y| < 1$ from lines 191--270 is
formalized in `Papers.arxiv_2602_07822.AnalyticConvergence`.)

## Formalization Notes

- Lines 183 and 285: the printed Riordan array `(1/(y - 1), y/(y - 1))` and printed composition
  `(1/(xy - 1)) * (1 + F_aux(x, xy/(xy - 1)))` differ in sign and argument order from the signed
  Pascal composition `(1/(1 - xy)) * (1 + F_aux(-xy/(1 - xy), x))`; disproved by
  `erratum_negInvPascal_entry_zero_zero`, `erratum_printed_riordan_comp_ne`, and
  `erratum_printed_riordan_comp_swapped_ne`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Prudnikov Identity and Auxiliary Bivariate Series -/

section PrudnikovAndAuxF

/-- **Prudnikov identity** (`\eqref{LidenPrudnik}`): for all $n \in \mathbb{N}$ and $m \ge 1$,
$\sum_{k=0}^n (-1)^k \binom{n}{k} \frac{m}{m + k} = \binom{n + m}{n}^{-1}$. -/
theorem prudnikov_identity (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (m : ℚ) / (m + k : ℚ) =
      recipBinom (n + m) n := by
  induction n generalizing m with
  | zero =>
    simp [recipBinom_def, show (m : ℚ) ≠ 0 by positivity]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hbase : (-1 : ℚ) ^ 0 * ((n + 1).choose 0 : ℚ) * (m : ℚ) / (m + (0 : ℕ) : ℚ) = 1 := by
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      simp [hm0]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) * (m : ℚ) /
            (m + (k + 1 : ℕ) : ℚ)) =
          (∑ k ∈ Finset.range n,
            (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) * (m : ℚ) /
              (m + (k + 1 : ℕ) : ℚ)) -
            ((m : ℚ) / (m + 1 : ℚ)) *
              ∑ k ∈ Finset.range (n + 1),
                (-1 : ℚ) ^ k * (n.choose k : ℚ) * (m + 1 : ℕ) /
                  ((m + 1 : ℕ) + k : ℕ) := by
      have hch : ∀ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) * (m : ℚ) /
            (m + (k + 1 : ℕ) : ℚ) =
            (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) * (m : ℚ) /
              (m + (k + 1 : ℕ) : ℚ) -
              ((m : ℚ) / (m + 1 : ℚ)) *
                ((-1 : ℚ) ^ k * (n.choose k : ℚ) * (m + 1 : ℕ) /
                  ((m + 1 : ℕ) + k : ℕ)) := by
        intro k _
        have hpc : ((n + 1).choose (k + 1) : ℚ) = (n.choose k : ℚ) + (n.choose (k + 1) : ℚ) := by
          exact_mod_cast Nat.choose_succ_succ n k
        have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
        have hmk : (m : ℚ) + (k : ℚ) + 1 ≠ 0 := by positivity
        rw [hpc, pow_succ (-1 : ℚ) k]
        push_cast
        field_simp [hm1, hmk]
        ring
      rw [Finset.sum_congr rfl hch, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
        zero_div, add_zero]
    have hfirst :
        (∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) * (m : ℚ) /
            (m + (k + 1 : ℕ) : ℚ)) + 1 =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ k * (n.choose k : ℚ) * (m : ℚ) / (m + k : ℚ) := by
      rw [Finset.sum_range_succ']
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      simp [hm0]
    rw [hbase, hsplit]
    have ih1 := ih hm
    have ih2 := ih (by omega : 1 ≤ m + 1)
    have hmain : (∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) * (m : ℚ) / (m + (k + 1 : ℕ) : ℚ)) -
        ((m : ℚ) / (m + 1 : ℚ)) *
          (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (m + 1 : ℕ) /
            ((m + 1 : ℕ) + k : ℕ)) + 1 =
        (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (m : ℚ) / (m + k : ℚ)) -
          ((m : ℚ) / (m + 1 : ℚ)) * recipBinom (n + (m + 1)) n := by
      rw [← hfirst, ← ih2]
      push_cast
      ring
    rw [hmain, ih1]
    rw [recipBinom_eq_factorial_div (Nat.le_add_right n m),
      recipBinom_eq_factorial_div (Nat.le_add_right n (m + 1)),
      recipBinom_eq_factorial_div (Nat.le_add_right (n + 1) m)]
    have hsub1 : n + m - n = m := Nat.add_sub_cancel_left n m
    have hsub2 : n + (m + 1) - n = m + 1 := Nat.add_sub_cancel_left n (m + 1)
    have hsub3 : n + 1 + m - (n + 1) = m := Nat.add_sub_cancel_left (n + 1) m
    rw [hsub1, hsub2, hsub3, show n + (m + 1) = (n + m) + 1 by omega,
      show n + 1 + m = (n + m) + 1 by omega, Nat.factorial_succ (n + m), Nat.factorial_succ n,
      Nat.factorial_succ m]
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfnm : ((n + m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hnm1 : (n : ℚ) + (m : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hfn, hfm, hfnm, hm1, hnm1]
    ring

/-- Boundary remark for `\eqref{LidenPrudnik}` at $m = 0$: $\binom{n + 0}{n}^{-1} = 1$. -/
theorem recipBinom_add_zero (n : ℕ) : recipBinom (n + 0) n = 1 :=
  recipBinom_self n

/-- Auxiliary bivariate formal series $F_{\mathrm{aux}}(x, y) = \sum_{n \ge 0} \sum_{k \ge 1}
\frac{k}{n + k} x^n y^k$. -/
noncomputable def auxF : MvPowerSeries (Fin 2) ℚ :=
  mkBiv fun n k ↦ if k = 0 then 0 else (k : ℚ) / (n + k : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.auxF`. -/
theorem auxF_def :
    auxF = mkBiv fun n k ↦ if k = 0 then 0 else (k : ℚ) / (n + k : ℚ) := by rfl

@[simp, grind =]
theorem bivCoeff_auxF (n k : ℕ) :
    bivCoeff n k auxF = if k = 0 then 0 else (k : ℚ) / (n + k : ℚ) := by
  rw [auxF_def, bivCoeff_mkBiv]

/-- Specialization $F_{\mathrm{aux}}(0, y) = \frac{y}{1 - y} = \sum_{k \ge 1} y^k$. -/
theorem auxF_subst_zero_X :
    auxF.subst ![(0 : PowerSeries ℚ), PowerSeries.X] =
      PowerSeries.X * PowerSeries.mk (1 : ℕ → ℚ) := by
  have hs : MvPowerSeries.HasSubst (σ := Fin 2) ![(0 : PowerSeries ℚ), PowerSeries.X] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s
      · simp
      · exact PowerSeries.constantCoeff_X
  ext k
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst hs]
  have hterm (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff d auxF •
        MvPowerSeries.coeff (Finsupp.single () k)
          (d.prod fun s r ↦ (![(0 : PowerSeries ℚ), PowerSeries.X] s) ^ r) =
        if d = bivIdx 0 k ∧ k ≠ 0 then 1 else 0 := by
    have hprod : (d.prod fun s r ↦ (![(0 : PowerSeries ℚ), PowerSeries.X] s) ^ r) =
        if d 0 = 0 then PowerSeries.X ^ d 1 else 0 := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h0 : d 0 = 0
      · simp [h0]
      · simp [h0, zero_pow h0]
    rw [hprod]
    by_cases h0 : d 0 = 0
    · rw [ite_eq_left h0]
      change MvPowerSeries.coeff d auxF • PowerSeries.coeff k (PowerSeries.X ^ d 1) = _
      rw [PowerSeries.coeff_X_pow]
      by_cases hk : k = d 1
      · subst hk
        by_cases hk0 : d 1 = 0
        · rw [eq_bivIdx d, h0, hk0, ← bivCoeff_def, bivCoeff_auxF]
          simp
        · have hd : d = bivIdx 0 (d 1) := bivIdx_eq_iff.mpr ⟨h0, rfl⟩
          rw [ite_eq_left rfl, smul_eq_mul, mul_one, ite_eq_left ⟨hd, hk0⟩, eq_bivIdx d, h0,
            ← bivCoeff_def, bivCoeff_auxF, ite_eq_right hk0]
          have hne : (d 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
          simp [hne]
      · have hne : ¬ (d = bivIdx 0 k ∧ k ≠ 0) := fun h ↦
          hk (by simpa [bivIdx_apply_one] using (bivIdx_eq_iff.mp h.1).2.symm)
        rw [ite_eq_right hk, smul_zero, ite_eq_right hne]
    · have hne : ¬ (d = bivIdx 0 k ∧ k ≠ 0) := fun h ↦
        h0 (by simpa [bivIdx_apply_zero] using (bivIdx_eq_iff.mp h.1).1)
      rw [ite_eq_right h0, map_zero, smul_zero, ite_eq_right hne]
  simp_rw [hterm]
  cases k with
  | zero =>
    rw [finsum_eq_zero_of_forall_eq_zero (fun _ ↦ ite_eq_right (by simp))]
    change (0 : ℚ) = PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.mk (1 : ℕ → ℚ))
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ m =>
    rw [finsum_eq_single _ (bivIdx 0 (m + 1))]
    · rw [ite_eq_left ⟨rfl, Nat.succ_ne_zero m⟩]
      change _ = PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.mk (1 : ℕ → ℚ))
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, Pi.one_apply]
    · intro d hd
      rw [ite_eq_right (fun h ↦ hd h.1)]

private noncomputable def auxB : MvPowerSeries (Fin 2) ℚ :=
  mkBiv fun n k ↦ if n = 0 ∨ k = 0 then 0 else ((n + k - 1 : ℕ) : ℚ)⁻¹

private lemma bivCoeff_auxB (n k : ℕ) :
    bivCoeff n k auxB = if n = 0 ∨ k = 0 then 0 else ((n + k - 1 : ℕ) : ℚ)⁻¹ :=
  bivCoeff_mkBiv _ n k

private lemma auxF_sub_mul_eq :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) * auxF +
        MvPowerSeries.X 1 ^ 2 * (PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (1 : Fin 2) =
      auxB := by
  refine bivExt fun n k ↦ ?_
  rw [bivCoeff_add, sub_mul, bivCoeff_sub, bivCoeff_auxB]
  have hterm2 :
      bivCoeff n k (MvPowerSeries.X 1 ^ 2 *
          (PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (1 : Fin 2)) =
        if n = 0 ∧ 2 ≤ k then 1 else 0 := by
    cases k with
    | zero =>
      rw [pow_two, mul_assoc, bivCoeff_zero_X_one_mul, ite_eq_right (by omega)]
    | succ k' =>
      cases k' with
      | zero =>
        rw [pow_two, mul_assoc, bivCoeff_X_one_mul, bivCoeff_zero_X_one_mul,
          ite_eq_right (by omega)]
      | succ r =>
        rw [pow_two, mul_assoc, bivCoeff_X_one_mul, bivCoeff_X_one_mul,
          bivCoeff_toMvPowerSeries_one]
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn]
  rw [hterm2]
  cases n with
  | zero =>
    rw [bivCoeff_zero_X_zero_mul, zero_sub]
    cases k with
    | zero =>
      rw [bivCoeff_zero_X_one_mul]
      simp
    | succ r =>
      rw [bivCoeff_X_one_mul, bivCoeff_auxF]
      cases r with
      | zero => simp
      | succ s =>
        have hs : (s : ℚ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, true_and, true_or, ↓reduceIte]
        push_cast
        field_simp [hs]
        ring
  | succ n' =>
    rw [bivCoeff_X_zero_mul, bivCoeff_auxF]
    cases k with
    | zero =>
      rw [bivCoeff_zero_X_one_mul]
      simp
    | succ k' =>
      rw [bivCoeff_X_one_mul, bivCoeff_auxF, ite_eq_right (Nat.succ_ne_zero k'),
        ite_eq_right (by omega : ¬ (n' + 1 = 0 ∧ 2 ≤ k' + 1)), add_zero,
        ite_eq_right (by omega : ¬ (n' + 1 = 0 ∨ k' + 1 = 0))]
      cases k' with
      | zero =>
        have hn1 : (n' : ℚ) + 1 ≠ 0 := by positivity
        simp only [↓reduceIte, sub_zero, add_tsub_cancel_right]
        push_cast
        field_simp [hn1]
      | succ s =>
        have hnk : (n' : ℚ) + (s : ℚ) + 2 ≠ 0 := by positivity
        rw [ite_eq_right (Nat.succ_ne_zero s), show n' + 1 + (s + 1 + 1) - 1 = n' + s + 2 by omega]
        push_cast
        field_simp [hnk]
        ring

private lemma auxB_mul_eq :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) * auxB =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (MvPowerSeries.formalLog (1 - MvPowerSeries.X 1) -
          MvPowerSeries.formalLog (1 - MvPowerSeries.X 0)) := by
  refine bivExt fun n k ↦ ?_
  rw [sub_mul, bivCoeff_sub, mul_assoc (MvPowerSeries.X 0) (MvPowerSeries.X 1)]
  cases n with
  | zero =>
    rw [bivCoeff_zero_X_zero_mul, bivCoeff_zero_X_zero_mul]
    cases k with
    | zero => rw [bivCoeff_zero_X_one_mul, sub_zero]
    | succ r => rw [bivCoeff_X_one_mul, bivCoeff_auxB, ite_eq_left (Or.inl rfl), sub_zero]
  | succ n' =>
    rw [bivCoeff_X_zero_mul, bivCoeff_X_zero_mul]
    cases k with
    | zero =>
      rw [bivCoeff_zero_X_one_mul, bivCoeff_zero_X_one_mul, bivCoeff_auxB,
        ite_eq_left (Or.inr rfl), sub_zero]
    | succ k' =>
      rw [bivCoeff_X_one_mul, bivCoeff_X_one_mul, bivCoeff_auxB, bivCoeff_auxB, bivCoeff_sub,
        bivCoeff_formalLog_one_sub_X_one, bivCoeff_formalLog_one_sub_X_zero]
      rcases n' with _ | a <;> rcases k' with _ | b
      · simp
      · simp [Nat.cast_add_one]
      · simp [Nat.cast_add_one]
      · simp [show a + 1 + (b + 1 + 1) - 1 = a + b + 2 by omega,
          show a + 1 + 1 + (b + 1) - 1 = a + b + 2 by omega]

/-- Cleared-denominator closed-form identity for $F_{\mathrm{aux}}$:
$(x - y)^2 (1 - y) F_{\mathrm{aux}}(x, y) = x y (1 - y) (\log(1 - y) - \log(1 - x)) -
y^2 (x - y)$. -/
theorem auxF_denom_mul_eq :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2 * (1 - MvPowerSeries.X 1) * auxF =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (1 - MvPowerSeries.X 1) *
          (MvPowerSeries.formalLog (1 - MvPowerSeries.X 1) -
            MvPowerSeries.formalLog (1 - MvPowerSeries.X 0)) -
        MvPowerSeries.X 1 ^ 2 * (MvPowerSeries.X 0 - MvPowerSeries.X 1) := by
  have hgeom : (1 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) *
      (PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (1 : Fin 2) = 1 := by
    rw [← map_one (PowerSeries.toMvPowerSeries (1 : Fin 2) : PowerSeries ℚ →ₐ[ℚ] _)]
    have h := congrArg (PowerSeries.toMvPowerSeries (1 : Fin 2) : PowerSeries ℚ →ₐ[ℚ] _)
      (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
    simpa [map_mul, map_sub, map_one, mul_comm] using h
  have hmul := congrArg
    ((MvPowerSeries.X 0 - MvPowerSeries.X 1) * (1 - MvPowerSeries.X 1) * ·) auxF_sub_mul_eq
  rw [mul_add, ← mul_assoc _ _ auxF, mul_comm (MvPowerSeries.X 0 - MvPowerSeries.X 1)
    (1 - MvPowerSeries.X 1), mul_assoc (1 - MvPowerSeries.X 1), ← sq,
    mul_comm (1 - MvPowerSeries.X 1) ((MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2)] at hmul
  have hmid : (1 - MvPowerSeries.X 1) * (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
      (MvPowerSeries.X 1 ^ 2 * (PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (1 : Fin 2)) =
      MvPowerSeries.X 1 ^ 2 * (MvPowerSeries.X 0 - MvPowerSeries.X 1) := by
    calc
      (1 - MvPowerSeries.X 1) * (MvPowerSeries.X 0 - MvPowerSeries.X 1) *
          (MvPowerSeries.X 1 ^ 2 * (PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (1 : Fin 2))
        = (MvPowerSeries.X 1 ^ 2 * (MvPowerSeries.X 0 - MvPowerSeries.X 1)) *
            ((1 - MvPowerSeries.X 1) *
              (PowerSeries.mk (1 : ℕ → ℚ)).toMvPowerSeries (1 : Fin 2)) := by ring
      _ = MvPowerSeries.X 1 ^ 2 * (MvPowerSeries.X 0 - MvPowerSeries.X 1) := by
          rw [hgeom, mul_one]
  rw [hmid] at hmul
  have hrhs : (1 - MvPowerSeries.X 1) * (MvPowerSeries.X 0 - MvPowerSeries.X 1) * auxB =
      (1 - MvPowerSeries.X 1) * ((MvPowerSeries.X 0 - MvPowerSeries.X 1) * auxB) := by ring
  rw [hrhs, auxB_mul_eq] at hmul
  linear_combination hmul

end PrudnikovAndAuxF

/-! ### Main Generating Function `genFunA` and Main Theorem (`\eqref{Lgf77}`) -/

section MainTheorem

/-- The main bivariate generating function `\eqref{Lgf77}` in `MvPowerSeries (Fin 2) ℚ`:
$A(x, y) = -\frac{y \log((1 - x)(1 - xy))}{(-xy + y + 1)^2} + \frac{x y^2}{(1 - xy)(-xy + y + 1)} +
\frac{1}{1 - x}$. -/
noncomputable def genFunA : MvPowerSeries (Fin 2) ℚ :=
  -(MvPowerSeries.X 1 *
      MvPowerSeries.formalLog
        ((1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
      Ring.inverse ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
    (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
      Ring.inverse
        ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
          (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
    Ring.inverse (1 - MvPowerSeries.X 0)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA`. -/
theorem genFunA_def :
    genFunA =
      -(MvPowerSeries.X 1 *
          MvPowerSeries.formalLog
            ((1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
          Ring.inverse ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
        (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
          Ring.inverse
            ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
        Ring.inverse (1 - MvPowerSeries.X 0) := by rfl

private lemma genFunA_cleared_ring_step {R : Type*} [CommRing R]
    (x y inv1 inv2 inv3sq inv23 Fsub L A : R)
    (hd1 : (1 - x) * inv1 = 1) (hd2 : (1 - x * y) * inv2 = 1)
    (hd3sq : (1 + y - x * y) ^ 2 * inv3sq = 1)
    (hd23 : ((1 - x * y) * (1 + y - x * y)) * inv23 = 1)
    (hsub : (-x * (1 + y - x * y) * inv2) ^ 2 * (1 - x) * Fsub =
      (-(x * y) * inv2) * x * (1 - x) * L - x ^ 2 * (-x * (1 + y - x * y) * inv2))
    (hA : A = -(y * L) * inv3sq + (x * y ^ 2) * inv23 + inv1) :
    x ^ 2 * (1 - x) * ((1 + y - x * y) ^ 2 * (1 - x * y) * (inv2 * (1 + Fsub))) =
      x ^ 2 * (1 - x) * ((1 + y - x * y) ^ 2 * (1 - x * y) * A) := by
  let d1 := 1 - x
  let d2 := 1 - x * y
  let d3 := 1 + y - x * y
  have hmul_d2 : x ^ 2 * d1 * d3 ^ 2 * inv2 * Fsub = -(x ^ 2 * y * d1 * L) + x ^ 3 * d3 := by
    have hsub' : d2 * (x ^ 2 * d1 * d3 ^ 2 * inv2 ^ 2 * Fsub) =
        d2 * (-(x ^ 2 * y * d1 * L * inv2) + x ^ 3 * d3 * inv2) := by
      congr 1
      calc
        x ^ 2 * d1 * d3 ^ 2 * inv2 ^ 2 * Fsub = (-x * d3 * inv2) ^ 2 * d1 * Fsub := by
            dsimp only [d1, d3]; ring
        _ = (-(x * y) * inv2) * x * (1 - x) * L - x ^ 2 * (-x * (1 + y - x * y) * inv2) := hsub
        _ = -(x ^ 2 * y * d1 * L * inv2) + x ^ 3 * d3 * inv2 := by dsimp only [d1, d3]; ring
    calc
      x ^ 2 * d1 * d3 ^ 2 * inv2 * Fsub = (d2 * inv2) * (x ^ 2 * d1 * d3 ^ 2 * inv2 * Fsub) := by
          rw [hd2, one_mul]
      _ = d2 * (x ^ 2 * d1 * d3 ^ 2 * inv2 ^ 2 * Fsub) := by ring
      _ = d2 * (-(x ^ 2 * y * d1 * L * inv2) + x ^ 3 * d3 * inv2) := hsub'
      _ = -(x ^ 2 * y * d1 * L) * (d2 * inv2) + x ^ 3 * d3 * (d2 * inv2) := by ring
      _ = -(x ^ 2 * y * d1 * L) + x ^ 3 * d3 := by rw [hd2, mul_one, mul_one]
  have hA_eq : d1 * d2 * d3 ^ 2 * A = -(d1 * d2 * y * L) + d1 * d3 * x * y ^ 2 + d2 * d3 ^ 2 := by
    rw [hA]
    calc
      d1 * d2 * d3 ^ 2 * (-(y * L) * inv3sq + (x * y ^ 2) * inv23 + inv1)
        = -(d1 * d2 * y * L) * (d3 ^ 2 * inv3sq) + d1 * d3 * (x * y ^ 2) * ((d2 * d3) * inv23) +
            d2 * d3 ^ 2 * (d1 * inv1) := by ring
      _ = -(d1 * d2 * y * L) + d1 * d3 * x * y ^ 2 + d2 * d3 ^ 2 := by
          rw [hd3sq, hd23, hd1, mul_one, mul_one, mul_one]; ring
  calc
    x ^ 2 * d1 * (d3 ^ 2 * d2 * (inv2 * (1 + Fsub)))
      = x ^ 2 * d1 * d3 ^ 2 * (d2 * inv2) + d2 * (x ^ 2 * d1 * d3 ^ 2 * inv2 * Fsub) := by ring
    _ = x ^ 2 * d1 * d3 ^ 2 + d2 * (-(x ^ 2 * y * d1 * L) + x ^ 3 * d3) := by
        rw [hd2, mul_one, hmul_d2]
    _ = x ^ 2 * (-(d1 * d2 * y * L) + (d1 * d3 ^ 2 + d2 * d3 * x)) := by ring
    _ = x ^ 2 * (-(d1 * d2 * y * L) + d1 * d3 * x * y ^ 2 + d2 * d3 ^ 2) := by
        dsimp only [d1, d2, d3]; ring
    _ = x ^ 2 * (d1 * d2 * d3 ^ 2 * A) := by rw [← hA_eq]
    _ = x ^ 2 * d1 * (d3 ^ 2 * d2 * A) := by ring

/-- Riordan composition representation of $A(x, y)$:
$A(x, y) = \frac{1}{1 - xy} \bigl(1 + F_{\mathrm{aux}}(\frac{xy}{xy - 1}, x)\bigr)$. -/
theorem genFunA_eq_riordan_comp :
    genFunA =
      Ring.inverse (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
        (1 + auxF.subst
          ![-(MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              Ring.inverse (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1),
            MvPowerSeries.X 0]) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let d1 : MvPowerSeries (Fin 2) ℚ := 1 - x
  let d2 : MvPowerSeries (Fin 2) ℚ := 1 - x * y
  let d3 : MvPowerSeries (Fin 2) ℚ := 1 + y - x * y
  have hu1 : IsUnit d1 := isUnit_one_sub_X_zero
  have hu2 : IsUnit d2 := isUnit_one_sub_X_zero_mul_X_one
  have hu3 : IsUnit d3 := isUnit_one_add_X_one_sub_mul
  have hd1 : d1 * Ring.inverse d1 = 1 := Ring.mul_inverse_cancel _ hu1
  have hd2 : d2 * Ring.inverse d2 = 1 := Ring.mul_inverse_cancel _ hu2
  have hd3sq : d3 ^ 2 * Ring.inverse (d3 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu3.pow 2)
  have hd23 : (d2 * d3) * Ring.inverse (d2 * d3) = 1 := Ring.mul_inverse_cancel _ (hu2.mul hu3)
  let u : MvPowerSeries (Fin 2) ℚ := -(x * y) * Ring.inverse d2
  have hs : MvPowerSeries.HasSubst (σ := Fin 2) ![u, x] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s
      · simp [u, x, y]
      · simp [x]
  have h1u : 1 - u = Ring.inverse d2 := by
    calc
      1 - u = (d2 + x * y) * Ring.inverse d2 := by
          dsimp only [u, d2]
          rw [add_mul, neg_mul, sub_neg_eq_add, hd2]
      _ = 1 * Ring.inverse d2 := by dsimp only [d2]; ring_nf
      _ = Ring.inverse d2 := one_mul _
  have huv : u - x = -x * d3 * Ring.inverse d2 := by
    calc
      u - x = -(x * y) * Ring.inverse d2 - x * (d2 * Ring.inverse d2) := by rw [hd2, mul_one]
      _ = -x * d3 * Ring.inverse d2 := by dsimp only [d2, d3]; ring
  have hlog_u : MvPowerSeries.formalLog (1 - u) = -MvPowerSeries.formalLog d2 := by
    rw [h1u]
    have h0 := MvPowerSeries.formalLog_mul (u := d2) (v := Ring.inverse d2)
      (by simp [d2, x, y]) (by
        have hc := congrArg MvPowerSeries.constantCoeff hd2
        rw [map_mul, map_one] at hc
        simpa [d2, x, y] using hc)
    rw [hd2, MvPowerSeries.formalLog_one] at h0
    linear_combination -h0
  have hlog_uv : MvPowerSeries.formalLog d1 - MvPowerSeries.formalLog (1 - u) =
      MvPowerSeries.formalLog (d1 * d2) := by
    rw [hlog_u, sub_neg_eq_add, MvPowerSeries.formalLog_mul (by simp [d1, x]) (by simp [d2, x, y])]
  have hsub := congrArg (MvPowerSeries.substAlgHom hs) auxF_denom_mul_eq
  simp only [MvPowerSeries.coe_substAlgHom, map_sub, map_mul, map_pow, map_one,
    MvPowerSeries.subst_X hs, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
  have hsub_log0 :
      (MvPowerSeries.formalLog (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)).subst ![u, x] =
        MvPowerSeries.formalLog (1 - u) := by
    rw [MvPowerSeries.subst_formalLog hs (by simp)]
    rw [← MvPowerSeries.coe_substAlgHom hs, map_sub, map_one, MvPowerSeries.coe_substAlgHom hs,
      MvPowerSeries.subst_X hs]
    rfl
  have hsub_log1 :
      (MvPowerSeries.formalLog (1 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)).subst ![u, x] =
        MvPowerSeries.formalLog d1 := by
    rw [MvPowerSeries.subst_formalLog hs (by simp)]
    rw [← MvPowerSeries.coe_substAlgHom hs, map_sub, map_one, MvPowerSeries.coe_substAlgHom hs,
      MvPowerSeries.subst_X hs]
    rfl
  rw [hsub_log1, hsub_log0, hlog_uv, huv, show (1 - x : MvPowerSeries (Fin 2) ℚ) = d1 from rfl]
    at hsub
  have hcleared := genFunA_cleared_ring_step x y (Ring.inverse d1) (Ring.inverse d2)
    (Ring.inverse (d3 ^ 2)) (Ring.inverse (d2 * d3)) (auxF.subst ![u, x])
    (MvPowerSeries.formalLog (d1 * d2)) genFunA hd1 hd2 hd3sq hd23 hsub genFunA_def
  have hx0 : (x : MvPowerSeries (Fin 2) ℚ) ≠ 0 := fun h ↦ by
    have hc := congrArg (bivCoeff 1 0) h
    simp [x] at hc
  have hd1_ne : d1 ≠ 0 := hu1.ne_zero
  have hd2_ne : d2 ≠ 0 := hu2.ne_zero
  have hd3_ne : d3 ≠ 0 := hu3.ne_zero
  have h1 : Ring.inverse d2 * (1 + auxF.subst ![u, x]) = genFunA := by
    have hc1 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hx0) hd1_ne) hcleared
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd3_ne) hd2_ne) hc1
  exact h1.symm

private lemma bivCoeff_subst_X_zero_mul_X_one (p : PowerSeries ℚ) (n m : ℕ) :
    bivCoeff n m (p.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)) =
      if n = m then PowerSeries.coeff n p else 0 := by
  let z : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
  have hz : MvPowerSeries.constantCoeff z = 0 := by simp [z]
  rw [bivCoeff_subst_powerSeries p hz n m]
  have hzk (k : ℕ) : bivCoeff n m (z ^ k) = if n = k ∧ m = k then 1 else 0 := by
    have hzpow : z ^ k = (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ k *
        MvPowerSeries.X 1 ^ k := by dsimp only [z]; ring
    rw [hzpow, bivCoeff_X_zero_pow_mul_X_one_pow]
  simp_rw [hzk]
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left rfl, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      simp [hkn.symm]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · rw [ite_eq_right hnm, Finset.sum_eq_zero]
    intro k _
    have hnot : ¬ (n = k ∧ m = k) := fun ⟨h1, h2⟩ ↦ hnm (h1.trans h2.symm)
    rw [ite_eq_right hnot, mul_zero]

private lemma coeff_subst_z_mul_X_zero_pow (p : PowerSeries ℚ) (b N M : ℕ) :
    bivCoeff N M
        (p.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) *
          MvPowerSeries.X 0 ^ b) =
      if M ≤ N ∧ N - M = b then PowerSeries.coeff M p else 0 := by
  rw [mul_comm, bivCoeff_X_zero_pow_mul, bivCoeff_subst_X_zero_mul_X_one]
  by_cases hMN : M ≤ N ∧ N - M = b
  · have hbN : b ≤ N := by omega
    have hNM : N - b = M := by omega
    rw [ite_eq_left hMN, ite_eq_left hbN, hNM, ite_eq_left rfl]
  · rw [ite_eq_right hMN]
    split_ifs with h1 h2
    · exfalso; apply hMN; exact ⟨by omega, by omega⟩
    · rfl
    · rfl

/-- The signed Pascal Riordan array `(1 / (1 - X), -X / (1 - X))` over `ℚ`, with entries
`(-1)^k * n.choose k`. -/
noncomputable def signedPascalRiordan : Combinatorics.RiordanArray ℚ where
  g := Combinatorics.invOneSubX ℚ
  f := -PowerSeries.X * Combinatorics.invOneSubX ℚ
  isUnit_constantCoeff_g := by
    rw [Combinatorics.constantCoeff_invOneSubX]
    exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul 0,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Combinatorics.constantCoeff_invOneSubX]
    exact isUnit_one.neg

@[simp]
theorem signedPascalRiordan_g : signedPascalRiordan.g = Combinatorics.invOneSubX ℚ := by rfl

@[simp]
theorem signedPascalRiordan_f :
    signedPascalRiordan.f = -PowerSeries.X * Combinatorics.invOneSubX ℚ := by rfl

/-- Entries of `signedPascalRiordan`: `signedPascalRiordan.entry n k = (-1)^k * C(n, k)`. -/
theorem entry_signedPascalRiordan (n k : ℕ) :
    signedPascalRiordan.entry n k = (-1 : ℚ) ^ k * (n.choose k : ℚ) := by
  rw [Combinatorics.RiordanArray.entry_def, signedPascalRiordan_g, signedPascalRiordan_f,
    neg_mul, neg_pow, ← Combinatorics.RiordanArray.pascal_f ℚ,
    ← Combinatorics.RiordanArray.pascal_g ℚ]
  have hneg : (-1 : ℚ⟦X⟧) ^ k = PowerSeries.C ((-1 : ℚ) ^ k) := by
    rw [map_pow, map_neg, map_one]
  rw [hneg, mul_left_comm, PowerSeries.coeff_C_mul,
    ← Combinatorics.RiordanArray.entry_def, Combinatorics.RiordanArray.pascal_entry]

/-- The negative-reciprocal Pascal Riordan array `(1 / (X - 1), X / (X - 1))` printed in
Section 3.1 (line 183), with entries `(-1)^(k + 1) * n.choose k`. -/
noncomputable def negInvPascalRiordan : Combinatorics.RiordanArray ℚ where
  g := -Combinatorics.invOneSubX ℚ
  f := -PowerSeries.X * Combinatorics.invOneSubX ℚ
  isUnit_constantCoeff_g := by
    rw [map_neg, Combinatorics.constantCoeff_invOneSubX]
    exact isUnit_one.neg
  constantCoeff_f := by simp
  isUnit_coeff_one_f := signedPascalRiordan.isUnit_coeff_one_f

@[simp]
theorem negInvPascalRiordan_g : negInvPascalRiordan.g = -Combinatorics.invOneSubX ℚ := by rfl

@[simp]
theorem negInvPascalRiordan_f :
    negInvPascalRiordan.f = -PowerSeries.X * Combinatorics.invOneSubX ℚ := by rfl

/-- Entries of `negInvPascalRiordan`: `negInvPascalRiordan.entry n k = (-1)^(k + 1) * C(n, k)`. -/
theorem entry_negInvPascalRiordan (n k : ℕ) :
    negInvPascalRiordan.entry n k = (-1 : ℚ) ^ (k + 1) * (n.choose k : ℚ) := by
  rw [Combinatorics.RiordanArray.entry_def, negInvPascalRiordan_g, negInvPascalRiordan_f,
    neg_mul, map_neg, ← signedPascalRiordan_f, ← signedPascalRiordan_g,
    ← Combinatorics.RiordanArray.entry_def, entry_signedPascalRiordan, pow_succ']
  ring

private lemma ring_inverse_one_sub_z :
    Ring.inverse (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) =
      signedPascalRiordan.g.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
  let z : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero (by simp [z])
  have hmul : (1 - z) * signedPascalRiordan.g.subst z = 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hz) (Combinatorics.one_sub_X_mul_invOneSubX ℚ)
    simp only [PowerSeries.coe_substAlgHom, map_mul, map_sub, map_one, PowerSeries.subst_X hz] at h1
    simpa [signedPascalRiordan_g] using h1
  have hu2 : IsUnit (1 - z) := isUnit_one_sub_X_zero_mul_X_one
  exact hu2.mul_left_cancel ((Ring.mul_inverse_cancel _ hu2).trans hmul.symm)

private lemma neg_z_mul_ring_inverse_one_sub_z :
    -(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) *
        Ring.inverse (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) =
      signedPascalRiordan.f.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
  let z : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero (by simp [z])
  rw [ring_inverse_one_sub_z, signedPascalRiordan_f,
    ← PowerSeries.coe_substAlgHom hz, map_mul, map_neg, PowerSeries.coe_substAlgHom hz,
    PowerSeries.subst_X hz, signedPascalRiordan_g]

/-- **Main Theorem** (`\eqref{Lgf77}`): the coefficients of `genFunA` are the reciprocal binomial
coefficients $[x^n y^m] A(x, y) = \binom{n}{m}^{-1}$ for all $n, m \in \mathbb{N}$. -/
@[simp, grind =]
theorem bivCoeff_genFunA (n m : ℕ) :
    bivCoeff n m genFunA = recipBinom n m := by
  rw [genFunA_eq_riordan_comp, neg_z_mul_ring_inverse_one_sub_z, ring_inverse_one_sub_z]
  let z : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
  let r := signedPascalRiordan
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero (by simp [z])
  let u : MvPowerSeries (Fin 2) ℚ := r.f.subst z
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by
    dsimp only [u]
    exact PowerSeries.constantCoeff_subst_eq_zero (by simp [z]) _ r.constantCoeff_f
  rw [mul_add, mul_one, bivCoeff_add]
  have h1 : bivCoeff n m (r.g.subst z) = if n = m then 1 else 0 := by
    rw [← mul_one (r.g.subst z), ← pow_zero (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ),
      coeff_subst_z_mul_X_zero_pow]
    by_cases hnm : n = m
    · subst hnm
      simp [r, signedPascalRiordan_g]
    · have hnot : ¬ (m ≤ n ∧ n - m = 0) := fun ⟨h1, h2⟩ ↦ hnm (by omega)
      simp [hnm, hnot]
  let S : MvPowerSeries (Fin 2) ℚ := auxF.subst ![u, MvPowerSeries.X 0]
  have hprod : bivCoeff n m (r.g.subst z * S) =
      ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
        bivCoeff a b auxF *
          (if m ≤ n ∧ n - m = b then (-1 : ℚ) ^ a * (m.choose a : ℚ) else 0) := by
    rw [bivCoeff_mul]
    have hS : ∀ p ∈ Finset.range (n + 1), ∀ q ∈ Finset.range (m + 1),
        bivCoeff (n - p) (m - q) S =
          ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
            bivCoeff a b auxF *
              bivCoeff (n - p) (m - q) (u ^ a * MvPowerSeries.X 0 ^ b) := fun p _ q _ ↦
      bivCoeff_subst_finTwo_trunc hu0 (by simp) auxF (by omega)
    calc
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (m + 1),
          bivCoeff p q (r.g.subst z) * bivCoeff (n - p) (m - q) S
        = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (m + 1),
            ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
              bivCoeff a b auxF *
                (bivCoeff p q (r.g.subst z) *
                  bivCoeff (n - p) (m - q) (u ^ a * MvPowerSeries.X 0 ^ b)) := by
            refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
            rw [hS p hp q hq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
            bivCoeff a b auxF *
              bivCoeff n m (r.g.subst z * (u ^ a * MvPowerSeries.X 0 ^ b)) := by
            let F : ℕ → ℕ → ℕ → ℕ → ℚ := fun p q a b ↦
              bivCoeff a b auxF *
                (bivCoeff p q (r.g.subst z) *
                  bivCoeff (n - p) (m - q) (u ^ a * MvPowerSeries.X 0 ^ b))
            change ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (m + 1),
                ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1), F p q a b =
              ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
                bivCoeff a b auxF *
                  bivCoeff n m (r.g.subst z * (u ^ a * MvPowerSeries.X 0 ^ b))
            calc
              ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (m + 1),
                  ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1), F p q a b
                = ∑ p ∈ Finset.range (n + 1),
                    ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
                      ∑ q ∈ Finset.range (m + 1), F p q a b := by
                    refine Finset.sum_congr rfl fun p _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
              _ = ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
                    ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (m + 1), F p q a b := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
              _ = ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
                    bivCoeff a b auxF *
                      bivCoeff n m (r.g.subst z * (u ^ a * MvPowerSeries.X 0 ^ b)) := by
                    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                    simp only [F, ← Finset.mul_sum, bivCoeff_mul]
      _ = ∑ a ∈ Finset.range (n + m + 1), ∑ b ∈ Finset.range (n + m + 1),
            bivCoeff a b auxF *
              (if m ≤ n ∧ n - m = b then (-1 : ℚ) ^ a * (m.choose a : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            congr 1
            have hfg : r.g.subst z * (u ^ a * MvPowerSeries.X 0 ^ b) =
                (r.g * r.f ^ a).subst z * MvPowerSeries.X 0 ^ b := by
              dsimp only [u]
              rw [← mul_assoc, ← PowerSeries.coe_substAlgHom hz, ← map_pow, ← map_mul,
                PowerSeries.coe_substAlgHom hz]
            rw [hfg, coeff_subst_z_mul_X_zero_pow]
            split_ifs
            · rw [← Combinatorics.RiordanArray.entry_def]
              exact entry_signedPascalRiordan m a
            · rfl
  rw [h1, hprod]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have hne : n ≠ m := hlt.ne
    have hnot : ∀ a b : ℕ, ¬ (m ≤ n ∧ n - m = b) := fun _ _ ⟨h, _⟩ ↦ hlt.not_ge h
    have hzero_term : ∀ a b : ℕ,
        (if m ≤ n ∧ n - m = b then (-1 : ℚ) ^ a * (m.choose a : ℚ) else 0) = 0 :=
      fun a b ↦ ite_eq_right (hnot a b)
    simp_rw [hzero_term]
    simp [hne, recipBinom_of_lt hlt]
  · simp only [↓reduceIte, le_refl, tsub_self, true_and]
    have hb0 : ∀ a ∈ Finset.range (n + n + 1),
        (∑ b ∈ Finset.range (n + n + 1),
          bivCoeff a b auxF * if 0 = b then (-1 : ℚ) ^ a * (n.choose a : ℚ) else 0) = 0 := by
      intro a _
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0
        simp [hb0.symm]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [Finset.sum_eq_zero hb0, add_zero, recipBinom_self]
  · have hne : n ≠ m := hgt.ne'
    have hlt_b : n - m ∈ Finset.range (n + m + 1) := Finset.mem_range.mpr (by omega)
    have hsum_b : ∀ a ∈ Finset.range (n + m + 1),
        (∑ b ∈ Finset.range (n + m + 1),
          bivCoeff a b auxF *
            if m ≤ n ∧ n - m = b then (-1 : ℚ) ^ a * (m.choose a : ℚ) else 0) =
          (-1 : ℚ) ^ a * (m.choose a : ℚ) * ((n - m : ℕ) : ℚ) /
            (((n - m : ℕ) : ℚ) + (a : ℚ)) := by
      intro a _
      rw [Finset.sum_eq_single (n - m)]
      · simp only [hgt.le, ↓reduceIte, true_and, bivCoeff_auxF, show n - m ≠ 0 by omega]
        ring
      · intro b _ hbnm
        have hnot : ¬ (m ≤ n ∧ n - m = b) := fun h ↦ hbnm h.2.symm
        rw [ite_eq_right hnot, mul_zero]
      · intro hmem
        exact absurd hlt_b hmem
    rw [ite_eq_right hne, zero_add, Finset.sum_congr rfl hsum_b]
    have hm_sub : m + 1 ≤ n + m + 1 := by omega
    have hzero_a : ∀ a ∈ Finset.range (n + m + 1), a ∉ Finset.range (m + 1) →
        (-1 : ℚ) ^ a * (m.choose a : ℚ) * ((n - m : ℕ) : ℚ) /
          (((n - m : ℕ) : ℚ) + (a : ℚ)) = 0 := by
      intro a _ ha
      simp only [Finset.mem_range, not_lt] at ha
      rw [Nat.choose_eq_zero_of_lt ha, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    rw [← Finset.sum_subset (Finset.range_mono hm_sub) hzero_a,
      prudnikov_identity m (by omega : 1 ≤ n - m), Nat.add_sub_cancel' hgt.le]

end MainTheorem

/-! ### Compiled-Source Discrepancy Disproofs (Section 3.1) -/

section Errata

/-- Erratum 1 counterexample (line 183): the printed Riordan array `(1/(y - 1), y/(y - 1))`
(`negInvPascalRiordan`) has `(0, 0)`-entry `-1 ≠ 1`. -/
theorem erratum_negInvPascal_entry_zero_zero :
    negInvPascalRiordan.entry 0 0 ≠ 1 := by
  simp only [entry_negInvPascalRiordan, zero_add, pow_one,
    Nat.choose_zero_right, Nat.cast_one, mul_one, ne_eq]
  norm_num

/-- Erratum 1 counterexample (line 285): the printed Riordan composition
`(1/(xy - 1)) * (1 + F_aux(x, xy/(xy - 1)))` has constant term `-1 ≠ 1 = recipBinom 0 0`. -/
theorem erratum_printed_riordan_comp_ne :
    bivCoeff 0 0
        (Ring.inverse (MvPowerSeries.X 0 * MvPowerSeries.X 1 - 1 : MvPowerSeries (Fin 2) ℚ) *
          (1 + auxF.subst ![MvPowerSeries.X 0, (MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            Ring.inverse (MvPowerSeries.X 0 * MvPowerSeries.X 1 - 1)])) ≠
      recipBinom 0 0 := by
  have hunit :
      IsUnit (MvPowerSeries.X 0 * MvPowerSeries.X 1 - 1 : MvPowerSeries (Fin 2) ℚ) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  have hinv_cc : MvPowerSeries.constantCoeff
      (Ring.inverse
        (MvPowerSeries.X 0 * MvPowerSeries.X 1 - 1 : MvPowerSeries (Fin 2) ℚ)) = -1 := by
    have hmul := congrArg MvPowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hunit)
    simp only [map_mul, map_sub, MvPowerSeries.constantCoeff_X, mul_zero, map_one, zero_sub] at hmul
    linarith
  have hcc_arg1 : MvPowerSeries.constantCoeff
      ((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) *
        Ring.inverse (MvPowerSeries.X 0 * MvPowerSeries.X 1 - 1)) = 0 := by
    simp
  have hcc_sub : MvPowerSeries.constantCoeff
      (auxF.subst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ),
        (MvPowerSeries.X 0 * MvPowerSeries.X 1) *
          Ring.inverse (MvPowerSeries.X 0 * MvPowerSeries.X 1 - 1)]) = 0 := by
    have hs : MvPowerSeries.HasSubst (σ := Fin 2)
        ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ),
          (MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            Ring.inverse (MvPowerSeries.X 0 * MvPowerSeries.X 1 - 1)] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [hcc_arg1]
    rw [MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hs
      (fun s ↦ by fin_cases s <;> simp [hcc_arg1]), ← bivCoeff_zero_zero, bivCoeff_auxF]
    norm_num
  rw [bivCoeff_zero_zero, map_mul, map_add, map_one, hinv_cc, hcc_sub, add_zero, mul_one,
    recipBinom_self]
  norm_num

/-- Erratum 1 counterexample (line 285, argument order): even after correcting `(xy - 1)⁻¹` to
`(1 - xy)⁻¹`, the printed swapped argument order `F_aux(x, xy / (xy - 1))` produces `[x^2 y^1]`
equal to `-1/2 ≠ 1/2 = recipBinom 2 1`. -/
theorem erratum_printed_riordan_comp_swapped_ne :
    bivCoeff 2 1
        (Ring.inverse (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) *
          (1 + auxF.subst ![MvPowerSeries.X 0, -(MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            Ring.inverse (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)])) ≠
      recipBinom 2 1 := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let z : MvPowerSeries (Fin 2) ℚ := x * y
  let u : MvPowerSeries (Fin 2) ℚ := -z * Ring.inverse (1 - z)
  let W : MvPowerSeries (Fin 2) ℚ := Ring.inverse (1 - z) * (1 + auxF.subst ![x, u])
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, z, x, y]
  have hXdvd : ∀ b : ℕ, MvPowerSeries.X 1 ^ b ∣ u ^ b := by
    intro b
    refine pow_dvd_pow_of_dvd ?_ b
    refine ⟨-(x * Ring.inverse (1 - z)), ?_⟩
    dsimp only [u, z]
    ring
  have hu2 : IsUnit (1 - z) := isUnit_one_sub_X_zero_mul_X_one
  have h1z_W : (1 - z) * W = 1 + auxF.subst ![x, u] := by
    dsimp only [W]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu2, one_mul]
  have hu_split : u = -z - z ^ 2 * Ring.inverse (1 - z) := by
    have hd : (1 - z) * Ring.inverse (1 - z) = 1 := Ring.mul_inverse_cancel _ hu2
    dsimp only [u]
    linear_combination -z * hd
  have hcoeff10 : bivCoeff 1 0 W = 0 := by
    have h1z_mul : (1 - z) * W = W - z * W := by ring
    have hc10_lhs : bivCoeff 1 0 ((1 - z) * W) = bivCoeff 1 0 W := by
      rw [h1z_mul, bivCoeff_sub, show z * W = x * (y * W) by dsimp only [z]; ring,
        bivCoeff_X_zero_mul, bivCoeff_zero_X_one_mul, sub_zero]
    have hsub10 : bivCoeff 1 0 (auxF.subst ![x, u]) = 0 := by
      rw [bivCoeff_subst_finTwo_trunc (by simp [x]) hu0 auxF (N := 1) (by omega)]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rcases b with _ | b
      · simp
      · obtain ⟨q, hq⟩ := hXdvd (b + 1)
        rw [hq, show x ^ a * (y ^ (b + 1) * q) = y * (x ^ a * y ^ b * q) by
          rw [pow_succ']; ring, bivCoeff_zero_X_one_mul, mul_zero]
    rw [← hc10_lhs, h1z_W, bivCoeff_add, bivCoeff_one, hsub10]
    simp
  have hc21_lhs : bivCoeff 2 1 ((1 - z) * W) = bivCoeff 2 1 W := by
    have h1z_mul : (1 - z) * W = W - z * W := by ring
    rw [h1z_mul, bivCoeff_sub, show z * W = x * (y * W) by dsimp only [z]; ring,
      bivCoeff_X_zero_mul, bivCoeff_X_one_mul, hcoeff10, sub_zero]
  have hsub21 : bivCoeff 2 1 (auxF.subst ![x, u]) = -1 / 2 := by
    rw [bivCoeff_subst_finTwo_trunc (by simp [x]) hu0 auxF (N := 3) (by omega)]
    have hsum_b : ∀ a ∈ Finset.range (3 + 1),
        (∑ b ∈ Finset.range (3 + 1), bivCoeff a b auxF * bivCoeff 2 1 (x ^ a * u ^ b)) =
          bivCoeff a 1 auxF * bivCoeff 2 1 (x ^ a * u) := fun a _ ↦ by
      rw [Finset.sum_eq_single 1]
      · rw [pow_one]
      · rintro (_ | _ | b') _ hb1
        · simp
        · exact absurd rfl hb1
        · obtain ⟨q, hq⟩ := hXdvd (b' + 2)
          have hy2 : x ^ a * u ^ (b' + 2) = y ^ 2 * (x ^ a * y ^ b' * q) := by
            dsimp only [y] at *
            rw [hq, show b' + 2 = 2 + b' by omega, pow_add]
            ring
          rw [hy2, bivCoeff_X_one_pow_mul, ite_eq_right (by omega), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [Finset.sum_congr rfl hsum_b]
    have hxau : ∀ a ∈ Finset.range (3 + 1),
        bivCoeff 2 1 (x ^ a * u) = if a = 1 then -1 else 0 := fun a _ ↦ by
      rw [hu_split, mul_sub, mul_neg, bivCoeff_sub, bivCoeff_neg,
        show x ^ a * z =
            (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ (a + 1) * MvPowerSeries.X 1 ^ 1 by
          dsimp only [x, y, z]; rw [pow_succ', pow_one]; ring,
        bivCoeff_X_zero_pow_mul_X_one_pow (a + 1) 1 2 1,
        show x ^ a * (z ^ 2 * Ring.inverse (1 - z)) =
            (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2 *
              (x ^ (a + 2) * Ring.inverse (1 - z)) by
          dsimp only [x, y, z]; ring,
        bivCoeff_X_one_pow_mul, ite_eq_right (by omega : ¬ 2 ≤ 1), sub_zero]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hxau a ha]]
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, mul_neg, mul_one, bivCoeff_auxF]
      norm_num
    · intro a _ ha1
      rw [ite_eq_right ha1, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hW : bivCoeff 2 1 W = -1 / 2 := by
    rw [← hc21_lhs, h1z_W, bivCoeff_add, bivCoeff_one, ite_eq_right (by omega), zero_add, hsub21]
  change bivCoeff 2 1 W ≠ recipBinom 2 1
  rw [hW, recipBinom_def]
  norm_num

end Errata

end Papers.arxiv_2602_07822
