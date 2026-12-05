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

public import Papers.arxiv_2610_18346.BinomialWaringRank

import PaperLib.RingTheory.Regular.Permutability
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Section 4.3 Examples and Sharpness Counterexamples

Sharpness counterexamples for the index and squarefree-branch discrepancies in
`\label{Thm:BinomialRank}`, together with Example 4.7 of Bhat–Carlini–Masuti–Sebastian
(`arXiv:2610.18346v1`).

## Main declarations

* `Papers.«arxiv-2610.18346».counterexample_binomialRank_ak_index`,
  `Papers.«arxiv-2610.18346».counterexample_binomialRank_squarefree_branch`,
  `Papers.«arxiv-2610.18346».counterexample_binomialRank_aTail_zero`.
* `Papers.«arxiv-2610.18346».example47Form`,
  `Papers.«arxiv-2610.18346».not_mem_apolarAnnihilator_example47Form_X0_cubed`,
  `Papers.«arxiv-2610.18346».not_exists_four_generators_apolarAnnihilator_example47Form`,
  `Papers.«arxiv-2610.18346».waringRank_example47Form_bounds`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Section 4.3:
  * `\label{Thm:BinomialRank}` (lines 504–533): `counterexample_binomialRank_ak_index`,
    `counterexample_binomialRank_squarefree_branch`, `counterexample_binomialRank_aTail_zero`.
  * Example 4.7 (lines 536–539): `example47Form`,
    `not_mem_apolarAnnihilator_example47Form_X0_cubed`,
    `not_exists_four_generators_apolarAnnihilator_example47Form`,
    `waringRank_example47Form_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open MvPolynomial RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

section BinomialRankAndExamples

private lemma vec3_two {α : Type*} (x y z : α) : ![x, y, z] 2 = z := rfl

private lemma binomialMinRatio_eq_zero_of_zero {a b : Fin 3 → ℕ} (h : a 1 / b 1 = 0) :
    binomialMinRatio (by decide : 2 ≤ 2) a b = 0 := by
  rw [binomialMinRatio_def]
  exact le_antisymm
    ((Finset.inf'_le (fun i : Fin 2 ↦ a i.succ / b i.succ) (Finset.mem_univ (0 : Fin 2))).trans
      h.le)
    (Finset.le_inf' _ _ fun i _ ↦ Nat.zero_le _)

/-- **Erratum witness for `\label{Thm:BinomialRank}` (`a_k + 1` index typo, lines 508–510)**:
for `k = 2`, `r = 1` (`n = 3`), `a = ![5, 1, 2]`, `b = ![3, 2, 1]`, `aTail = ![5]` over `ℂ`,
`waringRank (fullBinomialForm ℂ a b aTail) 16 = 144`, whereas including `a_k + 1 = a_2 + 1 = 3` in
`λ` gives `192 ≠ 144`. -/
theorem counterexample_binomialRank_ak_index :
    let a : Fin 3 → ℕ := ![5, 1, 2]
    let b : Fin 3 → ℕ := ![3, 2, 1]
    let aTail : Fin 1 → ℕ := ![5]
    waringRank (fullBinomialForm ℂ a b aTail) 16 = 144 ∧
      ((a 0 + 1) * (a 1 + b 1 + 1) * (a 2 + b 2 + 1) * (aTail 0 + 1)) /
        min (min (a 0 + 1) (a 2 + 1)) (min (a 1 + b 1 + 1) (a 2 + b 2 + 1)) = 192 := by
  let a : Fin 3 → ℕ := ![5, 1, 2]
  let b : Fin 3 → ℕ := ![3, 2, 1]
  let aTail : Fin 1 → ℕ := ![5]
  have hm0 := binomialMinRatio_eq_zero_of_zero (by decide : a 1 / b 1 = 0)
  have hhom : IsHomogeneous (binomialQuasiMonomialGen (by decide : 2 ≤ 2) ℂ a b) 6 := by
    rw [binomialQuasiMonomialGen_def, hm0]
    refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    interval_cases j
    · simpa [a, b] using isHomogeneous_X_pow (R := ℂ) 0 6
    · have h1 :
          ((∏ i : Fin 2, (X i.succ : MvPolynomial (Fin 3) ℂ) ^ b i.succ) ^ 1).IsHomogeneous
            3 := by
        rw [pow_one, Fin.prod_univ_two]
        simpa [b] using (isHomogeneous_X_pow (R := ℂ) 1 2).mul (isHomogeneous_X_pow (R := ℂ) 2 1)
      simpa [a, b] using ((isHomogeneous_X_pow (R := ℂ) 0 3).C_mul _).mul h1
  have hnsq : ¬ Squarefree (binomialQuasiMonomialGen (by decide : 2 ≤ 2) ℂ a b) := by
    rw [not_squarefree_iff_exists_isHomogeneous_sq_mul hhom]
    refine ⟨1, X 0, ∑ j ∈ Finset.range 2,
      C (((binomialA0 a b : ℂ) / (binomialA1 a b : ℂ)) ^ j) *
        X 0 ^ (4 - j * 3) * (∏ i : Fin 2, X i.succ ^ b i.succ) ^ j,
      isHomogeneous_X ℂ 0, le_rfl, ?_⟩
    rw [binomialQuasiMonomialGen_def, hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : a 0 + 1 - j * b 0 = 2 + (4 - j * 3) := by
      interval_cases j <;> decide
    rw [hexp, pow_add (X 0), ← mul_assoc, ← mul_assoc]; ring
  have hrk := waringRank_binomial_completeIntersection (K := ℂ) (by decide : 2 ≤ 2)
    (a := a) (b := b) (aTail := aTail)
    (fun i ↦ by fin_cases i <;> decide) rfl
    ⟨0, by decide⟩ (fun j ↦ by fin_cases j; decide) hnsq
  have hdeg : ((∑ i : Fin 3, a i + b 0) + ∑ j : Fin 1, aTail j) = 16 := by
    simp [Fin.sum_univ_three, a, b, aTail]
  have hlam : binomialRankTrueLambda a b aTail = 4 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun u _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (Fin.castAdd 1 1))).trans (by decide)
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · fin_cases i <;> decide
      · fin_cases j; decide
  rw [hdeg, hlam, Fin.prod_univ_two, Fin.prod_univ_one] at hrk
  refine ⟨hrk.trans (by norm_num [a, b, aTail]), by norm_num [a, b, aTail]⟩

/-- **Erratum witness for `\label{Thm:BinomialRank}` (squarefree branch when
`a_0 + 1 - (m + 1)b_0 ≤ 1`)**:
for `k = 2`, `r = 0` (`n = 2`), `a = ![4, 2, 5]`, `b = ![4, 3, 1]` over `ℂ`,
`binomialQuasiMonomialGen` is `X_0 (X_0^4 + (7/6) X_1^3 X_2)` which is squarefree, so
`waringRank (multivariateBinomial ℂ a b) 15 = 35` by `\label{Thm:MainRank}`, whereas the
non-squarefree formula gives `(5 * 6 * 7) / 5 = 42`. -/
theorem counterexample_binomialRank_squarefree_branch :
    let a : Fin 3 → ℕ := ![4, 2, 5]
    let b : Fin 3 → ℕ := ![4, 3, 1]
    Squarefree (binomialQuasiMonomialGen (by decide : 2 ≤ 2) ℂ a b) ∧
      waringRank (multivariateBinomial ℂ a b) 15 = 35 ∧
      ((a 0 + 1) * (a 1 + b 1 + 1) * (a 2 + b 2 + 1)) /
        min (a 0 + 1) (min (a 1 + b 1 + 1) (a 2 + b 2 + 1)) = 42 := by
  let a : Fin 3 → ℕ := ![4, 2, 5]
  let b : Fin 3 → ℕ := ![4, 3, 1]
  have hm0 := binomialMinRatio_eq_zero_of_zero (by decide : a 1 / b 1 = 0)
  have hgen_val : binomialQuasiMonomialGen (by decide : 2 ≤ 2) ℂ a b =
      X 0 ^ 5 + C (14 / 3 : ℂ) * X 0 * X 1 ^ 3 * X 2 := by
    rw [binomialQuasiMonomialGen_def, hm0, Finset.sum_range_succ, Finset.sum_range_one]
    have hA0 : (binomialA0 a b : ℂ) = 1680 := by
      norm_num [binomialA0_def, a, b, Nat.descFactorial]
    have hA1 : (binomialA1 a b : ℂ) = 360 := by
      norm_num [binomialA1_def, Fin.prod_univ_two, a, b, Nat.descFactorial]
    simp only [pow_zero, map_one, one_mul, pow_one, hA0, hA1, Fin.prod_univ_two, a, b,
      Matrix.cons_val_zero]
    norm_num; ring
  have hsq : Squarefree (binomialQuasiMonomialGen (by decide : 2 ≤ 2) ℂ a b) := by
    rw [hgen_val]
    have hfac : (X 0 ^ 5 + C (14 / 3 : ℂ) * X 0 * X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℂ) =
        X 0 * (X 0 ^ 4 + C (14 / 3 : ℂ) * X 1 ^ 3 * X 2) := by ring
    rw [hfac]
    have hX_mon : ∀ i : Fin 3,
        (X i : MvPolynomial (Fin 3) ℂ) = monomial (Finsupp.single i 1) 1 := fun i ↦ by
      rw [← pow_one (X i), X_pow_eq_monomial]
    let Q := (X 0 ^ 4 + C (14 / 3 : ℂ) * X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℂ)
    let ψ0 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![0, X 0, X 1]
    have hψ_mon : ∀ (d : Fin 3 →₀ ℕ) (c : ℂ),
        ψ0 (monomial d c) =
          if d 0 = 0 then monomial (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) c else 0 := by
      intro d c
      simp only [ψ0, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
        algebraMap_eq]
      by_cases hd0 : d 0 = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h), hd0, pow_zero, one_mul,
          X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
          mul_one, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), zero_pow hd0, zero_mul, zero_mul, mul_zero]
    have hψ0_iff : ∀ p : MvPolynomial (Fin 3) ℂ, ψ0 p = 0 ↔ (X 0 : MvPolynomial (Fin 3) ℂ) ∣ p := by
      intro p
      constructor
      · intro hp0
        have hp_zero : ∀ f : Fin 3 →₀ ℕ, f 0 = 0 → p.coeff f = 0 := by
          intro f hf0
          have hc := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦
            q.coeff (Finsupp.single 0 (f 1) + Finsupp.single 1 (f 2))) hp0
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, p.as_sum, map_sum, coeff_sum] at hc
          have hsum_eq : (∑ d ∈ p.support,
              (ψ0 (monomial d (p.coeff d))).coeff
                (Finsupp.single 0 (f 1) + Finsupp.single 1 (f 2))) = p.coeff f := by
            by_cases hfs : f ∈ p.support
            · rw [Finset.sum_eq_single f]
              · rw [hψ_mon, ite_eq_left_iff.mpr (fun h ↦ absurd hf0 h), coeff_monomial,
                  ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              · intro d _ hne
                by_cases hd0 : d 0 = 0
                · rw [hψ_mon, ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h), coeff_monomial,
                    ite_eq_right_iff]
                  intro heq; exfalso; apply hne; ext j
                  fin_cases j
                  · simp [hd0, hf0]
                  · simpa using congrArg (· 0) heq
                  · simpa using congrArg (· 1) heq
                · rw [hψ_mon, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0),
                    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              · intro hnot; exact absurd hfs hnot
            · rw [notMem_support_iff.mp hfs]
              refine Finset.sum_eq_zero fun d hd ↦ ?_
              by_cases hd0 : d 0 = 0
              · rw [hψ_mon, ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h), coeff_monomial,
                  ite_eq_right_iff]
                intro heq; exfalso; apply hfs
                convert hd using 1; ext j; fin_cases j
                · simp [hd0, hf0]
                · simpa using (congrArg (· 0) heq).symm
                · simpa using (congrArg (· 1) heq).symm
              · rw [hψ_mon, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0),
                  AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          exact hsum_eq.symm.trans hc
        refine ⟨∑ d ∈ p.support, monomial (d - Finsupp.single 0 1) (p.coeff d), ?_⟩
        ext e
        by_cases he0 : e 0 = 0
        · rw [hp_zero e he0, Finset.mul_sum, coeff_sum]
          refine (Finset.sum_eq_zero fun d _ ↦ ?_).symm
          rw [hX_mon, monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_right_iff]
          intro heq; have h0 := congrArg (· 0) heq; simp [he0] at h0
        · rw [Finset.mul_sum, coeff_sum]
          by_cases hes : e ∈ p.support
          · rw [Finset.sum_eq_single e]
            · rw [hX_mon, monomial_mul_monomial, one_mul, coeff_monomial,
                ite_eq_left_iff.mpr (fun hne ↦ absurd
                  (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero he0)))
                  hne)]
            · intro d hd hne
              have hd0 : d 0 ≠ 0 := mt (hp_zero d) (mem_support_iff.mp hd)
              rw [hX_mon, monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_right_iff]
              intro heq; exfalso; apply hne
              exact (add_tsub_cancel_of_le
                (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hd0))).symm.trans heq
            · intro hnot; exact absurd hes hnot
          · rw [notMem_support_iff.mp hes]
            refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
            have hd0 : d 0 ≠ 0 := mt (hp_zero d) (mem_support_iff.mp hd)
            rw [hX_mon, monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_right_iff]
            intro heq; exfalso; apply hes
            have hde : d = e := (add_tsub_cancel_of_le
              (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hd0))).symm.trans heq
            exact hde ▸ hd
      · rintro ⟨w, rfl⟩; simp [ψ0]
    have hnot_X0 : ¬ (X 0 : MvPolynomial (Fin 3) ℂ) ∣ Q := by
      rw [← hψ0_iff]; intro h0
      have hev := congrArg (eval ![1, 1]) h0
      simp [ψ0, Q] at hev
    have hQ_sq : Squarefree Q := by
      intro q ⟨v, hu⟩
      have hQ_ne : Q ≠ 0 := fun h0 ↦ by
        have := congrArg (eval ![1, 0, 0]) h0; simp [Q] at this
      have hq_ne : q ≠ 0 := fun h0 ↦ hQ_ne (by simp [hu, h0])
      have hv_ne : v ≠ 0 := fun h0 ↦ hQ_ne (by simp [hu, h0])
      have hQ_tot : Q.totalDegree = 4 := by
        refine le_antisymm ?_ ?_
        · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
          · simp
          · refine le_trans (totalDegree_mul _ _) ?_
            refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
            simp [totalDegree_C]
        · have hQ_mon : Q = monomial (Finsupp.single 0 4) 1 +
              monomial (Finsupp.single 1 3 + Finsupp.single 2 1) (14 / 3 : ℂ) := by
            dsimp only [Q]
            rw [X_pow_eq_monomial, X_pow_eq_monomial, hX_mon 2, C_mul_monomial,
              monomial_mul_monomial, mul_one, mul_one]
          have hmem : Finsupp.single 0 4 ∈ Q.support := by
            rw [mem_support_iff, hQ_mon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              coeff_monomial, coeff_monomial,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ by have := congrArg (· 0) h; simp at this), add_zero]
            exact one_ne_zero
          simpa using le_totalDegree hmem
      have htot := congrArg totalDegree hu
      rw [hQ_tot, totalDegree_mul_of_isDomain (mul_ne_zero hq_ne hq_ne) hv_ne,
        totalDegree_mul_of_isDomain hq_ne hq_ne] at htot
      have hline : ∀ (π : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ),
          IsCoprime (π Q) (Polynomial.derivative (π Q)) → (π q).natDegree = 0 := by
        intro π hcop
        have hπ_eq : π Q = π q * π q * π v := by rw [hu, map_mul, map_mul]
        have hdvd_P : π q ∣ π Q := ⟨π q * π v, by rw [hπ_eq]; ring⟩
        have hdvd_dP : π q ∣ Polynomial.derivative (π Q) := by
          rw [hπ_eq, Polynomial.derivative_mul, Polynomial.derivative_mul]
          exact ⟨2 * Polynomial.derivative (π q) * π v + π q * Polynomial.derivative (π v), by ring⟩
        exact Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' hdvd_P hdvd_dP)
      let π₀ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.X, 1, 1]
      let π₁ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ := aeval ![1, Polynomial.X, 1]
      let π₂ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ := aeval ![1, 1, Polynomial.X]
      have hdeg0 : (π₀ q).natDegree = 0 := by
        refine hline π₀ ⟨Polynomial.C (3 / 14 : ℂ), -Polynomial.C (3 / 56 : ℂ) * Polynomial.X, ?_⟩
        simp only [π₀, Q, map_add, map_pow, map_mul, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, vec3_two, aeval_C, Polynomial.algebraMap_eq, one_pow,
          mul_one, Polynomial.derivative_C, Polynomial.derivative_X_pow, Nat.cast_ofNat,
          Nat.reduceSub, add_zero]
        calc Polynomial.C (3 / 14 : ℂ) * (Polynomial.X ^ 4 + Polynomial.C (14 / 3 : ℂ)) +
              -Polynomial.C (3 / 56 : ℂ) * Polynomial.X * (Polynomial.C 4 * Polynomial.X ^ 3)
            = (Polynomial.C (3 / 14 : ℂ) - Polynomial.C (3 / 56 : ℂ) * Polynomial.C 4) *
                Polynomial.X ^ 4 + Polynomial.C (3 / 14 : ℂ) * Polynomial.C (14 / 3 : ℂ) := by
              ring
          _ = 1 := by simp only [← map_mul, ← map_sub]; norm_num
      have hdeg1 : (π₁ q).natDegree = 0 := by
        refine hline π₁ ⟨1, -Polynomial.C (1 / 3 : ℂ) * Polynomial.X, ?_⟩
        simp only [π₁, Q, map_add, map_pow, map_mul, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, vec3_two, aeval_C, Polynomial.algebraMap_eq, one_pow,
          mul_one, Polynomial.derivative_one, Polynomial.derivative_C, Polynomial.derivative_mul,
          Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.reduceSub]
        calc 1 * (1 + Polynomial.C (14 / 3 : ℂ) * Polynomial.X ^ 3) +
              -Polynomial.C (1 / 3 : ℂ) * Polynomial.X *
                (0 +
                  (0 * Polynomial.X ^ 3 +
                    Polynomial.C (14 / 3 : ℂ) * (Polynomial.C 3 * Polynomial.X ^ 2)))
            = 1 + (Polynomial.C (14 / 3 : ℂ) -
                Polynomial.C (1 / 3 : ℂ) * Polynomial.C (14 / 3 : ℂ) * Polynomial.C 3) *
                Polynomial.X ^ 3 := by
              ring
          _ = 1 := by simp only [← map_mul, ← map_sub]; norm_num
      have hdeg2 : (π₂ q).natDegree = 0 := by
        refine hline π₂ ⟨0, Polynomial.C (3 / 14 : ℂ), ?_⟩
        simp only [π₂, Q, map_add, map_pow, map_mul, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, vec3_two, aeval_C, Polynomial.algebraMap_eq, one_pow,
          mul_one, Polynomial.derivative_C, Polynomial.derivative_mul, zero_add, zero_mul]
        ext n; simp [Polynomial.coeff_C, Polynomial.coeff_one]
      by_cases hqt0 : q.totalDegree = 0
      · have hqc := totalDegree_eq_zero_iff_eq_C.mp hqt0
        have hc0_ne : q.coeff 0 ≠ 0 := fun hc0 ↦ hq_ne (by rw [hqc, hc0, map_zero])
        exact hqc ▸ (IsUnit.mk0 (q.coeff 0) hc0_ne).map C
      · exfalso
        by_cases hqt2 : q.totalDegree = 2
        · have hvt0 : v.totalDegree = 0 := by omega
          have hvc := totalDegree_eq_zero_iff_eq_C.mp hvt0
          have hπ0_eq : π₀ Q = π₀ q * π₀ q * π₀ v := by rw [hu, map_mul, map_mul]
          have hπ0_Q : π₀ Q = Polynomial.X ^ 4 + Polynomial.C (14 / 3 : ℂ) := by
            simp [π₀, Q, Polynomial.algebraMap_eq]
          have hπ0_v : π₀ v = Polynomial.C (v.coeff 0) := by
            rw [hvc]; simp [π₀, Polynomial.algebraMap_eq]
          have hdeg_lhs : (π₀ Q).natDegree = 4 := by
            rw [hπ0_Q]; compute_degree!
          have hdeg_rhs : (π₀ q * π₀ q * π₀ v).natDegree = 0 := by
            rw [hπ0_v]
            have h1 := Polynomial.natDegree_mul_le
              (p := π₀ q * π₀ q) (q := Polynomial.C (v.coeff 0))
            have h2 := Polynomial.natDegree_mul_le (p := π₀ q) (q := π₀ q)
            rw [Polynomial.natDegree_C] at h1
            rw [hdeg0] at h2
            exact le_antisymm (h1.trans (by omega)) (Nat.zero_le _)
          rw [hπ0_eq, hdeg_rhs] at hdeg_lhs
          exact absurd hdeg_lhs (by decide)
        · have hqt1 : q.totalDegree = 1 := by omega
          have hcoeff_lin : ∀ k : Fin 3, q.coeff (Finsupp.single k 1) = 0 := by
            have hlin_eval : ∀ (k : Fin 3) (π : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ),
                π (X k) = Polynomial.X → (∀ j ≠ k, π (X j) = 1) → (π q).natDegree = 0 →
                q.coeff (Finsupp.single k 1) = 0 := by
              intro k π hπk hπj hdeg_π
              have hc1 : (π q).coeff 1 = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hcoeff_finset : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → Polynomial ℂ),
                  (∑ x ∈ s, f x).coeff 1 = ∑ x ∈ s, (f x).coeff 1 := fun s f ↦ by
                induction s using Finset.induction_on <;> simp [*]
              rw [q.as_sum, map_sum, hcoeff_finset] at hc1
              have hsum1 : (∑ d ∈ q.support,
                  (π (monomial d (q.coeff d))).coeff 1) = q.coeff (Finsupp.single k 1) := by
                have hterm : ∀ d ∈ q.support,
                    (π (monomial d (q.coeff d))).coeff 1 =
                      if d = Finsupp.single k 1 then q.coeff (Finsupp.single k 1) else 0 := by
                  intro d hd
                  have hd_le : d.sum (fun _ m ↦ m) ≤ 1 :=
                    hqt1 ▸ le_totalDegree hd
                  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hd_le
                  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes,
                    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                    map_prod, Polynomial.algebraMap_eq]
                  have hprod : (∏ j : Fin 3, π (X j ^ d j)) = Polynomial.X ^ d k := by
                    rw [Finset.prod_eq_single k]
                    · rw [map_pow, hπk]
                    · intro j _ hjk
                      rw [map_pow, hπj j hjk, one_pow]
                    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
                  rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                  by_cases hdk : d k = 1
                  · have hd_eq : d = Finsupp.single k 1 := by
                      refine Finsupp.ext fun j ↦ ?_
                      by_cases hjk : j = k
                      · subst hjk; simp [hdk]
                      · have hdj : d j = 0 := by
                          fin_cases k <;> fin_cases j <;> simp at hjk hdk hd_le ⊢ <;> omega
                        simp [hjk, hdj]
                    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdk.symm h),
                      ite_eq_left_iff.mpr (fun h ↦ absurd hd_eq h), hd_eq]
                    exact mul_one _
                  · have hdk0 : d k = 0 := by
                      fin_cases k <;> simp at hd_le hdk ⊢ <;> omega
                    have hd_ne : d ≠ Finsupp.single k 1 := fun h ↦ by
                      have := congrArg (· k) h; simp [hdk0] at this
                    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdk),
                      ite_eq_right_iff.mpr (fun h ↦ absurd h hd_ne)]
                    exact mul_zero _
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
                split_ifs with hmem
                · rfl
                · exact (notMem_support_iff.mp hmem).symm
              exact hsum1.symm.trans hc1
            intro k; fin_cases k
            · exact hlin_eval 0 π₀ (by simp [π₀]) (fun j hj ↦ by fin_cases j <;> simp [π₀] at hj ⊢)
                hdeg0
            · exact hlin_eval 1 π₁ (by simp [π₁]) (fun j hj ↦ by fin_cases j <;> simp [π₁] at hj ⊢)
                hdeg1
            · exact hlin_eval 2 π₂ (by simp [π₂]) (fun j hj ↦ by fin_cases j <;> simp [π₂] at hj ⊢)
                hdeg2
          have hq_const : q = C (q.coeff 0) := by
            ext d
            by_cases hd0 : d = 0
            · subst hd0; simp
            · rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd0)]
              by_contra hcd
              have hd_mem := mem_support_iff.mpr hcd
              have hd_le : d.sum (fun _ m ↦ m) ≤ 1 := hqt1 ▸ le_totalDegree hd_mem
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hd_le
              have hd_ne : d 0 + d 1 + d 2 ≠ 0 := fun hsum ↦ hd0 (Finsupp.ext fun j ↦ by
                fin_cases j <;> simp <;> omega)
              have hcases : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨
                  d = Finsupp.single 2 1 := by
                by_cases h0 : d 0 = 1
                · left; ext j; fin_cases j <;> simp <;> omega
                · by_cases h1 : d 1 = 1
                  · right; left; ext j; fin_cases j <;> simp <;> omega
                  · right; right; ext j; fin_cases j <;> simp <;> omega
              rcases hcases with rfl | rfl | rfl <;> exact hcd (hcoeff_lin _)
          have hqt0' : q.totalDegree = 0 := by rw [hq_const]; exact totalDegree_C _
          exact hqt0 hqt0'
    intro q ⟨u, hu⟩
    by_cases hqX0 : (X 0 : MvPolynomial (Fin 3) ℂ) ∣ q
    · exfalso
      obtain ⟨w, rfl⟩ := hqX0
      have hX02 : (X 0 : MvPolynomial (Fin 3) ℂ) * X 0 ∣ X 0 * Q := ⟨w * w * u, by rw [hu]; ring⟩
      obtain ⟨z, hz⟩ := hX02
      exact hnot_X0 ⟨z, mul_left_cancel₀ (X_ne_zero 0) (by linear_combination hz)⟩
    · have hX0_qu : (X 0 : MvPolynomial (Fin 3) ℂ) ∣ q * q * u := ⟨Q, hu.symm⟩
      have hψ0_qu : ψ0 q * ψ0 q * ψ0 u = 0 := by
        rw [← map_mul, ← map_mul, (hψ0_iff _).mpr hX0_qu]
      have hψ0_q_ne : ψ0 q ≠ 0 := fun h0 ↦ hqX0 ((hψ0_iff q).mp h0)
      have hψ0_u0 : ψ0 u = 0 := by
        rcases mul_eq_zero.mp hψ0_qu with hq2 | hu0
        · rcases mul_eq_zero.mp hq2 with h0 | h0 <;> exact absurd h0 hψ0_q_ne
        · exact hu0
      obtain ⟨v, rfl⟩ := (hψ0_iff u).mp hψ0_u0
      exact hQ_sq q ⟨v, mul_left_cancel₀ (X_ne_zero 0) (by linear_combination hu)⟩
  have hFperp := apolarAnnihilator_multivariateBinomial (K := ℂ) (by decide : 2 ≤ 2)
    (a := a) (b := b) (fun i ↦ by fin_cases i <;> decide) rfl ⟨0, by decide⟩
  have hG_hom :
      (C (14 / 3 : ℂ) * X 0 * X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 5 := by
    rw [mul_assoc, mul_assoc]
    exact ((isHomogeneous_X ℂ 0).mul
      ((isHomogeneous_X_pow 1 3).mul (isHomogeneous_X ℂ 2))).C_mul (14 / 3 : ℂ)
  have hG_deg : (C (14 / 3 : ℂ) * X 0 * X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) ℂ).degreeOf 0 < 5 := by
    refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_mul_le _ _ _) _) ?_
    refine lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_right (degreeOf_mul_le _ _ _) _) _) ?_
    simp [degreeOf_C, degreeOf_X_self, degreeOf_X_pow_of_ne, degreeOf_X_of_ne]
  have hrk := (waringRank_quasiMonomial_of_squarefree (K := ℂ) (n := 2) (d := 15)
    (a := ![5, 6, 7]) (by decide)
    (by simpa [Fin.sum_univ_three, a, b] using
      isHomogeneous_multivariateBinomial (R := ℂ) (a := a) (b := b) rfl)
    hG_hom hG_deg (fun j ↦ by fin_cases j <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
    (by
      rw [hFperp]; congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp only [List.length_ofFn] at hi1
      interval_cases i <;> simp [hgen_val, a, b])
    (hgen_val ▸ hsq)).1
  rw [Fin.prod_univ_one] at hrk
  refine ⟨hsq, hrk.trans (by decide), by norm_num [a, b]⟩

/-- **Erratum witness for `\label{Thm:BinomialRank}` (positivity of tail exponents `a_j ≥ 1`)**:
for `k = 2`, `r = 1` (`n = 3`), `a = ![5, 1, 2]`, `b = ![3, 2, 1]`, `aTail = ![0]` over `ℂ`,
`fullBinomialForm ℂ a b aTail` is independent of `x_3` and has `waringRank ... 11 = 24`, whereas
including `aTail 0 + 1 = 1` in `λ` gives `96 ≠ 24`. -/
theorem counterexample_binomialRank_aTail_zero :
    let a : Fin 3 → ℕ := ![5, 1, 2]
    let b : Fin 3 → ℕ := ![3, 2, 1]
    let aTail : Fin 1 → ℕ := ![0]
    waringRank (fullBinomialForm ℂ a b aTail) 11 = 24 ∧
      ((a 0 + 1) * (a 1 + b 1 + 1) * (a 2 + b 2 + 1) * (aTail 0 + 1)) /
        binomialRankTrueLambda a b aTail = 96 := by
  let a : Fin 3 → ℕ := ![5, 1, 2]
  let b : Fin 3 → ℕ := ![3, 2, 1]
  let aTail : Fin 1 → ℕ := ![0]
  have hm0 := binomialMinRatio_eq_zero_of_zero (by decide : a 1 / b 1 = 0)
  have hhom : IsHomogeneous (binomialQuasiMonomialGen (by decide : 2 ≤ 2) ℂ a b) 6 := by
    rw [binomialQuasiMonomialGen_def, hm0]
    refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    interval_cases j
    · simpa [a, b] using isHomogeneous_X_pow (R := ℂ) 0 6
    · have h1 :
          ((∏ i : Fin 2, (X i.succ : MvPolynomial (Fin 3) ℂ) ^ b i.succ) ^ 1).IsHomogeneous
            3 := by
        rw [pow_one, Fin.prod_univ_two]
        simpa [b] using (isHomogeneous_X_pow (R := ℂ) 1 2).mul (isHomogeneous_X_pow (R := ℂ) 2 1)
      simpa [a, b] using ((isHomogeneous_X_pow (R := ℂ) 0 3).C_mul _).mul h1
  have hnsq : ¬ Squarefree (binomialQuasiMonomialGen (by decide : 2 ≤ 2) ℂ a b) := by
    rw [not_squarefree_iff_exists_isHomogeneous_sq_mul hhom]
    refine ⟨1, X 0, ∑ j ∈ Finset.range 2,
      C (((binomialA0 a b : ℂ) / (binomialA1 a b : ℂ)) ^ j) *
        X 0 ^ (4 - j * 3) * (∏ i : Fin 2, X i.succ ^ b i.succ) ^ j,
      isHomogeneous_X ℂ 0, le_rfl, ?_⟩
    rw [binomialQuasiMonomialGen_def, hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : a 0 + 1 - j * b 0 = 2 + (4 - j * 3) := by interval_cases j <;> decide
    rw [hexp, pow_add (X 0), ← mul_assoc, ← mul_assoc]; ring
  have hrk0 := waringRank_binomial_completeIntersection (K := ℂ) (by decide : 2 ≤ 2)
    (a := a) (b := b) (aTail := ![])
    (fun i ↦ by fin_cases i <;> decide) rfl
    ⟨0, by decide⟩ (fun j ↦ j.elim0) hnsq
  have hdeg0 : ((∑ i : Fin 3, a i + b 0) + ∑ j : Fin 0, (![] : Fin 0 → ℕ) j) = 11 := by
    simp [Fin.sum_univ_three, a, b]
  have hlam0 : binomialRankTrueLambda a b ![] = 4 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun u _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (Fin.castAdd 0 1))).trans (by decide)
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ j.elim0) u
      fin_cases i <;> decide
  rw [hdeg0, hlam0, Fin.prod_univ_two, Fin.prod_univ_zero] at hrk0
  have hrk_base : waringRank (multivariateBinomial ℂ a b) 11 = 24 := by
    let embEquiv : Fin 3 ≃ Fin (3 + 0) :=
      (Equiv.sumEmpty (Fin 3) (Fin 0)).symm.trans finSumFinEquiv
    have hform0 : fullBinomialForm ℂ a b ![] =
        rename embEquiv (multivariateBinomial ℂ a b) := by
      rw [fullBinomialForm_def, extendWithTailMonomial_def, disjointProdFin_def, disjointProd_def]
      simp [embEquiv, Equiv.sumEmpty]
    rw [hform0, waringRank_rename_equiv] at hrk0
    exact hrk0.trans (by norm_num [a, b])
  let embL : Fin 3 → Fin (3 + 1) := finSumFinEquiv ∘ Sum.inl
  have hform_eq : fullBinomialForm ℂ a b aTail = rename embL (multivariateBinomial ℂ a b) := by
    rw [fullBinomialForm_def, extendWithTailMonomial_def, disjointProdFin_def, disjointProd_def]
    simp [aTail, embL]
  have hle_emb : waringRank (fullBinomialForm ℂ a b aTail) 11 ≤ 24 := by
    have hhom11 : (multivariateBinomial ℂ a b).IsHomogeneous 11 := by
      have h0 := isHomogeneous_multivariateBinomial (R := ℂ) (a := a) (b := b) rfl
      have hdeg : ∑ i, a i + b 0 = 11 := by decide
      rw [hdeg] at h0
      exact h0
    obtain ⟨α, v, hv_ne, hdec⟩ := hasWaringDecomp_waringRank hhom11
    let eRk : Fin 24 ≃ Fin (waringRank (multivariateBinomial ℂ a b) 11) :=
      finCongr hrk_base.symm
    let vEmb : Fin 24 → Fin (3 + 1) → ℂ := fun j s ↦
      Sum.elim (v (eRk j)) (fun _ ↦ 0) (finSumFinEquiv.symm s)
    refine waringRank_le_of_hasWaringDecomp
      ⟨fun j ↦ α (eRk j), vEmb, fun j h0 ↦ hv_ne (eRk j) (funext fun i ↦ ?_), ?_⟩
    · have := congrFun h0 (embL i)
      simpa [vEmb, embL] using this
    · conv_lhs => rw [hform_eq, hdec]
      rw [map_sum, ← Fintype.sum_equiv eRk _ _ fun _ ↦ rfl]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, rename_C, map_pow]
      congr 2
      simp only [linearForm_def, map_sum, map_mul, rename_C, rename_X]
      conv_rhs => rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [vEmb, embL]
  have hge_emb : 24 ≤ waringRank (fullBinomialForm ℂ a b aTail) 11 := by
    let π := aeval (R := ℂ) fun s : Fin (3 + 1) ↦
      Sum.elim X (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 3) ℂ)) (finSumFinEquiv.symm s)
    have hπ_back : π (fullBinomialForm ℂ a b aTail) = multivariateBinomial ℂ a b := by
      rw [hform_eq]
      induction multivariateBinomial ℂ a b using MvPolynomial.induction_on with
      | C c => simp [π]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | mul_X x s hx => rw [map_mul, map_mul, hx, rename_X]; simp [π, embL]
    rw [← hrk_base, ← hπ_back]
    by_contra hlt
    have hhom11 : (fullBinomialForm ℂ a b aTail).IsHomogeneous 11 := by
      rw [hform_eq]
      intro s hs; by_contra hd; apply hs
      rw [coeff_rename_eq_zero]; intro m' hm'; subst hm'
      rw [coeff_rename_mapDomain embL (finSumFinEquiv.injective.comp Sum.inl_injective)] at hs
      have h1 : (multivariateBinomial ℂ a b).IsHomogeneous 11 := by
        have h0 := isHomogeneous_multivariateBinomial (R := ℂ) (a := a) (b := b) rfl
        have hdeg : ∑ i, a i + b 0 = 11 := by decide
        rw [hdeg] at h0
        exact h0
      have h2 := h1 hs; simp only [Finsupp.weight_apply, smul_eq_mul] at hd h2
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)] at hd
      exact False.elim (hd h2)
    obtain ⟨α, v, _, hdec⟩ := hasWaringDecomp_waringRank hhom11
    let r := waringRank (fullBinomialForm ℂ a b aTail) 11
    let vProj : Fin r → Fin 3 → ℂ := fun j s ↦ v j (embL s)
    let active : Finset (Fin r) := Finset.univ.filter fun j ↦ vProj j ≠ 0
    let eAct : active ≃ Fin active.card := active.equivFin
    have hπ_lin : ∀ j : Fin r, π (linearForm (v j)) = linearForm (vProj j) := fun j ↦ by
      simp only [π, linearForm_def, vProj, Fin.sum_univ_add, Fin.sum_univ_one]
      rw [map_add, map_sum]
      simp only [map_mul, aeval_C, algebraMap_eq, aeval_X]
      have hL : ∀ x : Fin 3, finSumFinEquiv.symm (Fin.castAdd 1 x) = Sum.inl x := fun x ↦
        finSumFinEquiv.symm_apply_apply (Sum.inl x)
      have hR : Sum.elim (X : Fin 3 → MvPolynomial (Fin 3) ℂ) (fun _ : Fin 1 ↦ 0)
          (finSumFinEquiv.symm (Fin.natAdd 3 (0 : Fin 1))) = 0 := rfl
      simp only [hL, hR, embL, Sum.elim_inl, mul_zero, add_zero, Fin.sum_univ_three]
      rfl
    have hle_act : waringRank (π (fullBinomialForm ℂ a b aTail)) 11 ≤ active.card := by
      refine waringRank_le_of_hasWaringDecomp
        ⟨fun u ↦ α (eAct.symm u).1, fun u ↦ vProj (eAct.symm u).1,
          fun u ↦ (Finset.mem_filter.mp (eAct.symm u).2).2, ?_⟩
      calc π (fullBinomialForm ℂ a b aTail)
          = ∑ j : Fin r, C (α j) * linearForm (vProj j) ^ 11 := by
            conv_lhs => rw [hdec]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, map_pow, hπ_lin]
            simp [π]
        _ = ∑ j ∈ active, C (α j) * linearForm (vProj j) ^ 11 := by
            rw [← Finset.sum_subset (Finset.subset_univ active)]
            intro j _ hj_not
            have hv0 : vProj j = 0 := by simpa [active] using hj_not
            simp [hv0, linearForm_def]
        _ = ∑ u : Fin active.card,
              C (α (eAct.symm u).1) * linearForm (vProj (eAct.symm u).1) ^ 11 := by
            rw [← active.sum_coe_sort (fun j ↦ C (α j) * linearForm (vProj j) ^ 11)]
            exact (Fintype.sum_equiv eAct.symm _ _ fun _ ↦ rfl).symm
    have hcard_le : active.card ≤ r :=
      (Finset.card_le_univ active).trans (by simp [r])
    omega
  refine ⟨le_antisymm hle_emb hge_emb, ?_⟩
  have hlam : binomialRankTrueLambda a b aTail = 1 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun u _ ↦ ?_)
    · exact (Finset.inf'_le _ (Finset.mem_univ (Fin.natAdd 3 0))).trans (by decide)
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · fin_cases i <;> decide
      · fin_cases j; decide
  rw [hlam]
  norm_num [a, b, aTail]

/-- The four-variable octic-times-sextic binomial form
`F = x_0^2 x_1^3 x_2^3 x_3^4 (x_0^6 - x_1^4 x_2 x_3)` of Example 4.7 over `ℂ`. -/
noncomputable def example47Form : MvPolynomial (Fin 4) ℂ :=
  multivariateBinomial ℂ (![2, 3, 3, 4] : Fin 4 → ℕ) (![6, 4, 1, 1] : Fin 4 → ℕ)

/-- In Example 4.7, `q = ⌊3 / 6⌋ = 0` so `\label{Thm:BinomialAnnihilator}` does not apply:
`X_0^3 ∉ apolarAnnihilator example47Form`. -/
theorem not_mem_apolarAnnihilator_example47Form_X0_cubed :
    (X 0 ^ 3 : MvPolynomial (Fin 4) ℂ) ∉ apolarAnnihilator example47Form := by
  intro hmem
  rw [mem_apolarAnnihilator_iff, example47Form, multivariateBinomial_eq_sub_monomial] at hmem
  have hX0_3 : (X 0 : MvPolynomial (Fin 4) ℂ) ^ 3 = monomial (mvExp 3 ![0, 0, 0]) 1 := by
    rw [monomial_mvExp]; simp [Fin.prod_univ_three]
  have ha1 : (fun i : Fin 3 ↦ (![2, 3, 3, 4] : Fin 4 → ℕ) i.succ) = ![3, 3, 4] := by
    ext i; fin_cases i <;> rfl
  have ha2 : (fun i : Fin 3 ↦ (![2, 3, 3, 4] : Fin 4 → ℕ) i.succ +
      (![6, 4, 1, 1] : Fin 4 → ℕ) i.succ) = ![7, 4, 5] := by
    ext i; fin_cases i <;> rfl
  rw [hX0_3, ha1, ha2, map_sub, diffOp_monomial_mvExp, diffOp_monomial_mvExp] at hmem
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩ h),
    ite_eq_right_iff.mpr (by rintro ⟨h0, _⟩; revert h0; decide), sub_zero] at hmem
  have hc := congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff (mvExp 5 ![3, 3, 4])) hmem
  have hexp_eq : (mvExp ((![2, 3, 3, 4] : Fin 4 → ℕ) 0 + (![6, 4, 1, 1] : Fin 4 → ℕ) 0 - 3)
      fun i : Fin 3 ↦ (![3, 3, 4] : Fin 3 → ℕ) i - (![0, 0, 0] : Fin 3 → ℕ) i) =
      mvExp 5 ![3, 3, 4] := by
    ext j; fin_cases j <;> rfl
  rw [coeff_smul, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hexp_eq h),
    AddMonoidAlgebra.coeff_zero, smul_eq_mul, mul_one] at hc
  norm_num [Nat.descFactorial, Fin.prod_univ_three] at hc

/-- **Unconditional Waring rank bounds in Example 4.7**: for
`example47Form = x_0^2 x_1^3 x_2^3 x_3^4 (x_0^6 - x_1^4 x_2 x_3) ∈ ℂ[x_0, x_1, x_2, x_3]_{18}`,
since `q = ⌊3 / 6⌋ = 0`, `\label{Thm:BinomialAnnihilator}` and `\label{Thm:BinomialRank}` do not
apply; splitting into the two constituent monomials (`rk = 180` and `rk = 240`) and a degree-13
catalecticant minor yields `18 ≤ waringRank example47Form 18 ≤ 420`. -/
theorem waringRank_example47Form_bounds :
    18 ≤ waringRank example47Form 18 ∧ waringRank example47Form 18 ≤ 420 := by
  let a : Fin 4 → ℕ := ![2, 3, 3, 4]
  let b : Fin 4 → ℕ := ![6, 4, 1, 1]
  have hF_eq : example47Form =
      monomial (mvExp 8 ![3, 3, 4]) 1 - monomial (mvExp 2 ![7, 4, 5]) 1 := by
    have ha1 : (fun i : Fin 3 ↦ a i.succ) = ![3, 3, 4] := by ext i; fin_cases i <;> rfl
    have ha2 : (fun i : Fin 3 ↦ a i.succ + b i.succ) = ![7, 4, 5] := by ext i; fin_cases i <;> rfl
    rw [example47Form, multivariateBinomial_eq_sub_monomial, ha1, ha2]
    rfl
  have hF_hom : example47Form.IsHomogeneous 18 := by
    simpa [example47Form, Fin.sum_univ_four, a, b] using
      isHomogeneous_multivariateBinomial (R := ℂ) (a := a) (b := b) rfl
  have hle : waringRank example47Form 18 ≤ 420 := by
    let M₁ : MvPolynomial (Fin 4) ℂ := ∏ j : Fin 4, X j ^ (![8, 3, 3, 4] : Fin 4 → ℕ) j
    let M₂ : MvPolynomial (Fin 4) ℂ := ∏ j : Fin 4, X j ^ (![2, 7, 4, 5] : Fin 4 → ℕ) j
    have hM₁_eq : M₁ = monomial (mvExp 8 ![3, 3, 4]) 1 := by
      rw [monomial_mvExp]; simp [M₁, Fin.prod_univ_four, Fin.prod_univ_three, mul_assoc]
    have hM₂_eq : M₂ = monomial (mvExp 2 ![7, 4, 5]) 1 := by
      rw [monomial_mvExp]; simp [M₂, Fin.prod_univ_four, Fin.prod_univ_three, mul_assoc]
    have hM_diff : example47Form = M₁ + -M₂ := by
      rw [hF_eq, ← hM₁_eq, ← hM₂_eq, sub_eq_add_neg]
    have hM₁_hom : M₁.IsHomogeneous 18 :=
      (by decide : (∑ j : Fin 4, (![8, 3, 3, 4] : Fin 4 → ℕ) j) = 18) ▸
        IsHomogeneous.prod _ _ _ fun j _ ↦ isHomogeneous_X_pow j _
    have hM₂_hom : M₂.IsHomogeneous 18 :=
      (by decide : (∑ j : Fin 4, (![2, 7, 4, 5] : Fin 4 → ℕ) j) = 18) ▸
        IsHomogeneous.prod _ _ _ fun j _ ↦ isHomogeneous_X_pow j _
    have hrk₁ : waringRank M₁ 18 = 180 := by
      let p0 : MvPolynomial (Fin 4) ℂ := X 0 ^ 9
      let p1 : MvPolynomial (Fin 4) ℂ := X 1 ^ 4
      let p2 : MvPolynomial (Fin 4) ℂ := X 2 ^ 4
      let p3 : MvPolynomial (Fin 4) ℂ := X 3 ^ 5
      let f₁ : Fin 4 → MvPolynomial (Fin 4) ℂ := ![p1, p2, p3, p0]
      let d₁ : Fin 4 → ℕ := ![4, 4, 5, 9]
      have hf₁_hom : ∀ i, (f₁ i).IsHomogeneous (d₁ i) := fun i ↦ by
        fin_cases i <;> exact isHomogeneous_X_pow _ _
      have hlist_orig : (List.ofFn fun j : Fin 4 ↦
          (X j : MvPolynomial (Fin 4) ℂ) ^ ((![8, 3, 3, 4] : Fin 4 → ℕ) j + 1)) =
          [p0, p1, p2, p3] := by
        simp [List.ofFn_succ, p0, p1, p2, p3]
      have hlist_f₁ : List.ofFn f₁ = [p1, p2, p3, p0] := by
        simp [List.ofFn_succ, f₁]
      have hperm : [p0, p1, p2, p3].Perm [p1, p2, p3, p0] :=
        ((List.Perm.swap p0 p1 [p2, p3]).symm.trans
          (List.Perm.cons p1 (List.Perm.swap p0 p2 [p3]).symm)).trans
          (List.Perm.cons p1 (List.Perm.cons p2 (List.Perm.swap p0 p3 []).symm))
      have hreg₁ : IsRegular (MvPolynomial (Fin 4) ℂ) (List.ofFn f₁) := by
        rw [hlist_f₁]
        have hreg0 := isRegular_list_X_pow (K := ℂ)
          (fun j : Fin 4 ↦ (![8, 3, 3, 4] : Fin 4 → ℕ) j + 1)
          (fun j ↦ by fin_cases j <;> decide)
        rw [hlist_orig] at hreg0
        exact hreg0.of_perm_of_gradedRing (homogeneousSubmodule (Fin 4) ℂ) hperm fun r hr ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, isHomogeneous_X_pow _ _⟩
      have hperp₁ : apolarAnnihilator M₁ = Ideal.ofList (List.ofFn f₁) := by
        rw [apolarAnnihilator_prod_X_pow, hlist_orig, hlist_f₁]
        exact Ideal.ofList_eq_of_perm hperm
      obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection hM₁_hom hf₁_hom
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
        hreg₁ hperp₁ (k := 0) (by
          dsimp only [f₁, p1, Matrix.cons_val_zero]
          rw [not_squarefree_iff_exists_isHomogeneous_sq_mul (isHomogeneous_X_pow 1 4)]
          exact ⟨1, X 1, X 1 ^ 2, isHomogeneous_X ℂ 1, le_rfl, by ring⟩)
        (isReduced_proj_prefixHomogIdeal_zero hf₁_hom hreg₁)
      exact hrk.trans (by decide)
    have hrk₂ : waringRank M₂ 18 = 240 := by
      let q0 : MvPolynomial (Fin 4) ℂ := X 0 ^ 3
      let q1 : MvPolynomial (Fin 4) ℂ := X 1 ^ 8
      let q2 : MvPolynomial (Fin 4) ℂ := X 2 ^ 5
      let q3 : MvPolynomial (Fin 4) ℂ := X 3 ^ 6
      let f₂ : Fin 4 → MvPolynomial (Fin 4) ℂ := ![q0, q2, q3, q1]
      let d₂ : Fin 4 → ℕ := ![3, 5, 6, 8]
      have hf₂_hom : ∀ i, (f₂ i).IsHomogeneous (d₂ i) := fun i ↦ by
        fin_cases i <;> exact isHomogeneous_X_pow _ _
      have hlist_orig : (List.ofFn fun j : Fin 4 ↦
          (X j : MvPolynomial (Fin 4) ℂ) ^ ((![2, 7, 4, 5] : Fin 4 → ℕ) j + 1)) =
          [q0, q1, q2, q3] := by
        simp [List.ofFn_succ, q0, q1, q2, q3]
      have hlist_f₂ : List.ofFn f₂ = [q0, q2, q3, q1] := by
        simp [List.ofFn_succ, f₂]
      have hperm₂ : [q0, q1, q2, q3].Perm [q0, q2, q3, q1] :=
        List.Perm.cons q0 ((List.Perm.swap q1 q2 [q3]).symm.trans
          (List.Perm.cons q2 (List.Perm.swap q1 q3 []).symm))
      have hreg₂ : IsRegular (MvPolynomial (Fin 4) ℂ) (List.ofFn f₂) := by
        rw [hlist_f₂]
        have hreg0 := isRegular_list_X_pow (K := ℂ)
          (fun j : Fin 4 ↦ (![2, 7, 4, 5] : Fin 4 → ℕ) j + 1)
          (fun j ↦ by fin_cases j <;> decide)
        rw [hlist_orig] at hreg0
        exact hreg0.of_perm_of_gradedRing (homogeneousSubmodule (Fin 4) ℂ) hperm₂ fun r hr ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, isHomogeneous_X_pow _ _⟩
      have hperp₂ : apolarAnnihilator M₂ = Ideal.ofList (List.ofFn f₂) := by
        rw [apolarAnnihilator_prod_X_pow, hlist_orig, hlist_f₂]
        exact Ideal.ofList_eq_of_perm hperm₂
      obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection hM₂_hom hf₂_hom
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
        hreg₂ hperp₂ (k := 0) (by
          dsimp only [f₂, q0, Matrix.cons_val_zero]
          rw [not_squarefree_iff_exists_isHomogeneous_sq_mul (isHomogeneous_X_pow 0 3)]
          exact ⟨1, X 0, X 0, isHomogeneous_X ℂ 0, le_rfl, by ring⟩)
        (isReduced_proj_prefixHomogIdeal_zero hf₂_hom hreg₂)
      exact hrk.trans (by decide)
    obtain ⟨α₁, v₁, hv₁, hdec₁⟩ := hasWaringDecomp_waringRank hM₁_hom
    obtain ⟨α₂, v₂, hv₂, hdec₂⟩ := hasWaringDecomp_waringRank hM₂_hom
    let e₁ : Fin 180 ≃ Fin (waringRank M₁ 18) := finCongr hrk₁.symm
    let e₂ : Fin 240 ≃ Fin (waringRank M₂ 18) := finCongr hrk₂.symm
    refine waringRank_le_of_hasWaringDecomp
      ⟨Fin.append (fun i ↦ α₁ (e₁ i)) (fun j ↦ -α₂ (e₂ j)),
        Fin.append (fun i ↦ v₁ (e₁ i)) (fun j ↦ v₂ (e₂ j)),
        fun i ↦ Fin.addCases
          (motive := fun i ↦ Fin.append (fun k ↦ v₁ (e₁ k)) (fun k ↦ v₂ (e₂ k)) i ≠ 0)
          (fun j ↦ by simpa using hv₁ (e₁ j))
          (fun j ↦ by simpa using hv₂ (e₂ j)) i, ?_⟩
    have hsum₁ : (∑ i : Fin 180, C (α₁ (e₁ i)) * linearForm (v₁ (e₁ i)) ^ 18) = M₁ := by
      rw [Equiv.sum_comp e₁ (fun i ↦ C (α₁ i) * linearForm (v₁ i) ^ 18), ← hdec₁]
    have hsum₂ : (∑ j : Fin 240, C (α₂ (e₂ j)) * linearForm (v₂ (e₂ j)) ^ 18) = M₂ := by
      rw [Equiv.sum_comp e₂ (fun j ↦ C (α₂ j) * linearForm (v₂ j) ^ 18), ← hdec₂]
    calc example47Form
        = M₁ + -M₂ := hM_diff
      _ = (∑ i : Fin 180, C (α₁ (e₁ i)) * linearForm (v₁ (e₁ i)) ^ 18) +
            ∑ j : Fin 240, C (-α₂ (e₂ j)) * linearForm (v₂ (e₂ j)) ^ 18 := by
          rw [hsum₁]
          congr 1
          calc -M₂ = -(∑ j : Fin 240, C (α₂ (e₂ j)) * linearForm (v₂ (e₂ j)) ^ 18) := by rw [hsum₂]
            _ = ∑ j : Fin 240, C (-α₂ (e₂ j)) * linearForm (v₂ (e₂ j)) ^ 18 := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_neg, neg_mul]
      _ = ∑ i : Fin (180 + 240),
            C (Fin.append (fun i ↦ α₁ (e₁ i)) (fun j ↦ -α₂ (e₂ j)) i) *
              linearForm (Fin.append (fun i ↦ v₁ (e₁ i)) (fun j ↦ v₂ (e₂ j)) i) ^ 18 := by
          rw [Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
  refine ⟨?_, hle⟩
  obtain ⟨α, v, _, hdec⟩ := hasWaringDecomp_waringRank hF_hom
  let r := waringRank example47Form 18
  let idx := Fin 3 × Fin 3 × Fin 2
  let eOf : idx → Fin 4 →₀ ℕ := fun t ↦
    mvExp t.1.1 ![t.2.1.1 + 5, t.2.2.1 + 3, 13 - (t.1.1 + (t.2.1.1 + 5) + (t.2.2.1 + 3))]
  let βOf : idx → Fin 4 →₀ ℕ := fun t ↦
    mvExp (2 - t.1.1) ![7 - (t.2.1.1 + 5), 4 - (t.2.2.1 + 3),
      5 - (13 - (t.1.1 + (t.2.1.1 + 5) + (t.2.2.1 + 3)))]
  have hβ_inj : Function.Injective βOf := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ heq
    have h0 := congrArg (· (0 : Fin 4)) heq
    have h1 := congrArg (· (0 : Fin 3).succ) heq
    have h2 := congrArg (· (1 : Fin 3).succ) heq
    simp only [βOf, mvExp_zero, mvExp_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    have ha : a1 = a2 := Fin.ext (by omega)
    have hb : b1 = b2 := Fin.ext (by omega)
    have hc : c1 = c2 := Fin.ext (by omega)
    subst ha; subst hb; subst hc; rfl
  let W : Submodule ℂ (MvPolynomial (Fin 4) ℂ) :=
    Submodule.span ℂ (Set.range fun j : Fin r ↦ (linearForm (v j)) ^ 5)
  have he_hom : ∀ t : idx, (monomial (eOf t) (1 : ℂ)).IsHomogeneous 13 := fun t ↦
    isHomogeneous_monomial 1 (by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_succ, Fin.sum_univ_three]
      simp only [eOf, mvExp_zero, mvExp_succ,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
      omega)
  have hmem_W : ∀ t : idx, monomial (βOf t) (1 : ℂ) ∈ W := fun t ↦ by
    have hdiff_mem : diffOp (monomial (eOf t) (1 : ℂ)) example47Form ∈ W := by
      rw [hdec, map_sum]
      refine W.sum_mem fun j _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, diffOp_linearForm_pow (v j) (he_hom t) (by decide : 13 ≤ 18),
        mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, show 18 - 13 = 5 by decide]
      exact W.smul_mem _ (W.smul_mem _ (W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)))
    let c : ℂ := (((2 : ℕ).descFactorial t.1.1 *
      (7 : ℕ).descFactorial (t.2.1.1 + 5) *
      (4 : ℕ).descFactorial (t.2.2.1 + 3) *
      (5 : ℕ).descFactorial (13 - (t.1.1 + (t.2.1.1 + 5) + (t.2.2.1 + 3))) : ℕ) : ℂ)
    have hdiff_eq : diffOp (monomial (eOf t) (1 : ℂ)) example47Form =
        - (c • monomial (βOf t) 1) := by
      rw [hF_eq, map_sub, diffOp_monomial_mvExp, diffOp_monomial_mvExp]
      have hneg1 : ¬ (t.1.1 ≤ 8 ∧ ∀ i : Fin 3,
          ![t.2.1.1 + 5, t.2.2.1 + 3,
            13 - (t.1.1 + (t.2.1.1 + 5) + (t.2.2.1 + 3))] i ≤ ![3, 3, 4] i) := fun h ↦ by
        have := h.2 0; simp at this
      have hpos2 : t.1.1 ≤ 2 ∧ ∀ i : Fin 3,
          ![t.2.1.1 + 5, t.2.2.1 + 3,
            13 - (t.1.1 + (t.2.1.1 + 5) + (t.2.2.1 + 3))] i ≤ ![7, 4, 5] i :=
        ⟨by omega, fun i ↦ by fin_cases i <;> simp <;> omega⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hpos2 h), zero_sub]
      congr 1
      refine congrArg₂ (· • ·) ?_ ?_
      · simp only [c]
        congr 1
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
        ring
      · exact congrArg (monomial · (1 : ℂ)) (Finsupp.ext fun j ↦ by fin_cases j <;> rfl)
    rw [hdiff_eq] at hdiff_mem
    have hc_ne : c ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero ?_ ?_) ?_) ?_)
      · exact (Nat.descFactorial_pos.mpr (by omega)).ne'
      · exact (Nat.descFactorial_pos.mpr (by omega)).ne'
      · exact (Nat.descFactorial_pos.mpr (by omega)).ne'
      · exact (Nat.descFactorial_pos.mpr (by omega)).ne'
    have hpos_mem := W.neg_mem hdiff_mem
    rw [neg_neg] at hpos_mem
    have h1 := W.smul_mem c⁻¹ hpos_mem
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h1
  have hli : LinearIndependent ℂ (fun t : idx ↦ monomial (βOf t) (1 : ℂ)) :=
    (MvPolynomial.basisMonomials (Fin 4) ℂ).linearIndependent.comp βOf hβ_inj
  have : Module.Finite ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hfin_le : 18 ≤ Module.finrank ℂ W := by
    let fLin : (idx →₀ ℂ) →ₗ[ℂ] W :=
      Finsupp.linearCombination ℂ fun t : idx ↦ ⟨monomial (βOf t) 1, hmem_W t⟩
    have hinj : Function.Injective fLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hc' : (Finsupp.linearCombination ℂ fun t : idx ↦ monomial (βOf t) (1 : ℂ)) c = 0 := by
        have hval := congrArg (Subtype.val : W → MvPolynomial (Fin 4) ℂ) hc
        simpa only [fLin, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
          Submodule.coe_smul, Submodule.coe_zero] using hval
      exact Finsupp.ext (Fintype.linearIndependent_iff.mp hli (fun t ↦ c t) (by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc'))
    have hle_w := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_finsupp_self] at hle_w
    simpa [idx, Fintype.card_prod, Fintype.card_fin] using hle_w
  have hW_le : Module.finrank ℂ W ≤ r := by
    exact (finrank_span_le_card _).trans
      (by simpa [r] using (Finset.card_image_le (f := fun j : Fin r ↦ (linearForm (v j)) ^ 5)
        (s := Finset.univ)))
  exact hfin_le.trans hW_le

/-- In Example 4.7, `apolarAnnihilator example47Form` is not generated by `4` elements (in
particular, it is not a `4`-generator complete intersection). -/
theorem not_exists_four_generators_apolarAnnihilator_example47Form :
    ¬ ∃ g₀ g₁ g₂ g₃ : MvPolynomial (Fin 4) ℂ,
      apolarAnnihilator example47Form = Ideal.span {g₀, g₁, g₂, g₃} := by
  rintro ⟨g₀, g₁, g₂, g₃, hspan⟩
  let m₁ : Fin 4 →₀ ℕ := mvExp 8 ![3, 3, 4]
  let m₂ : Fin 4 →₀ ℕ := mvExp 2 ![7, 4, 5]
  have hF_eq : example47Form = monomial m₁ (1 : ℂ) - monomial m₂ 1 := by
    have ha1 : (fun i : Fin 3 ↦ (![2, 3, 3, 4] : Fin 4 → ℕ) i.succ) = ![3, 3, 4] := by
      ext i; fin_cases i <;> rfl
    have ha2 : (fun i : Fin 3 ↦ (![2, 3, 3, 4] : Fin 4 → ℕ) i.succ +
        (![6, 4, 1, 1] : Fin 4 → ℕ) i.succ) = ![7, 4, 5] := by
      ext i; fin_cases i <;> rfl
    rw [example47Form, multivariateBinomial_eq_sub_monomial, ha1, ha2]
    rfl
  let c₁ : (Fin 4 →₀ ℕ) → ℂ := fun e ↦
    if e ≤ m₁ then ((∏ j : Fin 4, (m₁ j).descFactorial (e j) : ℕ) : ℂ) else 0
  let c₂ : (Fin 4 →₀ ℕ) → ℂ := fun e ↦
    if e ≤ m₂ then ((∏ j : Fin 4, (m₂ j).descFactorial (e j) : ℕ) : ℂ) else 0
  have hc₁_ne : ∀ {e}, e ≤ m₁ → c₁ e ≠ 0 := fun {e} he ↦ by
    simp only [c₁, ite_eq_left he]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (Nat.descFactorial_pos.mpr (he j)).ne')
  have hc₂_ne : ∀ {e}, e ≤ m₂ → c₂ e ≠ 0 := fun {e} he ↦ by
    simp only [c₂, ite_eq_left he]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (Nat.descFactorial_pos.mpr (he j)).ne')
  have hdiff_single : ∀ (e : Fin 4 →₀ ℕ) (d₀ : ℕ) (d : Fin 3 → ℕ),
      diffOp (monomial e (1 : ℂ)) (monomial (mvExp d₀ d) 1) =
        if e ≤ mvExp d₀ d then
          ((∏ j : Fin 4, (mvExp d₀ d j).descFactorial (e j) : ℕ) : ℂ) •
            monomial (mvExp d₀ d - e) 1
        else 0 := fun e d₀ d ↦ by
    have he_eq : e = mvExp (e 0) (fun i : Fin 3 ↦ e i.succ) :=
      Finsupp.ext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    conv_lhs => rw [he_eq]
    rw [diffOp_monomial_mvExp]
    have hiff : (e 0 ≤ d₀ ∧ ∀ i : Fin 3, e i.succ ≤ d i) ↔ e ≤ mvExp d₀ d :=
      ⟨fun ⟨h0, hs⟩ j ↦ Fin.cases h0 hs j, fun hle ↦ ⟨hle 0, fun i ↦ hle i.succ⟩⟩
    by_cases hle : e ≤ mvExp d₀ d
    · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
      refine congrArg₂ (· • ·) ?_ (congrArg (monomial · (1 : ℂ))
        (Finsupp.ext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))
      exact congrArg Nat.cast
        (Fin.prod_univ_succ (fun j : Fin 4 ↦ (mvExp d₀ d j).descFactorial (e j))).symm
    · rw [ite_eq_right (fun h ↦ hle (hiff.mp h)), ite_eq_right hle]
  have hdiff_mon : ∀ e : Fin 4 →₀ ℕ,
      diffOp (monomial e (1 : ℂ)) example47Form =
        c₁ e • monomial (m₁ - e) 1 - c₂ e • monomial (m₂ - e) 1 := fun e ↦ by
    rw [hF_eq, map_sub, hdiff_single, hdiff_single]
    by_cases h1 : e ≤ m₁ <;> by_cases h2 : e ≤ m₂
    · rw [ite_eq_left (show e ≤ mvExp 8 ![3, 3, 4] from h1),
        ite_eq_left (show e ≤ mvExp 2 ![7, 4, 5] from h2)]
      simp only [c₁, c₂, ite_eq_left h1, ite_eq_left h2]
      rfl
    · rw [ite_eq_left (show e ≤ mvExp 8 ![3, 3, 4] from h1),
        ite_eq_right (show ¬ e ≤ mvExp 2 ![7, 4, 5] from h2)]
      simp only [c₁, c₂, ite_eq_left h1, ite_eq_right h2, zero_smul]
      rfl
    · rw [ite_eq_right (show ¬ e ≤ mvExp 8 ![3, 3, 4] from h1),
        ite_eq_left (show e ≤ mvExp 2 ![7, 4, 5] from h2)]
      simp only [c₁, c₂, ite_eq_right h1, ite_eq_left h2, zero_smul]
      rfl
    · rw [ite_eq_right (show ¬ e ≤ mvExp 8 ![3, 3, 4] from h1),
        ite_eq_right (show ¬ e ≤ mvExp 2 ![7, 4, 5] from h2)]
      simp only [c₁, c₂, ite_eq_right h1, ite_eq_right h2, zero_smul]
  have hzero_m₁ : ∀ {g : MvPolynomial (Fin 4) ℂ}, g ∈ apolarAnnihilator example47Form →
      ∀ {e}, e ≤ m₁ → 3 ≤ (m₁ - e) 0 → g.coeff e = 0 := by
    intro g hg e he h0
    rw [mem_apolarAnnihilator_iff] at hg
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff (m₁ - e)) hg
    rw [AddMonoidAlgebra.coeff_zero] at hcoeff
    have hterm : ∀ x : Fin 4 →₀ ℕ,
        diffOp (monomial x (g.coeff x)) example47Form =
          g.coeff x • diffOp (monomial x 1) example47Form := fun x ↦ by
      have hsm : monomial x (g.coeff x) = g.coeff x • monomial x (1 : ℂ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul]
      rfl
    conv_lhs at hcoeff => rw [g.as_sum, map_sum, LinearMap.sum_apply, coeff_sum]
    simp_rw [hterm] at hcoeff
    have he_mem : e ∈ g.support →
        (∑ x ∈ g.support, (g.coeff x • diffOp (monomial x 1) example47Form).coeff (m₁ - e)) =
          g.coeff e * c₁ e := by
      intro _
      rw [Finset.sum_eq_single e]
      · rw [hdiff_mon, coeff_smul, coeff_sub, coeff_smul, coeff_smul, coeff_monomial,
          coeff_monomial, ite_eq_left rfl, ite_eq_right_iff.mpr (fun h_eq ↦ by
            have hm2 := congrArg (· (0 : Fin 4)) h_eq
            simp only [Finsupp.tsub_apply, m₁, m₂, mvExp_zero] at hm2 h0
            omega)]
        simp [smul_eq_mul]
      · intro x _ hxe
        rw [hdiff_mon, coeff_smul, coeff_sub, coeff_smul, coeff_smul,
          coeff_monomial, coeff_monomial]
        have hne1 : ¬ (m₁ - x = m₁ - e ∧ c₁ x ≠ 0) := by
          rintro ⟨h_eq, hc1x⟩
          have hx_le : x ≤ m₁ := by
            by_contra hx_not; simp [c₁, hx_not] at hc1x
          exact hxe (Finsupp.ext fun j ↦ by
            have hj := congrArg (· j) h_eq
            have hxj := hx_le j; have hej := he j
            simp only [Finsupp.tsub_apply] at hj; omega)
        have hne2 : ¬ (m₂ - x = m₁ - e ∧ c₂ x ≠ 0) := by
          rintro ⟨h_eq, _⟩
          have hm2 := congrArg (· (0 : Fin 4)) h_eq
          simp only [Finsupp.tsub_apply, m₁, m₂, mvExp_zero] at hm2 h0
          omega
        by_cases h1 : m₁ - x = m₁ - e
        · have hc0 : c₁ x = 0 := Classical.not_not.mp fun hne ↦ hne1 ⟨h1, hne⟩
          by_cases h2 : m₂ - x = m₁ - e
          · have hc20 : c₂ x = 0 := Classical.not_not.mp fun hne ↦ hne2 ⟨h2, hne⟩
            simp [hc0, hc20]
          · simp [hc0, h2]
        · by_cases h2 : m₂ - x = m₁ - e
          · have hc20 : c₂ x = 0 := Classical.not_not.mp fun hne ↦ hne2 ⟨h2, hne⟩
            simp [h1, hc20]
          · simp [h1, h2]
      · intro _; exact absurd ‹e ∈ g.support› ‹e ∉ g.support›
    by_cases heg : e ∈ g.support
    · rw [he_mem heg] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (hc₁_ne he)
    · exact notMem_support_iff.mp heg
  have hzero_m₂ : ∀ {g : MvPolynomial (Fin 4) ℂ}, g ∈ apolarAnnihilator example47Form →
      ∀ {e}, e ≤ m₂ → (4 ≤ (m₂ - e) 1 ∨ 4 ≤ (m₂ - e) 2) → g.coeff e = 0 := by
    intro g hg e he h12
    rw [mem_apolarAnnihilator_iff] at hg
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff (m₂ - e)) hg
    rw [AddMonoidAlgebra.coeff_zero] at hcoeff
    have hterm : ∀ x : Fin 4 →₀ ℕ,
        diffOp (monomial x (g.coeff x)) example47Form =
          g.coeff x • diffOp (monomial x 1) example47Form := fun x ↦ by
      have hsm : monomial x (g.coeff x) = g.coeff x • monomial x (1 : ℂ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul]
      rfl
    conv_lhs at hcoeff => rw [g.as_sum, map_sum, LinearMap.sum_apply, coeff_sum]
    simp_rw [hterm] at hcoeff
    have hm1_1 : m₁ 1 = 3 := rfl
    have hm1_2 : m₁ 2 = 3 := rfl
    have hm2_1 : m₂ 1 = 7 := rfl
    have hm2_2 : m₂ 2 = 4 := rfl
    have he_mem : e ∈ g.support →
        (∑ x ∈ g.support, (g.coeff x • diffOp (monomial x 1) example47Form).coeff (m₂ - e)) =
          -(g.coeff e * c₂ e) := by
      intro _
      rw [Finset.sum_eq_single e]
      · rw [hdiff_mon, coeff_smul, coeff_sub, coeff_smul, coeff_smul, coeff_monomial,
          coeff_monomial, ite_eq_left rfl, ite_eq_right_iff.mpr (fun h_eq ↦ by
            have hm1 := congrArg (· (1 : Fin 4)) h_eq
            have hm2 := congrArg (· (2 : Fin 4)) h_eq
            simp only [Finsupp.tsub_apply, hm1_1, hm1_2, hm2_1, hm2_2] at hm1 hm2 h12
            omega)]
        simp [smul_eq_mul]
      · intro x _ hxe
        rw [hdiff_mon, coeff_smul, coeff_sub, coeff_smul, coeff_smul,
          coeff_monomial, coeff_monomial]
        have hne1 : m₁ - x ≠ m₂ - e := fun h_eq ↦ by
          have hm1 := congrArg (· (1 : Fin 4)) h_eq
          have hm2 := congrArg (· (2 : Fin 4)) h_eq
          simp only [Finsupp.tsub_apply, hm1_1, hm1_2, hm2_1, hm2_2] at hm1 hm2 h12
          omega
        have hne2 : ¬ (m₂ - x = m₂ - e ∧ c₂ x ≠ 0) := by
          rintro ⟨h_eq, hc2x⟩
          have hx_le : x ≤ m₂ := by
            by_contra hx_not; simp [c₂, hx_not] at hc2x
          exact hxe (Finsupp.ext fun j ↦ by
            have hj := congrArg (· j) h_eq
            have hxj := hx_le j; have hej := he j
            simp only [Finsupp.tsub_apply] at hj; omega)
        rw [ite_eq_right hne1]
        by_cases h2 : m₂ - x = m₂ - e
        · have hc20 : c₂ x = 0 := Classical.not_not.mp fun hne ↦ hne2 ⟨h2, hne⟩
          simp [hc20]
        · simp [h2]
      · intro _; exact absurd ‹e ∈ g.support› ‹e ∉ g.support›
    by_cases heg : e ∈ g.support
    · rw [he_mem heg] at hcoeff
      exact (mul_eq_zero.mp (neg_eq_zero.mp hcoeff)).resolve_right (hc₂_ne he)
    · exact notMem_support_iff.mp heg
  let eVec : Fin 5 → Fin 4 →₀ ℕ :=
    ![mvExp 0 ![0, 5, 0], mvExp 0 ![0, 0, 6], mvExp 6 ![0, 0, 0],
      mvExp 3 ![0, 4, 0], mvExp 3 ![4, 0, 0]]
  have hm₁_val : ∀ j : Fin 4, m₁ j = (![8, 3, 3, 4] : Fin 4 → ℕ) j := fun j ↦ by
    fin_cases j <;> rfl
  have hm₂_val : ∀ j : Fin 4, m₂ j = (![2, 7, 4, 5] : Fin 4 → ℕ) j := fun j ↦ by
    fin_cases j <;> rfl
  have heVec_val : ∀ (i : Fin 5) (j : Fin 4),
      eVec i j = (![![0, 0, 5, 0], ![0, 0, 0, 6], ![6, 0, 0, 0],
        ![3, 0, 4, 0], ![3, 4, 0, 0]] : Fin 5 → Fin 4 → ℕ) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hzero_lt : ∀ {g : MvPolynomial (Fin 4) ℂ}, g ∈ apolarAnnihilator example47Form →
      ∀ (i : Fin 5) {e}, e ≤ eVec i → e ≠ eVec i → g.coeff e = 0 := by
    intro g hg i e hle hne
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    simp only [heVec_val] at h0 h1 h2 h3
    fin_cases i
    · have he0_le : e 0 ≤ 0 := h0; have he1_le : e 1 ≤ 0 := h1
      have he2_le : e 2 ≤ 5 := h2; have he3_le : e 3 ≤ 0 := h3
      have he2_le4 : e 2 ≤ 4 := by
        by_contra hge
        exact hne (Finsupp.ext fun j ↦ by
          fin_cases j <;> simp [heVec_val] <;> omega)
      refine hzero_m₂ hg (fun j ↦ ?_) (Or.inl (by
        simp [Finsupp.tsub_apply, hm₂_val]; omega))
      fin_cases j <;> simp [hm₂_val] <;> omega
    · have he0_le : e 0 ≤ 0 := h0; have he1_le : e 1 ≤ 0 := h1
      have he2_le : e 2 ≤ 0 := h2; have he3_le : e 3 ≤ 6 := h3
      have he3_le5 : e 3 ≤ 5 := by
        by_contra hge
        exact hne (Finsupp.ext fun j ↦ by
          fin_cases j <;> simp [heVec_val] <;> omega)
      refine hzero_m₂ hg (fun j ↦ ?_) (Or.inl (by
        simp [Finsupp.tsub_apply, hm₂_val]; omega))
      fin_cases j <;> simp [hm₂_val] <;> omega
    · have he0_le : e 0 ≤ 6 := h0; have he1_le : e 1 ≤ 0 := h1
      have he2_le : e 2 ≤ 0 := h2; have he3_le : e 3 ≤ 0 := h3
      have he0_le5 : e 0 ≤ 5 := by
        by_contra hge
        exact hne (Finsupp.ext fun j ↦ by
          fin_cases j <;> simp [heVec_val] <;> omega)
      refine hzero_m₁ hg (fun j ↦ ?_) (by
        simp [Finsupp.tsub_apply, hm₁_val]; omega)
      fin_cases j <;> simp [hm₁_val] <;> omega
    · have he0_le : e 0 ≤ 3 := h0; have he1_le : e 1 ≤ 0 := h1
      have he2_le : e 2 ≤ 4 := h2; have he3_le : e 3 ≤ 0 := h3
      by_cases hc3 : e 2 ≤ 3
      · refine hzero_m₁ hg (fun j ↦ ?_) (by
          simp [Finsupp.tsub_apply, hm₁_val]; omega)
        fin_cases j <;> simp [hm₁_val] <;> omega
      · have he0_le2 : e 0 ≤ 2 := by
          by_contra hge
          exact hne (Finsupp.ext fun j ↦ by
            fin_cases j <;> simp [heVec_val] <;> omega)
        refine hzero_m₂ hg (fun j ↦ ?_) (Or.inl (by
          simp [Finsupp.tsub_apply, hm₂_val]; omega))
        fin_cases j <;> simp [hm₂_val] <;> omega
    · have he0_le : e 0 ≤ 3 := h0; have he1_le : e 1 ≤ 4 := h1
      have he2_le : e 2 ≤ 0 := h2; have he3_le : e 3 ≤ 0 := h3
      by_cases hb3 : e 1 ≤ 3
      · refine hzero_m₁ hg (fun j ↦ ?_) (by
          simp [Finsupp.tsub_apply, hm₁_val]; omega)
        fin_cases j <;> simp [hm₁_val] <;> omega
      · have he0_le2 : e 0 ≤ 2 := by
          by_contra hge
          exact hne (Finsupp.ext fun j ↦ by
            fin_cases j <;> simp [heVec_val] <;> omega)
        refine hzero_m₂ hg (fun j ↦ ?_) (Or.inr (by
          simp [Finsupp.tsub_apply, hm₂_val]; omega))
        fin_cases j <;> simp [hm₂_val] <;> omega
  let L : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun p i ↦ p.coeff (eVec i)
      map_add' := fun p q ↦ funext fun i ↦ by simp
      map_smul' := fun c p ↦ funext fun i ↦ by simp }
  have hL_mul : ∀ (q : MvPolynomial (Fin 4) ℂ) {g : MvPolynomial (Fin 4) ℂ},
      g ∈ apolarAnnihilator example47Form → L (q * g) = q.coeff 0 • L g := by
    intro q g hg
    ext i
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, coeff_mul]
    rw [Finset.sum_eq_single (0, eVec i)]
    · intro x hx hx0
      rw [Finset.mem_antidiagonal] at hx
      have hx2_le : x.2 ≤ eVec i := hx ▸ le_add_of_nonneg_left bot_le
      have hx2_ne : x.2 ≠ eVec i := fun h_eq ↦ hx0 (Prod.ext (by
        rw [h_eq] at hx
        exact add_right_cancel (hx.trans (zero_add (eVec i)).symm)) h_eq)
      rw [hzero_lt hg i hx2_le hx2_ne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add (eVec i))) hnot
  let V : Submodule ℂ (Fin 5 → ℂ) :=
    Submodule.span ℂ (Set.range ![L g₀, L g₁, L g₂, L g₃])
  have hmem_V : ∀ g ∈ apolarAnnihilator example47Form, L g ∈ V := by
    intro g hg
    rw [hspan] at hg
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp [V])
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact V.add_mem hx hy)
      (fun q x hx hLx ↦ ?_) hg
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
    · have hx_ann : x ∈ apolarAnnihilator example47Form := by rw [hspan]; exact hx
      change L (q * x) ∈ V
      rw [hL_mul q hx_ann]
      exact V.smul_mem _ hLx
  let p : Fin 5 → MvPolynomial (Fin 4) ℂ :=
    ![monomial (eVec 0) 1, monomial (eVec 1) 1,
      monomial (eVec 2) 5 + monomial (mvExp 0 ![4, 1, 1]) 6,
      monomial (eVec 3) 1, monomial (eVec 4) 1]
  have hp0 : p 0 = monomial (eVec 0) 1 := rfl
  have hp1 : p 1 = monomial (eVec 1) 1 := rfl
  have hp2 : p 2 = monomial (eVec 2) 5 + monomial (mvExp 0 ![4, 1, 1]) 6 := rfl
  have hp3 : p 3 = monomial (eVec 3) 1 := rfl
  have hp4 : p 4 = monomial (eVec 4) 1 := rfl
  have hp_mem : ∀ i : Fin 5, p i ∈ apolarAnnihilator example47Form := fun i ↦ by
    rw [mem_apolarAnnihilator_iff]
    fin_cases i
    · change (diffOp (p 0)) example47Form = 0
      rw [hp0, hdiff_mon]
      dsimp only [c₁, c₂]
      rw [ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 2) (by decide)),
        ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 2) (by decide))]
      simp
    · change (diffOp (p 1)) example47Form = 0
      rw [hp1, hdiff_mon]
      dsimp only [c₁, c₂]
      rw [ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 3) (by decide)),
        ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 3) (by decide))]
      simp
    · change (diffOp (p 2)) example47Form = 0
      have hm5 : monomial (eVec 2) (5 : ℂ) = (5 : ℂ) • monomial (eVec 2) 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have hm6 : monomial (mvExp 0 ![4, 1, 1]) (6 : ℂ) =
          (6 : ℂ) • monomial (mvExp 0 ![4, 1, 1]) 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hp2, hm5, hm6, map_add, map_smul, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, hdiff_mon, hdiff_mon]
      dsimp only [c₁, c₂]
      have h1a : eVec 2 ≤ m₁ := fun j ↦ by fin_cases j <;> decide
      have h1b : ¬ eVec 2 ≤ m₂ := fun hle ↦ absurd (hle 0) (by decide)
      have h2a : ¬ mvExp 0 ![4, 1, 1] ≤ m₁ := fun hle ↦ absurd (hle 1) (by decide)
      have h2b : mvExp 0 ![4, 1, 1] ≤ m₂ := fun j ↦ by fin_cases j <;> decide
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1a h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1b),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2a),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2b h)]
      simp only [zero_smul, sub_zero, zero_sub, smul_neg, smul_smul, ← sub_eq_add_neg, sub_eq_zero]
      refine congrArg₂ (· • ·) ?_ ?_
      · exact_mod_cast (by
          decide : 5 * (∏ j, (m₁ j).descFactorial (eVec 2 j)) =
            6 * (∏ j, (m₂ j).descFactorial ((mvExp 0 ![4, 1, 1]) j)))
      · exact congrArg (monomial · (1 : ℂ)) (Finsupp.ext fun j ↦ by fin_cases j <;> rfl)
    · change (diffOp (p 3)) example47Form = 0
      rw [hp3, hdiff_mon]
      dsimp only [c₁, c₂]
      rw [ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 2) (by decide)),
        ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 0) (by decide))]
      simp
    · change (diffOp (p 4)) example47Form = 0
      rw [hp4, hdiff_mon]
      dsimp only [c₁, c₂]
      rw [ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 1) (by decide)),
        ite_eq_right_iff.mpr (fun hle ↦ absurd (hle 0) (by decide))]
      simp
  have hne_eVec : ∀ {i j : Fin 5}, i ≠ j → eVec i ≠ eVec j := fun {i j} hij h_eq ↦ by
    fin_cases i <;> fin_cases j <;>
      (dsimp only [eVec] at hij h_eq;
       first | exact absurd rfl hij | (rw [Finsupp.ext_iff] at h_eq; revert h_eq; decide))
  have hne_extra : ∀ j : Fin 5, mvExp 0 ![4, 1, 1] ≠ eVec j := fun j h_eq ↦ by
    fin_cases j <;>
      (dsimp only [eVec] at h_eq; rw [Finsupp.ext_iff] at h_eq; revert h_eq; decide)
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_eq : v = v 0 • L (p 0) + v 1 • L (p 1) + (v 2 / 5) • L (p 2) +
        v 3 • L (p 3) + v 4 • L (p 4) := by
      ext j
      fin_cases j <;>
        simp [L, p, coeff_monomial,
          ite_eq_right (hne_eVec (by decide : (0 : Fin 5) ≠ 1)),
          ite_eq_right (hne_eVec (by decide : (0 : Fin 5) ≠ 2)),
          ite_eq_right (hne_eVec (by decide : (0 : Fin 5) ≠ 3)),
          ite_eq_right (hne_eVec (by decide : (0 : Fin 5) ≠ 4)),
          ite_eq_right (hne_eVec (by decide : (1 : Fin 5) ≠ 0)),
          ite_eq_right (hne_eVec (by decide : (1 : Fin 5) ≠ 2)),
          ite_eq_right (hne_eVec (by decide : (1 : Fin 5) ≠ 3)),
          ite_eq_right (hne_eVec (by decide : (1 : Fin 5) ≠ 4)),
          ite_eq_right (hne_eVec (by decide : (2 : Fin 5) ≠ 0)),
          ite_eq_right (hne_eVec (by decide : (2 : Fin 5) ≠ 1)),
          ite_eq_right (hne_eVec (by decide : (2 : Fin 5) ≠ 3)),
          ite_eq_right (hne_eVec (by decide : (2 : Fin 5) ≠ 4)),
          ite_eq_right (hne_eVec (by decide : (3 : Fin 5) ≠ 0)),
          ite_eq_right (hne_eVec (by decide : (3 : Fin 5) ≠ 1)),
          ite_eq_right (hne_eVec (by decide : (3 : Fin 5) ≠ 2)),
          ite_eq_right (hne_eVec (by decide : (3 : Fin 5) ≠ 4)),
          ite_eq_right (hne_eVec (by decide : (4 : Fin 5) ≠ 0)),
          ite_eq_right (hne_eVec (by decide : (4 : Fin 5) ≠ 1)),
          ite_eq_right (hne_eVec (by decide : (4 : Fin 5) ≠ 2)),
          ite_eq_right (hne_eVec (by decide : (4 : Fin 5) ≠ 3)),
          ite_eq_right (hne_extra _)]
    rw [hv_eq]
    exact V.add_mem (V.add_mem (V.add_mem (V.add_mem
      (V.smul_mem _ (hmem_V _ (hp_mem 0)))
      (V.smul_mem _ (hmem_V _ (hp_mem 1))))
      (V.smul_mem _ (hmem_V _ (hp_mem 2))))
      (V.smul_mem _ (hmem_V _ (hp_mem 3))))
      (V.smul_mem _ (hmem_V _ (hp_mem 4)))
  have hfin := congrArg (fun S : Submodule ℂ (Fin 5 → ℂ) ↦ Module.finrank ℂ S) hV_top
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hfin
  have hle4 : Module.finrank ℂ V ≤ 4 := by
    let Φ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
      Fintype.linearCombination ℂ ![L g₀, L g₁, L g₂, L g₃]
    have hrange : LinearMap.range Φ = V :=
      Fintype.range_linearCombination ℂ ![L g₀, L g₁, L g₂, L g₃]
    rw [← hrange]
    exact (LinearMap.finrank_range_le Φ).trans_eq
      ((Module.finrank_pi (R := ℂ)).trans (Fintype.card_fin 4))
  omega

end BinomialRankAndExamples

end Papers.arxiv_2610_18346
