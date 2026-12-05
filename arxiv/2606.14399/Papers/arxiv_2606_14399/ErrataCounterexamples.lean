module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.ConjectureAndWitness

/-!
# Genuine-Carrier Counterexamples for Printed Errata in `arXiv:2606.14399`

This module formalizes explicit counterexamples over `RatFunc (ZMod p)` refuting all six
mathematical errata in `arXiv:2606.14399`:
1. `erratum_ex10_1_sign_false` (`DDC.tex:1781`, Example 10.1 `+` sign).
2. `erratum_ex8_1_dropped_term_false` (`DDC.tex:1325`, Example 8.1 dropped `-ξ_{2,0}^{(-1)}`).
3. `erratum_table3_736_false` (`DDC.tex:964-973`, Table 3 row `(7, 3, 6)`).
4. `erratum_table3_836_false` (`DDC.tex:979`, Table 3 row `(8, 3, 6)`).
5. `erratum_remark2_spurious_term_false` (`DDC.tex:1713`, Remark 2 spurious `l = r₂ - 1` term).
6. `erratum_table5_13_6_11_false` (`DDC.tex:1385`, Table 5 row `(13, 6, 11)` `b_j^{(3)}` typo).

## Main declarations

* `Papers.arxiv_2606_14399.erratum_ex10_1_sign_false`
* `Papers.arxiv_2606_14399.erratum_ex8_1_dropped_term_false`
* `Papers.arxiv_2606_14399.erratum_table3_736_false`
* `Papers.arxiv_2606_14399.erratum_table3_836_false`
* `Papers.arxiv_2606_14399.erratum_remark2_spurious_term_false`
* `Papers.arxiv_2606_14399.erratum_table5_13_6_11_false`

## Source correspondence

* `DDC.tex:964-973, 979, 1325, 1385, 1713, 1781`: genuine-carrier counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

section ErrataCounterexamples

private lemma ratFunc_zmod3_three_eq_zero : (3 : RatFunc (ZMod 3)) = 0 := by
  have h : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have hc := congrArg (algebraMap (ZMod 3) (RatFunc (ZMod 3))) h
  rwa [map_natCast, map_zero] at hc

private lemma coeff_C_mul_X_cw {F : Type*} {L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] (a : L) (n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L)).coeff n = if n = 1 then a else 0 := by
  rw [← pow_one (X : FrobeniusSkewPoly F L)]; exact coeff_C_mul_X_pow_cw a 1 n

/-- **Erratum 1 (`DDC.tex:1781`)**: in Example 10.1 over `F = ZMod 3`, `K = RatFunc (ZMod 3)`,
with `ψ₁ = θ + τ^8`, `ψ₂ = θ + τ + τ^2 + τ^3`, `δ = τ^7`, the printed `+` sign in
$(\Delta_{2,2} + \Delta_{3,0})^\vee \equiv +\xi_{2,2}^{(-1)} \sum_{j=1}^3
\delta_{\psi_2,\theta}^{(b_j^{(1)}\tau^{j+1})} \pmod{\mathrm{Der}_{\mathrm{in}}}$ is false. -/
theorem erratum_ex10_1_sign_false :
    let F := ZMod 3
    let K := RatFunc (ZMod 3)
    let θ : K := RatFunc.X
    let ψ₁ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 8 (by decide) 0 (by simp) (by simp)
    let ψ₂ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 3 (by decide) (X + X ^ 2) (by simp)
        (by
          refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (natDegree_X_cw (F := F) (K := K)).le.trans_lt (by decide)
          · exact (natDegree_X_pow_cw (F := F) (K := K) 2).le.trans_lt (by decide))
    let ξ := xiCoeff ψ₂ 1 7
    let V22 : FrobeniusSkewPoly F K :=
      C (-1 : K) * ∑ j ∈ Finset.Icc 1 3, C (frobPow F K 1 (ψ₂.atT.coeff j)) * X ^ (j + 1)
    ¬ InDerIn ψ₁ ψ₂
        (dblDualBideriv ψ₁ ψ₂
          (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) + deltaKL ψ₂ 3 0 (ξ 3 0))) -
          (V22 * ψ₂.atT - C θ * V22)) := by
  intro F K θ ψ₁ ψ₂ ξ V22 hbad
  have hmon₁ : ψ₁.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hmon₂ : ψ₂.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hr₁ : ψ₁.rank = 8 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₂ : ψ₂.rank = 3 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hgood := example_10_1_joint_congr ψ₁ ψ₂ hmon₁ hmon₂ hr₁ hr₂ 1
  have hdiff : InDerIn ψ₁ ψ₂ ((2 : ℕ) • (V22 * ψ₂.atT - C θ * V22)) := by
    have hsub : ((dblDualBideriv ψ₁ ψ₂
          (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) + deltaKL ψ₂ 3 0 (ξ 3 0))) -
          (-(V22 * ψ₂.atT - C θ * V22))) -
        (dblDualBideriv ψ₁ ψ₂
          (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) + deltaKL ψ₂ 3 0 (ξ 3 0))) -
          (V22 * ψ₂.atT - C θ * V22))) = (2 : ℕ) • (V22 * ψ₂.atT - C θ * V22) := by
      rw [two_nsmul]; abel
    rw [← hsub]
    rcases (inDerIn_iff ψ₁ ψ₂ _).mp hgood with ⟨u₁, hu₁⟩
    rcases (inDerIn_iff ψ₁ ψ₂ _).mp hbad with ⟨u₂, hu₂⟩
    exact (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨u₁ - u₂, by rw [hu₁, hu₂, sub_mul, mul_sub]; abel⟩
  have hψ2_atT : ψ₂.atT = C θ + X + X ^ 2 + X ^ 3 := by
    rw [mkSimpleDrinfeld_atT]; simp [C_one]; abel
  have hb1 : ψ₂.atT.coeff 1 = 1 := by
    rw [hψ2_atT]; simp [coeff_add, coeff_C, coeff_X, coeff_X_pow_nat_cw]
  have hb2 : ψ₂.atT.coeff 2 = 1 := by
    rw [hψ2_atT]; simp [coeff_add, coeff_C, coeff_X, coeff_X_pow_nat_cw]
  have hb3 : ψ₂.atT.coeff 3 = 1 := by
    have h := coeff_rank_of_isMonic_cw hmon₂
    rwa [hr₂] at h
  have hV22_exp : V22 = -(X ^ 2 + X ^ 3 + X ^ 4) := by
    dsimp [V22]
    rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hb1, hb2, hb3,
      map_one, C_one, one_mul, map_neg, C_one, neg_mul, one_mul]
    simp only [Nat.reduceAdd, one_mul]; abel
  have hVdeg : ((-(X ^ 2 + X ^ 3 + X ^ 4) : FrobeniusSkewPoly F K)).natDegree ≤ 4 :=
    (natDegree_neg _).trans_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_X_pow_cw (F := F) (K := K) 2).le.trans (by decide))
        ((natDegree_X_pow_cw (F := F) (K := K) 3).le.trans (by decide))))
        (natDegree_X_pow_cw (F := F) (K := K) 4).le))
  have h2deg : (C θ + (X : FrobeniusSkewPoly F K) + X ^ 2 + X ^ 3).natDegree ≤ 3 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_C_cw θ).le.trans (by decide))
        ((natDegree_X_cw (F := F) (K := K)).le.trans (by decide))))
      ((natDegree_X_pow_cw (F := F) (K := K) 2).le.trans (by decide))))
      (natDegree_X_pow_cw (F := F) (K := K) 3).le)
  have hdeg_le : ((2 : ℕ) • (V22 * ψ₂.atT - C θ * V22)).natDegree ≤ 7 := by
    rw [two_nsmul, hV22_exp, hψ2_atT]
    have h0deg : ((-(X ^ 2 + X ^ 3 + X ^ 4) : FrobeniusSkewPoly F K) *
        (C θ + X + X ^ 2 + X ^ 3)).natDegree ≤ 7 :=
      (natDegree_mul_le _ _).trans (Nat.add_le_add hVdeg h2deg)
    have h1deg : (C θ * -(X ^ 2 + X ^ 3 + X ^ 4) : FrobeniusSkewPoly F K).natDegree ≤ 4 :=
      (natDegree_mul_le _ _).trans (by rw [natDegree_C_cw]; exact (zero_add _).trans_le hVdeg)
    have hd : ((-(X ^ 2 + X ^ 3 + X ^ 4) : FrobeniusSkewPoly F K) *
        (C θ + X + X ^ 2 + X ^ 3) - C θ * -(X ^ 2 + X ^ 3 + X ^ 4)).natDegree ≤ 7 :=
      (natDegree_sub_le _ _).trans (max_le h0deg (h1deg.trans (by decide)))
    exact (natDegree_add_le _ _).trans (max_le hd hd)
  have hzero := inDerIn_eq_zero_of_natDegree_lt (by rw [hr₁, hr₂]; decide) hdiff
    (hdeg_le.trans_lt (by rw [hr₁]; decide))
  have hexp : V22 * ψ₂.atT - C θ * V22 =
      -(C (frobPow F K 2 θ) * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 +
        (C (frobPow F K 3 θ) * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) +
        (C (frobPow F K 4 θ) * X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7)) +
      (C θ * X ^ 2 + C θ * X ^ 3 + C θ * X ^ 4) := by
    rw [hV22_exp, hψ2_atT, neg_mul, mul_neg, sub_neg_eq_add, add_mul, add_mul,
      mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
      mul_add (C θ), mul_add (C θ), tau_pow_mul_C, tau_pow_mul_C, tau_pow_mul_C,
      show (X : FrobeniusSkewPoly F K) ^ 2 * X = X ^ 3 by rw [← pow_succ],
      show (X : FrobeniusSkewPoly F K) ^ 2 * X ^ 2 = X ^ 4 by rw [← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 2 * X ^ 3 = X ^ 5 by rw [← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 3 * X = X ^ 4 by rw [← pow_succ],
      show (X : FrobeniusSkewPoly F K) ^ 3 * X ^ 2 = X ^ 5 by rw [← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 3 * X ^ 3 = X ^ 6 by rw [← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 4 * X = X ^ 5 by rw [← pow_succ],
      show (X : FrobeniusSkewPoly F K) ^ 4 * X ^ 2 = X ^ 6 by rw [← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 4 * X ^ 3 = X ^ 7 by rw [← pow_add]]
  have hc7 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 7) hzero
  rw [two_nsmul, coeff_add, hexp] at hc7
  simp only [coeff_add, coeff_neg, coeff_C_mul_X_pow_cw, coeff_X_pow_nat_cw, coeff_zero] at hc7
  norm_num at hc7
  exact ratFunc_zmod3_two_ne_zero hc7

/-- **Erratum 2 (`DDC.tex:1325`)**: in Example 8.1 (`(r₁, r₂, h) = (7, 3, 6)`), dropping the
`- ξ_{2,0}^{(-1)}` term from the `\tau^2`-coefficient in `DDC.tex:1325` makes the residual
`(ξ_{1,2} - ξ_{2,1}^{(-1)} b_2)(θ^{(2)} - θ)` nonzero and refutes the printed congruence. -/
theorem erratum_ex8_1_dropped_term_false :
    let F := ZMod 2
    let K := RatFunc (ZMod 2)
    let θ : K := RatFunc.X
    let ψ₁ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 7 (by decide) 0 (by simp) (by simp)
    let ψ₂ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 3 (by decide) (C θ * X ^ 2) (by simp)
        (by exact (natDegree_C_mul_X_pow_le_cw θ 2).trans_lt (by decide))
    let b₂ := ψ₂.atT.coeff 2
    let ξ := xiCoeff ψ₂ 1 6
    let ξr₁ := xiTwoRoot ψ₂ 1 6 1
    (ξ 1 2 - ξr₁ * b₂) * (frobPow F K 2 θ - θ) ≠ 0 ∧
    ¬ InDerIn ψ₁ ψ₂
        (dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C 1 * X ^ 6)) -
          (C 1 * X ^ 6 + C ((ξ 1 2 - ξr₁ * b₂) * (frobPow F K 2 θ - θ)) * X ^ 2)) := by
  intro F K θ ψ₁ ψ₂ b₂ ξ ξr₁
  have hmon₁ : ψ₁.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hmon₂ : ψ₂.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hr₁ : ψ₁.rank = 7 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₂ : ψ₂.rank = 3 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  rcases example_7_1 ψ₁ ψ₂ hmon₁ hmon₂ hr₁ hr₂ 1 with
    ⟨_, _, hξ13, hξ12, _, _, _, _, _, _, _⟩
  rcases example_8_1 ψ₁ ψ₂ hmon₁ hmon₂ hr₁ hr₂ 1 with
    ⟨_, _, _, _, _, _, _, _, _, _, hξr1, hdual⟩
  have hb2 : b₂ = θ := by
    dsimp [b₂]; rw [mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_X_pow_nat_cw]
  have hξr1' : ξr₁ = -1 := neg_eq_iff_eq_neg.mp hξr1
  have hcoeff_eq : (ξ 1 2 - ξr₁ * b₂) * (frobPow F K 2 θ - θ) =
      (θ ^ 8 + θ) * (θ ^ 4 - θ) := by
    dsimp [b₂, ξ]
    change ψ₂.atT.coeff 2 = θ at hb2
    rw [hξ12, hξ13, hξr1', neg_mul, one_mul, neg_neg, neg_one_mul, sub_neg_eq_add,
      hb2, ratFunc_frobPow_X, ratFunc_frobPow_X]
    norm_num; rfl
  have hne : (ξ 1 2 - ξr₁ * b₂) * (frobPow F K 2 θ - θ) ≠ 0 := by
    rw [hcoeff_eq]
    have hP_eq : ((Polynomial.X ^ 8 + Polynomial.X) * (Polynomial.X ^ 4 - Polynomial.X) :
        Polynomial (ZMod 2)) =
        Polynomial.X ^ 12 - Polynomial.X ^ 9 + Polynomial.X ^ 5 - Polynomial.X ^ 2 := by ring
    have hP := ratFunc_poly_coeff_ne_zero 2
      ((Polynomial.X ^ 8 + Polynomial.X) * (Polynomial.X ^ 4 - Polynomial.X)) 12
      (by
        rw [hP_eq]
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow]
        decide)
    simpa [RatFunc.algebraMap_X] using hP
  refine ⟨hne, fun hbad ↦ ?_⟩
  have hin : InDerIn ψ₁ ψ₂ (C ((ξ 1 2 - ξr₁ * b₂) * (frobPow F K 2 θ - θ)) * X ^ 2) := by
    have hsub : (dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C 1 * X ^ 6)) - C 1 * X ^ 6) -
        (dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C 1 * X ^ 6)) -
          (C 1 * X ^ 6 + C ((ξ 1 2 - ξr₁ * b₂) * (frobPow F K 2 θ - θ)) * X ^ 2)) =
        C ((ξ 1 2 - ξr₁ * b₂) * (frobPow F K 2 θ - θ)) * X ^ 2 := by abel
    rw [← hsub]
    rcases (inDerIn_iff ψ₁ ψ₂ _).mp hdual with ⟨u₁, hu₁⟩
    rcases (inDerIn_iff ψ₁ ψ₂ _).mp hbad with ⟨u₂, hu₂⟩
    exact (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨u₁ - u₂, by rw [hu₁, hu₂, sub_mul, mul_sub]; abel⟩
  have hzero := inDerIn_eq_zero_of_natDegree_lt (by rw [hr₁, hr₂]; decide) hin
    ((natDegree_C_mul_X_pow_le_cw _ 2).trans_lt (by rw [hr₁]; decide))
  have hc2 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 2) hzero
  rw [coeff_C_mul_X_pow_cw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_zero] at hc2
  exact hne hc2

/-- **Erratum 3 (`DDC.tex:963-973`, Table 3 row `(7, 3, 6)`)**: with nonzero `a₁ = a₂ = θ` and
`d = θ` over `RatFunc (ZMod 3)`, the verbatim printed polynomial `table3U736` fails
`± (dblDual - δ) = u * ψ₂ - ψ₁ * u` at `τ^7` (`+ τ^7 d^{(7)} = d^{(14)} τ^7`); even fixing the
leading term to `+ d^{(7)} τ^7` (`table3U736_leadFixed`) still fails both sign conventions at
`τ^0` and `τ^1` because of the spurious inner `a₁, a₂` factors in `DDC.tex:965-966`. -/
theorem erratum_table3_736_false :
    let F := ZMod 3
    let K := RatFunc (ZMod 3)
    let θ : K := RatFunc.X
    let ψ₁ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 7 (by decide) (C θ * X + C θ * X ^ 2) (by simp)
        (by
          refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (natDegree_mul_le _ _).trans_lt
              (by rw [natDegree_C_cw, natDegree_X_cw]; decide)
          · exact (natDegree_C_mul_X_pow_le_cw θ 2).trans_lt (by decide))
    let ψ₂ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 3 (by decide) (X + X ^ 2) (by simp)
        (by
          refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (natDegree_X_cw (F := F) (K := K)).le.trans_lt (by decide)
          · exact (natDegree_X_pow_cw (F := F) (K := K) 2).le.trans_lt (by decide))
    let d : K := θ
    let a : ℕ → K := fun i ↦ ψ₁.atT.coeff i
    let b₁ : K := ψ₂.atT.coeff 1
    let b₂ : K := ψ₂.atT.coeff 2
    let p_le6 : FrobeniusSkewPoly F K :=
      C (d * (θ - frobPow F K 3 θ + frobPow F K 3 b₁ * frobPow F K 1 b₂ +
          frobPow F K 2 b₁ * frobPow F K 3 b₂ -
          frobPow F K 3 b₂ * frobPow F K 2 b₂ * frobPow F K 1 b₂) -
        a 1 * frobPow F K 1 d * (frobPow F K 4 b₂ + a 1 * frobPow F K 1 b₂)) +
      C (a 1 * frobPow F K 1 d - d * frobPow F K 3 b₁ +
          d * (frobPow F K 3 b₂ * frobPow F K 2 b₂) -
        a 2 * frobPow F K 2 d * (frobPow F K 2 b₂ + a 2 * frobPow F K 5 b₂)) * X +
      C (a 2 * frobPow F K 2 d - d * frobPow F K 3 b₂ -
        a 3 * frobPow F K 3 d * (frobPow F K 3 b₂ + frobPow F K 6 b₂)) * X ^ 2 +
      C (d + a 3 * frobPow F K 3 d -
        a 4 * frobPow F K 4 d * (frobPow F K 4 b₂ + frobPow F K 7 b₂)) * X ^ 3 +
      C (a 4 * frobPow F K 4 d -
        a 5 * frobPow F K 5 d * (frobPow F K 5 b₂ + frobPow F K 8 b₂)) * X ^ 4 +
      C (a 5 * frobPow F K 5 d -
        a 6 * frobPow F K 6 d * (frobPow F K 6 b₂ + frobPow F K 9 b₂)) * X ^ 5 +
      C (a 6 * frobPow F K 6 d -
        frobPow F K 7 d * (frobPow F K 7 b₂ + frobPow F K 10 b₂)) * X ^ 6
    let table3U736 : FrobeniusSkewPoly F K := p_le6 + X ^ 7 * C (frobPow F K 7 d)
    let table3U736_leadFixed : FrobeniusSkewPoly F K := p_le6 + C (frobPow F K 7 d) * X ^ 7
    dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ 6)) - C d * X ^ 6 ≠
      table3U736 * ψ₂.atT - ψ₁.atT * table3U736 ∧
    -(dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ 6)) - C d * X ^ 6) ≠
      table3U736 * ψ₂.atT - ψ₁.atT * table3U736 ∧
    dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ 6)) - C d * X ^ 6 ≠
      table3U736_leadFixed * ψ₂.atT - ψ₁.atT * table3U736_leadFixed ∧
    -(dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ 6)) - C d * X ^ 6) ≠
      table3U736_leadFixed * ψ₂.atT - ψ₁.atT * table3U736_leadFixed ∧
    table3U736_leadFixed.coeff 1 ≠ (-aldWitnessPoly ψ₁ ψ₂ d 6).coeff 1 := by
  intro F K θ ψ₁ ψ₂ d a b₁ b₂ p_le6 table3U736 table3U736_leadFixed
  have hmon₁ : ψ₁.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hmon₂ : ψ₂.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hr₁ : ψ₁.rank = 7 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₂ : ψ₂.rank = 3 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have ha1 : a 1 = θ := by
    dsimp [a]; rw [mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow_nat_cw]
  have ha2 : a 2 = θ := by
    dsimp [a]; rw [mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow_nat_cw]
  have hb1 : b₁ = 1 := by
    dsimp [b₁]; rw [mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_X, coeff_X_pow_nat_cw]
  have hb2 : b₂ = 1 := by
    dsimp [b₂]; rw [mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_X, coeff_X_pow_nat_cw]
  have htel := monic_case2_telescoping ψ₁ ψ₂ hmon₁ hmon₂ (by omega) (by omega) d
    (h := 6) (by omega) (by omega) (by omega)
  have hM1 : explicitM ψ₂.rank 6 1 = 3 := by rw [hr₂, explicitM_def]
  have hM2 : explicitM ψ₂.rank 6 2 = 1 := by rw [hr₂, explicitM_def]
  have hξ13 : xiCoeff ψ₂ d 6 1 3 = -θ := by
    have ht := xiCoeff_eq_top_one ψ₂ d (h := 6) (by rw [hr₂]; decide) (by rw [hr₂]; decide)
    rw [hM1] at ht; exact ht
  have hξ12 : xiCoeff ψ₂ d 6 1 2 = θ := by
    rw [xiCoeff_eq_mid ψ₂ d (h := 6) (k := 1) (l := 2) (by rw [hr₂]; decide)
      (by rw [hr₂]; decide) le_rfl (by rw [hM1]; decide) (by rw [hM1, hr₂]; decide), hM1, hr₂]
    simp only [↓reduceIte, show 3 - 2 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
      zero_sub, show (2 : ℕ) + 1 = 3 by rfl]
    change -(xiCoeff ψ₂ d 6 1 3 * frobPow F K 3 b₂) = θ
    rw [hξ13, hb2]; simp
  have hξ11 : xiCoeff ψ₂ d 6 1 1 = 0 := by
    rw [xiCoeff_eq_mid ψ₂ d (h := 6) (k := 1) (l := 1) (by rw [hr₂]; decide)
      (by rw [hr₂]; decide) le_rfl (by rw [hM1]; decide) (by rw [hM1, hr₂]; decide), hM1, hr₂]
    simp only [↓reduceIte, zero_sub, show 3 - 1 = 2 by rfl,
      show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    change -(xiCoeff ψ₂ d 6 1 2 * frobPow F K 2 b₂ +
      xiCoeff ψ₂ d 6 1 3 * frobPow F K 3 b₁) = 0
    rw [hξ12, hξ13, hb1, hb2]; simp
  have hξ10 : xiCoeff ψ₂ d 6 1 0 = θ ^ 28 - θ ^ 2 - θ := by
    rw [xiCoeff_eq_low ψ₂ d (h := 6) (k := 1) (l := 0) (by rw [hr₂]; decide)
      (by rw [hr₂]; decide) le_rfl (by rw [hM1, hr₂]), hr₂]
    simp only [↓reduceIte, zero_add, zero_sub, show 3 - 1 = 2 by rfl,
      show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    change -(xiCoeff ψ₂ d 6 1 3 * (frobPow F K 3 θ - θ)) -
      (xiCoeff ψ₂ d 6 1 2 * frobPow F K 2 b₁ + xiCoeff ψ₂ d 6 1 1 * frobPow F K 1 b₂) = _
    rw [hξ13, hξ12, hξ11, hb1, hb2, ratFunc_frobPow_X]; norm_num; ring
  have hξ21 : xiCoeff ψ₂ d 6 2 1 = -(θ ^ 3) := by
    have ht := xiCoeff_eq_top_succ ψ₂ d (h := 6) (by rw [hr₂]; decide) (by rw [hr₂]; decide)
      (k := 2) le_rfl
    rw [hM2, hM1, hξ13, map_neg, ratFunc_frobPow_X] at ht; norm_num at ht; exact ht
  have hξ20 : xiCoeff ψ₂ d 6 2 0 = -(θ ^ 3) := by
    rw [xiCoeff_eq_mid ψ₂ d (h := 6) (k := 2) (l := 0) (by rw [hr₂]; decide)
      (by rw [hr₂]; decide) (by decide) (by rw [hM2]; decide) (by rw [hM2, hr₂]; decide),
      hM2, hr₂]
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.zero_add,
      show 3 - 1 = 2 by rfl, show 1 - 0 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
    change frobPow F K 1 (xiCoeff ψ₂ d 6 1 2) - xiCoeff ψ₂ d 6 2 1 * frobPow F K 1 b₂ = -(θ ^ 3)
    rw [hξ12, hξ21, hb2, ratFunc_frobPow_X, map_one, show (3 : ℕ) ^ 1 = 3 by decide]
    calc θ ^ 3 - -(θ ^ 3) * 1 = (2 : K) * θ ^ 3 := by ring
      _ = (3 : K) * θ ^ 3 - θ ^ 3 := by ring
      _ = -(θ ^ 3) := by rw [ratFunc_zmod3_three_eq_zero, zero_mul, zero_sub]
  have hu_c7 : (aldWitnessPoly ψ₁ ψ₂ d 6).coeff 7 = -frobPow F K 7 θ := by
    rw [aldWitnessPoly_case2 ψ₁ ψ₂ d (by omega) (by omega), hM2, hr₁, hr₂]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add]
    have hc_sum : ∀ l ∈ ({0, 1} : Finset ℕ), (∑ i ∈ Finset.Icc 1 7,
        (C (ψ₁.atT.coeff i * frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 l)) *
          (X : FrobeniusSkewPoly F K) ^ (l + i - 1))).coeff 7 =
        if l = 1 then frobPow F K 6 (xiCoeff ψ₂ d 6 2 1) else 0 := fun l hl ↦ by
      rw [finsetSum_coeff]
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · simp only [show ¬(0 : ℕ) = 1 by decide, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi ↦ by
          have := Finset.mem_Icc.mp hi
          rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)]
      · rcases Finset.mem_singleton.mp hl' with rfl
        have hrank1 : ψ₁.atT.coeff 7 = 1 := by
          have h := coeff_rank_of_isMonic_cw hmon₁
          rwa [hr₁] at h
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single 7
          (fun i hi h7 ↦ by
            have := Finset.mem_Icc.mp hi
            rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)])
          (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hn),
          coeff_C_mul_X_pow_cw,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (7 : ℕ) = 1 + 7 - 1) h),
          hrank1, one_mul]
    have hj_sum : ∀ l ∈ ({0, 1} : Finset ℕ),
        (C (xiTwoRoot ψ₂ d 6 l) * ∑ j ∈ Finset.Icc (3 - l) 3,
          C (if j = 3 then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            X ^ (j + l - 1)).coeff 7 = 0 := fun l hl ↦ by
      have hsum : (∑ j ∈ Finset.Icc (3 - l) 3,
          (C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 7) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [coeff_C_mul_X_pow_cw]
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
          · rcases Finset.mem_singleton.mp hl' with rfl
            have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
      have h0 : ((C (xiTwoRoot ψ₂ d 6 l) : FrobeniusSkewPoly F K) *
          ∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 7 =
          xiTwoRoot ψ₂ d 6 l * (∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 7 :=
        coeff_C_mul _ _ 7
      rw [h0, finsetSum_coeff, hsum, mul_zero]
    rw [coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      hj_sum 0 (by decide), hj_sum 1 (by decide), hc_sum 0 (by decide), hc_sum 1 (by decide),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp only [coeff_zero, zero_add, add_zero]
    have htop1 : xiCoeff ψ₂ d 6 1 3 = -d := by
      have ht := xiCoeff_eq_top_one ψ₂ d (h := 6) (by rw [hr₂]; decide) (by rw [hr₂]; decide)
      rw [hM1] at ht; exact ht
    have htop2 : xiCoeff ψ₂ d 6 2 1 = frobPow F K 1 (xiCoeff ψ₂ d 6 1 3) := by
      have ht := xiCoeff_eq_top_succ ψ₂ d (h := 6) (by rw [hr₂]; decide) (by rw [hr₂]; decide)
        (k := 2) le_rfl
      rw [hM2, hM1] at ht; exact ht
    rw [htop2, htop1, map_neg, map_neg, frobPow_frobPow_of_add_cw (rfl : 6 + 1 = 7) d]
  have hp_deg : p_le6.natDegree ≤ 6 := by
    have hdeg_le : ∀ (c : K) (k : ℕ), k ≤ 6 →
        (C c * (X : FrobeniusSkewPoly F K) ^ k).natDegree ≤ 6 :=
      fun c k hk ↦ (natDegree_C_mul_X_pow_le_cw c k).trans hk
    have hdeg1 : ∀ c : K, (C c * (X : FrobeniusSkewPoly F K)).natDegree ≤ 6 := fun c ↦ by
      simpa using hdeg_le c 1 (by decide)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_cw _).le.trans (by decide)) (hdeg1 _)))
      (hdeg_le _ 2 (by decide)))) (hdeg_le _ 3 (by decide)))) (hdeg_le _ 4 (by decide))))
      (hdeg_le _ 5 (by decide)))) (hdeg_le _ 6 (by decide)))
  have ht_c7 : table3U736.coeff 7 = frobPow F K 14 d := by
    dsimp [table3U736]
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt (by decide)), zero_add,
      tau_pow_mul_C, coeff_C_mul_X_pow_cw, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      frobPow_frobPow_of_add_cw (rfl : 7 + 7 = 14) d]
  have hu_c0 : (aldWitnessPoly ψ₁ ψ₂ d 6).coeff 0 = θ ^ 28 - θ ^ 4 - θ ^ 2 - θ := by
    rw [aldWitnessPoly_case2 ψ₁ ψ₂ d (by omega) (by omega), hM2, hr₁, hr₂]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add]
    have hi0 : (∑ i ∈ Finset.Icc 1 7, C (ψ₁.atT.coeff i *
        frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 0)) *
          (X : FrobeniusSkewPoly F K) ^ (0 + i - 1)).coeff 0 =
        a 1 * xiCoeff ψ₂ d 6 2 0 := by
      rw [finsetSum_coeff, Finset.sum_eq_single 1
        (fun i hi h1 ↦ by
          have := Finset.mem_Icc.mp hi
          rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)])
        (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩) hn),
        coeff_C_mul_X_pow_cw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp [a]
    have hi1 : (∑ i ∈ Finset.Icc 1 7, C (ψ₁.atT.coeff i *
        frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 1)) *
          (X : FrobeniusSkewPoly F K) ^ (1 + i - 1)).coeff 0 = 0 := by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_Icc.mp hi
        rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)]
    have hj_zero : ∀ l ∈ ({0, 1} : Finset ℕ),
        (C (xiTwoRoot ψ₂ d 6 l) * ∑ j ∈ Finset.Icc (3 - l) 3,
          C (if j = 3 then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            X ^ (j + l - 1)).coeff 0 = 0 := fun l hl ↦ by
      have hsum : (∑ j ∈ Finset.Icc (3 - l) 3,
          (C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [coeff_C_mul_X_pow_cw]
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
          · rcases Finset.mem_singleton.mp hl' with rfl
            have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
      have h0 : ((C (xiTwoRoot ψ₂ d 6 l) : FrobeniusSkewPoly F K) *
          ∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 0 =
          xiTwoRoot ψ₂ d 6 l * (∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 0 :=
        coeff_C_mul _ _ 0
      rw [h0, finsetSum_coeff, hsum, mul_zero]
    rw [coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      hj_zero 0 (by decide), hj_zero 1 (by decide), hi0, hi1]
    simp only [coeff_zero, zero_add, add_zero]
    rw [hξ10, ha1, hξ20]; ring
  have hp_c0 : table3U736_leadFixed.coeff 0 = -(θ ^ 28) - θ ^ 5 - θ ^ 4 + θ ^ 2 + θ := by
    dsimp [table3U736_leadFixed, p_le6]
    simp only [coeff_add, coeff_C, coeff_C_mul_X_cw, coeff_C_mul_X_pow_cw]
    simp only [↓reduceIte, show ¬ (0 : ℕ) = 1 by decide, show ¬ (0 : ℕ) = 2 by decide,
      show ¬ (0 : ℕ) = 3 by decide, show ¬ (0 : ℕ) = 4 by decide,
      show ¬ (0 : ℕ) = 5 by decide, show ¬ (0 : ℕ) = 6 by decide,
      show ¬ (0 : ℕ) = 7 by decide, add_zero]
    rw [ha1, hb1, hb2, ratFunc_frobPow_X, map_one]
    dsimp [d]; rw [ratFunc_frobPow_X]; norm_num; ring
  have hu_c1 : (aldWitnessPoly ψ₁ ψ₂ d 6).coeff 1 = -(θ ^ 10) - θ ^ 4 := by
    rw [aldWitnessPoly_case2 ψ₁ ψ₂ d (by omega) (by omega), hM2, hr₁, hr₂]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add]
    have hi0 : (∑ i ∈ Finset.Icc 1 7, C (ψ₁.atT.coeff i *
        frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 0)) *
          (X : FrobeniusSkewPoly F K) ^ (0 + i - 1)).coeff 1 =
        a 2 * frobPow F K 1 (xiCoeff ψ₂ d 6 2 0) := by
      rw [finsetSum_coeff, Finset.sum_eq_single 2
        (fun i hi h2 ↦ by
          have := Finset.mem_Icc.mp hi
          rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)])
        (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by decide, by decide⟩) hn),
        coeff_C_mul_X_pow_cw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hi1 : (∑ i ∈ Finset.Icc 1 7, C (ψ₁.atT.coeff i *
        frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 1)) *
          (X : FrobeniusSkewPoly F K) ^ (1 + i - 1)).coeff 1 =
        a 1 * xiCoeff ψ₂ d 6 2 1 := by
      rw [finsetSum_coeff, Finset.sum_eq_single 1
        (fun i hi h1 ↦ by
          have := Finset.mem_Icc.mp hi
          rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)])
        (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩) hn),
        coeff_C_mul_X_pow_cw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp [a]
    have hj_zero : ∀ l ∈ ({0, 1} : Finset ℕ),
        (C (xiTwoRoot ψ₂ d 6 l) * ∑ j ∈ Finset.Icc (3 - l) 3,
          C (if j = 3 then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            X ^ (j + l - 1)).coeff 1 = 0 := fun l hl ↦ by
      have hsum : (∑ j ∈ Finset.Icc (3 - l) 3,
          (C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 1) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [coeff_C_mul_X_pow_cw]
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
          · rcases Finset.mem_singleton.mp hl' with rfl
            have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
      have h0 : ((C (xiTwoRoot ψ₂ d 6 l) : FrobeniusSkewPoly F K) *
          ∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 1 =
          xiTwoRoot ψ₂ d 6 l * (∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 1 :=
        coeff_C_mul _ _ 1
      rw [h0, finsetSum_coeff, hsum, mul_zero]
    rw [coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      hj_zero 0 (by decide), hj_zero 1 (by decide), hi0, hi1]
    simp only [coeff_zero, zero_add, add_zero]
    rw [hξ11, ha1, ha2, hξ20, hξ21, map_neg, map_pow, ratFunc_frobPow_X]; norm_num; ring
  have hp_c1 : table3U736_leadFixed.coeff 1 = θ ^ 4 - θ ^ 10 - θ ^ 11 := by
    dsimp [table3U736_leadFixed, p_le6]
    simp only [coeff_add, coeff_C, coeff_C_mul_X_cw, coeff_C_mul_X_pow_cw]
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (1 : ℕ) = 2 by decide,
      show ¬ (1 : ℕ) = 3 by decide, show ¬ (1 : ℕ) = 4 by decide,
      show ¬ (1 : ℕ) = 5 by decide, show ¬ (1 : ℕ) = 6 by decide,
      show ¬ (1 : ℕ) = 7 by decide, zero_add, add_zero]
    rw [ha1, ha2, hb1, hb2]
    dsimp [d]; rw [ratFunc_frobPow_X, ratFunc_frobPow_X, map_one, map_one]; norm_num; ring
  have hc1_ne : table3U736_leadFixed.coeff 1 ≠ (-aldWitnessPoly ψ₁ ψ₂ d 6).coeff 1 := by
    intro heq
    rw [hp_c1, coeff_neg, hu_c1] at heq
    have hP := ratFunc_poly_coeff_ne_zero 3
      (Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 10 : Polynomial (ZMod 3)) 11
      (by simp)
    apply hP
    simp only [map_add, map_pow, RatFunc.algebraMap_X]
    calc (θ : K) ^ 11 + θ ^ 10 + θ ^ 10
        = -(-(θ ^ 10) - θ ^ 4) - (θ ^ 4 - θ ^ 10 - θ ^ 11) := by ring
      _ = 0 := by rw [← heq, sub_self]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_, hc1_ne⟩
  · rw [htel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    have hc7 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 7) hu
    rw [hu_c7, ht_c7, ratFunc_frobPow_X, ratFunc_frobPow_X] at hc7
    exact ratFunc_X_pow_add_X_pow_ne_zero 3 (by decide : 3 ^ 14 ≠ 3 ^ 7)
      (by rw [← sub_eq_zero]; rw [← hc7]; ring)
  · rw [htel, show -((aldWitnessPoly ψ₁ ψ₂ d 6) * ψ₂.atT - ψ₁.atT * (aldWitnessPoly ψ₁ ψ₂ d 6)) =
        (-aldWitnessPoly ψ₁ ψ₂ d 6) * ψ₂.atT - ψ₁.atT * (-aldWitnessPoly ψ₁ ψ₂ d 6) by
        rw [neg_mul, mul_neg]; abel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    have hc7 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 7) hu
    rw [coeff_neg, hu_c7, ht_c7, neg_neg, ratFunc_frobPow_X, ratFunc_frobPow_X] at hc7
    exact ratFunc_X_pow_sub_X_pow_ne_zero 3 (by decide : 3 ^ 7 ≠ 3 ^ 14) (sub_eq_zero.mpr hc7)
  · rw [htel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    have hc0 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 0) hu
    rw [hu_c0, hp_c0] at hc0
    have hP := ratFunc_poly_coeff_ne_zero 3
      (Polynomial.X ^ 28 + Polynomial.X ^ 28 + Polynomial.X ^ 5 -
        Polynomial.X ^ 2 - Polynomial.X ^ 2 - Polynomial.X - Polynomial.X : Polynomial (ZMod 3))
      28 (by
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
        decide)
    apply hP
    simp only [map_sub, map_add, map_pow, RatFunc.algebraMap_X]
    calc (θ : K) ^ 28 + θ ^ 28 + θ ^ 5 - θ ^ 2 - θ ^ 2 - θ - θ
        = (θ ^ 28 - θ ^ 4 - θ ^ 2 - θ) - (-(θ ^ 28) - θ ^ 5 - θ ^ 4 + θ ^ 2 + θ) := by ring
      _ = 0 := by rw [hc0, sub_self]
  · rw [htel, show -((aldWitnessPoly ψ₁ ψ₂ d 6) * ψ₂.atT - ψ₁.atT * (aldWitnessPoly ψ₁ ψ₂ d 6)) =
        (-aldWitnessPoly ψ₁ ψ₂ d 6) * ψ₂.atT - ψ₁.atT * (-aldWitnessPoly ψ₁ ψ₂ d 6) by
        rw [neg_mul, mul_neg]; abel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    have hc0 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 0) hu
    rw [coeff_neg, hu_c0, hp_c0] at hc0
    have hP := ratFunc_poly_coeff_ne_zero 3
      (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 4 : Polynomial (ZMod 3)) 5
      (by simp)
    apply hP
    simp only [map_add, map_pow, RatFunc.algebraMap_X]
    calc (θ : K) ^ 5 + θ ^ 4 + θ ^ 4
        = -(θ ^ 28 - θ ^ 4 - θ ^ 2 - θ) - (-(θ ^ 28) - θ ^ 5 - θ ^ 4 + θ ^ 2 + θ) := by ring
      _ = 0 := by rw [hc0, sub_self]

/-- **Erratum 4 (`DDC.tex:979`, Table 3 row `(8, 3, 6)`)**: with non-constant `d = θ`, `a₇ = θ ≠ 1`,
and `b₂ = θ` over `RatFunc (ZMod 3)`, the printed increment `diff_printed` differs from both
`±(u(8,3,6) - u(7,3,6))` (including at `τ^6` for `(1 - a₇)`, `τ^8`, and `τ^7` for `b₂^{(11)}`),
and adding it to either `± aldWitnessPoly(7,3,6)` fails `±(dblDual(ψ₁') - δ) = u * ψ₂ - ψ₁' * u`. -/
theorem erratum_table3_836_false :
    let F := ZMod 3
    let K := RatFunc (ZMod 3)
    let θ : K := RatFunc.X
    let ψ₁ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 7 (by decide) 0 (by simp) (by simp)
    let ψ₁' : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 8 (by decide) (C θ * X ^ 7) (by simp)
        (by exact (natDegree_C_mul_X_pow_le_cw θ 7).trans_lt (by decide))
    let ψ₂ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 3 (by decide) (C θ * X ^ 2) (by simp)
        (by exact (natDegree_C_mul_X_pow_le_cw θ 2).trans_lt (by decide))
    let d : K := θ
    let a₇ := ψ₁'.atT.coeff 7
    let b₂ := ψ₂.atT.coeff 2
    let diff_printed : FrobeniusSkewPoly F K :=
      C (frobPow F K 7 d * (1 - a₇) * (frobPow F K 7 b₂ + frobPow F K 10 b₂)) * X ^ 6 -
      C (frobPow F K 7 d * (1 - a₇) + frobPow F K 8 d * (frobPow F K 8 b₂ - frobPow F K 11 b₂)) *
        X ^ 7 +
      C (frobPow F K 8 d) * X ^ 8
    let u8_neg_printed := -aldWitnessPoly ψ₁ ψ₂ d 6 + diff_printed
    let u8_pos_printed := aldWitnessPoly ψ₁ ψ₂ d 6 + diff_printed
    diff_printed ≠ aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6 ∧
    diff_printed ≠ -(aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6) ∧
    diff_printed.coeff 6 ≠ (aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6).coeff 6 ∧
    dblDualBideriv ψ₁' ψ₂ (dualBideriv ψ₁' ψ₂ (C d * X ^ 6)) - C d * X ^ 6 ≠
      u8_neg_printed * ψ₂.atT - ψ₁'.atT * u8_neg_printed ∧
    -(dblDualBideriv ψ₁' ψ₂ (dualBideriv ψ₁' ψ₂ (C d * X ^ 6)) - C d * X ^ 6) ≠
      u8_neg_printed * ψ₂.atT - ψ₁'.atT * u8_neg_printed ∧
    dblDualBideriv ψ₁' ψ₂ (dualBideriv ψ₁' ψ₂ (C d * X ^ 6)) - C d * X ^ 6 ≠
      u8_pos_printed * ψ₂.atT - ψ₁'.atT * u8_pos_printed ∧
    -(dblDualBideriv ψ₁' ψ₂ (dualBideriv ψ₁' ψ₂ (C d * X ^ 6)) - C d * X ^ 6) ≠
      u8_pos_printed * ψ₂.atT - ψ₁'.atT * u8_pos_printed := by
  intro F K θ ψ₁ ψ₁' ψ₂ d a₇ b₂ diff_printed u8_neg_printed u8_pos_printed
  have hmon₁ : ψ₁.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hmon₁' : ψ₁'.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hmon₂ : ψ₂.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hr₁ : ψ₁.rank = 7 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₁' : ψ₁'.rank = 8 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₂ : ψ₂.rank = 3 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have ha7 : a₇ = θ := by
    dsimp [a₇]; rw [mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_X_pow_nat_cw]
  have hb2 : b₂ = θ := by
    dsimp [b₂]; rw [mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_X_pow_nat_cw]
  have hcoeff : ∀ i ∈ Finset.Ico 1 ψ₁.rank, ψ₁'.atT.coeff i = ψ₁.atT.coeff i := fun i hi ↦ by
    have hi' := Finset.mem_Ico.mp hi; rw [hr₁] at hi'
    rw [mkSimpleDrinfeld_atT, mkSimpleDrinfeld_atT]
    simp [coeff_add, coeff_C, coeff_X_pow_nat_cw,
      show i ≠ 0 by omega, show i ≠ 7 by omega, show (7 : ℕ) ≠ i by omega, show i ≠ 8 by omega]
  have hstep := obs_b_aldWitnessPoly_step ψ₁ ψ₁' ψ₂ hmon₁ hmon₁' (by omega)
    (by omega) hcoeff d (h := 6) (by omega)
  have hM1 : explicitM ψ₂.rank 6 1 = 3 := by rw [hr₂, explicitM_def]
  have hM2 : explicitM ψ₂.rank 6 2 = 1 := by rw [hr₂, explicitM_def]
  have hxi13 : xiCoeff ψ₂ d 6 1 3 = -θ := by
    have ht := xiCoeff_eq_top_one ψ₂ d (h := 6) (by rw [hr₂]; decide) (by rw [hr₂]; decide)
    rw [hM1] at ht; exact ht
  have hxi21 : xiCoeff ψ₂ d 6 2 1 = -frobPow F K 1 θ := by
    have ht := xiCoeff_eq_top_succ ψ₂ d (h := 6) (by rw [hr₂]; decide) (by rw [hr₂]; decide)
      (k := 2) le_rfl
    rw [hM2, hM1, hxi13, map_neg] at ht; exact ht
  have hxi20 : xiCoeff ψ₂ d 6 2 0 = frobPow F K 1 θ * (frobPow F K 4 θ + frobPow F K 1 θ) := by
    rw [xiCoeff_eq_mid ψ₂ d (h := 6) (k := 2) (l := 0) (by rw [hr₂]; decide)
      (by rw [hr₂]; decide) (by decide) (by rw [hM2]; decide) (by rw [hM2, hr₂]; decide),
      hM2, hr₂]
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.zero_add,
      show 3 - 1 = 2 by rfl, show 1 - 0 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have h12 : xiCoeff ψ₂ d 6 1 2 = θ * frobPow F K 3 θ := by
      rw [xiCoeff_eq_mid ψ₂ d (h := 6) (k := 1) (l := 2) (by rw [hr₂]; decide)
        (by rw [hr₂]; decide) le_rfl (by rw [hM1]; decide) (by rw [hM1, hr₂]; decide), hM1, hr₂]
      simp only [↓reduceIte, show 3 - 2 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
        zero_sub, show (2 : ℕ) + 1 = 3 by rfl]
      change -(xiCoeff ψ₂ d 6 1 3 * frobPow F K 3 b₂) = _
      rw [hxi13, hb2]; ring
    change frobPow F K 1 (xiCoeff ψ₂ d 6 1 2) -
      xiCoeff ψ₂ d 6 2 1 * frobPow F K 1 b₂ = _
    rw [h12, hxi21, hb2, map_mul, frobPow_frobPow_of_add_cw (rfl : 1 + 3 = 4) θ]; ring
  have hstep_exp : aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6 =
      C ((θ - 1) * frobPow F K 7 θ * (frobPow F K 10 θ + frobPow F K 7 θ)) * X ^ 6 +
      C (frobPow F K 7 θ * (1 - θ) +
        frobPow F K 8 θ * (frobPow F K 11 θ + frobPow F K 8 θ)) * X ^ 7 -
      C (frobPow F K 8 θ) * X ^ 8 := by
    dsimp [a₇] at ha7
    rw [hstep, show explicitM ψ₂.rank 6 2 + 1 = 2 by rw [hM2], Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hr₁, ha7]
    simp only [zero_add, show 1 + 7 - 1 = 7 by rfl, show 1 + 7 = 8 by rfl,
      show 7 - 1 = 6 by rfl]
    rw [hxi20, hxi21, map_mul (frobPow F K 6), map_add (frobPow F K 6),
      frobPow_frobPow_of_add_cw (rfl : 6 + 1 = 7) θ,
      frobPow_frobPow_of_add_cw (rfl : 6 + 4 = 10) θ,
      map_mul (frobPow F K 7), map_add (frobPow F K 7),
      frobPow_frobPow_of_add_cw (rfl : 7 + 1 = 8) θ,
      frobPow_frobPow_of_add_cw (rfl : 7 + 4 = 11) θ,
      map_neg (frobPow F K 6), frobPow_frobPow_of_add_cw (rfl : 6 + 1 = 7) θ,
      map_neg (frobPow F K 7), frobPow_frobPow_of_add_cw (rfl : 7 + 1 = 8) θ]
    refine TauCeti.OreExtension.ext fun n ↦ ?_
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow_cw]
    split_ifs <;> first | omega | ring
  have hdp_exp : diff_printed =
      C (frobPow F K 7 θ * (1 - θ) * (frobPow F K 7 θ + frobPow F K 10 θ)) * X ^ 6 -
      C (frobPow F K 7 θ * (1 - θ) +
        frobPow F K 8 θ * (frobPow F K 8 θ - frobPow F K 11 θ)) * X ^ 7 +
      C (frobPow F K 8 θ) * X ^ 8 := by
    dsimp [diff_printed, d]; rw [ha7, hb2]
  have hd_c8 : diff_printed.coeff 8 = frobPow F K 8 θ := by
    rw [hdp_exp, coeff_add, coeff_sub, coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      coeff_C_mul_X_pow_cw]
    simp
  have hs_c8 : (aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6).coeff 8 =
      -frobPow F K 8 θ := by
    rw [hstep_exp, coeff_sub, coeff_add, coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      coeff_C_mul_X_pow_cw]
    simp
  have hd_c7 : diff_printed.coeff 7 =
      -(frobPow F K 7 θ * (1 - θ) +
        frobPow F K 8 θ * (frobPow F K 8 θ - frobPow F K 11 θ)) := by
    rw [hdp_exp, coeff_add, coeff_sub, coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      coeff_C_mul_X_pow_cw]
    simp only [show ¬ (7 : ℕ) = 6 by decide, show ¬ (7 : ℕ) = 8 by decide, ↓reduceIte,
      zero_sub, add_zero]
  have hs_c7 : (aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6).coeff 7 =
      frobPow F K 7 θ * (1 - θ) + frobPow F K 8 θ * (frobPow F K 11 θ + frobPow F K 8 θ) := by
    rw [hstep_exp, coeff_sub, coeff_add, coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      coeff_C_mul_X_pow_cw]
    simp
  have hd_c6 : diff_printed.coeff 6 =
      frobPow F K 7 θ * (1 - θ) * (frobPow F K 7 θ + frobPow F K 10 θ) := by
    rw [hdp_exp, coeff_add, coeff_sub, coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      coeff_C_mul_X_pow_cw]
    simp
  have hs_c6 : (aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6).coeff 6 =
      (θ - 1) * frobPow F K 7 θ * (frobPow F K 10 θ + frobPow F K 7 θ) := by
    rw [hstep_exp, coeff_sub, coeff_add, coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      coeff_C_mul_X_pow_cw]
    simp
  have hθ0 : θ ≠ 0 := by
    simpa [RatFunc.algebraMap_X] using ratFunc_poly_coeff_ne_zero 3 Polynomial.X 1 (by simp)
  have h1θ : (1 : K) - θ ≠ 0 := by
    simpa [pow_zero, pow_one] using ratFunc_X_pow_sub_X_pow_ne_zero 3 (by decide : 0 ≠ 1)
  have hne1 : diff_printed ≠ aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6 := by
    intro heq
    have hc8 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 8) heq
    rw [hd_c8, hs_c8, ratFunc_frobPow_X] at hc8
    have h0 : 2 * (θ ^ (3 ^ 8) : K) = 0 := by
      calc 2 * (θ ^ (3 ^ 8) : K) = θ ^ (3 ^ 8) - -(θ ^ (3 ^ 8)) := by ring
        _ = 0 := by rw [← hc8, sub_self]
    exact ratFunc_zmod3_two_ne_zero ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hθ0))
  have hne2 : diff_printed ≠ -(aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6) := by
    intro heq
    have hc7 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 7) heq
    rw [hd_c7, coeff_neg, hs_c7, ratFunc_frobPow_X, ratFunc_frobPow_X, ratFunc_frobPow_X] at hc7
    have h0 : 2 * (θ ^ (3 ^ 8) : K) * θ ^ (3 ^ 11) = 0 := by
      calc 2 * (θ ^ (3 ^ 8) : K) * θ ^ (3 ^ 11)
          = -(θ ^ (3 ^ 7) * (1 - θ) + θ ^ (3 ^ 8) * (θ ^ (3 ^ 8) - θ ^ (3 ^ 11))) -
            -(θ ^ (3 ^ 7) * (1 - θ) + θ ^ (3 ^ 8) * (θ ^ (3 ^ 11) + θ ^ (3 ^ 8))) := by ring
        _ = 0 := by
            change -(RatFunc.X ^ 3 ^ 7 * (1 - θ) + RatFunc.X ^ 3 ^ 8 *
              (RatFunc.X ^ 3 ^ 8 - RatFunc.X ^ 3 ^ 11)) -
              -(RatFunc.X ^ 3 ^ 7 * (1 - θ) + RatFunc.X ^ 3 ^ 8 *
              (RatFunc.X ^ 3 ^ 11 + RatFunc.X ^ 3 ^ 8)) = 0
            rw [hc7, sub_self]
    exact ratFunc_zmod3_two_ne_zero
      ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hθ0))).resolve_right
        (pow_ne_zero _ hθ0))
  have hne_c6 : diff_printed.coeff 6 ≠
      (aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6).coeff 6 := by
    intro hc6
    rw [hd_c6, hs_c6, ratFunc_frobPow_X, ratFunc_frobPow_X] at hc6
    have h0 : 2 * (1 - θ) * (θ ^ (3 ^ 7) : K) * (θ ^ (3 ^ 10) + θ ^ (3 ^ 7)) = 0 := by
      calc 2 * (1 - θ) * (θ ^ (3 ^ 7) : K) * (θ ^ (3 ^ 10) + θ ^ (3 ^ 7))
          = θ ^ (3 ^ 7) * (1 - θ) * (θ ^ (3 ^ 7) + θ ^ (3 ^ 10)) -
            (θ - 1) * θ ^ (3 ^ 7) * (θ ^ (3 ^ 10) + θ ^ (3 ^ 7)) := by ring
        _ = 0 := by rw [hc6, sub_self]
    have hsum_ne : (θ ^ (3 ^ 10) : K) + θ ^ (3 ^ 7) ≠ 0 :=
      ratFunc_X_pow_add_X_pow_ne_zero 3 (by decide : 3 ^ 10 ≠ 3 ^ 7)
    have h2 : 2 * (1 - θ) * (θ ^ (3 ^ 7) : K) = 0 := (mul_eq_zero.mp h0).resolve_right hsum_ne
    have h1 : 2 * (1 - θ) = 0 := (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hθ0)
    exact ratFunc_zmod3_two_ne_zero ((mul_eq_zero.mp h1).resolve_right h1θ)
  have hu_c8 : (aldWitnessPoly ψ₁ ψ₂ d 6).coeff 8 = 0 := by
    rw [aldWitnessPoly_case2 ψ₁ ψ₂ d (by omega) (by omega), hM2, hr₁, hr₂]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, zero_add]
    have hi : ∀ l ∈ ({0, 1} : Finset ℕ), (∑ i ∈ Finset.Icc 1 7,
        (C (ψ₁.atT.coeff i * frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 l)) *
          (X : FrobeniusSkewPoly F K) ^ (l + i - 1))).coeff 8 = 0 := fun l hl ↦ by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [coeff_C_mul_X_pow_cw]
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · have := Finset.mem_Icc.mp hi; exact ite_eq_right_iff.mpr (by omega)
        · rcases Finset.mem_singleton.mp hl' with rfl
          have := Finset.mem_Icc.mp hi; exact ite_eq_right_iff.mpr (by omega)
    have hj : ∀ l ∈ ({0, 1} : Finset ℕ),
        (C (xiTwoRoot ψ₂ d 6 l) * ∑ j ∈ Finset.Icc (3 - l) 3,
          C (if j = 3 then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            X ^ (j + l - 1)).coeff 8 = 0 := fun l hl ↦ by
      have hsum : (∑ j ∈ Finset.Icc (3 - l) 3,
          (C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
            (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 8) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [coeff_C_mul_X_pow_cw]
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
          · rcases Finset.mem_singleton.mp hl' with rfl
            have := Finset.mem_Icc.mp hj; exact ite_eq_right_iff.mpr (by omega)
      have h0 : ((C (xiTwoRoot ψ₂ d 6 l) : FrobeniusSkewPoly F K) *
          ∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 8 =
          xiTwoRoot ψ₂ d 6 l * (∑ j ∈ Finset.Icc (3 - l) 3,
            C (if j = 3 then (1 : K) else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              (X : FrobeniusSkewPoly F K) ^ (j + l - 1)).coeff 8 :=
        coeff_C_mul _ _ 8
      rw [h0, finsetSum_coeff, hsum, mul_zero]
    have hi0 : (∑ x ∈ Finset.Icc 1 7,
        (C (ψ₁.atT.coeff x * frobPow F K (x - 1) (xiCoeff ψ₂ d 6 2 0)) *
          (X : FrobeniusSkewPoly F K) ^ (x - 1))).coeff 8 = 0 := by
      simpa only [Nat.zero_add] using hi 0 (by decide)
    rw [coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      hi0, hi 1 (by decide), hj 0 (by decide), hj 1 (by decide)]
    simp
  have hu_c7 : (aldWitnessPoly ψ₁ ψ₂ d 6).coeff 7 = -frobPow F K 7 θ := by
    rw [aldWitnessPoly_case2 ψ₁ ψ₂ d (by omega) (by omega), hM2, hr₁, hr₂]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add]
    have hi0 : (∑ i ∈ Finset.Icc 1 7, C (ψ₁.atT.coeff i *
        frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 0)) *
          (X : FrobeniusSkewPoly F K) ^ (0 + i - 1)).coeff 7 = 0 := by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_Icc.mp hi
        rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)]
    have hi1 : (∑ i ∈ Finset.Icc 1 7, C (ψ₁.atT.coeff i *
        frobPow F K (i - 1) (xiCoeff ψ₂ d 6 2 1)) *
          (X : FrobeniusSkewPoly F K) ^ (1 + i - 1)).coeff 7 =
        frobPow F K 6 (xiCoeff ψ₂ d 6 2 1) := by
      have hrank1 : ψ₁.atT.coeff 7 = 1 := by
        have h := coeff_rank_of_isMonic_cw hmon₁
        rwa [hr₁] at h
      rw [finsetSum_coeff, Finset.sum_eq_single 7
        (fun i hi h7 ↦ by
          have := Finset.mem_Icc.mp hi
          rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)])
        (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hn),
        coeff_C_mul_X_pow_cw,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (7 : ℕ) = 1 + 7 - 1) h),
        hrank1, one_mul]
    have hj0 : (C (xiTwoRoot ψ₂ d 6 0) * ∑ j ∈ Finset.Icc (3 - 0) 3,
        C (if j = 3 then 1 else frobPow F K (0 - 1) (ψ₂.atT.coeff j)) *
          (X : FrobeniusSkewPoly F K) ^ (j + 0 - 1)).coeff 7 = 0 := by
      have hsum : (∑ j ∈ Finset.Icc (3 - 0) 3,
          (C (if j = 3 then (1 : K) else frobPow F K (0 - 1) (ψ₂.atT.coeff j)) *
            (X : FrobeniusSkewPoly F K) ^ (j + 0 - 1)).coeff 7) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_Icc.mp hj
          rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)]
      rw [coeff_C_mul, finsetSum_coeff, hsum, mul_zero]
    have hj1 : (C (xiTwoRoot ψ₂ d 6 1) * ∑ j ∈ Finset.Icc (3 - 1) 3,
        C (if j = 3 then 1 else frobPow F K (1 - 1) (ψ₂.atT.coeff j)) *
          (X : FrobeniusSkewPoly F K) ^ (j + 1 - 1)).coeff 7 = 0 := by
      have hsum : (∑ j ∈ Finset.Icc (3 - 1) 3,
          (C (if j = 3 then (1 : K) else frobPow F K (1 - 1) (ψ₂.atT.coeff j)) *
            (X : FrobeniusSkewPoly F K) ^ (j + 1 - 1)).coeff 7) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_Icc.mp hj
          rw [coeff_C_mul_X_pow_cw, ite_eq_right_iff.mpr (by omega)]
      rw [coeff_C_mul, finsetSum_coeff, hsum, mul_zero]
    rw [coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      hi0, hi1, hj0, hj1, hxi21, map_neg, frobPow_frobPow_of_add_cw (rfl : 6 + 1 = 7) θ]
    simp
  have htel' := monic_case2_telescoping ψ₁' ψ₂ hmon₁' hmon₂ (by rw [hr₂]; decide)
    (by rw [hr₁', hr₂]; decide) d (h := 6) (by rw [hr₂]; decide) (by rw [hr₂])
    (by rw [hr₁']; decide)
  refine ⟨hne1, hne2, hne_c6, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [htel'] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁' ψ₂ (by rw [hr₁', hr₂]; decide) heq
    have hc8 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 8) hu
    have hu'_c8 : (aldWitnessPoly ψ₁' ψ₂ d 6).coeff 8 = -frobPow F K 8 θ := by
      calc (aldWitnessPoly ψ₁' ψ₂ d 6).coeff 8
          = ((aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6) +
              aldWitnessPoly ψ₁ ψ₂ d 6).coeff 8 := by congr 1; abel
        _ = (aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6).coeff 8 +
              (aldWitnessPoly ψ₁ ψ₂ d 6).coeff 8 := coeff_add _ _ 8
        _ = -frobPow F K 8 θ := by rw [hs_c8, hu_c8, add_zero]
    dsimp [u8_neg_printed] at hc8
    rw [coeff_add, coeff_neg, hu'_c8, hu_c8, hd_c8, ratFunc_frobPow_X] at hc8
    change -(θ ^ (3 ^ 8) : K) = -0 + θ ^ (3 ^ 8) at hc8
    have h0 : 2 * (θ ^ (3 ^ 8) : K) = 0 := by
      calc 2 * (θ ^ (3 ^ 8) : K) = (-0 + θ ^ (3 ^ 8)) - -(θ ^ (3 ^ 8)) := by ring
        _ = 0 := by rw [← hc8, sub_self]
    exact ratFunc_zmod3_two_ne_zero ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hθ0))
  · rw [htel', show -((aldWitnessPoly ψ₁' ψ₂ d 6) * ψ₂.atT -
          ψ₁'.atT * (aldWitnessPoly ψ₁' ψ₂ d 6)) =
        (-aldWitnessPoly ψ₁' ψ₂ d 6) * ψ₂.atT - ψ₁'.atT * (-aldWitnessPoly ψ₁' ψ₂ d 6) by
        rw [neg_mul, mul_neg]; abel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁' ψ₂ (by rw [hr₁', hr₂]; decide) heq
    dsimp [u8_neg_printed] at hu
    exact hne2 (by
      calc diff_printed = (-aldWitnessPoly ψ₁ ψ₂ d 6 + diff_printed) +
          aldWitnessPoly ψ₁ ψ₂ d 6 := by abel
        _ = -aldWitnessPoly ψ₁' ψ₂ d 6 + aldWitnessPoly ψ₁ ψ₂ d 6 := by rw [← hu]
        _ = -(aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6) := by abel)
  · rw [htel'] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁' ψ₂ (by rw [hr₁', hr₂]; decide) heq
    dsimp [u8_pos_printed] at hu
    exact hne1 (by rw [hu]; abel)
  · rw [htel', show -((aldWitnessPoly ψ₁' ψ₂ d 6) * ψ₂.atT -
          ψ₁'.atT * (aldWitnessPoly ψ₁' ψ₂ d 6)) =
        (-aldWitnessPoly ψ₁' ψ₂ d 6) * ψ₂.atT - ψ₁'.atT * (-aldWitnessPoly ψ₁' ψ₂ d 6) by
        rw [neg_mul, mul_neg]; abel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁' ψ₂ (by rw [hr₁', hr₂]; decide) heq
    have hc7 := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 7) hu
    have hu'_c7 : (aldWitnessPoly ψ₁' ψ₂ d 6).coeff 7 =
        (frobPow F K 7 θ * (1 - θ) +
          frobPow F K 8 θ * (frobPow F K 11 θ + frobPow F K 8 θ)) - frobPow F K 7 θ := by
      calc (aldWitnessPoly ψ₁' ψ₂ d 6).coeff 7
          = ((aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6) +
              aldWitnessPoly ψ₁ ψ₂ d 6).coeff 7 := by congr 1; abel
        _ = (aldWitnessPoly ψ₁' ψ₂ d 6 - aldWitnessPoly ψ₁ ψ₂ d 6).coeff 7 +
              (aldWitnessPoly ψ₁ ψ₂ d 6).coeff 7 := coeff_add _ _ 7
        _ = (frobPow F K 7 θ * (1 - θ) +
              frobPow F K 8 θ * (frobPow F K 11 θ + frobPow F K 8 θ)) -
              frobPow F K 7 θ := by rw [hs_c7, hu_c7]; ring
    dsimp [u8_pos_printed] at hc7
    rw [coeff_add, coeff_neg, hu'_c7, hu_c7, hd_c7, ratFunc_frobPow_X, ratFunc_frobPow_X,
      ratFunc_frobPow_X] at hc7
    change -(θ ^ (3 ^ 7) * (1 - θ) + θ ^ (3 ^ 8) * (θ ^ (3 ^ 11) + θ ^ (3 ^ 8)) -
        θ ^ (3 ^ 7)) =
      -(θ ^ (3 ^ 7)) + -(θ ^ (3 ^ 7) * (1 - θ) +
        θ ^ (3 ^ 8) * (θ ^ (3 ^ 8) - θ ^ (3 ^ 11))) at hc7
    have h0 : 2 * (θ ^ (3 ^ 7) - θ ^ (3 ^ 8 + 3 ^ 11) : K) = 0 := by
      have hpow : (θ : K) ^ (3 ^ 8 + 3 ^ 11) = θ ^ (3 ^ 8) * θ ^ (3 ^ 11) := pow_add θ _ _
      rw [hpow]
      calc 2 * (θ ^ (3 ^ 7) - θ ^ (3 ^ 8) * θ ^ (3 ^ 11) : K)
          = -(θ ^ (3 ^ 7) * (1 - θ) + θ ^ (3 ^ 8) * (θ ^ (3 ^ 11) + θ ^ (3 ^ 8)) -
              θ ^ (3 ^ 7)) -
            (-(θ ^ (3 ^ 7)) + -(θ ^ (3 ^ 7) * (1 - θ) +
              θ ^ (3 ^ 8) * (θ ^ (3 ^ 8) - θ ^ (3 ^ 11)))) := by ring
        _ = 0 := by rw [hc7, sub_self]
    have hsub := (mul_eq_zero.mp h0).resolve_left ratFunc_zmod3_two_ne_zero
    exact ratFunc_X_pow_sub_X_pow_ne_zero 3 (by decide : 3 ^ 7 ≠ 3 ^ 8 + 3 ^ 11) hsub

/-- **Erratum 5 (`DDC.tex:1713`, Remark 2)**: summing the first sum `\sum_l \xi_{1,l}\tau^l` in
Remark 2 over all `l ∈ range r₂` instead of `l ∈ range (r₂ - 1)` adds a spurious `l = r₂ - 1`
term `ξ_{1, r₂ - 1} τ^{r₂ - 1}` that fails `± (dblDual - δ) = u * ψ₂ - ψ₁ * u` over
`RatFunc (ZMod 2)`. -/
theorem erratum_remark2_spurious_term_false :
    let F := ZMod 2
    let K := RatFunc (ZMod 2)
    let θ : K := RatFunc.X
    let ψ₁ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 7 (by decide) 0 (by simp) (by simp)
    let ψ₂ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 3 (by decide) (X ^ 2) (by simp)
        (by exact (natDegree_X_pow_cw (F := F) (K := K) 2).le.trans_lt (by decide))
    let d : K := 1
    let h : ℕ := 6
    let u_rem2 := aldWitnessPoly ψ₁ ψ₂ d h +
      C (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1)) * X ^ (ψ₂.rank - 1)
    dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ h)) - C d * X ^ h ≠
      u_rem2 * ψ₂.atT - ψ₁.atT * u_rem2 ∧
    -(dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ h)) - C d * X ^ h) ≠
      u_rem2 * ψ₂.atT - ψ₁.atT * u_rem2 := by
  intro F K θ ψ₁ ψ₂ d h u_rem2
  have hmon₁ : ψ₁.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hmon₂ : ψ₂.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hr₁ : ψ₁.rank = 7 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₂ : ψ₂.rank = 3 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hb2 : ψ₂.atT.coeff 2 = 1 := by
    rw [mkSimpleDrinfeld_atT]; simp [coeff_add, coeff_C, coeff_X_pow_nat_cw]
  have hξ12 : xiCoeff ψ₂ d h 1 (ψ₂.rank - 1) = 1 := by
    have hM1 : explicitM ψ₂.rank h 1 = 3 := by
      change explicitM ψ₂.rank 6 1 = 3; rw [hr₂, explicitM_def]
    have htop : xiCoeff ψ₂ d h 1 3 = -1 := by
      have ht := xiCoeff_eq_top_one ψ₂ d (h := h) (by rw [hr₂]; decide)
        (by rw [hr₂]; change 3 ≤ 6; decide)
      rw [hM1] at ht; exact ht
    have hmid := xiCoeff_eq_mid ψ₂ d (h := h) (k := 1) (l := 2) (by rw [hr₂]; decide)
      (by rw [hr₂]; change 3 ≤ 6; decide) le_rfl
      (by rw [hM1]; decide) (by rw [hM1, hr₂]; decide)
    rw [hM1, hr₂] at hmid
    have hmid' : xiCoeff ψ₂ d h 1 2 =
        -(∑ j ∈ Finset.Icc 1 1, xiCoeff ψ₂ d h 1 (2 + j) *
          frobPow F K (2 + j) (ψ₂.atT.coeff (3 - j))) := by
      simpa using hmid
    rw [hr₂, show 3 - 1 = 2 by rfl, hmid', Finset.Icc_self, Finset.sum_singleton,
      show 2 + 1 = 3 by rfl, show 3 - 1 = 2 by rfl, htop, hb2]
    simp
  have htel := monic_case2_telescoping ψ₁ ψ₂ hmon₁ hmon₂ (by rw [hr₂]; decide)
    (by rw [hr₁, hr₂]; decide) d (h := h) (hh1 := by rw [hr₂]; change 2 * 3 - 1 ≤ 6; decide)
    (hh2 := by rw [hr₂])
    (hh₁ := by rw [hr₁]; change 6 < 7; decide)
  have hsp : C (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1)) * (X : FrobeniusSkewPoly F K) ^ (ψ₂.rank - 1) ≠
      0 := by
    intro h0
    have hc := congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff (ψ₂.rank - 1)) h0
    rw [coeff_C_mul_X_pow_cw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hξ12, coeff_zero] at hc
    exact one_ne_zero hc
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [htel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    dsimp [u_rem2] at hu
    exact hsp (by
      rw [← add_sub_cancel_left (aldWitnessPoly ψ₁ ψ₂ d h)
        (C (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1)) * (X : FrobeniusSkewPoly F K) ^ (ψ₂.rank - 1)),
        ← hu, sub_self])
  · rw [htel, show -((aldWitnessPoly ψ₁ ψ₂ d h) * ψ₂.atT - ψ₁.atT * (aldWitnessPoly ψ₁ ψ₂ d h)) =
        (-aldWitnessPoly ψ₁ ψ₂ d h) * ψ₂.atT - ψ₁.atT * (-aldWitnessPoly ψ₁ ψ₂ d h) by
        rw [neg_mul, mul_neg]; abel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    rw [fsp_zmod2_neg_eq] at hu
    dsimp [u_rem2] at hu
    exact hsp (by
      rw [← add_sub_cancel_left (aldWitnessPoly ψ₁ ψ₂ d h)
        (C (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1)) * (X : FrobeniusSkewPoly F K) ^ (ψ₂.rank - 1)),
        ← hu, sub_self])

/-- **Erratum 6 (`DDC.tex:1385`, Table 5 row `(13, 6, 11)`)**: replacing `b_j^{(2)}` by
`b_j^{(3)}` in `u_{2,3}(\tau)` fails `± (Δ_{2,3}^\vee - δ_{2,3}^{\mathrm{red}}) = u * ψ₂ - ψ₁ * u`
over `RatFunc (ZMod 2)` at `τ^5` (`θ^8 ≠ θ^4`). -/
theorem erratum_table5_13_6_11_false :
    let F := ZMod 2
    let K := RatFunc (ZMod 2)
    let θ : K := RatFunc.X
    let ψ₁ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 13 (by decide) 0 (by simp) (by simp)
    let ψ₂ : DrinfeldModule F K θ :=
      mkSimpleDrinfeld θ 1 one_ne_zero 6 (by decide) (C θ * X ^ 3) (by simp)
        (by exact (natDegree_C_mul_X_pow_le_cw θ 3).trans_lt (by decide))
    let ξ : K := 1
    let ξroot : K := 1
    let l : ℕ := 3
    let V_true : FrobeniusSkewPoly F K :=
      C ξroot * ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank,
        C (if j = ψ₂.rank then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) * X ^ (j + l - 1)
    let U_true : FrobeniusSkewPoly F K :=
      ∑ i ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K (i - 1) ξ) * X ^ (l + i - 1)
    let u_printed : FrobeniusSkewPoly F K :=
      U_true + C ξroot * ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank,
        C (if j = ψ₂.rank then 1 else frobPow F K l (ψ₂.atT.coeff j)) * X ^ (j + l - 1)
    dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l ξ)) -
        (-(V_true * ψ₂.atT - C θ * V_true)) ≠
      u_printed * ψ₂.atT - ψ₁.atT * u_printed ∧
    -(dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l ξ)) -
        (-(V_true * ψ₂.atT - C θ * V_true))) ≠
      u_printed * ψ₂.atT - ψ₁.atT * u_printed := by
  intro F K θ ψ₁ ψ₂ ξ ξroot l V_true U_true u_printed
  have hmon₁ : ψ₁.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hmon₂ : ψ₂.IsMonic := mkSimpleDrinfeld_isMonic _ _ _ _ _ _
  have hr₁ : ψ₁.rank = 13 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₂ : ψ₂.rank = 6 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hlem := lem_straszny_two ψ₁ ψ₂ hmon₁ hmon₂ (by omega) (by omega)
    (l := l) (by omega) ξ ξroot (by simp [ξ, ξroot])
  have hb3 : ψ₂.atT.coeff 3 = θ := by
    rw [mkSimpleDrinfeld_atT]; simp [coeff_add, coeff_C, coeff_X_pow_nat_cw]
  have hU_c5 : U_true.coeff 5 = 0 := by
    dsimp [U_true]; rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi; rw [hr₁] at hi'
    rw [coeff_C_mul_X_pow_cw]; split_ifs with heq
    · have hi3 : i = 3 := by omega
      subst hi3
      rw [mkSimpleDrinfeld_atT]
      simp [coeff_add, coeff_C, coeff_X_pow_nat_cw]
    · rfl
  have hVt_c5 : V_true.coeff 5 = θ ^ 4 := by
    dsimp [V_true]
    rw [coeff_C_mul, finsetSum_coeff, hr₂]
    rw [Finset.sum_eq_single 3
      (fun j hj hne ↦ by
        have := Finset.mem_Icc.mp hj; rw [coeff_C_mul_X_pow_cw]
        exact ite_eq_right_iff.mpr (by omega))
      (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn)]
    dsimp [l]
    rw [coeff_C_mul_X_pow_cw, hb3, ratFunc_frobPow_X]
    simp [ξroot]; rfl
  have hup_c5 : u_printed.coeff 5 = θ ^ 8 := by
    dsimp [u_printed]
    rw [coeff_add, hU_c5, zero_add, coeff_C_mul, finsetSum_coeff, hr₂]
    rw [Finset.sum_eq_single 3
      (fun j hj hne ↦ by
        have := Finset.mem_Icc.mp hj; rw [coeff_C_mul_X_pow_cw]
        exact ite_eq_right_iff.mpr (by omega))
      (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hn)]
    dsimp [l]
    rw [coeff_C_mul_X_pow_cw, hb3, ratFunc_frobPow_X]
    simp [ξroot]; rfl
  have hne_c5 : u_printed.coeff 5 ≠ (U_true + V_true).coeff 5 := by
    rw [hup_c5, coeff_add, hU_c5, zero_add, hVt_c5, ← sub_ne_zero]
    exact ratFunc_X_pow_sub_X_pow_ne_zero 2 (by decide : 8 ≠ 4)
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [hlem] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    exact hne_c5 (congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 5) hu).symm
  · rw [hlem, show -((U_true + V_true) * ψ₂.atT - ψ₁.atT * (U_true + V_true)) =
        (-(U_true + V_true)) * ψ₂.atT - ψ₁.atT * (-(U_true + V_true)) by
        rw [neg_mul, mul_neg]; abel] at heq
    have hu := inner_eq_iff_of_rank_ne ψ₁ ψ₂ (by rw [hr₁, hr₂]; decide) heq
    rw [fsp_zmod2_neg_eq] at hu
    exact hne_c5 (congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 5) hu).symm

end ErrataCounterexamples

end Papers.arxiv_2606_14399

end
