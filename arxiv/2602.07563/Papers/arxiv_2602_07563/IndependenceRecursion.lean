module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07563.ForwardIndependence
import Mathlib.Tactic

/-!
# Proof of the Ghost Generating Function Recursion and Transpose Symmetry

Formalization of Section 3.4 of `arXiv:2602.07563v1` under standard
Lean axioms.

## Source correspondence

- `\label{T:matchingRecursion}` (`Moments1.tex`, lines 6003–6039):
  `denom_eval_ne_zero_ghostRat_of_re_nonpos`, `tendsto_ghostExpectation_div_pow_eq_evalRatFunc`,
  `probGhostGF`, `probGhostGF_eq_evalRatFunc`, `probGhostGF_recursion_zero` (`\eqref{recursion0}`),
  `probGhostGF_recursion_pos` (`\eqref{recursionThm}`),
  `complexMGF_eq_evalRatFunc_mgfRat_of_re_nonpos`, `mgfRat_swap`.

## Formalization Notes

None.
-/

open scoped BigOperators Topology MeasureTheory ProbabilityTheory Polynomial
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2602_07563

public section

/-! ### Main Recursion and Transpose Symmetry -/

section MainRecursion

private lemma re_pos_ne_zero {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun e ↦ by
  have := congrArg Complex.re e; simp at this; linarith

private lemma tendsto_div_add_nhdsWithin (a b : ℂ) (hb : b ≠ 0) :
    Tendsto (fun h : ℝ ↦ a / (b + (h : ℂ))) (𝓝[>] 0) (𝓝 (a / b)) := by
  have h0 : Tendsto (fun h : ℝ ↦ (h : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun h : ℝ ↦ b + (h : ℂ)) (𝓝[>] 0) (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add h0
  exact tendsto_const_nhds.div hden hb

private lemma one_sub_re_pos {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z.re ≤ 0) :
    (1 - (c : ℂ) * z) ≠ 0 := re_pos_ne_zero (by
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have : 0 ≤ c * (-z.re) := mul_nonneg hc.le (neg_nonneg.mpr hz); linarith)

private lemma denom_eval_C_ne_zero (c z : ℂ) : (RatFunc.C c).denom.eval z ≠ 0 :=
  denom_eval_ne_zero_of_eq_div (P := Polynomial.C c) (Q := 1)
    (by simp [RatFunc.algebraMap_C]) (by simp)

private lemma denom_eval_X_ne_zero (z : ℂ) : (RatFunc.X : RatFunc ℂ).denom.eval z ≠ 0 :=
  denom_eval_ne_zero_of_eq_div (P := Polynomial.X) (Q := 1)
    (by simp [RatFunc.algebraMap_X]) (by simp)

private lemma denom_eval_mul_ne_zero {F G : RatFunc ℂ} {z : ℂ}
    (hF : F.denom.eval z ≠ 0) (hG : G.denom.eval z ≠ 0) : (F * G).denom.eval z ≠ 0 :=
  denom_eval_ne_zero_of_eq_div (P := F.num * G.num) (Q := F.denom * G.denom)
    (by rw [map_mul, map_mul, mul_div_mul_comm, RatFunc.num_div_denom, RatFunc.num_div_denom])
    (by simp [hF, hG])

private lemma denom_eval_add_ne_zero {F G : RatFunc ℂ} {z : ℂ}
    (hF : F.denom.eval z ≠ 0) (hG : G.denom.eval z ≠ 0) : (F + G).denom.eval z ≠ 0 :=
  denom_eval_ne_zero_of_eq_div (P := F.num * G.denom + G.num * F.denom) (Q := F.denom * G.denom)
    (by rw [map_add, map_mul, map_mul, map_mul, add_div,
        mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero G.denom_ne_zero),
        mul_comm (algebraMap ℂ[X] (RatFunc ℂ) G.num) _,
        mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero F.denom_ne_zero),
        RatFunc.num_div_denom, RatFunc.num_div_denom])
    (by simp [hF, hG])

/-- For `k ≤ m`, `k ≤ n`, and `z.re ≤ 0`, the reduced denominator of `ghostRat k m n d` never
vanishes at `z`. -/
theorem denom_eval_ne_zero_ghostRat_of_re_nonpos {k m n d : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : z.re ≤ 0) :
    (ghostRat k (m : ℂ) (n : ℂ) d).denom.eval z ≠ 0 := by
  by_cases hdk : d ≤ k
  · simp only [ghostRat_def, hdk, ↓reduceIte]
    refine denom_eval_ne_zero_of_eq_div
      (ghostTriangularRat_eq_div_triangularPoly k (m : ℂ) (n : ℂ) (by omega : k - d ≤ k)) ?_
    rw [triangularDenPoly_def, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j' _; rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro i' hi'
    have hlt : j' < i' ∧ i' ≤ k := ⟨(Finset.mem_Icc.mp hi').1, (Finset.mem_Icc.mp hi').2⟩
    have hc : (0 : ℝ) < ((i' - j' : ℕ) : ℝ) / (((n : ℝ) - k + i') * ((m : ℝ) - j')) := by
      have h1 : (0 : ℝ) < ((i' - j' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i' - j')
      have h2 : (0 : ℝ) < (n : ℝ) - k + i' := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have : (1 : ℝ) ≤ i' := by exact_mod_cast (by omega : 1 ≤ i')
        linarith
      have h3 : (0 : ℝ) < (m : ℝ) - j' := by
        have : (j' : ℝ) < m := by exact_mod_cast (by omega : j' < m)
        linarith
      exact div_pos h1 (mul_pos h2 h3)
    simpa only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_natCast] using one_sub_re_pos hc hz
  · simp [ghostRat_def, hdk]

private lemma tendsto_ghostExpectation_div_pow_of_gt {k m n d : ℕ} (hkd : k < d) (z : ℂ) :
    Tendsto (fun h ↦ ghostExpectation k m n d h z / (h : ℂ) ^ d)
      (𝓝[>] 0) (𝓝 (evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) d) z)) := by
  have h0 : (fun h : ℝ ↦ ghostExpectation k m n d h z / (h : ℂ) ^ d) = fun _ ↦ 0 := by
    ext h; rw [ghostExpectation_def]; simp [ghostCountIndicator_of_gt hkd]
  rw [h0, ghostRat_of_gt k _ _ hkd, evalRatFunc_zero]; exact tendsto_const_nhds

private lemma evalRatFunc_ghostRat_zero_right {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) {z : ℂ} (hz : z.re ≤ 0) :
    evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) 0) z =
      (z / (n : ℂ)) * evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) 1) z +
        evalRatFunc (ghostRat (k - 1) (m : ℂ) ((n - 1 : ℕ) : ℂ) 0) z := by
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hd1 := denom_eval_ne_zero_ghostRat_of_re_nonpos (d := 1) hkm hkn hz
  have hd0 := denom_eval_ne_zero_ghostRat_of_re_nonpos (k := k - 1) (m := m) (n := n - 1)
    (d := 0) (by omega) (by omega) hz
  have hCX := denom_eval_mul_ne_zero (denom_eval_C_ne_zero (1 / (n : ℂ)) z) (denom_eval_X_ne_zero z)
  rw [ghostRat_zero_right hk1 (m : ℂ) (n : ℂ), ← hn1,
    evalRatFunc_add (denom_eval_mul_ne_zero hCX hd1) hd0,
    evalRatFunc_mul hCX hd1, evalRatFunc_mul (denom_eval_C_ne_zero _ z) (denom_eval_X_ne_zero z),
    evalRatFunc_C, evalRatFunc_X]; ring

private lemma evalRatFunc_ghostRat_pos_right {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) (hd1 : 1 ≤ d) (hdk : d ≤ k) {z : ℂ} (hz : z.re ≤ 0) :
    evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) d) z =
      (1 - ((d : ℂ) / (((m : ℂ) - (k : ℂ) + (d : ℂ)) * (n : ℂ))) * z)⁻¹ *
        ((1 / ((m : ℂ) - (k : ℂ) + (d : ℂ))) *
            evalRatFunc (ghostRat (k - 1) (m : ℂ) ((n - 1 : ℕ) : ℂ) (d - 1)) z +
          (((d + 1 : ℕ) : ℂ) / (n : ℂ)) * z *
            evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) (d + 1)) z +
          evalRatFunc (ghostRat (k - 1) (m : ℂ) ((n - 1 : ℕ) : ℂ) d) z) := by
  have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  set c : ℂ := (d : ℂ) / (((m : ℂ) - (k : ℂ) + (d : ℂ)) * (n : ℂ))
  have hlin_ne : 1 - c * z ≠ 0 := by
    have hc : (0 : ℝ) < (d : ℝ) / (((m : ℝ) - k + d) * n) := by
      have h1 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have h2 : (0 : ℝ) < (m : ℝ) - k + d := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hkm
        linarith
      have h3 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact div_pos h1 (mul_pos h2 h3)
    simpa only [c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_natCast] using one_sub_re_pos hc hz
  have hlin_eq : (1 - RatFunc.C c * RatFunc.X : RatFunc ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.C c * Polynomial.X) := by
    simp [map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hlinP_ne : (1 - Polynomial.C c * Polynomial.X).eval z ≠ 0 := by simpa using hlin_ne
  have hlin_num : (1 - RatFunc.C c * RatFunc.X : RatFunc ℂ).num.eval z ≠ 0 := by
    rw [hlin_eq, RatFunc.num_algebraMap]; exact hlinP_ne
  have hlin_inv_den : ((1 - RatFunc.C c * RatFunc.X : RatFunc ℂ)⁻¹).denom.eval z ≠ 0 :=
    denom_eval_ne_zero_of_eq_div (P := 1) (Q := 1 - Polynomial.C c * Polynomial.X)
      (by rw [hlin_eq, map_one, one_div]) hlinP_ne
  have hd_sub1 := denom_eval_ne_zero_ghostRat_of_re_nonpos (k := k - 1) (m := m) (n := n - 1)
    (d := d - 1) (by omega) (by omega) hz
  have hd_sub0 := denom_eval_ne_zero_ghostRat_of_re_nonpos (k := k - 1) (m := m) (n := n - 1)
    (d := d) (by omega) (by omega) hz
  have hd_succ := denom_eval_ne_zero_ghostRat_of_re_nonpos (d := d + 1) hkm hkn hz
  have hT1_den := denom_eval_mul_ne_zero
    (denom_eval_C_ne_zero (1 / ((m : ℂ) - (k : ℂ) + (d : ℂ))) z) hd_sub1
  have hCX := denom_eval_mul_ne_zero (denom_eval_C_ne_zero (((d + 1 : ℕ) : ℂ) / (n : ℂ)) z)
    (denom_eval_X_ne_zero z)
  have hT2_den := denom_eval_mul_ne_zero hCX hd_succ
  rw [ghostRat_pos_right hk1 hd1 hdk (m : ℂ) (n : ℂ), ← hn1]
  rw [evalRatFunc_mul hlin_inv_den (denom_eval_add_ne_zero (denom_eval_add_ne_zero hT1_den hT2_den)
      hd_sub0),
    evalRatFunc_inv hlin_num, hlin_eq, evalRatFunc_algebraMap,
    evalRatFunc_add (denom_eval_add_ne_zero hT1_den hT2_den) hd_sub0,
    evalRatFunc_add hT1_den hT2_den,
    evalRatFunc_mul (denom_eval_C_ne_zero _ z) hd_sub1, evalRatFunc_C,
    evalRatFunc_mul hCX hd_succ,
    evalRatFunc_mul (denom_eval_C_ne_zero _ z) (denom_eval_X_ne_zero z),
    evalRatFunc_C, evalRatFunc_X]
  simp [c]

/-- **Theorem 8, convergence to the rational recursion**: for all
`k ≤ m`, `k ≤ n`, `d : ℕ`, and `z : ℂ` with `z.re ≤ 0`, the scaled ghost expectation
`ghostExpectation k m n d h z / h^d` converges as `h → 0⁺` to
`evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) d) z`. -/
theorem tendsto_ghostExpectation_div_pow_eq_evalRatFunc {k m n d : ℕ}
    (hkm : k ≤ m) (hkn : k ≤ n) {z : ℂ} (hz : z.re ≤ 0) :
    Tendsto (fun h ↦ ghostExpectation k m n d h z / (h : ℂ) ^ d)
      (𝓝[>] 0) (𝓝 (evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) d) z)) := by
  induction k generalizing m n d with
  | zero =>
      cases d with
      | zero => simpa [complexMGF_zero_left] using tendsto_ghostExpectation_zero hkm hkn hz
      | succ d' => exact tendsto_ghostExpectation_div_pow_of_gt (Nat.succ_pos d') z
  | succ k ih =>
      have hpos : ∀ r d, 1 ≤ d → k + 2 - d ≤ r →
          Tendsto (fun h ↦ ghostExpectation (k + 1) m n d h z / (h : ℂ) ^ d)
            (𝓝[>] 0) (𝓝 (evalRatFunc (ghostRat (k + 1) (m : ℂ) (n : ℂ) d) z)) := by
        intro r; induction r with
        | zero => intro d _ hr; exact tendsto_ghostExpectation_div_pow_of_gt (by omega) z
        | succ r ihr =>
            intro d hd1 hr
            by_cases hdk : d ≤ k + 1
            · set D : ℂ := (m : ℂ) - ((k + 1 : ℕ) : ℂ) + (d : ℂ)
              have hD_pos : (0 : ℝ) < (m : ℝ) - ((k + 1 : ℕ) : ℝ) + (d : ℝ) := by
                have : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hkm
                have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
                linarith
              have hD_re : D.re = (m : ℝ) - ((k + 1 : ℕ) : ℝ) + (d : ℝ) := by
                simp only [D, Complex.add_re, Complex.sub_re, Complex.natCast_re]
              have hD_ne : D ≠ 0 := re_pos_ne_zero (hD_re ▸ hD_pos)
              have hD1_ne : D + 1 ≠ 0 := re_pos_ne_zero (by
                simp only [Complex.add_re, Complex.one_re, hD_re]; linarith)
              have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hA_ne : ∀ t : ℝ, 0 ≤ t →
                  1 - ((d : ℂ) / ((D + (t : ℂ)) * (n : ℂ))) * z ≠ 0 := fun t ht ↦ by
                have hc : (0 : ℝ) < (d : ℝ) / (((m : ℝ) - ((k + 1 : ℕ) : ℝ) + d + t) * n) :=
                  div_pos (by exact_mod_cast (by omega : 0 < d))
                    (mul_pos (by linarith) (by exact_mod_cast (by omega : 0 < n)))
                simpa only [D, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
                  Complex.ofReal_sub, Complex.ofReal_natCast] using one_sub_re_pos hc hz
              have hA0_ne : 1 - ((d : ℂ) / (D * (n : ℂ))) * z ≠ 0 := by
                simpa only [Complex.ofReal_zero, add_zero] using hA_ne 0 le_rfl
              have hL_sub1 := ih (m := m) (n := n - 1) (d := d - 1) (by omega) (by omega)
              have hL_sub0 := ih (m := m) (n := n - 1) (d := d) (by omega) (by omega)
              have hL_succ := ihr (d + 1) (by omega) (by omega)
              have hc1 := tendsto_div_add_nhdsWithin 1 D hD_ne
              have hc2 := tendsto_div_add_nhdsWithin (D + 1) (D + 1) hD1_ne
              rw [div_self hD1_ne] at hc2
              have hA_lim : Tendsto (fun h : ℝ ↦ (1 - ((d : ℂ) / ((D + (h : ℂ)) * (n : ℂ))) * z)⁻¹)
                  (𝓝[>] 0) (𝓝 (1 - ((d : ℂ) / (D * (n : ℂ))) * z)⁻¹) := by
                have hdiv : Tendsto (fun h : ℝ ↦ (d : ℂ) / ((D + (h : ℂ)) * (n : ℂ)))
                    (𝓝[>] 0) (𝓝 ((d : ℂ) / (D * (n : ℂ)))) := by
                  simpa only [div_div, mul_comm (n : ℂ)] using
                    tendsto_div_add_nhdsWithin ((d : ℂ) / (n : ℂ)) D hD_ne
                exact ((tendsto_const_nhds (x := (1 : ℂ))).sub
                  (hdiv.mul (tendsto_const_nhds (x := z)))).inv₀ hA0_ne
              have hRHS_lim := hA_lim.mul ((hc1.mul hL_sub1).add
                (hc2.mul (hL_sub0.add (hL_succ.const_mul ((((d + 1 : ℕ) : ℂ) / (n : ℂ)) * z)))))
              rw [one_mul] at hRHS_lim
              have htarget :
                  (1 - ((d : ℂ) / (D * (n : ℂ))) * z)⁻¹ *
                    ((1 / D) * evalRatFunc (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) (d - 1)) z +
                      (evalRatFunc (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) d) z +
                        (((d + 1 : ℕ) : ℂ) / (n : ℂ)) * z *
                          evalRatFunc (ghostRat (k + 1) (m : ℂ) (n : ℂ) (d + 1)) z)) =
                  evalRatFunc (ghostRat (k + 1) (m : ℂ) (n : ℂ) d) z := by
                rw [evalRatFunc_ghostRat_pos_right (k := k + 1) (by omega) hkm hkn hd1 hdk hz]
                simp only [D, Nat.add_sub_cancel]; ring
              rw [← htarget]; refine hRHS_lim.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
              have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
              have hDh_ne : D + (h : ℂ) ≠ 0 := re_pos_ne_zero (by
                simp only [Complex.add_re, Complex.ofReal_re, hD_re]; linarith)
              have hD1h_ne : D + 1 + (h : ℂ) ≠ 0 := re_pos_ne_zero (by
                simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, hD_re]; linarith)
              have hAh_ne := hA_ne h hh.le
              have h7 := ghostExpectation_eq_finite_h (k := k + 1) (by omega) hkm hkn hd1 hh hz
              have h1a := mixedGhostExpectation_eq_finite_h (k := k + 1) (d := d - 1) (by omega)
                hkm hkn hh hz
              have h1b := mixedGhostExpectation_eq_finite_h (k := k + 1) (d := d) (by omega)
                hkm hkn hh hz
              simp only [Nat.add_sub_cancel] at h1a h1b
              rw [Nat.sub_add_cancel hd1] at h1a; rw [h1a, h1b] at h7
              set E0 := ghostExpectation (k + 1) m n d h z
              set E1 := ghostExpectation (k + 1) m n (d + 1) h z
              set S0 := ghostExpectation k m (n - 1) d h z
              set S1 := ghostExpectation k m (n - 1) (d - 1) h z
              have h7' : E0 = ((h : ℂ) / (D + (h : ℂ))) *
                    (S1 + ((d : ℂ) / (n : ℂ)) * (z / (h : ℂ)) * E0) +
                  ((D + 1) / (D + 1 + (h : ℂ))) *
                    (S0 + (((d + 1 : ℕ) : ℂ) / (n : ℂ)) * (z / (h : ℂ)) * E1) := h7
              have hhd : (h : ℂ) ^ d = (h : ℂ) * (h : ℂ) ^ (d - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hd1]
              have hhd1 : (h : ℂ) ^ (d + 1) = (h : ℂ) * (h : ℂ) ^ d := by rw [pow_succ']
              apply mul_left_cancel₀ hAh_ne; rw [mul_inv_cancel_left₀ hAh_ne, hhd1, hhd]
              have hhd1_ne : (h : ℂ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hh_ne
              field_simp [hh_ne, hhd1_ne, hn_ne, hDh_ne, hD1h_ne] at h7' ⊢
              linear_combination -h7'
            · exact tendsto_ghostExpectation_div_pow_of_gt (by omega) z
      cases d with
      | succ d' => exact hpos (k + 2 - (d' + 1)) (d' + 1) (Nat.succ_pos d') le_rfl
      | zero =>
          have hL1 : Tendsto (fun h ↦ ghostExpectation (k + 1) m n 1 h z / (h : ℂ)) (𝓝[>] 0)
              (𝓝 (evalRatFunc (ghostRat (k + 1) (m : ℂ) (n : ℂ) 1) z)) := by
            simpa only [pow_one] using hpos (k + 1) 1 le_rfl (by omega)
          have hMGF := complexMGF_eq_recursion_zero (k := k + 1) (by omega) hkm hkn hz hL1
          have ht0 : Tendsto (fun h ↦ ghostExpectation k m (n - 1) 0 h z / (h : ℂ) ^ 0) (𝓝[>] 0)
              (𝓝 (complexMGF k m (n - 1) z)) := by
            simpa using tendsto_ghostExpectation_zero (k := k) (m := m) (n := n - 1)
              (by omega) (by omega) hz
          have hsub0 : complexMGF k m (n - 1) z =
              evalRatFunc (ghostRat k (m : ℂ) ((n - 1 : ℕ) : ℂ) 0) z :=
            tendsto_nhds_unique ht0 (ih (m := m) (n := n - 1) (d := 0) (by omega) (by omega))
          have heval0 := evalRatFunc_ghostRat_zero_right (k := k + 1) (by omega) hkm hkn hz
          simp only [Nat.add_sub_cancel] at hMGF heval0
          rw [hsub0, ← heval0] at hMGF
          simpa [← hMGF] using tendsto_ghostExpectation_zero hkm hkn hz

/-- The probabilistic ghost generating function $F_{k,m,n}^{(d)}(z) = \lim_{h \to 0^+}
h^{-d} \mathbb{E}_h[e^{z C_{k,m,n}} I_{k,m,n}(d)]$. -/
noncomputable def probGhostGF (k m n d : ℕ) (z : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun h ↦ ghostExpectation k m n d h z / (h : ℂ) ^ d)

/-- Unfolding lemma for `probGhostGF`. -/
theorem probGhostGF_def (k m n d : ℕ) (z : ℂ) :
    probGhostGF k m n d z =
      limUnder (𝓝[>] (0 : ℝ)) (fun h ↦ ghostExpectation k m n d h z / (h : ℂ) ^ d) := by rfl

/-- On $\mathrm{Re}(z) \le 0$, the probabilistic ghost generating function `probGhostGF` equals
the algebraic rational function `evalRatFunc (ghostRat k m n d) z`. -/
theorem probGhostGF_eq_evalRatFunc {k m n d : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : z.re ≤ 0) :
    probGhostGF k m n d z = evalRatFunc (ghostRat k (m : ℂ) (n : ℂ) d) z :=
  (tendsto_ghostExpectation_div_pow_eq_evalRatFunc hkm hkn hz).limUnder_eq

/-- **Theorem 8, equation `\eqref{recursion0}`**: for `1 ≤ k`,
`k ≤ m`, `k ≤ n`, and `z.re ≤ 0`,
$$F_{k,m,n}^{(0)}(z) = \frac{z}{n} F_{k,m,n}^{(1)}(z) + F_{k-1,m,n-1}^{(0)}(z).$$ -/
theorem probGhostGF_recursion_zero {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : z.re ≤ 0) :
    probGhostGF k m n 0 z =
      (z / (n : ℂ)) * probGhostGF k m n 1 z + probGhostGF (k - 1) m (n - 1) 0 z := by
  rw [probGhostGF_eq_evalRatFunc hkm hkn hz, probGhostGF_eq_evalRatFunc hkm hkn hz,
    probGhostGF_eq_evalRatFunc (by omega) (by omega) hz]
  exact evalRatFunc_ghostRat_zero_right hk1 hkm hkn hz

/-- **Theorem 8, equation `\eqref{recursionThm}`**: for `1 ≤ k`,
`k ≤ m`, `k ≤ n`, `1 ≤ d ≤ k`, and `z.re ≤ 0`,
$$F_{k,m,n}^{(d)}(z) = \left(1 - \frac{d z}{(m-k+d)n}\right)^{-1}
  \left(\frac{1}{m-k+d} F_{k-1,m,n-1}^{(d-1)}(z)
    + \frac{d+1}{n} z F_{k,m,n}^{(d+1)}(z) + F_{k-1,m,n-1}^{(d)}(z)\right).$$ -/
theorem probGhostGF_recursion_pos {k m n d : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (hd1 : 1 ≤ d) (hdk : d ≤ k) {z : ℂ} (hz : z.re ≤ 0) :
    probGhostGF k m n d z =
      (1 - ((d : ℂ) * z) / (((m : ℂ) - (k : ℂ) + (d : ℂ)) * (n : ℂ)))⁻¹ *
        ((1 / ((m : ℂ) - (k : ℂ) + (d : ℂ))) * probGhostGF (k - 1) m (n - 1) (d - 1) z +
          (((d + 1 : ℕ) : ℂ) / (n : ℂ)) * z * probGhostGF k m n (d + 1) z +
          probGhostGF (k - 1) m (n - 1) d z) := by
  rw [probGhostGF_eq_evalRatFunc hkm hkn hz,
    probGhostGF_eq_evalRatFunc (by omega) (by omega) hz,
    probGhostGF_eq_evalRatFunc hkm hkn hz,
    probGhostGF_eq_evalRatFunc (by omega) (by omega) hz,
    evalRatFunc_ghostRat_pos_right hk1 hkm hkn hd1 hdk hz, div_mul_eq_mul_div]

/-- Identification of the probabilistic complex MGF `complexMGF k m n z` with the algebraic
rational function `evalRatFunc (mgfRat k m n) z` on the closed left half-plane `z.re ≤ 0`. -/
theorem complexMGF_eq_evalRatFunc_mgfRat_of_re_nonpos {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : z.re ≤ 0) :
    complexMGF k m n z = evalRatFunc (mgfRat k m n) z := by
  rw [mgfRat_def]
  exact tendsto_nhds_unique
    (by simpa using tendsto_ghostExpectation_zero hkm hkn hz)
    (tendsto_ghostExpectation_div_pow_eq_evalRatFunc (d := 0) hkm hkn hz)

/-- Transpose symmetry of the algebraic MGF rational function: `mgfRat k m n = mgfRat k n m` for
all `k ≤ m` and `k ≤ n`. -/
theorem mgfRat_swap {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    mgfRat k m n = mgfRat k n m := by
  set F := mgfRat k m n; set G := mgfRat k n m
  let P : ℂ[X] := F.num * G.denom - G.num * F.denom
  have hroot : ∀ r : ℕ, P.IsRoot (-(r : ℂ)) := fun r ↦ by
    have hz : (-(r : ℂ)).re ≤ 0 := by simp
    have heq : evalRatFunc F (-(r : ℂ)) = evalRatFunc G (-(r : ℂ)) := by
      rw [← complexMGF_eq_evalRatFunc_mgfRat_of_re_nonpos hkm hkn hz,
        ← complexMGF_eq_evalRatFunc_mgfRat_of_re_nonpos hkn hkm hz]
      exact complexMGF_swap k m n (-(r : ℂ))
    have hFd : F.denom.eval (-(r : ℂ)) ≠ 0 := by
      simpa only [F, mgfRat_def] using denom_eval_ne_zero_ghostRat_of_re_nonpos (d := 0) hkm hkn hz
    have hGd : G.denom.eval (-(r : ℂ)) ≠ 0 := by
      simpa only [G, mgfRat_def] using denom_eval_ne_zero_ghostRat_of_re_nonpos (d := 0) hkn hkm hz
    rw [evalRatFunc_def, evalRatFunc_def, div_eq_div_iff hFd hGd] at heq
    simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_mul, heq, sub_self]
  have hsub : Set.range (fun r : ℕ ↦ -(r : ℂ)) ⊆ {z : ℂ | P.IsRoot z} := by
    rintro _ ⟨r, rfl⟩; exact hroot r
  have hinj : Function.Injective (fun r : ℕ ↦ -(r : ℂ)) := fun a b hab ↦
    Nat.cast_injective (neg_injective hab)
  have hinf : {z : ℂ | P.IsRoot z}.Infinite := (Set.infinite_range_of_injective hinj).mono hsub
  have hmul : F.num * G.denom = G.num * F.denom :=
    sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot P hinf)
  rw [← RatFunc.num_div_denom F, ← RatFunc.num_div_denom G,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero F.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero G.denom_ne_zero), ← map_mul, ← map_mul, hmul]

end MainRecursion

end

end Papers.arxiv_2602_07563
