module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.PassFiltrations

/-!
# Single-Step Error Propagation: Variance Bound (Lemma 1 and Theorem 1)

This module formalizes Lemma 1 (`lemma:boundness_v`) and Theorem 1 (`thm-utilde-u-0`) of
`arXiv:2602.20646v1`, deriving the exact depth-dependent amplification coefficients
`constCeDelta` (`C^e_{δ_i}`) and `constCeEps` (`C^e_{ε_{i+1}}`) of Eq. (`expr-C-delta-epsilon`,
`main.tex:611`) and proving the second-moment bound `E[‖ũ^(t) - u^(t)‖²]` under standard Lean
axioms.

## Main definitions and results

* `Papers.arxiv_2602_20646.constCeDelta`, `Papers.arxiv_2602_20646.constCeEps`: explicit
  variance amplification coefficients `C^e_{δ_i}` and `C^e_{ε_{i+1}}` from `main.tex:611`.
* `Papers.arxiv_2602_20646.lemma_boundness_v`: Lemma 1 (`main.tex:511–528`), uniform squared-norm
  bound `C_v² ≥ 1` on exact backward gradients `v_i^(t)`.
* `Papers.arxiv_2602_20646.norm_pertWeightGrad_sub_sq_le`: deterministic pointwise variance bound
  for `‖ũ - u‖²` in terms of `‖δ_i‖²` and `‖ε_{i+1}‖²`.
* `Papers.arxiv_2602_20646.integral_norm_pertWeightGrad_sub_sq_le`,
  `Papers.arxiv_2602_20646.HasPassFiltrations.integral_norm_pertWeightGrad_sub_sq_le`: Theorem 1
  (`thm-utilde-u-0`, `main.tex:532–615`), `E[‖ũ^(t) - u^(t)‖²] ≤ ∑ C^e_{δ_i} E[‖δ_i^(t)‖²] +
  ∑ C^e_{ε_{i+1}} E[‖ε_{i+1}^(t)‖²]`.

## Source correspondence

* Lemma 1 (`lemma:boundness_v`, `main.tex:511–528`): `lemma_boundness_v`.
* Theorem 1 (`thm-utilde-u-0`, `main.tex:532–615`), Eqs. (`error_variance`) and
  (`expr-C-delta-epsilon`): `constCeDelta`, `constCeEps`,
  `integral_norm_pertWeightGrad_sub_sq_le`.
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped BigOperators

/-! ### Explicit variance amplification coefficients (`main.tex:611`) -/

/-- Forward-perturbation variance coefficient `C^e_{δ_i}` (`main.tex:611`) at layer index
`k : Fin (N - 1)` (representing `i = k + 1 ∈ {1, …, N - 1}`). -/
def constCeDelta (N : ℕ) (C_df L_f L_df : ℝ) (k : Fin (N - 1)) : ℝ :=
  4 * constCv N C_df ^ 2 * L_df ^ 2 *
    ∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
      (∑ m ∈ Finset.range (j + 2), (3 * C_df ^ 2) ^ m) * (2 * L_f ^ 2) ^ (j - (k : ℕ))

/-- Unapplied unfolding equation for `constCeDelta`. -/
theorem constCeDelta_def (N : ℕ) (C_df L_f L_df : ℝ) (k : Fin (N - 1)) :
    constCeDelta N C_df L_f L_df k =
      4 * constCv N C_df ^ 2 * L_df ^ 2 *
        ∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
          (∑ m ∈ Finset.range (j + 2), (3 * C_df ^ 2) ^ m) * (2 * L_f ^ 2) ^ (j - (k : ℕ)) := by
  rfl

/-- Backward-perturbation variance coefficient `C^e_{ε_{i+1}} = ∑_{j=1}^i (3 C_{∇f}²)^j`
(`main.tex:611`) at index `k : Fin (N - 1)` (representing `i = k + 1 ∈ {1, …, N - 1}`). -/
def constCeEps (C_df : ℝ) {N : ℕ} (k : Fin (N - 1)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 ((k : ℕ) + 1), (3 * C_df ^ 2) ^ j

/-- Unapplied unfolding equation for `constCeEps`. -/
theorem constCeEps_def (C_df : ℝ) {N : ℕ} (k : Fin (N - 1)) :
    constCeEps C_df k = ∑ j ∈ Finset.Icc 1 ((k : ℕ) + 1), (3 * C_df ^ 2) ^ j := by rfl

/-- Nonnegativity of `constCeDelta`. -/
theorem constCeDelta_nonneg (N : ℕ) (C_df L_f L_df : ℝ) (k : Fin (N - 1)) :
    0 ≤ constCeDelta N C_df L_f L_df k := by
  rw [constCeDelta_def]
  refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (Finset.sum_nonneg fun m _ ↦ pow_nonneg (by positivity) m)
      (pow_nonneg (by positivity) _))

/-- Nonnegativity of `constCeEps`. -/
theorem constCeEps_nonneg (C_df : ℝ) {N : ℕ} (k : Fin (N - 1)) :
    0 ≤ constCeEps C_df k := by
  rw [constCeEps_def]
  exact Finset.sum_nonneg fun j _ ↦ pow_nonneg (by positivity) j

/-! ### Lemma 1: Uniform bound on exact backward gradients (`main.tex:511–528`) -/

/-- Lemma 1 (`lemma:boundness_v`, `main.tex:511–528`): under Assumption 3, there exists a constant
`C_v² ≥ 1` such that `‖v_k^(t)‖² ≤ C_v²` across all time steps `t`, sample realizations `ω`, and
layers `k`. -/
theorem lemma_boundness_v {Ω : Type*} {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))) (w : ℕ → Ω → WeightSpace N d_w) :
    ∃ CvSq ≥ 1, ∀ (t : ℕ) (ω : Ω) (k : Fin (N + 1)),
      ‖backwardPass net (x t ω) (w t ω) k‖ ^ 2 ≤ CvSq :=
  ⟨constCv N C_df ^ 2, one_le_constCv_sq N C_df,
    fun t ω k ↦ hop.norm_backwardPass_sq_le hdN (x t ω) (w t ω) k⟩

/-! ### Elementary geometric and Cauchy-Schwarz helpers -/

/-- Partial geometric sum of powers of `1 / 2` is at most `2`. -/
private theorem sum_half_pow_le_two (M : ℕ) :
    ∑ p ∈ Finset.range M, (2⁻¹ : ℝ) ^ p ≤ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hpow : ∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1) =
        (2⁻¹ : ℝ) * ∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ k := by
      simp_rw [pow_succ', Finset.mul_sum]
    rw [hpow, pow_zero]
    linarith

/-- Partial geometric sum of powers of `1 / 3` is at most `3 / 2`. -/
private theorem sum_third_pow_le (M : ℕ) :
    ∑ p ∈ Finset.range M, (3⁻¹ : ℝ) ^ p ≤ 3 / 2 := by
  induction M with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hpow : ∑ k ∈ Finset.range m, (3⁻¹ : ℝ) ^ (k + 1) =
        (3⁻¹ : ℝ) * ∑ k ∈ Finset.range m, (3⁻¹ : ℝ) ^ k := by
      simp_rw [pow_succ', Finset.mul_sum]
    rw [hpow, pow_zero]
    linarith

/-- Weighted Cauchy-Schwarz bound for a finite sum over `Ico a b` with geometric base `r > 0`. -/
private theorem sq_sum_Ico_le_geom {a b : ℕ} {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ico a b, f m) ^ 2 ≤
      (∑ p ∈ Finset.range (b - a), r⁻¹ ^ p) *
        ∑ m ∈ Finset.Ico a b, r ^ (m - a) * f m ^ 2 := by
  have hrew : ∑ m ∈ Finset.Ico a b, f m =
      ∑ m ∈ Finset.Ico a b,
        (Real.sqrt r⁻¹ ^ (m - a)) * (Real.sqrt r ^ (m - a) * f m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, ← mul_pow, ← Real.sqrt_mul (inv_nonneg.mpr hr.le),
      inv_mul_cancel₀ hr.ne', Real.sqrt_one, one_pow, one_mul]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a b)
    (fun m ↦ Real.sqrt r⁻¹ ^ (m - a)) (fun m ↦ Real.sqrt r ^ (m - a) * f m)
  refine hcs.trans_eq ?_
  congr 1
  · have hleft : ∑ m ∈ Finset.Ico a b, (Real.sqrt r⁻¹ ^ (m - a)) ^ 2 =
        ∑ m ∈ Finset.Ico a b, r⁻¹ ^ (m - a) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← pow_mul, mul_comm (m - a) 2, pow_mul, Real.sq_sqrt (inv_nonneg.mpr hr.le)]
    rw [hleft, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.add_sub_cancel_left]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm (m - a) 2, pow_mul, Real.sq_sqrt hr.le]

/-- Elementary inequality `4 * 2^p ≤ 2 * 3^p` for all `p ≥ 2`. -/
private theorem four_mul_two_pow_le_two_mul_three_pow {p : ℕ} (hp : 2 ≤ p) :
    4 * (2 : ℝ) ^ p ≤ 2 * (3 : ℝ) ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    linarith [show (0 : ℝ) ≤ 2 * (3 : ℝ) ^ k by positivity]

/-- Elementary inequality `1 + 6 * 2^m ≤ 2 * ∑ r ∈ range (m + 1), 3^r` for all `m ≥ 3`. -/
private theorem one_add_six_mul_two_pow_le {m : ℕ} (hm : 3 ≤ m) :
    1 + 6 * (2 : ℝ) ^ m ≤ 2 * ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ, pow_succ (2 : ℝ) k]
    have hpow : 6 * (2 : ℝ) ^ k ≤ 2 * (3 : ℝ) ^ (k + 1) := by
      have h1 := four_mul_two_pow_le_two_mul_three_pow (by omega : 2 ≤ k + 1)
      rw [pow_succ (2 : ℝ) k] at h1
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
    linarith

/-- Key coefficient domination for the `z_m²` terms in Theorem 1 (`main.tex:596, 611`),
comparing the direct telescoping expansion (with Cauchy-Schwarz factor `2` on `‖ũ - u‖` for
`i < N - 1` and factor `1` at `i = N - 1`) against `2 * C_v² * ∑_{r=0}^m (3 C_{∇f}²)^r`. -/
private theorem coeff_z_sq_le {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m < N)
    {C_df : ℝ} (hC : 0 < C_df) :
    (if m = N - 1 then (1 : ℝ) else 0) +
      4 * C_df ^ (2 * (N - 1)) * (2 : ℝ) ^ (m - 1) +
      ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
        4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - i) ≤
      2 * constCv N C_df ^ 2 * ∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r := by
  set x : ℝ := C_df ^ 2
  have hx : 0 < x := sq_pos_of_pos hC
  have hrew : ∀ a, C_df ^ (2 * a) = x ^ a := fun a ↦ by simp [x, pow_mul]
  simp_rw [hrew]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hcv : constCv N C_df = 1 := by
      rw [constCv_def, max_eq_left]
      have hC1 : C_df ≤ 1 := by nlinarith [hC]
      exact pow_le_one₀ hC.le hC1
    rw [hcv, one_pow, mul_one]
    have hreidx :
        ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
          4 * x ^ (N - 1 - i) * (2 : ℝ) ^ (m - i) =
        ∑ p ∈ Finset.Ico (m + 1 - min (m + 1) (N - 1)) m,
          4 * x ^ (N - 1 - (m - p)) * (2 : ℝ) ^ p := by
      refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro p hp
        simp only [Finset.mem_Ico] at hp
        refine ⟨m - p, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        rw [Nat.sub_sub_self (by omega)]
    rw [hreidx]
    by_cases hlast : m = N - 1
    · subst hlast
      have hmin : min (N - 1 + 1) (N - 1) = N - 1 := by omega
      simp only [↓reduceIte, hmin, show N - 1 + 1 - (N - 1) = 1 by omega]
      have hx_term : ∀ p ∈ Finset.Ico 1 (N - 1),
          4 * x ^ (N - 1 - (N - 1 - p)) * (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ p * x ^ p :=
        fun p hp ↦ by
          simp only [Finset.mem_Ico] at hp
          rw [Nat.sub_sub_self (by omega)]; ring
      rw [Finset.sum_congr rfl hx_term]
      rcases eq_or_lt_of_le (show 2 ≤ N by exact hN) with rfl | hN3
      · simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_range_succ,
          Finset.range_zero, pow_zero]
        norm_num; linarith
      · have hm2 : 2 ≤ N - 1 := by omega
        have hIco : Finset.Ico 1 (N - 1) = insert 1 (Finset.Ico 2 (N - 1)) := by
          ext p; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        rcases eq_or_lt_of_le (show 3 ≤ N by exact hN3) with rfl | hN4
        · simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_range_succ,
            Finset.range_zero, pow_zero, mul_pow, Nat.reduceSub, pow_one]
          norm_num
          nlinarith [sq_nonneg (1 - x)]
        · have hIco2 : Finset.Ico 2 (N - 1) = insert 2 (Finset.Ico 3 (N - 1)) := by
            ext p; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hIco2, Finset.sum_insert (by simp)]
          have htail : ∑ p ∈ Finset.Ico 3 (N - 1), 4 * (2 : ℝ) ^ p * x ^ p ≤
              2 * ∑ p ∈ Finset.Ico 3 (N - 1), (3 * x) ^ p := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun p hp ↦ ?_
            simp only [Finset.mem_Ico] at hp
            rw [mul_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (four_mul_two_pow_le_two_mul_three_pow (by omega)) (pow_nonneg hx.le p)
          have hlead : 4 * x ^ (N - 1) * (2 : ℝ) ^ (N - 1 - 1) ≤
              2 * (3 * x) ^ (N - 1) := by
            have h2pow : (2 : ℝ) ^ (N - 1) ≤ (3 : ℝ) ^ (N - 1) :=
              pow_le_pow_left₀ zero_le_two (by norm_num) _
            have hexp : N - 1 = (N - 2) + 1 := by omega
            have hexp2 : N - 1 - 1 = N - 2 := by omega
            calc 4 * x ^ (N - 1) * (2 : ℝ) ^ (N - 1 - 1)
              _ = 2 * (2 * (2 : ℝ) ^ (N - 2)) * x ^ (N - 1) := by rw [hexp2]; ring
              _ = 2 * (2 : ℝ) ^ (N - 1) * x ^ (N - 1) := by rw [← pow_succ' 2 (N - 2), ← hexp]
              _ ≤ 2 * (3 : ℝ) ^ (N - 1) * x ^ (N - 1) := by gcongr
              _ = 2 * (3 * x) ^ (N - 1) := by rw [mul_pow, mul_assoc]
          have hrhs : ∑ r ∈ Finset.range (N - 1 + 1), (3 * x) ^ r =
              1 + 3 * x + (3 * x) ^ 2 + ∑ p ∈ Finset.Ico 3 (N - 1), (3 * x) ^ p +
                (3 * x) ^ (N - 1) := by
            have hsplit : Finset.range (N - 1 + 1) =
                insert 0 (insert 1 (insert 2 (insert (N - 1) (Finset.Ico 3 (N - 1))))) := by
              ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hsplit, Finset.sum_insert (by simp; omega),
              Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
              Finset.sum_insert (by simp)]
            ring
          rw [hrhs]
          have hpoly : 1 + 4 * (2 : ℝ) ^ 1 * x ^ 1 + 4 * (2 : ℝ) ^ 2 * x ^ 2 ≤
              2 * (1 + 3 * x + (3 * x) ^ 2) := by
            nlinarith [sq_nonneg (1 - x)]
          linarith
    · have hmin : min (m + 1) (N - 1) = m + 1 := by omega
      simp only [hlast, ↓reduceIte, zero_add, hmin, show m + 1 - (m + 1) = 0 by omega]
      have hx_term : ∀ p ∈ Finset.Ico 0 m,
          4 * x ^ (N - 1 - (m - p)) * (2 : ℝ) ^ p ≤ 4 * (2 : ℝ) ^ p * x ^ (p + 1) :=
        fun p hp ↦ by
          simp only [Finset.mem_Ico] at hp
          have hpow_le : x ^ (N - 1 - (m - p)) ≤ x ^ (p + 1) :=
            pow_le_pow_of_le_one hx.le hx1 (by omega)
          calc 4 * x ^ (N - 1 - (m - p)) * (2 : ℝ) ^ p
            _ ≤ 4 * x ^ (p + 1) * (2 : ℝ) ^ p := by gcongr
            _ = 4 * (2 : ℝ) ^ p * x ^ (p + 1) := by ring
      have hsum_le := Finset.sum_le_sum hx_term
      have hlead : 4 * x ^ (N - 1) * (2 : ℝ) ^ (m - 1) ≤ 2 * (3 * x) ^ m := by
        have hpx : x ^ (N - 1) ≤ x ^ m := pow_le_pow_of_le_one hx.le hx1 (by omega)
        have h2p : (2 : ℝ) ^ m ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ zero_le_two (by norm_num) m
        have hm1' : m = (m - 1) + 1 := by omega
        calc 4 * x ^ (N - 1) * (2 : ℝ) ^ (m - 1)
          _ ≤ 4 * x ^ m * (2 : ℝ) ^ (m - 1) := by gcongr
          _ = 2 * (2 * (2 : ℝ) ^ (m - 1)) * x ^ m := by ring
          _ = 2 * (2 : ℝ) ^ m * x ^ m := by rw [← pow_succ' 2 (m - 1), ← hm1']
          _ ≤ 2 * (3 : ℝ) ^ m * x ^ m := by gcongr
          _ = 2 * (3 * x) ^ m := by rw [mul_pow, mul_assoc]
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · have hIco : Finset.Ico 0 1 = {0} := by ext p; simp
        simp_rw [hIco, Finset.sum_singleton] at hsum_le ⊢
        have hxN1 : x ^ (N - 1) ≤ x := by
          simpa using pow_le_pow_of_le_one hx.le hx1 (by omega : 1 ≤ N - 1)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, pow_one, mul_one, Nat.sub_self] at hsum_le ⊢
        linarith
      · rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
        · have hIco : Finset.Ico 0 2 = {0, 1} := by ext p; simp; omega
          have hsum_01 : ∑ p ∈ Finset.Ico 0 2, 4 * (2 : ℝ) ^ p * x ^ (p + 1) =
              4 * x + 8 * x ^ 2 := by
            rw [hIco, Finset.sum_pair (by norm_num)]
            ring
          rw [hsum_01] at hsum_le
          have hxN2 : x ^ (N - 1) ≤ x ^ 2 :=
            pow_le_pow_of_le_one hx.le hx1 (by omega : 2 ≤ N - 1)
          have hlead2 : 4 * x ^ (N - 1) * (2 : ℝ) ^ (2 - 1) ≤ 8 * x ^ 2 := by
            norm_num; linarith
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, mul_pow]
          nlinarith [sq_nonneg x]
        · have hIco : Finset.Ico 0 m = insert 0 (insert 1 (insert 2 (Finset.Ico 3 m))) := by
            ext p; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          have hsum_split : ∑ p ∈ Finset.Ico 0 m, 4 * (2 : ℝ) ^ p * x ^ (p + 1) =
              4 * x + 8 * x ^ 2 + 16 * x ^ 3 +
                ∑ p ∈ Finset.Ico 3 m, 4 * (2 : ℝ) ^ p * x ^ (p + 1) := by
            rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              Finset.sum_insert (by simp)]
            norm_num; ring
          rw [hsum_split] at hsum_le
          rcases eq_or_lt_of_le (by omega : 3 ≤ m) with rfl | hm4
          · simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hsum_le
            have hxN3 : x ^ (N - 1) ≤ x ^ 3 :=
              pow_le_pow_of_le_one hx.le hx1 (by omega : 3 ≤ N - 1)
            have hlead3 : 4 * x ^ (N - 1) * (2 : ℝ) ^ (3 - 1) ≤ 16 * x ^ 3 := by
              norm_num; linarith
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, mul_pow]
            nlinarith [sq_nonneg x, pow_nonneg hx.le 3]
          · have hIco3 : Finset.Ico 3 m = insert 3 (Finset.Ico 4 m) := by
              ext p; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hIco3, Finset.sum_insert (by simp)] at hsum_le
            have hx4 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le hx1 (by omega)
            have h3t : 4 * (2 : ℝ) ^ 3 * x ^ (3 + 1) ≤ 32 * x ^ 3 := by norm_num; linarith
            have htail : ∑ p ∈ Finset.Ico 4 m, 4 * (2 : ℝ) ^ p * x ^ (p + 1) ≤
                2 * ∑ p ∈ Finset.Ico 4 m, (3 * x) ^ p := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun p hp ↦ ?_
              simp only [Finset.mem_Ico] at hp
              have hxp : x ^ (p + 1) ≤ x ^ p := pow_le_pow_of_le_one hx.le hx1 (Nat.le_succ p)
              have h42 := four_mul_two_pow_le_two_mul_three_pow (by omega : 2 ≤ p)
              rw [mul_pow]
              calc 4 * (2 : ℝ) ^ p * x ^ (p + 1)
                _ ≤ 4 * (2 : ℝ) ^ p * x ^ p := by gcongr
                _ ≤ 2 * (3 : ℝ) ^ p * x ^ p := by gcongr
                _ = 2 * ((3 : ℝ) ^ p * x ^ p) := by ring
            have hrhs_split : Finset.range (m + 1) =
                insert 0 (insert 1 (insert 2 (insert 3 (insert m (Finset.Ico 4 m))))) := by
              ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            have hrhs_eq : ∑ r ∈ Finset.range (m + 1), (3 * x) ^ r =
                1 + 3 * x + 9 * x ^ 2 + 27 * x ^ 3 + (3 * x) ^ m +
                  ∑ p ∈ Finset.Ico 4 m, (3 * x) ^ p := by
              rw [hrhs_split, Finset.sum_insert (by simp; omega),
                Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
              ring
            rw [hrhs_eq]
            nlinarith [sq_nonneg x, pow_nonneg hx.le 3]
  · have hcv : constCv N C_df = C_df ^ N := by
      rw [constCv_def, max_eq_right]
      have hC1 : 1 ≤ C_df := by nlinarith [hC]
      exact one_le_pow₀ hC1
    have hcv_sq : constCv N C_df ^ 2 = x ^ N := by
      rw [hcv, ← pow_mul, mul_comm N 2]
      exact hrew N
    rw [hcv_sq]
    have h1_le_xN : 1 ≤ x ^ N := one_le_pow₀ hx1.le
    have hxN1_le : x ^ (N - 1) ≤ x ^ N := pow_le_pow_right₀ hx1.le (by omega)
    have hsum_bound : ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
        4 * x ^ (N - 1 - i) * (2 : ℝ) ^ (m - i) ≤
        x ^ (N - 1) * ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)), 4 * (2 : ℝ) ^ (m - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hxp : x ^ (N - 1 - i) ≤ x ^ (N - 1) := pow_le_pow_right₀ hx1.le (Nat.sub_le _ _)
      calc 4 * x ^ (N - 1 - i) * (2 : ℝ) ^ (m - i)
        _ ≤ 4 * x ^ (N - 1) * (2 : ℝ) ^ (m - i) := by gcongr
        _ = x ^ (N - 1) * (4 * (2 : ℝ) ^ (m - i)) := by ring
    have hgeom : ∀ k : ℕ, ∑ p ∈ Finset.range k, (2 : ℝ) ^ p = (2 : ℝ) ^ k - 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k' ihk => rw [Finset.sum_range_succ, ihk, pow_succ]; ring
    have hpow2_bound : ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)), (4 : ℝ) * (2 : ℝ) ^ (m - i) ≤
        4 * ((2 : ℝ) ^ m - 1) := by
      have hsub : Finset.Ico 1 (min (m + 1) (N - 1)) ⊆ Finset.Ico 1 (m + 1) :=
        Finset.Ico_subset_Ico_right (min_le_left _ _)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
      have hre : ∑ i ∈ Finset.Ico 1 (m + 1), (4 : ℝ) * (2 : ℝ) ^ (m - i) =
          4 * ∑ p ∈ Finset.range m, (2 : ℝ) ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi; simp [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro p hp; simp only [Finset.mem_range] at hp
          exact ⟨m - p, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _; rfl
      rw [hre, hgeom m]
    have hrhs_ge : x ^ N * (2 * ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r) ≤
        2 * x ^ N * ∑ r ∈ Finset.range (m + 1), (3 * x) ^ r := by
      rw [← mul_assoc, mul_comm (x ^ N) 2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have h1 : 1 ≤ x ^ r := one_le_pow₀ hx1.le
      calc 2 * x ^ N * (3 : ℝ) ^ r
        _ = 2 * x ^ N * ((3 : ℝ) ^ r * 1) := by ring
        _ ≤ 2 * x ^ N * ((3 : ℝ) ^ r * x ^ r) := by gcongr
        _ = 2 * x ^ N * (3 * x) ^ r := by rw [mul_pow]
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · by_cases hN2 : N = 2
      · subst hN2
        have hmin21 : min (1 + 1) (2 - 1) = 1 := by norm_num
        simp only [↓reduceIte, hmin21, Finset.Ico_self, Finset.sum_empty, add_zero,
          Nat.sub_self, pow_zero, mul_one, show 2 - 1 = 1 by rfl, pow_one,
          Finset.sum_range_succ, Finset.range_zero, zero_add]
        have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1.le
        have hx3 : x ≤ x ^ 3 := by nlinarith [pow_nonneg hx.le 2]
        nlinarith
      · have hlast' : 1 ≠ N - 1 := by omega
        have h11 : 1 - 1 = 0 := rfl
        have hN2' : N - 1 - 1 = N - 2 := by omega
        simp only [hlast', ↓reduceIte, zero_add, show min (1 + 1) (N - 1) = 2 by omega,
          show Finset.Ico 1 2 = {1} by decide,
          Finset.sum_singleton, h11, hN2', pow_zero, mul_one, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, pow_one]
        have hxN2 : x ^ (N - 2) ≤ x ^ (N - 1) := pow_le_pow_right₀ hx1.le (by omega)
        have hxNx : x ^ N ≤ x * x ^ N := by nlinarith [pow_nonneg hx.le N]
        nlinarith [pow_nonneg hx.le (N - 1)]
    · have hm1' : (m : ℕ) = (m - 1) + 1 := by omega
      have hlhs_m : (if m = N - 1 then (1 : ℝ) else 0) +
          4 * x ^ (N - 1) * (2 : ℝ) ^ (m - 1) +
          ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
            4 * x ^ (N - 1 - i) * (2 : ℝ) ^ (m - i) ≤
          1 + 6 * (2 : ℝ) ^ m * x ^ (N - 1) := by
        have hif : (if m = N - 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h4lead : 4 * x ^ (N - 1) * (2 : ℝ) ^ (m - 1) =
            2 * (2 : ℝ) ^ m * x ^ (N - 1) := by
          conv_rhs => rw [hm1', pow_succ']
          ring
        have hsum2 : x ^ (N - 1) * (4 * ((2 : ℝ) ^ m - 1)) ≤ 4 * (2 : ℝ) ^ m * x ^ (N - 1) := by
          nlinarith [pow_nonneg hx.le (N - 1)]
        linarith [hsum_bound, mul_le_mul_of_nonneg_left hpow2_bound (pow_nonneg hx.le (N - 1))]
      rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
      · have hhr : ∑ r ∈ Finset.range (2 + 1), (3 : ℝ) ^ r = 1 + 3 + 3 ^ 2 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, pow_one]
        rw [hhr] at hrhs_ge
        have h26 : 1 + 6 * (2 : ℝ) ^ 2 * x ^ (N - 1) ≤ x ^ N * (2 * (1 + 3 + 3 ^ 2)) := by
          nlinarith [hxN1_le, h1_le_xN]
        exact hlhs_m.trans (h26.trans hrhs_ge)
      · have hpoly3 := one_add_six_mul_two_pow_le hm3
        have hlift : 1 + 6 * (2 : ℝ) ^ m * x ^ (N - 1) ≤
            x ^ N * (2 * ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r) := by
          calc 1 + 6 * (2 : ℝ) ^ m * x ^ (N - 1)
            _ = 1 * 1 + 6 * (2 : ℝ) ^ m * x ^ (N - 1) := by ring
            _ ≤ 1 * x ^ N + 6 * (2 : ℝ) ^ m * x ^ N := by gcongr
            _ = (1 + 6 * (2 : ℝ) ^ m) * x ^ N := by ring
            _ ≤ (2 * ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r) * x ^ N := by gcongr
            _ = x ^ N * (2 * ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r) := by ring
        exact hlhs_m.trans (hlift.trans hrhs_ge)

/-! ### Pointwise variance bound and Theorem 1 (`main.tex:532–615`) -/

/-- Exact pointwise recursive second-moment bound for `‖ỹ_m - y_m‖²` (`main.tex:586`). -/
private theorem norm_pertForwardPass_sub_sq_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w₀ : WeightSpace N d_w) (δ₀ : ForwardPert N d_y) :
    ∀ (m : ℕ) (hm : m < N),
      ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
        forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ ^ 2 ≤
        2 * ∑ k ∈ Finset.range m,
          (2 * L_f ^ 2) ^ (m - 1 - k) * (if hk : k < N then ‖δ₀ ⟨k, hk⟩‖ ^ 2 else 0)
  | 0, hm => by
    have h0 : (⟨0, Nat.lt_succ_of_lt hm⟩ : Fin (N + 1)) = 0 := rfl
    rw [h0, pertForwardPass_zero, forwardPass_zero, sub_self, norm_zero]
    simp
  | m + 1, hm => by
    have hm' : m < N := by omega
    have ih := norm_pertForwardPass_sub_sq_le hop x₀ w₀ δ₀ m hm'
    let i : Fin N := ⟨m, hm'⟩
    have hi_succ : (⟨m + 1, Nat.lt_succ_of_lt hm⟩ : Fin (N + 1)) = i.succ := rfl
    have hi_cast : i.castSucc = (⟨m, Nat.lt_succ_of_lt hm'⟩ : Fin (N + 1)) := rfl
    have hsplit : pertForwardPass net x₀ w₀ δ₀ i.succ - forwardPass net x₀ w₀ i.succ =
        (net.op i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i) -
          net.op i (forwardPass net x₀ w₀ i.castSucc) (w₀.ofLp i)) + δ₀ i := by
      rw [pertForwardPass_succ, forwardPass_succ]; abel
    have h2 : ‖pertForwardPass net x₀ w₀ δ₀ i.succ - forwardPass net x₀ w₀ i.succ‖ ^ 2 ≤
        2 * L_f ^ 2 * ‖pertForwardPass net x₀ w₀ δ₀ i.castSucc -
          forwardPass net x₀ w₀ i.castSucc‖ ^ 2 + 2 * ‖δ₀ i‖ ^ 2 := by
      rw [hsplit]
      have hadd := norm_add_sq_le_two
        (net.op i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i) -
          net.op i (forwardPass net x₀ w₀ i.castSucc) (w₀.ofLp i)) (δ₀ i)
      have hlip := hop.lip_op i (pertForwardPass net x₀ w₀ δ₀ i.castSucc)
        (forwardPass net x₀ w₀ i.castSucc) (w₀.ofLp i)
      have hsq : ‖net.op i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i) -
          net.op i (forwardPass net x₀ w₀ i.castSucc) (w₀.ofLp i)‖ ^ 2 ≤
          L_f ^ 2 * ‖pertForwardPass net x₀ w₀ δ₀ i.castSucc -
            forwardPass net x₀ w₀ i.castSucc‖ ^ 2 :=
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop.l_f_pos.le (norm_nonneg _))).mpr
          hlip).trans_eq (mul_pow _ _ _)
      linarith
    have hrec : 2 * L_f ^ 2 * (2 * ∑ k ∈ Finset.range m,
        (2 * L_f ^ 2) ^ (m - 1 - k) * (if hk : k < N then ‖δ₀ ⟨k, hk⟩‖ ^ 2 else 0)) +
          2 * ‖δ₀ i‖ ^ 2 =
        2 * ∑ k ∈ Finset.range (m + 1),
          (2 * L_f ^ 2) ^ (m - k) * (if hk : k < N then ‖δ₀ ⟨k, hk⟩‖ ^ 2 else 0) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
        dite_eq_left_of_eq_true (eq_true hm'), mul_add]
      congr 1
      rw [mul_assoc]
      conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hexp : m - k = (m - 1 - k) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hi_succ]
    refine h2.trans ?_
    rw [hi_cast]
    calc 2 * L_f ^ 2 * ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm'⟩ -
            forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm'⟩‖ ^ 2 + 2 * ‖δ₀ i‖ ^ 2
      _ ≤ 2 * L_f ^ 2 * (2 * ∑ k ∈ Finset.range m,
            (2 * L_f ^ 2) ^ (m - 1 - k) * (if hk : k < N then ‖δ₀ ⟨k, hk⟩‖ ^ 2 else 0)) +
            2 * ‖δ₀ i‖ ^ 2 := by
          have hnn : 0 ≤ 2 * L_f ^ 2 := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left ih hnn) le_rfl
      _ = 2 * ∑ k ∈ Finset.range (m + 1),
            (2 * L_f ^ 2) ^ (m - k) * (if hk : k < N then ‖δ₀ ⟨k, hk⟩‖ ^ 2 else 0) := hrec

/-- Pointwise telescoping norm bound on `‖ṽ_k - v_k‖` down from `Fin.last N`. -/
private theorem norm_pertBackwardPass_sub_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (ε₀ : BackwardPert N d_y) (k : Fin (N + 1)) :
    ‖pertBackwardPass net x₀ w₀ δ₀ ε₀ k - backwardPass net x₀ w₀ k‖ ≤
      ∑ m ∈ Finset.Ico (k : ℕ) N, C_df ^ (m - (k : ℕ)) *
        (if hm : m < N then
          L_df * ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
              forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ * C_df ^ (N - 1 - m) +
            ‖ε₀ ⟨m, hm⟩‖
        else 0) := by
  refine Fin.reverseInduction ?_ (fun i ih ↦ ?_) k
  · simp
  · rw [pertBackwardPass_castSucc, backwardPass_castSucc]
    set yPert := pertForwardPass net x₀ w₀ δ₀ i.castSucc
    set yExact := forwardPass net x₀ w₀ i.castSucc
    set vPert := pertBackwardPass net x₀ w₀ δ₀ ε₀ i.succ
    set vExact := backwardPass net x₀ w₀ i.succ
    set A₁ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yPert (w₀.ofLp i))
    set A₀ := ContinuousLinearMap.adjoint (partialFDeriv₁ net i yExact (w₀.ofLp i))
    have hdecomp : A₁ vPert + ε₀ i - A₀ vExact =
        A₁ (vPert - vExact) + (A₁ - A₀) vExact + ε₀ i := by
      simp only [map_sub, sub_apply]; abel
    have htri : ‖A₁ vPert + ε₀ i - A₀ vExact‖ ≤
        ‖A₁ (vPert - vExact)‖ + ‖(A₁ - A₀) vExact‖ + ‖ε₀ i‖ := by
      rw [hdecomp]
      linarith [norm_add_le (A₁ (vPert - vExact) + (A₁ - A₀) vExact) (ε₀ i),
        norm_add_le (A₁ (vPert - vExact)) ((A₁ - A₀) vExact)]
    have hb1 : ‖A₁ (vPert - vExact)‖ ≤ C_df * ‖vPert - vExact‖ :=
      (A₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (by simpa only [A₁, LinearIsometryEquiv.norm_map] using
          hop.opNorm_partialFDeriv₁_le i yPert (w₀.ofLp i)) (norm_nonneg _))
    have hb2 : ‖(A₁ - A₀) vExact‖ ≤ L_df * ‖yPert - yExact‖ * C_df ^ (N - 1 - (i : ℕ)) := by
      have hnorm : ‖A₁ - A₀‖ ≤ L_df * ‖yPert - yExact‖ := by
        have hadj : A₁ - A₀ = ContinuousLinearMap.adjoint
            (partialFDeriv₁ net i yPert (w₀.ofLp i) - partialFDeriv₁ net i yExact (w₀.ofLp i)) := by
          simp only [A₁, A₀, map_sub]
        rw [hadj, LinearIsometryEquiv.norm_map]
        exact hop.opNorm_partialFDeriv₁_sub_le i yPert yExact (w₀.ofLp i)
      have hv : ‖vExact‖ ≤ C_df ^ (N - 1 - (i : ℕ)) := by
        simpa [vExact, Fin.val_succ, show N - ((i : ℕ) + 1) = N - 1 - (i : ℕ) by omega] using
          hop.norm_backwardPass_le_pow hdN x₀ w₀ i.succ
      exact ((A₁ - A₀).le_opNorm vExact).trans
        (mul_le_mul hnorm hv (norm_nonneg _) (mul_nonneg hop.l_df_pos.le (norm_nonneg _)))
    have hsplit_sum :
        ∑ m ∈ Finset.Ico (i.castSucc : ℕ) N, C_df ^ (m - (i.castSucc : ℕ)) *
          (if hm : m < N then
            L_df * ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
                forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ * C_df ^ (N - 1 - m) +
              ‖ε₀ ⟨m, hm⟩‖
          else 0) =
        (L_df * ‖yPert - yExact‖ * C_df ^ (N - 1 - (i : ℕ)) + ‖ε₀ i‖) +
          C_df * ∑ m ∈ Finset.Ico (i.succ : ℕ) N, C_df ^ (m - (i.succ : ℕ)) *
            (if hm : m < N then
              L_df * ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
                  forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ * C_df ^ (N - 1 - m) +
                ‖ε₀ ⟨m, hm⟩‖
            else 0) := by
      have hIco : Finset.Ico (i.castSucc : ℕ) N =
          insert (i : ℕ) (Finset.Ico (i.succ : ℕ) N) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Ico, Fin.val_castSucc, Fin.val_succ]
        have := i.isLt; omega
      rw [hIco, Finset.sum_insert (by simp [Fin.val_succ])]
      simp only [Fin.val_castSucc, Nat.sub_self, pow_zero, one_mul,
        dite_eq_left_of_eq_true (eq_true i.isLt)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico, Fin.val_succ] at hm
      have hexp : m - (i : ℕ) = (m - ((i : ℕ) + 1)) + 1 := by omega
      by_cases hmN : m < N
      · simp only [dite_eq_left_of_eq_true (eq_true hmN), hexp, pow_succ', Fin.val_succ,
          Nat.add_comm (i : ℕ) 1]
        ring
      · simp [hmN]
    rw [hsplit_sum]
    have hih : C_df * ‖vPert - vExact‖ ≤ C_df * ∑ m ∈ Finset.Ico (i.succ : ℕ) N,
        C_df ^ (m - (i.succ : ℕ)) * (if hm : m < N then
          L_df * ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
              forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ * C_df ^ (N - 1 - m) +
            ‖ε₀ ⟨m, hm⟩‖
        else 0) :=
      mul_le_mul_of_nonneg_left ih hop.c_df_pos.le
    linarith

/-- Pointwise deterministic variance bound of Theorem 1 (`thm-utilde-u-0`, `main.tex:532–615`):
`‖ũ - u‖² ≤ ∑ C^e_{δ_i} ‖δ_i‖² + ∑ C^e_{ε_{i+1}} ‖ε_{i+1}‖²` for every realization. -/
theorem norm_pertWeightGrad_sub_sq_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (ε₀ : BackwardPert N d_y) :
    ‖pertWeightGrad net x₀ w₀ δ₀ ε₀ - weightGrad net x₀ w₀‖ ^ 2 ≤
      ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ‖δ₀ (fwdIdx k)‖ ^ 2 +
        ∑ k : Fin (N - 1), constCeEps C_df k * ‖ε₀ (bwdIdx k)‖ ^ 2 := by
  by_cases hN2 : N < 2
  · have hempty : IsEmpty (Fin (N - 1)) := ⟨fun k ↦ by have := k.isLt; omega⟩
    rw [Fintype.sum_empty, Fintype.sum_empty, add_zero, norm_weightSpace_sq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hN2) with rfl | rfl
    · simp
    · rw [Fin.sum_univ_one, PiLp.sub_apply, pertWeightGrad_apply, weightGrad_apply]
      have hf : pertForwardPass net x₀ w₀ δ₀ (0 : Fin 1).castSucc = x₀ :=
        pertForwardPass_zero net x₀ w₀ δ₀
      have hf0 : forwardPass net x₀ w₀ (0 : Fin 1).castSucc = x₀ :=
        forwardPass_zero net x₀ w₀
      have hb : pertBackwardPass net x₀ w₀ δ₀ ε₀ (0 : Fin 1).succ = oneVec (d_y (Fin.last 1)) :=
        pertBackwardPass_last net x₀ w₀ δ₀ ε₀
      have hb0 : backwardPass net x₀ w₀ (0 : Fin 1).succ = oneVec (d_y (Fin.last 1)) :=
        backwardPass_last net x₀ w₀
      rw [hf, hf0, hb, hb0, sub_self, norm_zero, zero_pow two_ne_zero]
  · push Not at hN2
    let z : ℕ → ℝ := fun m ↦ if hm : m < N then
      ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
        forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ else 0
    let epsNorm : ℕ → ℝ := fun m ↦ if hm : m < N then ‖ε₀ ⟨m, hm⟩‖ else 0
    let deltaNorm : ℕ → ℝ := fun m ↦ if hm : m < N then ‖δ₀ ⟨m, hm⟩‖ else 0
    let uNorm : ℕ → ℝ := fun i ↦ if hi : i < N then
      ‖(pertWeightGrad net x₀ w₀ δ₀ ε₀ - weightGrad net x₀ w₀).ofLp ⟨i, hi⟩‖ else 0
    have hz0 : z 0 = 0 := by
      have h0N : 0 < N := by omega
      simp only [z, dite_eq_left_of_eq_true (eq_true h0N)]
      have h0 : (⟨0, Nat.lt_succ_of_lt h0N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, pertForwardPass_zero, forwardPass_zero, sub_self, norm_zero]
    have hz_nonneg : ∀ m, 0 ≤ z m := fun m ↦ by dsimp only [z]; split_ifs <;> positivity
    have heps_nonneg : ∀ m, 0 ≤ epsNorm m := fun m ↦ by
      dsimp only [epsNorm]; split_ifs <;> positivity
    let X : ℕ → ℝ := fun i ↦ L_df * C_df ^ (N - 1 - i) * ∑ m ∈ Finset.Ico (max 1 i) N, z m
    let Z : ℕ → ℝ := fun i ↦ ∑ m ∈ Finset.Ico (i + 1) N, C_df ^ (m - i) * epsNorm m
    have hX_nonneg : ∀ i, 0 ≤ X i := fun i ↦
      mul_nonneg (mul_nonneg hop.l_df_pos.le (pow_nonneg hop.c_df_pos.le _))
        (Finset.sum_nonneg fun m _ ↦ hz_nonneg m)
    have hZ_nonneg : ∀ i, 0 ≤ Z i := fun i ↦
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg hop.c_df_pos.le _) (heps_nonneg m)
    have hcoord_le : ∀ (i : ℕ) (hi : i < N), uNorm i ≤ X i + Z i := fun i hi ↦ by
      simp only [uNorm, dite_eq_left_of_eq_true (eq_true hi)]
      let fi : Fin N := ⟨i, hi⟩
      rw [PiLp.sub_apply, pertWeightGrad_apply, weightGrad_apply]
      set yPert := pertForwardPass net x₀ w₀ δ₀ fi.castSucc
      set yExact := forwardPass net x₀ w₀ fi.castSucc
      set vPert := pertBackwardPass net x₀ w₀ δ₀ ε₀ fi.succ
      set vExact := backwardPass net x₀ w₀ fi.succ
      set B₁ := ContinuousLinearMap.adjoint (partialFDeriv₂ net fi yPert (w₀.ofLp fi))
      set B₀ := ContinuousLinearMap.adjoint (partialFDeriv₂ net fi yExact (w₀.ofLp fi))
      have hdecomp : B₁ vPert - B₀ vExact = B₁ (vPert - vExact) + (B₁ - B₀) vExact := by
        simp only [map_sub, sub_apply]; abel
      have htri : ‖B₁ vPert - B₀ vExact‖ ≤ ‖B₁ (vPert - vExact)‖ + ‖(B₁ - B₀) vExact‖ := by
        rw [hdecomp]; exact norm_add_le _ _
      have hb2 : ‖(B₁ - B₀) vExact‖ ≤ L_df * z i * C_df ^ (N - 1 - i) := by
        have hnorm : ‖B₁ - B₀‖ ≤ L_df * z i := by
          have hadj : B₁ - B₀ = ContinuousLinearMap.adjoint
              (partialFDeriv₂ net fi yPert (w₀.ofLp fi) -
                partialFDeriv₂ net fi yExact (w₀.ofLp fi)) := by
            simp only [B₁, B₀, map_sub]
          rw [hadj, LinearIsometryEquiv.norm_map]
          have hzi : ‖yPert - yExact‖ = z i := by
            simp only [z, dite_eq_left_of_eq_true (eq_true hi), yPert, yExact]; rfl
          exact (hop.opNorm_partialFDeriv₂_sub_le fi yPert yExact (w₀.ofLp fi)).trans_eq
            (by rw [hzi])
        have hv : ‖vExact‖ ≤ C_df ^ (N - 1 - i) := by
          simpa [vExact, fi, Fin.val_succ, show N - (i + 1) = N - 1 - i by omega] using
            hop.norm_backwardPass_le_pow hdN x₀ w₀ fi.succ
        exact ((B₁ - B₀).le_opNorm vExact).trans
          (mul_le_mul hnorm hv (norm_nonneg _) (mul_nonneg hop.l_df_pos.le (hz_nonneg i)))
      have hb1 : ‖B₁ (vPert - vExact)‖ ≤
          L_df * C_df ^ (N - 1 - i) * ∑ m ∈ Finset.Ico (i + 1) N, z m + Z i := by
        have hB₁ : ‖B₁ (vPert - vExact)‖ ≤ C_df * ‖vPert - vExact‖ :=
          (B₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right
            (by simpa only [B₁, LinearIsometryEquiv.norm_map] using
              hop.opNorm_partialFDeriv₂_le fi yPert (w₀.ofLp fi)) (norm_nonneg _))
        have hv_sub := norm_pertBackwardPass_sub_le hop hdN x₀ w₀ δ₀ ε₀ fi.succ
        have hv_rew : ∑ m ∈ Finset.Ico (fi.succ : ℕ) N, C_df ^ (m - (fi.succ : ℕ)) *
            (if hm : m < N then
              L_df * ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hm⟩ -
                  forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hm⟩‖ * C_df ^ (N - 1 - m) +
                ‖ε₀ ⟨m, hm⟩‖
            else 0) =
            ∑ m ∈ Finset.Ico (i + 1) N, C_df ^ (m - (i + 1)) *
              (L_df * z m * C_df ^ (N - 1 - m) + epsNorm m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmN : m < N := (Finset.mem_Ico.mp hm).2
          simp only [z, epsNorm, dite_eq_left_of_eq_true (eq_true hmN), fi, Fin.val_succ]
        rw [hv_rew] at hv_sub
        have hmul : C_df * ∑ m ∈ Finset.Ico (i + 1) N, C_df ^ (m - (i + 1)) *
            (L_df * z m * C_df ^ (N - 1 - m) + epsNorm m) =
            L_df * C_df ^ (N - 1 - i) * ∑ m ∈ Finset.Ico (i + 1) N, z m + Z i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_ge : i + 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hmN : m < N := (Finset.mem_Ico.mp hm).2
          have hexp1 : m - i = (m - (i + 1)) + 1 := by omega
          have hexp2 : N - 1 - i = (m - i) + (N - 1 - m) := by omega
          calc C_df * (C_df ^ (m - (i + 1)) * (L_df * z m * C_df ^ (N - 1 - m) + epsNorm m))
            _ = (C_df ^ (m - (i + 1)) * C_df) * (L_df * z m * C_df ^ (N - 1 - m) + epsNorm m) := by
                ring
            _ = C_df ^ (m - i) * (L_df * z m * C_df ^ (N - 1 - m) + epsNorm m) := by
                rw [← pow_succ, ← hexp1]
            _ = L_df * (C_df ^ (m - i) * C_df ^ (N - 1 - m)) * z m +
                  C_df ^ (m - i) * epsNorm m := by ring
            _ = L_df * C_df ^ (N - 1 - i) * z m + C_df ^ (m - i) * epsNorm m := by
                rw [← pow_add, ← hexp2]
        exact hB₁.trans ((mul_le_mul_of_nonneg_left hv_sub hop.c_df_pos.le).trans_eq hmul)
      have hz_sum : z i + ∑ m ∈ Finset.Ico (i + 1) N, z m =
          ∑ m ∈ Finset.Ico (max 1 i) N, z m := by
        by_cases hi0 : i = 0
        · subst hi0; simp [hz0]
        · have hmax : max 1 i = i := by omega
          rw [hmax]
          have hIco : Finset.Ico i N = insert i (Finset.Ico (i + 1) N) := by
            ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hIco, Finset.sum_insert (by simp)]
      have htot : L_df * z i * C_df ^ (N - 1 - i) +
          (L_df * C_df ^ (N - 1 - i) * ∑ m ∈ Finset.Ico (i + 1) N, z m + Z i) =
          X i + Z i := by
        dsimp only [X]
        rw [← hz_sum]
        ring
      linarith
    have hu_nonneg : ∀ i, 0 ≤ uNorm i := fun i ↦ by dsimp only [uNorm]; split_ifs <;> positivity
    have hlast_le : uNorm (N - 1) ≤ X (N - 1) := by
      have hZ_last : Z (N - 1) = 0 := by
        dsimp only [Z]
        rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      simpa only [hZ_last, add_zero] using hcoord_le (N - 1) (by omega)
    have hsum_split :
        ‖pertWeightGrad net x₀ w₀ δ₀ ε₀ - weightGrad net x₀ w₀‖ ^ 2 =
          ∑ i ∈ Finset.range (N - 1), uNorm i ^ 2 + uNorm (N - 1) ^ 2 := by
      have hsum_eq :
          (∑ i : Fin N,
            ‖(pertWeightGrad net x₀ w₀ δ₀ ε₀ - weightGrad net x₀ w₀).ofLp i‖ ^ 2) =
          ∑ i : Fin N, uNorm (i : ℕ) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [uNorm, dite_eq_left_of_eq_true (eq_true i.isLt), Fin.eta]
      have hN_eq : N = (N - 1) + 1 := by omega
      rw [norm_weightSpace_sq, hsum_eq, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ uNorm i ^ 2) N]
      conv_lhs => rw [hN_eq, Finset.sum_range_succ]
    have hsq_split :
        ‖pertWeightGrad net x₀ w₀ δ₀ ε₀ - weightGrad net x₀ w₀‖ ^ 2 ≤
          (X (N - 1) ^ 2 + 2 * ∑ i ∈ Finset.range (N - 1), X i ^ 2) +
            2 * ∑ i ∈ Finset.range (N - 1), Z i ^ 2 := by
      have h1 : ∀ (i : ℕ) (hi : i < N - 1), uNorm i ^ 2 ≤ 2 * X i ^ 2 + 2 * Z i ^ 2 :=
        fun i hi ↦ by
        have hiN : i < N := by omega
        have hnorm := hcoord_le i hiN
        have hsq : uNorm i ^ 2 ≤ (X i + Z i) ^ 2 :=
          (sq_le_sq₀ (hu_nonneg i) (add_nonneg (hX_nonneg i) (hZ_nonneg i))).mpr hnorm
        nlinarith [sq_nonneg (X i - Z i)]
      have h2 : uNorm (N - 1) ^ 2 ≤ X (N - 1) ^ 2 :=
        (sq_le_sq₀ (hu_nonneg (N - 1)) (hX_nonneg (N - 1))).mpr hlast_le
      have hsum : ∑ i ∈ Finset.range (N - 1), uNorm i ^ 2 ≤
          ∑ i ∈ Finset.range (N - 1), (2 * X i ^ 2 + 2 * Z i ^ 2) :=
        Finset.sum_le_sum fun i hi ↦ h1 i (Finset.mem_range.mp hi)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      linarith
    have hZ_bound : 2 * ∑ i ∈ Finset.range (N - 1), Z i ^ 2 ≤
        ∑ k : Fin (N - 1), constCeEps C_df k * ‖ε₀ (bwdIdx k)‖ ^ 2 := by
      have hZi : ∀ i ∈ Finset.range (N - 1),
          2 * Z i ^ 2 ≤ ∑ m ∈ Finset.Ico (i + 1) N, (3 * C_df ^ 2) ^ (m - i) * epsNorm m ^ 2 := by
        intro i hi
        have hcs := sq_sum_Ico_le_geom (a := i + 1) (b := N) (r := (3 : ℝ)) (by norm_num)
          (fun m ↦ C_df ^ (m - i) * epsNorm m)
        have hgeom := sum_third_pow_le (N - (i + 1))
        have hcs' : Z i ^ 2 ≤ (3 / 2 : ℝ) *
            ∑ m ∈ Finset.Ico (i + 1) N,
              (3 : ℝ) ^ (m - (i + 1)) * (C_df ^ (m - i) * epsNorm m) ^ 2 :=
          hcs.trans (mul_le_mul_of_nonneg_right hgeom
            (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
        have hmul : 2 * Z i ^ 2 ≤ 3 * ∑ m ∈ Finset.Ico (i + 1) N,
            (3 : ℝ) ^ (m - (i + 1)) * (C_df ^ (m - i) * epsNorm m) ^ 2 := by linarith
        refine hmul.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_ge : i + 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hexp : m - i = (m - (i + 1)) + 1 := by omega
        calc 3 * ((3 : ℝ) ^ (m - (i + 1)) * (C_df ^ (m - i) * epsNorm m) ^ 2)
          _ = (3 * (3 : ℝ) ^ (m - (i + 1))) * (C_df ^ 2) ^ (m - i) * epsNorm m ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (m - i) 2, pow_mul]; ring
          _ = (3 : ℝ) ^ (m - i) * (C_df ^ 2) ^ (m - i) * epsNorm m ^ 2 := by
              rw [← pow_succ', ← hexp]
          _ = (3 * C_df ^ 2) ^ (m - i) * epsNorm m ^ 2 := by rw [← mul_pow]
      have hswap : ∑ i ∈ Finset.range (N - 1), ∑ m ∈ Finset.Ico (i + 1) N,
          (3 * C_df ^ 2) ^ (m - i) * epsNorm m ^ 2 =
          ∑ m ∈ Finset.Ico 1 N,
            (∑ i ∈ Finset.range m, (3 * C_df ^ 2) ^ (m - i)) * epsNorm m ^ 2 := by
        simp_rw [Finset.sum_Ico_eq_sum_range, Finset.sum_mul]
        have h1 : ∀ i ∈ Finset.range (N - 1),
            ∑ k ∈ Finset.range (N - (i + 1)),
              (3 * C_df ^ 2) ^ (i + 1 + k - i) * epsNorm (i + 1 + k) ^ 2 =
            ∑ m ∈ Finset.Ico 1 N,
              if i < m then (3 * C_df ^ 2) ^ (m - i) * epsNorm m ^ 2 else 0 := by
          intro i hi
          rw [← Finset.sum_Ico_eq_sum_range (fun m ↦ (3 * C_df ^ 2) ^ (m - i) * epsNorm m ^ 2)
            (i + 1) N]
          have hsub : Finset.Ico (i + 1) N ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_left (by omega)
          rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [Finset.mem_Ico] at hm ⊢
          by_cases him : i < m <;> simp [him, hm.2, show i + 1 ≤ m ↔ i < m by omega]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : 1 + k < N := by have := Finset.mem_range.mp hk; omega
        have hsub : Finset.range (1 + k) ⊆ Finset.range (N - 1) := fun _ hx ↦
          Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
        rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.mem_range]
      have hreidx : ∑ m ∈ Finset.Ico 1 N,
          (∑ i ∈ Finset.range m, (3 * C_df ^ 2) ^ (m - i)) * epsNorm m ^ 2 =
          ∑ k : Fin (N - 1), constCeEps C_df k * ‖ε₀ (bwdIdx k)‖ ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkN : 1 + (k : ℕ) < N := by have := k.isLt; omega
        have heps_k : epsNorm (1 + (k : ℕ)) = ‖ε₀ (bwdIdx k)‖ := by
          simp only [epsNorm, dite_eq_left_of_eq_true (eq_true hkN)]
          exact congrArg (fun i : Fin N ↦ ‖ε₀ i‖)
            (Fin.ext (show 1 + (k : ℕ) = (bwdIdx k : ℕ) from by rw [val_bwdIdx, Nat.add_comm]))
        rw [heps_k]
        congr 1
        rw [constCeEps_def]
        refine Finset.sum_bij (fun i _ ↦ 1 + (k : ℕ) - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
        · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_range] at hi₁ hi₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨1 + (k : ℕ) - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      calc 2 * ∑ i ∈ Finset.range (N - 1), Z i ^ 2
        _ = ∑ i ∈ Finset.range (N - 1), 2 * Z i ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Finset.range (N - 1), ∑ m ∈ Finset.Ico (i + 1) N,
              (3 * C_df ^ 2) ^ (m - i) * epsNorm m ^ 2 := Finset.sum_le_sum hZi
        _ = ∑ k : Fin (N - 1), constCeEps C_df k * ‖ε₀ (bwdIdx k)‖ ^ 2 := hswap.trans hreidx
    have hX_bound : X (N - 1) ^ 2 + 2 * ∑ i ∈ Finset.range (N - 1), X i ^ 2 ≤
        ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ‖δ₀ (fwdIdx k)‖ ^ 2 := by
      have hX_last : X (N - 1) ^ 2 = L_df ^ 2 * z (N - 1) ^ 2 := by
        have hIco : Finset.Ico (max 1 (N - 1)) N = {N - 1} := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        simp only [X, Nat.sub_self, pow_zero, mul_one, hIco, Finset.sum_singleton, mul_pow]
      have hXi : ∀ i ∈ Finset.range (N - 1),
          2 * X i ^ 2 ≤ L_df ^ 2 * ∑ m ∈ Finset.Ico (max 1 i) N,
            4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - max 1 i) * z m ^ 2 := fun i hi ↦ by
        have hcs := sq_sum_Ico_le_geom (a := max 1 i) (b := N) (r := (2 : ℝ)) (by norm_num) z
        have hgeom := sum_half_pow_le_two (N - max 1 i)
        have hcs' : (∑ m ∈ Finset.Ico (max 1 i) N, z m) ^ 2 ≤
            2 * ∑ m ∈ Finset.Ico (max 1 i) N, (2 : ℝ) ^ (m - max 1 i) * z m ^ 2 :=
          hcs.trans (mul_le_mul_of_nonneg_right hgeom
            (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
        have hpow_C : (L_df * C_df ^ (N - 1 - i)) ^ 2 = L_df ^ 2 * C_df ^ (2 * (N - 1 - i)) := by
          rw [mul_pow, ← pow_mul, mul_comm (N - 1 - i) 2, pow_mul]
        dsimp only [X]
        rw [mul_pow, hpow_C]
        have hmul_c : 0 ≤ L_df ^ 2 * C_df ^ (2 * (N - 1 - i)) :=
          mul_nonneg (sq_nonneg _) (pow_nonneg hop.c_df_pos.le _)
        calc 2 * (L_df ^ 2 * C_df ^ (2 * (N - 1 - i)) * (∑ m ∈ Finset.Ico (max 1 i) N, z m) ^ 2)
          _ ≤ 2 * (L_df ^ 2 * C_df ^ (2 * (N - 1 - i)) *
                (2 * ∑ m ∈ Finset.Ico (max 1 i) N, (2 : ℝ) ^ (m - max 1 i) * z m ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs' hmul_c) zero_le_two
          _ = L_df ^ 2 * ∑ m ∈ Finset.Ico (max 1 i) N,
                4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - max 1 i) * z m ^ 2 := by
              conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
      have hswapX :
          L_df ^ 2 * z (N - 1) ^ 2 +
            ∑ i ∈ Finset.range (N - 1), L_df ^ 2 * ∑ m ∈ Finset.Ico (max 1 i) N,
              4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - max 1 i) * z m ^ 2 =
            ∑ m ∈ Finset.Ico 1 N, L_df ^ 2 *
              ((if m = N - 1 then (1 : ℝ) else 0) +
                4 * C_df ^ (2 * (N - 1)) * (2 : ℝ) ^ (m - 1) +
                ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
                  4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - i)) * z m ^ 2 := by
        have h1 : ∑ i ∈ Finset.range (N - 1), L_df ^ 2 * ∑ m ∈ Finset.Ico (max 1 i) N,
            4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - max 1 i) * z m ^ 2 =
            ∑ i ∈ Finset.range (N - 1), ∑ m ∈ Finset.Ico 1 N,
              if max 1 i ≤ m then
                L_df ^ 2 * (4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - max 1 i)) * z m ^ 2
              else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mul_sum]
          have hsub : Finset.Ico (max 1 i) N ⊆ Finset.Ico 1 N :=
            Finset.Ico_subset_Ico_left (le_max_left 1 i)
          rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [Finset.mem_Ico] at hm ⊢
          by_cases him : max 1 i ≤ m
          · simp [him, hm.2]; ring
          · simp [him]
        rw [h1, Finset.sum_comm]
        have hlast_sum : L_df ^ 2 * z (N - 1) ^ 2 = ∑ m ∈ Finset.Ico 1 N,
            (if m = N - 1 then L_df ^ 2 * z m ^ 2 else 0) := by
          rw [← Finset.sum_filter]
          have hflt : (Finset.Ico 1 N).filter (fun m ↦ m = N - 1) = {N - 1} := by
            ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hflt, Finset.sum_singleton]
        rw [hlast_sum, add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmN : m < N := (Finset.mem_Ico.mp hm).2
        have hsplit0 : Finset.range (N - 1) = insert 0 (Finset.Ico 1 (N - 1)) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit0, Finset.sum_insert (by simp)]
        simp only [max_eq_left (Nat.zero_le 1), hm1, ↓reduceIte, Nat.sub_zero]
        have hflt2 : ∑ i ∈ Finset.Ico 1 (N - 1), (if max 1 i ≤ m then
            L_df ^ 2 * (4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - max 1 i)) * z m ^ 2
            else 0) =
            ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
              L_df ^ 2 * (4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - i)) * z m ^ 2 := by
          have hsub : Finset.Ico 1 (min (m + 1) (N - 1)) ⊆ Finset.Ico 1 (N - 1) :=
            Finset.Ico_subset_Ico_right (min_le_right _ _)
          rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_Ico] at hi ⊢
          rw [max_eq_right hi.1]
          have hiff : (1 ≤ i ∧ i < min (m + 1) (N - 1)) ↔ i ≤ m := by omega
          simp only [hiff]
        rw [hflt2]
        have hsum_fac : ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
            L_df ^ 2 * (4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - i)) * z m ^ 2 =
            L_df ^ 2 * (∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
              4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - i)) * z m ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hsum_fac]
        by_cases hmlast : m = N - 1
        · simp only [hmlast, ↓reduceIte]; ring
        · simp only [hmlast, ↓reduceIte, add_zero]; ring
      have hcoeff : ∑ m ∈ Finset.Ico 1 N, L_df ^ 2 *
          ((if m = N - 1 then (1 : ℝ) else 0) +
            4 * C_df ^ (2 * (N - 1)) * (2 : ℝ) ^ (m - 1) +
            ∑ i ∈ Finset.Ico 1 (min (m + 1) (N - 1)),
              4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - i)) * z m ^ 2 ≤
          ∑ m ∈ Finset.Ico 1 N, 2 * constCv N C_df ^ 2 * L_df ^ 2 *
            (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) * z m ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmN : m < N := (Finset.mem_Ico.mp hm).2
        have hc := coeff_z_sq_le hN2 hm1 hmN hop.c_df_pos
        calc L_df ^ 2 * _ * z m ^ 2
          _ ≤ L_df ^ 2 * (2 * constCv N C_df ^ 2 *
                ∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) * z m ^ 2 := by
              gcongr
          _ = 2 * constCv N C_df ^ 2 * L_df ^ 2 *
                (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) * z m ^ 2 := by ring
      have hz_subst : ∑ m ∈ Finset.Ico 1 N, 2 * constCv N C_df ^ 2 * L_df ^ 2 *
          (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) * z m ^ 2 ≤
          ∑ m ∈ Finset.Ico 1 N, 4 * constCv N C_df ^ 2 * L_df ^ 2 *
            (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
            ∑ k ∈ Finset.range m, (2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmN : m < N := (Finset.mem_Ico.mp hm).2
        have hzm := norm_pertForwardPass_sub_sq_le hop x₀ w₀ δ₀ m hmN
        have hzm' : z m ^ 2 ≤ 2 * ∑ k ∈ Finset.range m,
            (2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2 := by
          have hz_eq : z m = ‖pertForwardPass net x₀ w₀ δ₀ ⟨m, Nat.lt_succ_of_lt hmN⟩ -
              forwardPass net x₀ w₀ ⟨m, Nat.lt_succ_of_lt hmN⟩‖ :=
            dite_eq_left_of_eq_true (eq_true hmN)
          rw [hz_eq]
          refine hzm.trans_eq ?_
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkN : k < N := by have := Finset.mem_range.mp hk; omega
          simp only [deltaNorm, dite_eq_left_of_eq_true (eq_true hkN)]
        calc 2 * constCv N C_df ^ 2 * L_df ^ 2 *
              (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) * z m ^ 2
          _ ≤ 2 * constCv N C_df ^ 2 * L_df ^ 2 *
                (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
                (2 * ∑ k ∈ Finset.range m, (2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2) := by
              gcongr
          _ = 4 * constCv N C_df ^ 2 * L_df ^ 2 *
                (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
                ∑ k ∈ Finset.range m, (2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2 := by ring
      have hswap_delta :
          ∑ m ∈ Finset.Ico 1 N, 4 * constCv N C_df ^ 2 * L_df ^ 2 *
            (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
            ∑ k ∈ Finset.range m, (2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2 =
            ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ‖δ₀ (fwdIdx k)‖ ^ 2 := by
        have hfactor_l :
            ∑ m ∈ Finset.Ico 1 N, 4 * constCv N C_df ^ 2 * L_df ^ 2 *
              (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
              ∑ k ∈ Finset.range m, (2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2 =
            ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.range m,
              4 * constCv N C_df ^ 2 * L_df ^ 2 *
                (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
                ((2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
        have hswap1 :
            ∑ m ∈ Finset.Ico 1 N, ∑ k ∈ Finset.range m,
              4 * constCv N C_df ^ 2 * L_df ^ 2 *
                (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
                ((2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2) =
            ∑ k ∈ Finset.range (N - 1), ∑ m ∈ Finset.Ico (k + 1) N,
              4 * constCv N C_df ^ 2 * L_df ^ 2 *
                (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
                ((2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2) := by
          have h1 : ∀ m ∈ Finset.Ico 1 N,
              ∑ k ∈ Finset.range m, 4 * constCv N C_df ^ 2 * L_df ^ 2 *
                (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
                ((2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2) =
              ∑ k ∈ Finset.range (N - 1), if k < m then
                4 * constCv N C_df ^ 2 * L_df ^ 2 *
                  (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
                  ((2 * L_f ^ 2) ^ (m - 1 - k) * deltaNorm k ^ 2) else 0 := fun m hm ↦ by
            have hmN : m < N := (Finset.mem_Ico.mp hm).2
            have hsub : Finset.range m ⊆ Finset.range (N - 1) := fun _ hx ↦
              Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (by omega))
            rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Finset.mem_range]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkN : k < N - 1 := Finset.mem_range.mp hk
          rw [← Finset.inter_eq_right.mpr (Finset.Ico_subset_Ico_left (by omega : 1 ≤ k + 1)),
            ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [Finset.mem_Ico] at hm ⊢
          have hiff : (k + 1 ≤ m ∧ m < N) ↔ k < m := by omega
          simp only [hiff]
        rw [hfactor_l, hswap1, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkN : (k : ℕ) < N := by have := k.isLt; omega
        have hdel : deltaNorm (k : ℕ) = ‖δ₀ (fwdIdx k)‖ := by
          simp only [deltaNorm, dite_eq_left_of_eq_true (eq_true hkN)]
          exact congrArg (fun i : Fin N ↦ ‖δ₀ i‖) (Fin.ext (val_fwdIdx k).symm)
        rw [hdel, constCeDelta_def]
        have hre : ∑ m ∈ Finset.Ico ((k : ℕ) + 1) N,
            4 * constCv N C_df ^ 2 * L_df ^ 2 *
              (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) *
              ((2 * L_f ^ 2) ^ (m - 1 - (k : ℕ)) * ‖δ₀ (fwdIdx k)‖ ^ 2) =
            (4 * constCv N C_df ^ 2 * L_df ^ 2 *
              ∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
                (∑ m ∈ Finset.range (j + 2), (3 * C_df ^ 2) ^ m) *
                  (2 * L_f ^ 2) ^ (j - (k : ℕ))) * ‖δ₀ (fwdIdx k)‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            have hm_ge : (k : ℕ) + 1 ≤ m := (Finset.mem_Ico.mp hm).1
            rw [show m - 1 + 2 = m + 1 by omega]
            ring
        exact hre
      have hX_sum := Finset.sum_le_sum hXi
      calc X (N - 1) ^ 2 + 2 * ∑ i ∈ Finset.range (N - 1), X i ^ 2
        _ = L_df ^ 2 * z (N - 1) ^ 2 + ∑ i ∈ Finset.range (N - 1), 2 * X i ^ 2 := by
            rw [hX_last, Finset.mul_sum]
        _ ≤ L_df ^ 2 * z (N - 1) ^ 2 + ∑ i ∈ Finset.range (N - 1),
              L_df ^ 2 * ∑ m ∈ Finset.Ico (max 1 i) N,
                4 * C_df ^ (2 * (N - 1 - i)) * (2 : ℝ) ^ (m - max 1 i) * z m ^ 2 :=
            add_le_add le_rfl hX_sum
        _ = _ := hswapX
        _ ≤ _ := hcoeff
        _ ≤ _ := hz_subst
        _ = _ := hswap_delta
    linarith

/-- General probabilistic variance bound of Theorem 1 (`thm-utilde-u-0`, `main.tex:532–615`):
`E[‖ũ^(t) - u^(t)‖²] ≤ ∑ C^e_{δ_i} E[‖δ_i^(t)‖²] + ∑ C^e_{ε_{i+1}} E[‖ε_{i+1}^(t)‖²]`. -/
theorem integral_norm_pertWeightGrad_sub_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {x : Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : Ω → WeightSpace N d_w}
    {δ : Ω → ForwardPert N d_y} {ε : Ω → BackwardPert N d_y}
    (hint_u : Integrable (fun ω ↦ ‖pertWeightGrad net (x ω) (w ω) (δ ω) (ε ω) -
      weightGrad net (x ω) (w ω)‖ ^ 2) P)
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε ω (bwdIdx k)‖ ^ 2) P) :
    ∫ ω, ‖pertWeightGrad net (x ω) (w ω) (δ ω) (ε ω) - weightGrad net (x ω) (w ω)‖ ^ 2 ∂P ≤
      ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ∫ ω, ‖δ ω (fwdIdx k)‖ ^ 2 ∂P +
        ∑ k : Fin (N - 1), constCeEps C_df k * ∫ ω, ‖ε ω (bwdIdx k)‖ ^ 2 ∂P := by
  have hint_δ : Integrable (fun ω ↦
      ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ‖δ ω (fwdIdx k)‖ ^ 2) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hδ2 k).const_mul _
  have hint_ε : Integrable (fun ω ↦
      ∑ k : Fin (N - 1), constCeEps C_df k * ‖ε ω (bwdIdx k)‖ ^ 2) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hε2 k).const_mul _
  have hmono := integral_mono hint_u (hint_δ.add hint_ε) fun ω ↦
    norm_pertWeightGrad_sub_sq_le hop hdN (x ω) (w ω) (δ ω) (ε ω)
  have hadd : ∫ ω, (∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ‖δ ω (fwdIdx k)‖ ^ 2 +
      ∑ k : Fin (N - 1), constCeEps C_df k * ‖ε ω (bwdIdx k)‖ ^ 2) ∂P =
      ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ∫ ω, ‖δ ω (fwdIdx k)‖ ^ 2 ∂P +
        ∑ k : Fin (N - 1), constCeEps C_df k * ∫ ω, ‖ε ω (bwdIdx k)‖ ^ 2 ∂P := by
    rw [integral_add hint_δ hint_ε]
    congr 1
    · rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (hδ2 k).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    · rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (hε2 k).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  exact hmono.trans_eq hadd

/-- Theorem 1 (`thm-utilde-u-0`, `main.tex:532–615`) along a causal pass filtration for all `t`. -/
theorem HasPassFiltrations.integral_norm_pertWeightGrad_sub_sq_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ}
    {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : ℕ → Ω → WeightSpace N d_w}
    {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    ∫ ω, ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
        weightGrad net (x t ω) (w t ω)‖ ^ 2 ∂P ≤
      ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k * ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P +
        ∑ k : Fin (N - 1), constCeEps C_df k * ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P :=
  Papers.arxiv_2602_20646.integral_norm_pertWeightGrad_sub_sq_le hop hdN
    (hf.integrable_sq_pertWeightGrad_sub hop hdN hδ2 hε2) hδ2 hε2

end Papers.arxiv_2602_20646
