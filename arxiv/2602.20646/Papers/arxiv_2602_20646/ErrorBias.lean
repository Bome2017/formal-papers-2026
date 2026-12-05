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

public import Papers.arxiv_2602_20646.ForwardBias
public import Papers.arxiv_2602_20646.ErrorVariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Single-Step Error Propagation: Bias Bound (Theorem 2)

This module formalizes Theorem 2 (`thm-utilde-u`, `main.tex:652–779`) of `arXiv:2602.20646v1`,
bounding the squared conditional bias `E[‖E_t[ũ^(t) - u^(t)]‖²]` in terms of the expected forward
perturbations `E[‖E^{𝒢_{i-1}}_t[δ_i^(t)]‖²]`, the fourth moments `E[‖δ_i^(t)‖⁴]`, and the expected
backward perturbations `E[‖E^{ℋ_{i+1}}_t[ε_{i+1}^(t)]‖²]` under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2602_20646.constCbEps`: exact backward-perturbation bias coefficient
  `C^b_{ε_{i+1}} = 2 ∑_{j=1}^i (3 C_{∇f}²)^j` (`main.tex:774`).
* `Papers.arxiv_2602_20646.constCySq`, `Papers.arxiv_2602_20646.constCbDelta`,
  `Papers.arxiv_2602_20646.constCbDeltaTilde`: explicit nonnegative geometric-series bias
  coefficients repairing the `L_{∇²f}`/`C_{∇²f}` and `∇²_{11}` cross-term omissions in
  `main.tex:760, 773–774`.
* `Papers.arxiv_2602_20646.HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le`:
  Theorem 2 (`thm-utilde-u`, `main.tex:652–779`).
* `Papers.arxiv_2602_20646.HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le_succ`
  : tower-monotonicity corollary using `𝒢 t (fwdIdx k).succ`.

## Source correspondence

* Theorem 2 (`thm-utilde-u`, `main.tex:652–779`), Eqs. (`error_bias`) and (`eqwna`):
  `constCbEps`, `constCySq`, `constCbDelta`, `constCbDeltaTilde`,
  `HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le`.
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius BigOperators

/-! ### Explicit bias amplification coefficients (`main.tex:760, 773–775`) -/

/-- Backward-perturbation bias coefficient `C^b_{ε_{i+1}} = 2 ∑_{j=1}^i (3 C_{∇f}²)^j`
(`main.tex:774`) at index `k : Fin (N - 1)` (representing `i = k + 1 ∈ {1, …, N - 1}`). -/
def constCbEps (C_df : ℝ) {N : ℕ} (k : Fin (N - 1)) : ℝ :=
  2 * ∑ j ∈ Finset.Icc 1 ((k : ℕ) + 1), (3 * C_df ^ 2) ^ j

/-- Unapplied unfolding equation for `constCbEps`. -/
theorem constCbEps_def (C_df : ℝ) {N : ℕ} (k : Fin (N - 1)) :
    constCbEps C_df k = 2 * ∑ j ∈ Finset.Icc 1 ((k : ℕ) + 1), (3 * C_df ^ 2) ^ j := by rfl

/-- Nonnegativity of `constCbEps`. -/
theorem constCbEps_nonneg (C_df : ℝ) {N : ℕ} (k : Fin (N - 1)) : 0 ≤ constCbEps C_df k := by
  rw [constCbEps_def]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ pow_nonneg (by positivity) j)

/-- Intermediate forward fourth-moment weight `C_{y_j}²` (`main.tex:760`, repaired to include the
`∇²_{11}` and bilinear cross-term contributions). -/
noncomputable def constCySq (N : ℕ) (C_df C_d2f L_df L_d2f : ℝ) (j : ℕ) : ℝ :=
  (3 * constCv N C_df ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) *
      (∑ r ∈ Finset.range (j + 1), (3 * C_df ^ 2) ^ r) +
    12 * constCv N C_df ^ 4 * L_df ^ 6 *
      ∑ m ∈ Finset.range j,
        (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) * (8 * C_df ^ 4) ^ (j - 1 - m) +
    L_df ^ 2 * ∑ m ∈ Finset.Ico (j + 1) N,
      (6 * constCv N C_df ^ 2 *
        (C_d2f ^ 2 + L_df ^ 2 * ∑ r ∈ Finset.Icc 1 m, (3 * C_df ^ 2) ^ r)) *
        (4 * C_df ^ 2) ^ (m - 1 - j)

/-- Unapplied unfolding equation for `constCySq`. -/
theorem constCySq_def (N : ℕ) (C_df C_d2f L_df L_d2f : ℝ) (j : ℕ) :
    constCySq N C_df C_d2f L_df L_d2f j =
      (3 * constCv N C_df ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) *
          (∑ r ∈ Finset.range (j + 1), (3 * C_df ^ 2) ^ r) +
        12 * constCv N C_df ^ 4 * L_df ^ 6 *
          ∑ m ∈ Finset.range j,
            (∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r) * (8 * C_df ^ 4) ^ (j - 1 - m) +
        L_df ^ 2 * ∑ m ∈ Finset.Ico (j + 1) N,
          (6 * constCv N C_df ^ 2 *
            (C_d2f ^ 2 + L_df ^ 2 * ∑ r ∈ Finset.Icc 1 m, (3 * C_df ^ 2) ^ r)) *
            (4 * C_df ^ 2) ^ (m - 1 - j) := by rfl

/-- Nonnegativity of `constCySq`. -/
theorem constCySq_nonneg (N : ℕ) (C_df C_d2f L_df L_d2f : ℝ) (j : ℕ) :
    0 ≤ constCySq N C_df C_d2f L_df L_d2f j := by
  rw [constCySq_def]
  have hS0 : ∀ n, 0 ≤ ∑ r ∈ Finset.range (n + 1), (3 * C_df ^ 2) ^ r := fun _ ↦
    Finset.sum_nonneg fun r _ ↦ pow_nonneg (by positivity) r
  have hS1 : ∀ n, 0 ≤ ∑ r ∈ Finset.Icc 1 n, (3 * C_df ^ 2) ^ r := fun _ ↦
    Finset.sum_nonneg fun r _ ↦ pow_nonneg (by positivity) r
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (hS0 j))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hS0 m) (pow_nonneg (by positivity) _))))
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hS1 m))))
      (pow_nonneg (by positivity) _)))

/-- Forward-perturbation bias coefficient `C^b_{δ_i}` (`main.tex:773`, repaired for `C_{∇²f}` and
`∇²_{11}`) at index `k : Fin (N - 1)`. -/
def constCbDelta (N : ℕ) (C_df C_d2f _L_f L_df : ℝ) (k : Fin (N - 1)) : ℝ :=
  24 * constCv N C_df ^ 2 * ∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
    (C_d2f ^ 2 + L_df ^ 2 * ∑ r ∈ Finset.Icc 1 (j + 1), (3 * C_df ^ 2) ^ r) *
      (4 * C_df ^ 2) ^ (j - (k : ℕ))

/-- Unapplied unfolding equation for `constCbDelta`. -/
theorem constCbDelta_def (N : ℕ) (C_df C_d2f L_f L_df : ℝ) (k : Fin (N - 1)) :
    constCbDelta N C_df C_d2f L_f L_df k =
      24 * constCv N C_df ^ 2 * ∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
        (C_d2f ^ 2 + L_df ^ 2 * ∑ r ∈ Finset.Icc 1 (j + 1), (3 * C_df ^ 2) ^ r) *
          (4 * C_df ^ 2) ^ (j - (k : ℕ)) := by rfl

/-- Nonnegativity of `constCbDelta`. -/
theorem constCbDelta_nonneg (N : ℕ) (C_df C_d2f L_f L_df : ℝ) (k : Fin (N - 1)) :
    0 ≤ constCbDelta N C_df C_d2f L_f L_df k := by
  rw [constCbDelta_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun r _ ↦ pow_nonneg (by positivity) r)))
    (pow_nonneg (by positivity) _))

/-- Forward-perturbation fourth-moment bias coefficient `C̃^b_{δ_i}` (`main.tex:774`, repaired for
the `∇²_{11}` and bilinear cross-terms) at index `k : Fin (N - 1)`. -/
noncomputable def constCbDeltaTilde (N : ℕ) (C_df C_d2f L_f L_df L_d2f : ℝ)
    (k : Fin (N - 1)) : ℝ :=
  16 * ∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
    constCySq N C_df C_d2f L_df L_d2f (j + 1) * (8 * L_f ^ 4) ^ (j - (k : ℕ))

/-- Unapplied unfolding equation for `constCbDeltaTilde`. -/
theorem constCbDeltaTilde_def (N : ℕ) (C_df C_d2f L_f L_df L_d2f : ℝ) (k : Fin (N - 1)) :
    constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k =
      16 * ∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
        constCySq N C_df C_d2f L_df L_d2f (j + 1) * (8 * L_f ^ 4) ^ (j - (k : ℕ)) := by rfl

/-- Nonnegativity of `constCbDeltaTilde`. -/
theorem constCbDeltaTilde_nonneg (N : ℕ) (C_df C_d2f L_f L_df L_d2f : ℝ) (k : Fin (N - 1)) :
    0 ≤ constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k := by
  rw [constCbDeltaTilde_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (constCySq_nonneg N C_df C_d2f L_df L_d2f (j + 1)) (pow_nonneg (by positivity) _))

/-! ### Elementary summation, norm, and coordinate `condExp` helpers -/

private theorem sq_le_mul_sq_of_norm_le {E : Type*} [SeminormedAddCommGroup E] {x : E}
    {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (h : ‖x‖ ≤ c * v) : ‖x‖ ^ 2 ≤ c ^ 2 * v ^ 2 :=
  ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc hv)).mpr h).trans_eq (mul_pow _ _ _)

private theorem sum_third_pow_le (M : ℕ) : ∑ p ∈ Finset.range M, (3⁻¹ : ℝ) ^ p ≤ 3 / 2 := by
  induction M with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hpow : ∑ k ∈ Finset.range m, (3⁻¹ : ℝ) ^ (k + 1) =
        (3⁻¹ : ℝ) * ∑ k ∈ Finset.range m, (3⁻¹ : ℝ) ^ k := by simp_rw [pow_succ', Finset.mul_sum]
    rw [hpow]; linarith

private theorem one_add_sum_Icc_eq_sum_range (x : ℝ) (m : ℕ) :
    1 + ∑ r ∈ Finset.Icc 1 m, x ^ r = ∑ r ∈ Finset.range (m + 1), x ^ r := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp), pow_zero]

private theorem sum_range_sum_Ico_succ_swap (N : ℕ) (a : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i + 1) N, a i m * g m =
      ∑ m ∈ Finset.range N, (∑ i ∈ Finset.range m, a i m) * g m := by
  have h1 : ∀ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i + 1) N, a i m * g m =
      ∑ m ∈ Finset.range N, if i < m then a i m * g m else 0 := fun i _ ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr
      (by ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := Finset.mem_range.mp hm
  rw [Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr
    (by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega) fun _ _ ↦ rfl

private theorem sum_range_pow_sub_eq_Icc (x : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, x ^ (m - i) = ∑ r ∈ Finset.Icc 1 m, x ^ r :=
  Finset.sum_bij (fun i _ ↦ m - i)
    (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_range] at hi₁ hi₂; omega)
    (fun r hr ↦ by simp only [Finset.mem_Icc] at hr; exact ⟨m - r, Finset.mem_range.mpr (by omega),
      by omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Ico_one_geom_swap (N : ℕ) (r : ℝ) (g : ℕ → ℝ) :
    r * ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i + 1) N, r ^ (m - (i + 1)) * g m =
      ∑ m ∈ Finset.range N, (∑ j ∈ Finset.Icc 1 m, r ^ j) * g m := by
  rw [Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range N, r * ∑ m ∈ Finset.Ico (i + 1) N, r ^ (m - (i + 1)) * g m =
      ∑ m ∈ Finset.Ico (i + 1) N, r ^ (m - i) * g m := fun i _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have := (Finset.mem_Ico.mp hm).1
    rw [← mul_assoc, show m - i = (m - (i + 1)) + 1 by omega, pow_succ']
  rw [Finset.sum_congr rfl h1, sum_range_sum_Ico_succ_swap]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [sum_range_pow_sub_eq_Icc]

private theorem sum_Ico_range_swap_fin (N : ℕ) (c : ℕ → ℝ) (r : ℝ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.Ico 1 N, c m * ∑ k ∈ Finset.range m, r ^ (m - 1 - k) * g k =
      ∑ k : Fin (N - 1),
        (∑ j ∈ Finset.Ico (k : ℕ) (N - 1), c (j + 1) * r ^ (j - (k : ℕ))) * g (k : ℕ) := by
  have h1 : ∀ m ∈ Finset.Ico 1 N, c m * ∑ k ∈ Finset.range m, r ^ (m - 1 - k) * g k =
      ∑ k ∈ Finset.range (N - 1), if k < m then c m * r ^ (m - 1 - k) * g k else 0 :=
    fun m hm ↦ by
      have := (Finset.mem_Ico.mp hm).2
      rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
        fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := k.isLt
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_mul]
  exact Finset.sum_bij (fun m _ ↦ m - 1)
    (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢; omega)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂; omega)
    (fun j hj ↦ by simp only [Finset.mem_Ico] at hj
                   exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                     by omega⟩, by omega⟩)
    (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hm
                   rw [show m - 1 + 1 = m by omega])

private theorem sum_Ico_range_swap_Ico (N : ℕ) (c : ℕ → ℝ) (r : ℝ) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∑ m ∈ Finset.Ico 1 N, c m * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * g j =
      ∑ j ∈ Finset.Ico 1 N, (∑ m ∈ Finset.Ico (j + 1) N, c m * r ^ (m - 1 - j)) * g j := by
  have h1 : ∀ m ∈ Finset.Ico 1 N, c m * ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * g j =
      ∑ j ∈ Finset.Ico 1 N, if j < m then c m * r ^ (m - 1 - j) * g j else 0 := fun m hm ↦ by
    have hm1 := (Finset.mem_Ico.mp hm).1; have hmN := (Finset.mem_Ico.mp hm).2
    have hsp : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_insert (by simp), hg0, mul_zero, zero_add, Finset.mul_sum, Finset.sum_ite,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega)
      fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := (Finset.mem_Ico.mp hj).1
  rw [Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr (by ext m; simp only [Finset.mem_filter, Finset.mem_Ico]; omega)
    fun _ _ ↦ rfl

private noncomputable def weightCoordCLM {N : ℕ} {d_w : Fin N → ℕ} (i : Fin N) :
    WeightSpace N d_w →L[ℝ] Euc (d_w i) :=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap

private theorem integral_norm_condExp_weightSpace_sq_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] {N : ℕ} {d_w : Fin N → ℕ}
    (hm : m ≤ mΩ) {Z : Ω → WeightSpace N d_w}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    ∫ ω, ‖P[Z | m] ω‖ ^ 2 ∂P =
      ∑ i : Fin N, ∫ ω, ‖P[fun ω' ↦ (Z ω').ofLp i | m] ω‖ ^ 2 ∂P := by
  have hZ_int := integrable_of_integrable_norm_sq hZ_meas hZ2
  have hcoord_sq : ∀ i : Fin N, Integrable (fun ω ↦ ‖(Z ω).ofLp i‖ ^ 2) P := fun i ↦
    hZ2.mono' (((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hZ_meas).norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_weightSpace_sq]
        exact Finset.single_le_sum (f := fun j : Fin N ↦ ‖(Z ω).ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hcomm : ∀ i : Fin N,
      (fun ω ↦ (P[Z | m] ω).ofLp i) =ᵐ[P] P[fun ω' ↦ (Z ω').ofLp i | m] := fun i ↦
    ((weightCoordCLM i).comp_condExp_comm (m := m) hZ_int).trans
      (condExp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hae : (fun ω ↦ ‖P[Z | m] ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ∑ i : Fin N, ‖P[fun ω' ↦ (Z ω').ofLp i | m] ω‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hcomm] with ω hω
    rw [norm_weightSpace_sq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
  rw [integral_congr_ae hae]
  exact MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    integrable_norm_condExp_sq hm (hcoord_sq i)

/-! ### Causal linear backward-noise propagation (`ũ(δ, ε) - ũ(δ, 0)`) -/

private noncomputable def backwardPropCLM {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (m : Fin N) :
    (k : Fin (N + 1)) → (Euc (d_y m.castSucc) →L[ℝ] Euc (d_y k)) :=
  Fin.reverseInduction (motive := fun k ↦ Euc (d_y m.castSucc) →L[ℝ] Euc (d_y k)) 0 fun i L ↦
    if h : i = m then
      h ▸ ContinuousLinearMap.id ℝ (Euc (d_y m.castSucc))
    else
      (ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i))).comp L

private theorem backwardPropCLM_last {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (m : Fin N) :
    backwardPropCLM net x₀ w₀ δ₀ m (Fin.last N) = 0 :=
  Fin.reverseInduction_last

private theorem backwardPropCLM_castSucc {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (m i : Fin N) :
    backwardPropCLM net x₀ w₀ δ₀ m i.castSucc =
      if h : i = m then h ▸ ContinuousLinearMap.id ℝ (Euc (d_y m.castSucc))
      else (ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i))).comp
          (backwardPropCLM net x₀ w₀ δ₀ m i.succ) :=
  Fin.reverseInduction_castSucc i

private theorem backwardPropCLM_eq_zero_of_lt {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (m : Fin N) (k : Fin (N + 1)) (hmk : (m : ℕ) < (k : ℕ)) :
    backwardPropCLM net x₀ w₀ δ₀ m k = 0 := by
  refine Fin.reverseInduction (motive := fun k ↦ (m : ℕ) < (k : ℕ) →
      backwardPropCLM net x₀ w₀ δ₀ m k = 0)
    (fun _ ↦ backwardPropCLM_last net x₀ w₀ δ₀ m) (fun i ih hmi ↦ ?_) k hmk
  have hne : i ≠ m := fun h ↦ by subst h; simp at hmi
  rw [backwardPropCLM_castSucc, dite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ih (by simp only [Fin.val_castSucc, Fin.val_succ] at hmi ⊢; omega),
    ContinuousLinearMap.comp_zero]

private theorem pertBackwardPass_sub_zeroEps {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (ε₀ : BackwardPert N d_y) (k : Fin (N + 1)) :
    pertBackwardPass net x₀ w₀ δ₀ ε₀ k - pertBackwardPass net x₀ w₀ δ₀ (fun _ ↦ 0) k =
      ∑ m : Fin N, backwardPropCLM net x₀ w₀ δ₀ m k (ε₀ m) := by
  refine Fin.reverseInduction (by simp [backwardPropCLM_last]) (fun i ih ↦ ?_) k
  rw [pertBackwardPass_castSucc, pertBackwardPass_castSucc, add_zero,
    show ∀ a b c : Euc (d_y i.castSucc), (a + c) - b = (a - b) + c by intros; abel,
    ← map_sub, ih, map_sum]
  let A := ContinuousLinearMap.adjoint
    (partialFDeriv₁ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i))
  have hterm : ∀ m : Fin N, backwardPropCLM net x₀ w₀ δ₀ m i.castSucc (ε₀ m) =
      A (backwardPropCLM net x₀ w₀ δ₀ m i.succ (ε₀ m)) +
        if h : i = m then h ▸ ε₀ m else 0 := fun m ↦ by
    rw [backwardPropCLM_castSucc]
    by_cases h : i = m
    · subst h
      simp [backwardPropCLM_eq_zero_of_lt net x₀ w₀ δ₀ i i.succ (by simp)]
    · simp only [h, ↓reduceDIte, add_zero]; rfl
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private theorem opNorm_backwardPropCLM_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w) (δ₀ : ForwardPert N d_y)
    (m : Fin N) (k : Fin (N + 1)) (hkm : (k : ℕ) ≤ (m : ℕ)) :
    ‖backwardPropCLM net x₀ w₀ δ₀ m k‖ ≤ C_df ^ ((m : ℕ) - (k : ℕ)) := by
  refine Fin.reverseInduction (motive := fun k ↦ (k : ℕ) ≤ (m : ℕ) →
      ‖backwardPropCLM net x₀ w₀ δ₀ m k‖ ≤ C_df ^ ((m : ℕ) - (k : ℕ)))
    (fun hm ↦ by have := m.isLt; simp at hm; omega) (fun i ih him ↦ ?_) k hkm
  rw [backwardPropCLM_castSucc]
  by_cases h : i = m
  · subst h; simp only [↓reduceDIte, Fin.val_castSucc, Nat.sub_self, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · simp only [h, ↓reduceDIte]
    have hne : (i : ℕ) ≠ (m : ℕ) := fun heq ↦ h (Fin.ext heq)
    have his : (i.succ : ℕ) ≤ (m : ℕ) := by
      simp only [Fin.val_castSucc, Fin.val_succ] at him ⊢; omega
    have hA : ‖ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i))‖ ≤ C_df := by
      simpa only [LinearIsometryEquiv.norm_map] using hop.opNorm_partialFDeriv₁_le i _ _
    calc ‖_‖ ≤ _ * ‖backwardPropCLM net x₀ w₀ δ₀ m i.succ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_df * C_df ^ ((m : ℕ) - (i.succ : ℕ)) :=
          mul_le_mul hA (ih his) (norm_nonneg _) hop.c_df_pos.le
      _ = C_df ^ ((m : ℕ) - (i.castSucc : ℕ)) := by
          rw [← pow_succ', show (m : ℕ) - (i.castSucc : ℕ) = (m : ℕ) - (i.succ : ℕ) + 1 by
            simp only [Fin.val_castSucc, Fin.val_succ] at him ⊢; omega]

private noncomputable def gradEpsCLM {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (i m : Fin N) : Euc (d_y m.castSucc) →L[ℝ] Euc (d_w i) :=
  (ContinuousLinearMap.adjoint
    (partialFDeriv₂ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i))).comp
    (backwardPropCLM net x₀ w₀ δ₀ m i.succ)

private theorem gradEpsCLM_eq_zero_of_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (i m : Fin N) (hmi : (m : ℕ) ≤ (i : ℕ)) :
    gradEpsCLM net x₀ w₀ δ₀ i m = 0 := by
  rw [gradEpsCLM, backwardPropCLM_eq_zero_of_lt net x₀ w₀ δ₀ m i.succ (by simp; omega),
    ContinuousLinearMap.comp_zero]

private theorem pertWeightGrad_sub_zeroEps_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (ε₀ : BackwardPert N d_y) (i : Fin N) :
    (pertWeightGrad net x₀ w₀ δ₀ ε₀ - pertWeightGrad net x₀ w₀ δ₀ (fun _ ↦ 0)).ofLp i =
      ∑ k : Fin (N - 1), gradEpsCLM net x₀ w₀ δ₀ i (bwdIdx k) (ε₀ (bwdIdx k)) := by
  rw [PiLp.sub_apply, pertWeightGrad_apply, pertWeightGrad_apply, ← map_sub,
    pertBackwardPass_sub_zeroEps, map_sum]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 i
  · have hsplit : (Finset.univ : Finset (Fin N)) =
        insert ⟨0, hN⟩ (Finset.univ.image (bwdIdx (N := N))) := by
      ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hmpos
      · exact Or.inl (Fin.ext hm0)
      · exact Or.inr ⟨⟨(m : ℕ) - 1, by have := m.isLt; omega⟩, Fin.ext (by simp; omega)⟩
    have hnotmem : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.image (bwdIdx (N := N)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k hk; have := congrArg Fin.val hk; simp at this
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Fin.ext (by
      have := congrArg Fin.val heq; simp only [val_bwdIdx] at this; omega))]
    rw [backwardPropCLM_eq_zero_of_lt net x₀ w₀ δ₀ ⟨0, hN⟩ i.succ (by simp), zero_apply, map_zero,
      zero_add]; rfl

private theorem opNorm_gradEpsCLM_le {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (x₀ : Euc (d_y 0)) (w₀ : WeightSpace N d_w) (δ₀ : ForwardPert N d_y)
    (i m : Fin N) (him : (i : ℕ) < (m : ℕ)) :
    ‖gradEpsCLM net x₀ w₀ δ₀ i m‖ ≤ C_df ^ ((m : ℕ) - (i : ℕ)) := by
  have hB : ‖ContinuousLinearMap.adjoint
      (partialFDeriv₂ net i (pertForwardPass net x₀ w₀ δ₀ i.castSucc) (w₀.ofLp i))‖ ≤ C_df := by
    simpa only [LinearIsometryEquiv.norm_map] using hop.opNorm_partialFDeriv₂_le i _ _
  calc ‖gradEpsCLM net x₀ w₀ δ₀ i m‖
    _ ≤ _ * ‖backwardPropCLM net x₀ w₀ δ₀ m i.succ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C_df * C_df ^ ((m : ℕ) - (i.succ : ℕ)) :=
        mul_le_mul hB (opNorm_backwardPropCLM_le hop x₀ w₀ δ₀ m i.succ (by simp; omega))
          (norm_nonneg _) hop.c_df_pos.le
    _ = C_df ^ ((m : ℕ) - (i : ℕ)) := by
        rw [← pow_succ', show (m : ℕ) - (i : ℕ) = (m : ℕ) - (i.succ : ℕ) + 1 by simp; omega]

section PassBiasProofs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ}
  {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))} {w : ℕ → Ω → WeightSpace N d_w}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}
  {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}

private theorem HasPassFiltrations.zeroEps (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε) :
    HasPassFiltrations P ℱ 𝒢 ℋ x w δ (fun _ _ _ ↦ 0) :=
  { le_𝒢₀ := hf.le_𝒢₀, 𝒢_last_le_ℋ := hf.𝒢_last_le_ℋ, ℋ_zero_le := hf.ℋ_zero_le,
    x_meas := hf.x_meas, w_meas := hf.w_meas, δ_meas := hf.δ_meas,
    ε_meas := fun _ _ ↦ measurable_const }

private theorem continuous_adj_pfd₁ (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (i : Fin N) : Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦
      ContinuousLinearMap.adjoint (partialFDeriv₁ net i p.1 p.2)) :=
  ContinuousLinearMap.adjoint.continuous.comp <| by
    simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using
      (continuous_partialFDeriv₁ net i (hop.contDiff_one i)).comp
        (continuous_mkJoint continuous_fst continuous_snd)

private theorem continuous_adj_pfd₂ (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (i : Fin N) : Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦
      ContinuousLinearMap.adjoint (partialFDeriv₂ net i p.1 p.2)) :=
  ContinuousLinearMap.adjoint.continuous.comp <| by
    simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using
      (continuous_partialFDeriv₂ net i (hop.contDiff_one i)).comp
        (continuous_mkJoint continuous_fst continuous_snd)

private theorem HasPassFiltrations.sm_backwardPropCLM (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (t : ℕ) (m : Fin N) (k : Fin (N + 1)) :
    StronglyMeasurable[𝒢 t (Fin.last N)]
      (fun ω ↦ backwardPropCLM net (x t ω) (w t ω) (δ t ω) m k) := by
  refine Fin.reverseInduction (motive := fun k ↦ StronglyMeasurable[𝒢 t (Fin.last N)]
      (fun ω ↦ backwardPropCLM net (x t ω) (w t ω) (δ t ω) m k))
    (by simp_rw [backwardPropCLM_last]; exact stronglyMeasurable_const) (fun i ih ↦ ?_) k
  simp_rw [backwardPropCLM_castSucc]
  by_cases h : i = m
  · simp only [h, ↓reduceDIte]; exact stronglyMeasurable_const
  · simp only [h, ↓reduceDIte]
    have hy := (hf.stronglyMeasurable_pertForwardPass (fun j ↦ (hop.contDiff_one j).continuous) t
      i.castSucc).mono ((𝒢 t).mono (Fin.le_last _))
    have hw := ((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable
      (hf.stronglyMeasurable_w t)).mono (hf.ℱ_le_𝒢 t (Fin.last N))
    exact ((ContinuousLinearMap.compL ℝ (Euc (d_y m.castSucc)) (Euc (d_y i.succ))
      (Euc (d_y i.castSucc))).continuous.comp continuous_fst |>.clm_apply
      continuous_snd).comp_stronglyMeasurable
      (((continuous_adj_pfd₁ hop i).comp_stronglyMeasurable (hy.prodMk hw)).prodMk ih)

private theorem HasPassFiltrations.sm_gradEpsCLM (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (t : ℕ) (i m : Fin N) :
    StronglyMeasurable[𝒢 t (Fin.last N)]
      (fun ω ↦ gradEpsCLM net (x t ω) (w t ω) (δ t ω) i m) := by
  have hy := (hf.stronglyMeasurable_pertForwardPass (fun j ↦ (hop.contDiff_one j).continuous) t
    i.castSucc).mono ((𝒢 t).mono (Fin.le_last _))
  have hw := ((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable
    (hf.stronglyMeasurable_w t)).mono (hf.ℱ_le_𝒢 t (Fin.last N))
  exact ((ContinuousLinearMap.compL ℝ (Euc (d_y m.castSucc)) (Euc (d_y i.succ))
    (Euc (d_w i))).continuous.comp continuous_fst |>.clm_apply
    continuous_snd).comp_stronglyMeasurable
    (((continuous_adj_pfd₂ hop i).comp_stronglyMeasurable (hy.prodMk hw)).prodMk
      (hf.sm_backwardPropCLM hop t m i.succ))

private theorem HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_zeroEps_sq_le
    [IsFiniteMeasure P] (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 2) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    2 * ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
        pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) | ℱ t] ω‖ ^ 2 ∂P ≤
      ∑ k : Fin (N - 1), constCbEps C_df k *
        ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
          ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P := by
  have hZ_meas : AEStronglyMeasurable (fun ω ↦
      pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
        pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0)) P :=
    (((hf.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono (hf.ℋ_le t _)).sub
      ((hf.zeroEps.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono
        (hf.zeroEps.ℋ_le t _))).aestronglyMeasurable
  have hZ2 : Integrable (fun ω ↦ ‖pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
      pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0)‖ ^ 2) P :=
    (((hf.integrable_sq_pertWeightGrad_sub hop hdN hδ2 hε2).const_mul 2).add
      ((hf.zeroEps.integrable_sq_pertWeightGrad_sub hop hdN hδ2 (fun _ ↦ by simp)).const_mul
        2)).mono' (hZ_meas.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply,
        show pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
            pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) =
          (pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) - weightGrad net (x t ω) (w t ω)) +
          (-(pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) -
            weightGrad net (x t ω) (w t ω))) by abel]
      simpa only [norm_neg] using norm_add_sq_le_two
        (pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) - weightGrad net (x t ω) (w t ω))
        (-(pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) -
          weightGrad net (x t ω) (w t ω))))
  rw [integral_norm_condExp_weightSpace_sq_eq (hf.ℱ_le t) hZ_meas hZ2, Finset.mul_sum]
  let e (k : Fin (N - 1)) (ω : Ω) :=
    P[fun ω' ↦ ε t ω' (bwdIdx k) | ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω
  let eNorm (m : ℕ) (ω : Ω) : ℝ := if hm : 1 ≤ m ∧ m < N then ‖e ⟨m - 1, by omega⟩ ω‖ else 0
  let eInt (m : ℕ) : ℝ :=
    if hm : 1 ≤ m ∧ m < N then ∫ ω, ‖e ⟨m - 1, by omega⟩ ω‖ ^ 2 ∂P else 0
  have he2_int : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖e k ω‖ ^ 2) P := fun k ↦
    integrable_norm_condExp_sq (hf.ℋ_le t _) (hε2 k)
  have hε_int := fun k ↦ integrable_of_integrable_norm_sq
    ((hf.stronglyMeasurable_ε t (bwdIdx k)).mono (hf.ℋ_le t _)).aestronglyMeasurable (hε2 k)
  have hcoord : ∀ i : Fin N,
      2 * ∫ ω, ‖P[fun ω' ↦ (pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
          pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0)).ofLp i | ℱ t] ω‖ ^ 2 ∂P ≤
        ∑ m ∈ Finset.Ico ((i : ℕ) + 1) N, (3 * C_df ^ 2) ^ (m - (i : ℕ)) * eInt m := fun i ↦ by
    let T (k : Fin (N - 1)) (ω : Ω) := gradEpsCLM net (x t ω) (w t ω) (δ t ω) i (bwdIdx k)
    have hT_bdd : ∀ k ω, ‖T k ω‖ ≤ C_df ^ ((bwdIdx k : ℕ) - (i : ℕ)) := fun k ω ↦ by
      by_cases him : (i : ℕ) < (bwdIdx k : ℕ)
      · exact opNorm_gradEpsCLM_le hop _ _ _ i (bwdIdx k) him
      · rw [show T k ω = 0 from gradEpsCLM_eq_zero_of_le _ _ _ _ i (bwdIdx k) (by omega),
          norm_zero]; exact pow_nonneg hop.c_df_pos.le _
    have hT_sm : ∀ k, StronglyMeasurable[ℋ t (OrderDual.toDual (bwdIdx k).succ)] (T k) := fun k ↦
      (hf.sm_gradEpsCLM hop t i (bwdIdx k)).mono (hf.𝒢_le_ℋ t (Fin.last N) _)
    have hTε_int : ∀ k, Integrable (fun ω ↦ T k ω (ε t ω (bwdIdx k))) P := fun k ↦
      ((hε_int k).norm.const_mul (C_df ^ ((bwdIdx k : ℕ) - (i : ℕ)))).mono'
        ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (((hT_sm k).mono (hf.ℋ_le t _)).aestronglyMeasurable.prodMk (hε_int k).1))
        (Filter.Eventually.of_forall fun ω ↦ ((T k ω).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hT_bdd k ω) (norm_nonneg _)))
    have hTe_ae : ∀ k, AEStronglyMeasurable (fun ω ↦ T k ω (e k ω)) P := fun k ↦
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (((hT_sm k).mono (hf.ℋ_le t _)).aestronglyMeasurable.prodMk
          (stronglyMeasurable_condExp.mono (hf.ℋ_le t _)).aestronglyMeasurable)
    have hTe_int : ∀ k, Integrable (fun ω ↦ T k ω (e k ω)) P := fun k ↦
      integrable_of_integrable_norm_sq (hTe_ae k)
        (((he2_int k).const_mul ((C_df ^ ((bwdIdx k : ℕ) - (i : ℕ))) ^ 2)).mono'
          ((hTe_ae k).norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_le_mul_sq_of_norm_le (pow_nonneg hop.c_df_pos.le _) (norm_nonneg _)
              (((T k ω).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hT_bdd k ω) (norm_nonneg _)))))
    have hce_eq : P[fun ω' ↦ (pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
          pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0)).ofLp i | ℱ t] =ᵐ[P]
        P[fun ω' ↦ ∑ k : Fin (N - 1), T k ω' (e k ω') | ℱ t] := by
      have hterm : ∀ k, P[fun ω' ↦ T k ω' (ε t ω' (bwdIdx k)) | ℱ t] =ᵐ[P]
          P[fun ω' ↦ T k ω' (e k ω') | ℱ t] := fun k ↦
        (condExp_condExp_of_le (hf.ℱ_le_ℋ t _) (hf.ℋ_le t _)).symm.trans
          (condExp_congr_ae (condExp_clm_apply (hf.ℋ_le t _) (hT_sm k) (hT_bdd k) (hε_int k)))
      have hs1 : (fun ω' ↦ ∑ k : Fin (N - 1), T k ω' (ε t ω' (bwdIdx k))) =
          ∑ k : Fin (N - 1), fun ω' ↦ T k ω' (ε t ω' (bwdIdx k)) := by
        ext ω'; simp [Finset.sum_apply]
      have hs2 : (fun ω' ↦ ∑ k : Fin (N - 1), T k ω' (e k ω')) =
          ∑ k : Fin (N - 1), fun ω' ↦ T k ω' (e k ω') := by ext ω'; simp [Finset.sum_apply]
      filter_upwards [condExp_congr_ae (m := ℱ t) (μ := P) (Filter.Eventually.of_forall fun ω' ↦
          pertWeightGrad_sub_zeroEps_apply net (x t ω') (w t ω') (δ t ω') (ε t ω') i),
        condExp_finsetSum (m := ℱ t) (μ := P) (s := Finset.univ) fun k _ ↦ hTε_int k,
        condExp_finsetSum (m := ℱ t) (μ := P) (s := Finset.univ) fun k _ ↦ hTe_int k,
        ae_all_iff.mpr hterm] with ω ha hb hc hd
      rw [ha, hs1, hs2]
      have hb' : P[∑ k, fun ω' ↦ T k ω' (ε t ω' (bwdIdx k)) | ℱ t] ω =
          ∑ k, P[fun ω' ↦ T k ω' (ε t ω' (bwdIdx k)) | ℱ t] ω := by
        simpa [Finset.sum_apply] using hb
      have hc' : P[∑ k, fun ω' ↦ T k ω' (e k ω') | ℱ t] ω =
          ∑ k, P[fun ω' ↦ T k ω' (e k ω') | ℱ t] ω := by simpa [Finset.sum_apply] using hc
      rw [hb', hc']; exact Finset.sum_congr rfl fun k _ ↦ hd k
    have hpt : ∀ ω, 2 * ‖∑ k : Fin (N - 1), T k ω (e k ω)‖ ^ 2 ≤
        ∑ m ∈ Finset.Ico ((i : ℕ) + 1) N, (3 * C_df ^ 2) ^ (m - (i : ℕ)) * eNorm m ω ^ 2 :=
      fun ω ↦ by
      have hnorm : ‖∑ k : Fin (N - 1), T k ω (e k ω)‖ ≤
          ∑ m ∈ Finset.Ico ((i : ℕ) + 1) N, C_df ^ (m - (i : ℕ)) * eNorm m ω := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k ↦
          if (i : ℕ) < (bwdIdx k : ℕ) then C_df ^ ((bwdIdx k : ℕ) - (i : ℕ)) * ‖e k ω‖ else 0)
          fun k _ ↦ ?_).trans_eq ?_)
        · by_cases him : (i : ℕ) < (bwdIdx k : ℕ)
          · simp only [him, ↓reduceIte]
            exact ((T k ω).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hT_bdd k ω) (norm_nonneg _))
          · simp only [him, ↓reduceIte,
              show T k ω = 0 from gradEpsCLM_eq_zero_of_le _ _ _ _ i (bwdIdx k) (by omega),
              zero_apply, norm_zero, le_rfl]
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          exact Finset.sum_bij (fun k _ ↦ (bwdIdx k : ℕ))
            (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                           exact Finset.mem_Ico.mpr ⟨by omega, (bwdIdx k).isLt⟩)
            (fun k₁ _ k₂ _ heq ↦ Fin.ext (by simp only [val_bwdIdx] at heq; omega))
            (fun m hm ↦ by simp only [Finset.mem_Ico] at hm
                           exact ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                             by simp; omega⟩, by simp; omega⟩)
            (fun k _ ↦ by
              have hk : 1 ≤ (bwdIdx k : ℕ) ∧ (bwdIdx k : ℕ) < N := ⟨by simp, (bwdIdx k).isLt⟩
              have hfin : (⟨(bwdIdx k : ℕ) - 1, by omega⟩ : Fin (N - 1)) = k := Fin.ext (by simp)
              simp only [eNorm, dite_eq_left_of_eq_true (eq_true hk)]
              rw [hfin])
      have hsq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (pow_nonneg hop.c_df_pos.le _)
          (by dsimp only [eNorm]; split_ifs <;> positivity))).mpr hnorm
      have hcs := (sq_sum_Ico_le_geom (a := (i : ℕ) + 1) (b := N) (r := (3 : ℝ)) (by norm_num)
        (fun m ↦ C_df ^ (m - (i : ℕ)) * eNorm m ω)).trans
        (mul_le_mul_of_nonneg_right (sum_third_pow_le (N - ((i : ℕ) + 1)))
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (sq_nonneg _)))
      have h2 : 2 * ‖∑ k : Fin (N - 1), T k ω (e k ω)‖ ^ 2 ≤
          3 * ∑ m ∈ Finset.Ico ((i : ℕ) + 1) N,
            (3 : ℝ) ^ (m - ((i : ℕ) + 1)) * (C_df ^ (m - (i : ℕ)) * eNorm m ω) ^ 2 := by linarith
      refine h2.trans_eq ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_ge := (Finset.mem_Ico.mp hm).1
      rw [mul_pow, ← pow_mul, mul_comm (m - (i : ℕ)) 2, pow_mul,
        show m - (i : ℕ) = (m - ((i : ℕ) + 1)) + 1 by omega, mul_pow, pow_succ' 3]; ring
    have hrhs_term : ∀ m ∈ Finset.Ico ((i : ℕ) + 1) N,
        Integrable (fun ω ↦ (3 * C_df ^ 2) ^ (m - (i : ℕ)) * eNorm m ω ^ 2) P := fun m hm ↦ by
      have hm1 : 1 ≤ m ∧ m < N := ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
        (Finset.mem_Ico.mp hm).2⟩
      simpa only [eNorm, dite_eq_left_of_eq_true (eq_true hm1)] using
        (he2_int ⟨m - 1, by omega⟩).const_mul ((3 * C_df ^ 2) ^ (m - (i : ℕ)))
    have hrhs_int := MeasureTheory.integrable_finsetSum _ hrhs_term
    have hsum_sq_int : Integrable (fun ω ↦ ‖∑ k : Fin (N - 1), T k ω (e k ω)‖ ^ 2) P :=
      (hrhs_int.const_mul (1 / 2)).mono'
        (((MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hTe_int k).1.norm).pow 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [hpt ω])
    have hce_le : ∫ ω, ‖P[fun ω' ↦ (pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
          pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0)).ofLp i | ℱ t] ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖∑ k : Fin (N - 1), T k ω (e k ω)‖ ^ 2 ∂P := by
      rw [integral_congr_ae (hce_eq.mono fun ω hω ↦ by rw [hω])]
      exact integral_norm_condExp_sq_le (hf.ℱ_le t) hsum_sq_int
    have hint_le : ∫ ω, 2 * ‖∑ k : Fin (N - 1), T k ω (e k ω)‖ ^ 2 ∂P ≤
        ∑ m ∈ Finset.Ico ((i : ℕ) + 1) N, (3 * C_df ^ 2) ^ (m - (i : ℕ)) * eInt m :=
      (integral_mono (hsum_sq_int.const_mul 2) hrhs_int hpt).trans_eq <| by
        rw [MeasureTheory.integral_finsetSum _ hrhs_term]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m ∧ m < N := ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
          (Finset.mem_Ico.mp hm).2⟩
        simp only [eNorm, eInt, dite_eq_left_of_eq_true (eq_true hm1), integral_const_mul]
    rw [integral_const_mul] at hint_le; linarith
  calc ∑ i : Fin N, 2 * ∫ ω, ‖P[fun ω' ↦ (pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
          pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0)).ofLp i | ℱ t] ω‖ ^ 2 ∂P
    _ ≤ ∑ i : Fin N, ∑ m ∈ Finset.Ico ((i : ℕ) + 1) N, (3 * C_df ^ 2) ^ (m - (i : ℕ)) * eInt m :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ∑ m ∈ Finset.range N, (∑ r ∈ Finset.Icc 1 m, (3 * C_df ^ 2) ^ r) * eInt m := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ m ∈ Finset.Ico (i + 1) N,
          (3 * C_df ^ 2) ^ (m - i) * eInt m) N, sum_range_sum_Ico_succ_swap]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [sum_range_pow_sub_eq_Icc]
    _ = ∑ k : Fin (N - 1), (∑ r ∈ Finset.Icc 1 ((k : ℕ) + 1), (3 * C_df ^ 2) ^ r) *
          ∫ ω, ‖e k ω‖ ^ 2 ∂P := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · have hsp : Finset.range N = insert 0 (Finset.Ico 1 N) := by
            ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hsp, Finset.sum_insert (by simp), show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty,
            zero_mul, zero_add, Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk1 : 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 < N := ⟨by omega, by have := k.isLt; omega⟩
          have hfin : (⟨(k : ℕ) + 1 - 1, by omega⟩ : Fin (N - 1)) = k := Fin.ext (by simp)
          rw [Nat.add_comm 1 (k : ℕ)]
          simp only [eInt, dite_eq_left_of_eq_true (eq_true hk1)]
          rw [hfin]
    _ ≤ ∑ k : Fin (N - 1), constCbEps C_df k * ∫ ω, ‖e k ω‖ ^ 2 ∂P :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [constCbEps_def]
          have hS : 0 ≤ ∑ r ∈ Finset.Icc 1 ((k : ℕ) + 1), (3 * C_df ^ 2) ^ r :=
            Finset.sum_nonneg fun r _ ↦ pow_nonneg (by positivity) r
          have hI : 0 ≤ ∫ ω, ‖e k ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
          nlinarith

/-! ### Zero-backward-noise bias bound (`ũ(δ, 0) - u`) -/

private theorem HasPassFiltrations.zeroEpsWeightGrad_coord_condExp_le [IsFiniteMeasure P]
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ} (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P) (i : Fin N) :
    ∫ ω, ‖P[fun ω' ↦ (pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) -
        weightGrad net (x t ω') (w t ω')).ofLp i | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      3 * C_df ^ 2 * ∫ ω, ‖P[fun ω' ↦
          pertBackwardPass net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) i.succ -
            backwardPass net (x t ω') (w t ω') i.succ | 𝒢 t 0] ω‖ ^ 2 ∂P +
        6 * constCv N C_df ^ 2 * C_d2f ^ 2 * ∫ ω, ‖P[fun ω' ↦
          pertForwardPass net (x t ω') (w t ω') (δ t ω') i.castSucc -
            forwardPass net (x t ω') (w t ω') i.castSucc | 𝒢 t 0] ω‖ ^ 2 ∂P +
        (3 * constCv N C_df ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∫ ω, ‖
          pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc -
            forwardPass net (x t ω) (w t ω) i.castSucc‖ ^ 4 ∂P +
        (3 / 2 * L_df ^ 2) * ∫ ω, ‖
          pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.succ -
            backwardPass net (x t ω) (w t ω) i.succ‖ ^ 4 ∂P := by
  let Cv := constCv N C_df
  let yP (ω : Ω) := pertForwardPass net (x t ω) (w t ω) (δ t ω) i.castSucc
  let yE (ω : Ω) := forwardPass net (x t ω) (w t ω) i.castSucc
  let dy (ω : Ω) := yP ω - yE ω
  let vZ (ω : Ω) := pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) i.succ
  let vE (ω : Ω) := backwardPass net (x t ω) (w t ω) i.succ
  let dv (ω : Ω) := vZ ω - vE ω
  let wi (ω : Ω) := (w t ω).ofLp i
  let du (ω : Ω) := (pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) -
    weightGrad net (x t ω) (w t ω)).ofLp i
  have hdy4 := hf.integrable_pow_four_pertForwardPass_sub hop hδ4 i.castSucc i.isLt
  have hdv4 := hf.integrable_pow_four_zeroEpsBackwardPass_sub hop hdN hδ4 i.succ (by simp)
  have hyP_ae : AEStronglyMeasurable yP P :=
    ((hf.stronglyMeasurable_pertForwardPass (fun j ↦ (hop.contDiff_one j).continuous) t
      i.castSucc).mono (hf.𝒢_le t i.castSucc)).aestronglyMeasurable
  have hyE_sm : StronglyMeasurable[𝒢 t 0] yE :=
    hf.stronglyMeasurable_forwardPass (fun j ↦ (hop.contDiff_one j).continuous) t i.castSucc
  have hw_sm : StronglyMeasurable[𝒢 t 0] wi :=
    (PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable
      ((hf.stronglyMeasurable_w t).mono (hf.le_𝒢₀ t))
  have hw_ae : AEStronglyMeasurable wi P := (hw_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable
  have hdv_ae : AEStronglyMeasurable dv P :=
    (((hf.stronglyMeasurable_zeroEpsBackwardPass hop.contDiff_one t i.succ).mono
      (hf.𝒢_le t (Fin.last N))).sub
      ((hf.stronglyMeasurable_backwardPass hop.contDiff_one t i.succ).mono
        (hf.𝒢_le t 0))).aestronglyMeasurable
  have hdy_int : Integrable dy P := integrable_of_integrable_norm_sq
    (hyP_ae.sub (hyE_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable)
    (integrable_norm_sq_of_integrable_norm_pow_four hdy4)
  have hdv_int : Integrable dv P :=
    integrable_of_integrable_norm_sq hdv_ae (integrable_norm_sq_of_integrable_norm_pow_four hdv4)
  let B₀ (ω : Ω) := ContinuousLinearMap.adjoint (partialFDeriv₂ net i (yE ω) (wi ω))
  have hB₀_sm : StronglyMeasurable[𝒢 t 0] B₀ :=
    (continuous_adj_pfd₂ hop i).comp_stronglyMeasurable (hyE_sm.prodMk hw_sm)
  have hB₀_bdd : ∀ ω, ‖B₀ ω‖ ≤ C_df := fun ω ↦ by
    simpa only [B₀, LinearIsometryEquiv.norm_map] using hop.opNorm_partialFDeriv₂_le i _ _
  let T₁ (ω : Ω) := B₀ ω (dv ω)
  have hT₁_int : Integrable T₁ P := (hdv_int.norm.const_mul C_df).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hB₀_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable.prodMk hdv_ae))
    (Filter.Eventually.of_forall fun ω ↦ ((B₀ ω).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB₀_bdd ω) (norm_nonneg _)))
  let M (ω : Ω) := jacobian₂ net i (yP ω) (wi ω) - jacobian₂ net i (yE ω) (wi ω)
  have hJ₂_cont : Continuous (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦
      jacobian₂ net i p.1 p.2) := by
    rw [show (fun p : Euc (d_y i.castSucc) × Euc (d_w i) ↦ jacobian₂ net i p.1 p.2) =
        fun p ↦ clmToMatrixCLM _ _ (partialFDeriv₂ net i p.1 p.2) from by
      ext p j k; rw [jacobian₂_def, clmToMatrixCLM_apply]]
    exact (clmToMatrixCLM _ _).continuous.comp <| by
      simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using
        (continuous_partialFDeriv₂ net i (hop.contDiff_one i)).comp
          (continuous_mkJoint continuous_fst continuous_snd)
  have hM_int : Integrable M P := (hdy_int.norm.const_mul L_df).mono'
    ((hJ₂_cont.comp_aestronglyMeasurable (hyP_ae.prodMk hw_ae)).sub
      (hJ₂_cont.comp_aestronglyMeasurable
        ((hyE_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable.prodMk hw_ae)))
    (Filter.Eventually.of_forall fun ω ↦ hop.norm_jacobian₂_sub_le i _ _ (wi ω))
  have hvE_sm := hf.stronglyMeasurable_backwardPass hop.contDiff_one t i.succ
  have hvE_bdd : ∀ ω, ‖vE ω‖ ≤ Cv := fun ω ↦ hop.norm_backwardPass_le hdN (x t ω) (w t ω) _
  let T₂ (ω : Ω) := (ContinuousLinearMap.adjoint (matrixToCLM (M ω))) (vE ω)
  have hM_eq : ∀ ω, ContinuousLinearMap.adjoint (matrixToCLM (M ω)) =
      ContinuousLinearMap.adjoint (partialFDeriv₂ net i (yP ω) (wi ω)) - B₀ ω := fun ω ↦ by
    simp only [M, matrixToCLM_sub, jacobian₂_def, matrixToCLM_clmToMatrix, map_sub, B₀]
  have hT₂_bd : ∀ ω, ‖T₂ ω‖ ≤ Cv * L_df * ‖dy ω‖ := fun ω ↦ by
    dsimp only [T₂]; rw [hM_eq ω, ← map_sub]
    let D := partialFDeriv₂ net i (yP ω) (wi ω) - partialFDeriv₂ net i (yE ω) (wi ω)
    calc ‖(ContinuousLinearMap.adjoint D) (vE ω)‖
      _ ≤ ‖ContinuousLinearMap.adjoint D‖ * ‖vE ω‖ := (ContinuousLinearMap.adjoint D).le_opNorm _
      _ = ‖D‖ * ‖vE ω‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (L_df * ‖dy ω‖) * Cv := mul_le_mul (hop.opNorm_partialFDeriv₂_sub_le i _ _ _)
          (hvE_bdd ω) (norm_nonneg _) (mul_nonneg hop.l_df_pos.le (norm_nonneg _))
      _ = Cv * L_df * ‖dy ω‖ := by ring
  have hT₂_int : Integrable T₂ P := (hdy_int.norm.const_mul (Cv * L_df)).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((((continuous_adj_pfd₂ hop i).comp_aestronglyMeasurable (hyP_ae.prodMk hw_ae)).sub
        (hB₀_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun ω ↦ (hM_eq ω).symm)).prodMk
        (hvE_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable))
    (Filter.Eventually.of_forall hT₂_bd)
  let B₂ (ω : Ω) := Cv ^ 2 * (2 * C_d2f ^ 2 * ‖P[dy | 𝒢 t 0] ω‖ ^ 2 +
    L_d2f ^ 2 * P[fun ω' ↦ ‖dy ω'‖ ^ 4 | 𝒢 t 0] ω)
  have hT₂_ae : (fun ω ↦ ‖P[T₂ | 𝒢 t 0] ω‖ ^ 2) ≤ᵐ[P] B₂ := by
    filter_upwards [condExp_adjoint_matrixToCLM_apply (hf.𝒢_le t 0) hvE_sm hvE_bdd hM_int,
      condExp_jacobian₂_sub_opNorm_sq_ae_le (hf.𝒢_le t 0) hop i hyP_ae hyE_sm hw_sm hdy4]
      with ω h2 hJ
    rw [h2]
    have hnorm : ‖(ContinuousLinearMap.adjoint (matrixToCLM (P[M | 𝒢 t 0] ω))) (vE ω)‖ ≤
        Cv * ‖matrixToCLM (P[M | 𝒢 t 0] ω)‖ :=
      ((ContinuousLinearMap.adjoint (matrixToCLM (P[M | 𝒢 t 0] ω))).le_opNorm (vE ω)).trans <| by
        rw [LinearIsometryEquiv.norm_map, mul_comm]
        exact mul_le_mul_of_nonneg_right (hvE_bdd ω) (norm_nonneg _)
    exact (sq_le_mul_sq_of_norm_le (constCv_pos N C_df).le (norm_nonneg _) hnorm).trans
      (mul_le_mul_of_nonneg_left hJ (sq_nonneg Cv))
  let T₃ (ω : Ω) := (ContinuousLinearMap.adjoint (partialFDeriv₂ net i (yP ω) (wi ω)) - B₀ ω)
    (dv ω)
  have hdu_eq : du = fun ω ↦ T₁ ω + T₂ ω + T₃ ω := funext fun ω ↦ by
    dsimp only [du, T₁, T₂, T₃]; rw [PiLp.sub_apply, pertWeightGrad_apply, weightGrad_apply,
      hM_eq ω]
    change (ContinuousLinearMap.adjoint (partialFDeriv₂ net i (yP ω) (wi ω))) (vZ ω) -
        B₀ ω (vE ω) = B₀ ω (vZ ω - vE ω) +
        (ContinuousLinearMap.adjoint (partialFDeriv₂ net i (yP ω) (wi ω)) - B₀ ω) (vE ω) +
        (ContinuousLinearMap.adjoint (partialFDeriv₂ net i (yP ω) (wi ω)) - B₀ ω) (vZ ω - vE ω)
    simp only [sub_apply, map_sub]; abel
  have hT₃_bd : ∀ ω, ‖T₃ ω‖ ^ 2 ≤ L_df ^ 2 / 2 * ‖dy ω‖ ^ 4 + L_df ^ 2 / 2 * ‖dv ω‖ ^ 4 :=
    fun ω ↦ by
      have h1 : ‖T₃ ω‖ ^ 2 ≤ L_df ^ 2 * ‖dv ω‖ ^ 2 * ‖dy ω‖ ^ 2 :=
        (le_add_of_nonneg_left (sq_nonneg _)).trans
          (hop.norm_adjoint_partialFDeriv_blocks_sq_le i (yP ω) (yE ω) (wi ω) (dv ω))
      nlinarith [sq_nonneg (‖dy ω‖ ^ 2 - ‖dv ω‖ ^ 2), show (0 : ℝ) ≤ L_df ^ 2 / 2 by positivity]
  have hT₃_ae : AEStronglyMeasurable T₃ P :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((((continuous_adj_pfd₂ hop i).comp_aestronglyMeasurable (hyP_ae.prodMk hw_ae)).sub
        (hB₀_sm.mono (hf.𝒢_le t 0)).aestronglyMeasurable).prodMk hdv_ae)
  have hT₃2_int : Integrable (fun ω ↦ ‖T₃ ω‖ ^ 2) P :=
    ((hdy4.const_mul (L_df ^ 2 / 2)).add (hdv4.const_mul (L_df ^ 2 / 2))).mono'
      (hT₃_ae.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]; exact hT₃_bd ω)
  have hT₃_int := integrable_of_integrable_norm_sq hT₃_ae hT₃2_int
  have hdu2_int : Integrable (fun ω ↦ ‖du ω‖ ^ 2) P := by
    have hT₁2 : Integrable (fun ω ↦ ‖T₁ ω‖ ^ 2) P :=
      ((integrable_norm_sq_of_integrable_norm_pow_four hdv4).const_mul (C_df ^ 2)).mono'
        (hT₁_int.1.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_mul_sq_of_norm_le hop.c_df_pos.le (norm_nonneg _)
            (((B₀ ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB₀_bdd ω) (norm_nonneg _))))
    have hT₂2 : Integrable (fun ω ↦ ‖T₂ ω‖ ^ 2) P :=
      ((integrable_norm_sq_of_integrable_norm_pow_four hdy4).const_mul ((Cv * L_df) ^ 2)).mono'
        (hT₂_int.1.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_mul_sq_of_norm_le
            (mul_nonneg (constCv_pos N C_df).le hop.l_df_pos.le) (norm_nonneg _) (hT₂_bd ω))
    refine (((hT₁2.const_mul 3).add (hT₂2.const_mul 3)).add (hT₃2_int.const_mul 3)).mono'
      (((hT₁_int.1.add hT₂_int.1).add hT₃_int.1 |>.congr
        (Filter.Eventually.of_forall fun ω ↦ (congrFun hdu_eq ω).symm)).norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hdu_eq, Pi.add_apply, Pi.add_apply]
        exact norm_add_three_sq_le_three (T₁ ω) (T₂ ω) (T₃ ω))
  have hce : P[du | 𝒢 t 0] =ᵐ[P] fun ω ↦ B₀ ω (P[dv | 𝒢 t 0] ω) + P[T₂ | 𝒢 t 0] ω +
      P[T₃ | 𝒢 t 0] ω := by
    rw [hdu_eq]
    filter_upwards [condExp_add (hT₁_int.add hT₂_int) hT₃_int (𝒢 t 0),
      condExp_add hT₁_int hT₂_int (𝒢 t 0),
      condExp_clm_apply (hf.𝒢_le t 0) hB₀_sm hB₀_bdd hdv_int] with ω h1 h2 hB
    rw [show P[fun ω' ↦ T₁ ω' + T₂ ω' + T₃ ω' | 𝒢 t 0] ω =
        P[(fun ω' ↦ T₁ ω') + T₂ | 𝒢 t 0] ω + P[T₃ | 𝒢 t 0] ω from h1,
      show P[(fun ω' ↦ T₁ ω') + T₂ | 𝒢 t 0] ω =
        P[T₁ | 𝒢 t 0] ω + P[T₂ | 𝒢 t 0] ω from h2, hB]
  have hq1 := (integrable_norm_condExp_sq (hf.𝒢_le t 0)
    (integrable_norm_sq_of_integrable_norm_pow_four hdv4)).const_mul (3 * C_df ^ 2)
  have hq2a := (integrable_norm_condExp_sq (hf.𝒢_le t 0)
    (integrable_norm_sq_of_integrable_norm_pow_four hdy4)).const_mul (2 * C_d2f ^ 2)
  have hq2b : Integrable (fun ω ↦ L_d2f ^ 2 * P[fun ω' ↦ ‖dy ω'‖ ^ 4 | 𝒢 t 0] ω) P :=
    integrable_condExp.const_mul (L_d2f ^ 2)
  have hq2 := ((hq2a.add hq2b).const_mul (Cv ^ 2)).const_mul 3
  have hq3 := (integrable_norm_condExp_sq (hf.𝒢_le t 0) hT₃2_int).const_mul 3
  have hint : ∫ ω, ‖P[du | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      3 * C_df ^ 2 * ∫ ω, ‖P[dv | 𝒢 t 0] ω‖ ^ 2 ∂P +
        3 * ∫ ω, B₂ ω ∂P + 3 * ∫ ω, ‖P[T₃ | 𝒢 t 0] ω‖ ^ 2 ∂P :=
    (integral_mono_ae (integrable_norm_condExp_sq (hf.𝒢_le t 0) hdu2_int)
      ((hq1.add hq2).add hq3) (by
        filter_upwards [hce, hT₂_ae] with ω hω h2
        rw [hω, Pi.add_apply, Pi.add_apply]
        have hB := sq_le_mul_sq_of_norm_le hop.c_df_pos.le (norm_nonneg _)
          (((B₀ ω).le_opNorm (P[dv | 𝒢 t 0] ω)).trans
            (mul_le_mul_of_nonneg_right (hB₀_bdd ω) (norm_nonneg _)))
        have h3 := norm_add_three_sq_le_three (B₀ ω (P[dv | 𝒢 t 0] ω)) (P[T₂ | 𝒢 t 0] ω)
          (P[T₃ | 𝒢 t 0] ω)
        change _ ≤ 3 * C_df ^ 2 * ‖P[dv | 𝒢 t 0] ω‖ ^ 2 + 3 * B₂ ω + 3 * ‖P[T₃ | 𝒢 t 0] ω‖ ^ 2
        nlinarith)).trans_eq <|
      (integral_add (hq1.add hq2) hq3).trans
        ((congrArg₂ (· + ·) (integral_add hq1 hq2) (integral_const_mul 3 _)).trans (by
          rw [integral_const_mul, integral_const_mul]; rfl))
  have hB₂_eq : ∫ ω, B₂ ω ∂P = Cv ^ 2 * (2 * C_d2f ^ 2 * ∫ ω, ‖P[dy | 𝒢 t 0] ω‖ ^ 2 ∂P +
      L_d2f ^ 2 * ∫ ω, ‖dy ω‖ ^ 4 ∂P) := by
    change ∫ ω, Cv ^ 2 * ((2 * C_d2f ^ 2 * ‖P[dy | 𝒢 t 0] ω‖ ^ 2) +
      (L_d2f ^ 2 * P[fun ω' ↦ ‖dy ω'‖ ^ 4 | 𝒢 t 0] ω)) ∂P = _
    rw [integral_const_mul, integral_add hq2a hq2b, integral_const_mul, integral_const_mul,
      integral_condExp (hf.𝒢_le t 0)]
  have hT₃_le : 3 * ∫ ω, ‖P[T₃ | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
      3 / 2 * L_df ^ 2 * ∫ ω, ‖dy ω‖ ^ 4 ∂P + 3 / 2 * L_df ^ 2 * ∫ ω, ‖dv ω‖ ^ 4 ∂P := by
    have h1 := integral_norm_condExp_sq_le (hf.𝒢_le t 0) hT₃2_int
    have hr := (integral_mono hT₃2_int
      ((hdy4.const_mul (L_df ^ 2 / 2)).add (hdv4.const_mul (L_df ^ 2 / 2))) hT₃_bd).trans_eq
      (integral_add (hdy4.const_mul (L_df ^ 2 / 2)) (hdv4.const_mul (L_df ^ 2 / 2)))
    rw [integral_const_mul, integral_const_mul] at hr; linarith
  rw [hB₂_eq] at hint; linarith

private theorem HasPassFiltrations.integral_norm_condExp_zeroEpsWeightGrad_sub_sq_le
    [IsFiniteMeasure P] (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ} (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P) :
    2 * ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) -
        weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2 ∂P ≤
      ∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
        ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P +
      ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
        ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P := by
  have hδ2 := fun k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 k)
  have hu0_sq := hf.zeroEps.integrable_sq_pertWeightGrad_sub hop hdN hδ2 (fun _ ↦ by simp)
  have hu0_ae : AEStronglyMeasurable (fun ω ↦
      pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) - weightGrad net (x t ω) (w t ω)) P :=
    (((hf.zeroEps.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono
      (hf.zeroEps.ℋ_le t _)).sub
      ((hf.stronglyMeasurable_weightGrad hop.contDiff_one t).mono
        (hf.𝒢_le t 0))).aestronglyMeasurable
  have htower := integral_norm_condExp_sq_le_of_le (hf.le_𝒢₀ t) (hf.𝒢_le t 0) hu0_sq
  rw [integral_norm_condExp_weightSpace_sq_eq (hf.𝒢_le t 0) hu0_ae hu0_sq] at htower
  let Cv := constCv N C_df
  let By (m : ℕ) : ℝ := if hm : m < N then
    ∫ ω, ‖P[fun ω' ↦ pertForwardPass net (x t ω') (w t ω') (δ t ω') ⟨m, Nat.lt_succ_of_lt hm⟩ -
      forwardPass net (x t ω') (w t ω') ⟨m, Nat.lt_succ_of_lt hm⟩ | 𝒢 t 0] ω‖ ^ 2 ∂P else 0
  let Fy (m : ℕ) : ℝ := if hm : m < N then
    ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) ⟨m, Nat.lt_succ_of_lt hm⟩ -
      forwardPass net (x t ω) (w t ω) ⟨m, Nat.lt_succ_of_lt hm⟩‖ ^ 4 ∂P else 0
  let Bv (m : ℕ) : ℝ := if hm : m < N then
    ∫ ω, ‖P[fun ω' ↦ pertBackwardPass net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0)
        ⟨m + 1, Nat.succ_lt_succ hm⟩ -
      backwardPass net (x t ω') (w t ω') ⟨m + 1, Nat.succ_lt_succ hm⟩ | 𝒢 t 0] ω‖ ^ 2 ∂P else 0
  let Fv (m : ℕ) : ℝ := if hm : m < N then
    ∫ ω, ‖pertBackwardPass net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) ⟨m + 1, Nat.succ_lt_succ hm⟩ -
      backwardPass net (x t ω) (w t ω) ⟨m + 1, Nat.succ_lt_succ hm⟩‖ ^ 4 ∂P else 0
  let Db (k : ℕ) : ℝ := if hk : k < N then
    ∫ ω, ‖P[fun ω' ↦ δ t ω' ⟨k, hk⟩ | 𝒢 t (⟨k, hk⟩ : Fin N).castSucc] ω‖ ^ 2 ∂P else 0
  let D4 (k : ℕ) : ℝ := if hk : k < N then ∫ ω, ‖δ t ω ⟨k, hk⟩‖ ^ 4 ∂P else 0
  have hBy0 : By 0 = 0 := by
    dsimp only [By]; split_ifs with h0
    · change ∫ ω, ‖P[fun ω' ↦ pertForwardPass net (x t ω') (w t ω') (δ t ω') 0 -
          forwardPass net (x t ω') (w t ω') 0 | 𝒢 t 0] ω‖ ^ 2 ∂P = 0
      simp
    · rfl
  have hFy0 : Fy 0 = 0 := by
    dsimp only [Fy]; split_ifs with h0
    · change ∫ ω, ‖pertForwardPass net (x t ω) (w t ω) (δ t ω) 0 -
          forwardPass net (x t ω) (w t ω) 0‖ ^ 4 ∂P = 0
      simp
    · rfl
  let S0 (m : ℕ) : ℝ := ∑ r ∈ Finset.range (m + 1), (3 * C_df ^ 2) ^ r
  let S1 (m : ℕ) : ℝ := ∑ r ∈ Finset.Icc 1 m, (3 * C_df ^ 2) ^ r
  let cBy (m : ℕ) : ℝ := 6 * Cv ^ 2 * (C_d2f ^ 2 + L_df ^ 2 * S1 m)
  have hsum_coord :
      ∑ i : Fin N, ∫ ω, ‖P[fun ω' ↦ (pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) -
          weightGrad net (x t ω') (w t ω')).ofLp i | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
        3 * C_df ^ 2 * ∑ i ∈ Finset.range N, Bv i +
        6 * Cv ^ 2 * C_d2f ^ 2 * ∑ i ∈ Finset.range N, By i +
        (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∑ i ∈ Finset.range N, Fy i +
        (3 / 2 * L_df ^ 2) * ∑ i ∈ Finset.range N, Fv i := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ ↦
      hf.zeroEpsWeightGrad_coord_condExp_le hop hdN hδ4 i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    refine h1.trans_eq ?_
    simp only [← Fin.sum_univ_eq_sum_range, Bv, By, Fy, Fv, Fin.is_lt, ↓reduceDIte]
    rfl
  have hBv_sum : 3 * C_df ^ 2 * ∑ i ∈ Finset.range N, Bv i ≤
      6 * Cv ^ 2 * L_df ^ 2 * ∑ m ∈ Finset.range N, S1 m * By m +
      (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, S1 m * Fy m +
      (3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, S1 m * Fv m := by
    have hstep : ∑ i ∈ Finset.range N, Bv i ≤
        6 * Cv ^ 2 * L_df ^ 2 * ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i + 1) N,
          (3 * C_df ^ 2) ^ (m - (i + 1)) * By m +
        (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∑ i ∈ Finset.range N,
          ∑ m ∈ Finset.Ico (i + 1) N, (3 * C_df ^ 2) ^ (m - (i + 1)) * Fy m +
        (3 / 2 * L_df ^ 2) * ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i + 1) N,
          (3 * C_df ^ 2) ^ (m - (i + 1)) * Fv m := by
      have hi : ∑ i ∈ Finset.range N, Bv i ≤ ∑ i ∈ Finset.range N,
          (6 * Cv ^ 2 * L_df ^ 2 * ∑ m ∈ Finset.Ico (i + 1) N,
              (3 * C_df ^ 2) ^ (m - (i + 1)) * By m +
            (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.Ico (i + 1) N,
              (3 * C_df ^ 2) ^ (m - (i + 1)) * Fy m +
            (3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.Ico (i + 1) N,
              (3 * C_df ^ 2) ^ (m - (i + 1)) * Fv m) :=
        Finset.sum_le_sum fun i hi ↦ by
          have hiN : i < N := Finset.mem_range.mp hi
          simpa only [Bv, By, Fy, Fv, hiN, ↓reduceDIte] using
            hf.integral_norm_condExp_zeroEpsBackwardPass_sub_sq_le hop hdN hδ4
              ⟨i + 1, Nat.succ_lt_succ hiN⟩ (by simp)
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hi
    refine (mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 3 * C_df ^ 2)).trans_eq ?_
    simp_rw [mul_add, mul_left_comm (3 * C_df ^ 2), sum_Ico_one_geom_swap N (3 * C_df ^ 2)]; rfl
  have hFv_sum : (3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, S0 m * Fv m ≤
      12 * Cv ^ 4 * L_df ^ 6 * ∑ r ∈ Finset.Ico 1 N,
        (∑ m ∈ Finset.range r, S0 m * (8 * C_df ^ 4) ^ (r - 1 - m)) * Fy r := by
    have h1 : ∑ m ∈ Finset.range N, S0 m * Fv m ≤
        8 * Cv ^ 4 * L_df ^ 4 * ∑ m ∈ Finset.range N, ∑ r ∈ Finset.Ico (m + 1) N,
          (S0 m * (8 * C_df ^ 4) ^ (r - 1 - m)) * Fy r := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmN := Finset.mem_range.mp hm
      have hS0_nn : 0 ≤ S0 m := Finset.sum_nonneg fun r _ ↦ pow_nonneg (by positivity) r
      simp only [Fv, hmN, ↓reduceDIte]
      refine (mul_le_mul_of_nonneg_left
        (hf.integral_norm_zeroEpsBackwardPass_sub_pow_four_le hop hdN hδ4
          ⟨m + 1, Nat.succ_lt_succ hmN⟩ (by simp)) hS0_nn).trans_eq ?_
      rw [mul_left_comm, Finset.mul_sum]
      refine congr_arg ((8 * Cv ^ 4 * L_df ^ 4) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      simp only [Fy, show r - (m + 1) = r - 1 - m by omega]; ring
    have hswap : ∑ m ∈ Finset.range N, ∑ r ∈ Finset.Ico (m + 1) N,
        (S0 m * (8 * C_df ^ 4) ^ (r - 1 - m)) * Fy r =
        ∑ r ∈ Finset.Ico 1 N, (∑ m ∈ Finset.range r, S0 m * (8 * C_df ^ 4) ^ (r - 1 - m)) *
          Fy r := by
      rw [sum_range_sum_Ico_succ_swap]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hsp : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_insert (by simp), Finset.range_zero, Finset.sum_empty, zero_mul,
          zero_add]
    refine (mul_le_mul_of_nonneg_left (h1.trans_eq (congr_arg _ hswap))
      (by positivity : 0 ≤ 3 / 2 * L_df ^ 2)).trans_eq ?_; ring
  have hcomb1 :
      ∑ i : Fin N, ∫ ω, ‖P[fun ω' ↦ (pertWeightGrad net (x t ω') (w t ω') (δ t ω') (fun _ ↦ 0) -
          weightGrad net (x t ω') (w t ω')).ofLp i | 𝒢 t 0] ω‖ ^ 2 ∂P ≤
        ∑ m ∈ Finset.Ico 1 N, cBy m * By m +
        ∑ m ∈ Finset.Ico 1 N,
          ((3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * S0 m +
            12 * Cv ^ 4 * L_df ^ 6 * ∑ r ∈ Finset.range m, S0 r * (8 * C_df ^ 4) ^ (m - 1 - r)) *
          Fy m := by
    have hrange_Ico : ∀ (f g : ℕ → ℝ), g 0 = 0 →
        ∑ m ∈ Finset.range N, f m * g m = ∑ m ∈ Finset.Ico 1 N, f m * g m := fun f g hg0 ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hsp : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_insert (by simp), hg0, mul_zero, zero_add]
    have hBy_eq : 6 * Cv ^ 2 * C_d2f ^ 2 * ∑ m ∈ Finset.range N, By m +
        6 * Cv ^ 2 * L_df ^ 2 * ∑ m ∈ Finset.range N, S1 m * By m =
        ∑ m ∈ Finset.Ico 1 N, cBy m * By m := by
      rw [← hrange_Ico cBy By hBy0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [cBy]; ring
    have hFy_eq : (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, Fy m +
        (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, S1 m * Fy m =
        ∑ m ∈ Finset.Ico 1 N, (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * S0 m * Fy m := by
      rw [← hrange_Ico (fun m ↦ (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * S0 m) Fy hFy0,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show S0 m = 1 + S1 m from (one_add_sum_Icc_eq_sum_range _ m).symm]; ring
    have hFv_eq : (3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, Fv m +
        (3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, S1 m * Fv m =
        (3 / 2 * L_df ^ 2) * ∑ m ∈ Finset.range N, S0 m * Fv m := by
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show S0 m = 1 + S1 m from (one_add_sum_Icc_eq_sum_range _ m).symm]; ring
    have hFy_join : ∑ m ∈ Finset.Ico 1 N, (3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * S0 m *
        Fy m + 12 * Cv ^ 4 * L_df ^ 6 * ∑ m ∈ Finset.Ico 1 N,
          (∑ r ∈ Finset.range m, S0 r * (8 * C_df ^ 4) ^ (m - 1 - r)) * Fy m =
        ∑ m ∈ Finset.Ico 1 N, ((3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * S0 m +
          12 * Cv ^ 4 * L_df ^ 6 * ∑ r ∈ Finset.range m, S0 r * (8 * C_df ^ 4) ^ (m - 1 - r)) *
          Fy m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hBy_subst : ∑ m ∈ Finset.Ico 1 N, cBy m * By m ≤
      2 * ∑ k : Fin (N - 1), (∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
          cBy (j + 1) * (4 * C_df ^ 2) ^ (j - (k : ℕ))) * Db (k : ℕ) +
      L_df ^ 2 * ∑ j ∈ Finset.Ico 1 N, (∑ m ∈ Finset.Ico (j + 1) N,
          cBy m * (4 * C_df ^ 2) ^ (m - 1 - j)) * Fy j := by
    have hcBy_nn : ∀ m, 0 ≤ cBy m := fun _ ↦ mul_nonneg (by positivity)
      (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun r _ ↦ pow_nonneg (by positivity) r)))
    have h1 : ∑ m ∈ Finset.Ico 1 N, cBy m * By m ≤ ∑ m ∈ Finset.Ico 1 N,
        cBy m * (2 * ∑ k ∈ Finset.range m, (4 * C_df ^ 2) ^ (m - 1 - k) * Db k +
          L_df ^ 2 * ∑ j ∈ Finset.range m, (4 * C_df ^ 2) ^ (m - 1 - j) * Fy j) :=
      Finset.sum_le_sum fun m hm ↦ by
        have hmN := (Finset.mem_Ico.mp hm).2
        simp only [By, hmN, ↓reduceDIte]
        exact mul_le_mul_of_nonneg_left
          (hf.integral_norm_condExp_pertForwardPass_sub_sq_le_forward hop hδ4
            ⟨m, Nat.lt_succ_of_lt hmN⟩ hmN) (hcBy_nn m)
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (cBy _) 2,
      mul_left_comm (cBy _) (L_df ^ 2), ← Finset.mul_sum] at h1
    refine h1.trans_eq ?_; congr 1
    · exact congr_arg (2 * ·) (sum_Ico_range_swap_fin N cBy (4 * C_df ^ 2) Db)
    · exact congr_arg (L_df ^ 2 * ·) (sum_Ico_range_swap_Ico N cBy (4 * C_df ^ 2) Fy hFy0)
  have hFy_subst : ∑ j ∈ Finset.Ico 1 N, constCySq N C_df C_d2f L_df L_d2f j * Fy j ≤
      8 * ∑ k : Fin (N - 1), (∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
          constCySq N C_df C_d2f L_df L_d2f (j + 1) * (8 * L_f ^ 4) ^ (j - (k : ℕ))) *
        D4 (k : ℕ) := by
    have h1 : ∑ j ∈ Finset.Ico 1 N, constCySq N C_df C_d2f L_df L_d2f j * Fy j ≤
        ∑ j ∈ Finset.Ico 1 N, constCySq N C_df C_d2f L_df L_d2f j *
          (8 * ∑ k ∈ Finset.range j, (8 * L_f ^ 4) ^ (j - 1 - k) * D4 k) :=
      Finset.sum_le_sum fun j hj ↦ by
        have hjN := (Finset.mem_Ico.mp hj).2
        simp only [Fy, hjN, ↓reduceDIte]
        exact mul_le_mul_of_nonneg_left
          (hf.integral_norm_pertForwardPass_sub_pow_four_le hop hδ4 ⟨j, Nat.lt_succ_of_lt hjN⟩ hjN)
          (constCySq_nonneg N C_df C_d2f L_df L_d2f j)
    simp_rw [mul_left_comm (constCySq _ _ _ _ _ _) 8, ← Finset.mul_sum] at h1
    exact h1.trans_eq (congr_arg (8 * ·)
      (sum_Ico_range_swap_fin N (constCySq N C_df C_d2f L_df L_d2f) (8 * L_f ^ 4) D4))
  have hCy_eq : L_df ^ 2 * ∑ j ∈ Finset.Ico 1 N, (∑ m ∈ Finset.Ico (j + 1) N,
        cBy m * (4 * C_df ^ 2) ^ (m - 1 - j)) * Fy j +
      ∑ m ∈ Finset.Ico 1 N, ((3 * Cv ^ 2 * L_d2f ^ 2 + 3 / 2 * L_df ^ 2) * S0 m +
        12 * Cv ^ 4 * L_df ^ 6 * ∑ r ∈ Finset.range m, S0 r * (8 * C_df ^ 4) ^ (m - 1 - r)) *
        Fy m =
      ∑ j ∈ Finset.Ico 1 N, constCySq N C_df C_d2f L_df L_d2f j * Fy j := by
    rw [Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [constCySq_def]; dsimp only [Cv, S0, S1, cBy]; ring
  have hDb_eq : 2 * (2 * ∑ k : Fin (N - 1), (∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
        cBy (j + 1) * (4 * C_df ^ 2) ^ (j - (k : ℕ))) * Db (k : ℕ)) =
      ∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
        ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P := by
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkN : (k : ℕ) < N := by have := k.isLt; omega
    simp only [Db, hkN, ↓reduceDIte, constCbDelta_def, cBy, Cv, S1]
    rw [show (⟨(k : ℕ), hkN⟩ : Fin N) = fwdIdx k from Fin.ext (val_fwdIdx k).symm, ← mul_assoc]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hD4_eq : 2 * (8 * ∑ k : Fin (N - 1), (∑ j ∈ Finset.Ico (k : ℕ) (N - 1),
        constCySq N C_df C_d2f L_df L_d2f (j + 1) * (8 * L_f ^ 4) ^ (j - (k : ℕ))) * D4 (k : ℕ)) =
      ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
        ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P := by
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkN : (k : ℕ) < N := by have := k.isLt; omega
    simp only [D4, hkN, ↓reduceDIte, constCbDeltaTilde_def]
    rw [show (⟨(k : ℕ), hkN⟩ : Fin N) = fwdIdx k from Fin.ext (val_fwdIdx k).symm]; ring
  linarith

/-! ### Main result: Theorem 2 (`thm-utilde-u`, `main.tex:652–779`) -/

/-- Theorem 2 (`thm-utilde-u`, `main.tex:652–779`): under Assumption 3 (`HasOperatorSmoothness`)
and causal pass filtrations (`HasPassFiltrations`), the squared conditional bias
`E[‖E_t[ũ^(t) - u^(t)]‖²]` is bounded by a nonnegative geometric-series combination of the
conditional forward perturbation biases `E[‖E^{𝒢_{i-1}}_t[δ_i^(t)]‖²]`, the fourth moments
`E[‖δ_i^(t)‖⁴]`, and the conditional backward perturbation biases
`E[‖E^{ℋ_{i+1}}_t[ε_{i+1}^(t)]‖²]`. -/
theorem HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le [IsFiniteMeasure P]
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
        weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2 ∂P ≤
      ∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
        ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P +
      ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
        ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P +
      ∑ k : Fin (N - 1), constCbEps C_df k *
        ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
          ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P := by
  have hδ2 := fun k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 k)
  let Z (ω : Ω) := pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
    weightGrad net (x t ω) (w t ω)
  let Z₁ (ω : Ω) := pertWeightGrad net (x t ω) (w t ω) (δ t ω) (ε t ω) -
    pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0)
  let Z₂ (ω : Ω) := pertWeightGrad net (x t ω) (w t ω) (δ t ω) (fun _ ↦ 0) -
    weightGrad net (x t ω) (w t ω)
  have hZ_sq := hf.integrable_sq_pertWeightGrad_sub hop hdN hδ2 hε2
  have hZ₂_sq := hf.zeroEps.integrable_sq_pertWeightGrad_sub hop hdN hδ2 (fun _ ↦ by simp)
  have hZ₁_ae : AEStronglyMeasurable Z₁ P :=
    (((hf.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono (hf.ℋ_le t _)).sub
      ((hf.zeroEps.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono
        (hf.zeroEps.ℋ_le t _))).aestronglyMeasurable
  have hZ₂_ae : AEStronglyMeasurable Z₂ P :=
    (((hf.zeroEps.stronglyMeasurable_pertWeightGrad hop.contDiff_one t).mono
      (hf.zeroEps.ℋ_le t _)).sub
      ((hf.stronglyMeasurable_weightGrad hop.contDiff_one t).mono
        (hf.𝒢_le t 0))).aestronglyMeasurable
  have hZ₁_sq : Integrable (fun ω ↦ ‖Z₁ ω‖ ^ 2) P :=
    ((hZ_sq.const_mul 2).add (hZ₂_sq.const_mul 2)).mono' (hZ₁_ae.norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply,
          show Z₁ ω = Z ω + (-Z₂ ω) by dsimp only [Z, Z₁, Z₂]; abel]
        simpa only [norm_neg] using norm_add_sq_le_two (Z ω) (-Z₂ ω))
  have hce_add : P[Z | ℱ t] =ᵐ[P] fun ω ↦ P[Z₁ | ℱ t] ω + P[Z₂ | ℱ t] ω :=
    (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ show Z ω = Z₁ ω + Z₂ ω by
      dsimp only [Z, Z₁, Z₂]; abel)).trans
      (condExp_add (integrable_of_integrable_norm_sq hZ₁_ae hZ₁_sq)
        (integrable_of_integrable_norm_sq hZ₂_ae hZ₂_sq) (ℱ t))
  have hsplit : ∫ ω, ‖P[Z | ℱ t] ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖P[Z₁ | ℱ t] ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖P[Z₂ | ℱ t] ω‖ ^ 2 ∂P := by
    have hi1 := (integrable_norm_condExp_sq (hf.ℱ_le t) hZ₁_sq).const_mul 2
    have hi2 := (integrable_norm_condExp_sq (hf.ℱ_le t) hZ₂_sq).const_mul 2
    refine (integral_mono_ae (integrable_norm_condExp_sq (hf.ℱ_le t) hZ_sq)
      (hi1.add hi2) ?_).trans_eq ?_
    · filter_upwards [hce_add] with ω hω
      rw [hω, Pi.add_apply]; exact norm_add_sq_le_two _ _
    · change ∫ ω, (2 * ‖P[Z₁ | ℱ t] ω‖ ^ 2 + 2 * ‖P[Z₂ | ℱ t] ω‖ ^ 2) ∂P = _
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have h1 := hf.integral_norm_condExp_pertWeightGrad_sub_zeroEps_sq_le hop hdN hδ2 hε2
  have h2 := hf.integral_norm_condExp_zeroEpsWeightGrad_sub_sq_le hop hdN hδ4
  linarith

/-- Tower-monotonicity corollary of Theorem 2 (`thm-utilde-u`) replacing the pre-noise filtration
`𝒢 t (fwdIdx k).castSucc` by the post-noise filtration `𝒢 t (fwdIdx k).succ`. -/
theorem HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le_succ [IsFiniteMeasure P]
    (hf : HasPassFiltrations P ℱ 𝒢 ℋ x w δ ε)
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    {t : ℕ}
    (hδ4 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ k : Fin (N - 1), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P) :
    ∫ ω, ‖P[fun ω' ↦ pertWeightGrad net (x t ω') (w t ω') (δ t ω') (ε t ω') -
        weightGrad net (x t ω') (w t ω') | ℱ t] ω‖ ^ 2 ∂P ≤
      ∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k *
        ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).succ] ω‖ ^ 2 ∂P +
      ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k *
        ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P +
      ∑ k : Fin (N - 1), constCbEps C_df k *
        ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
          ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P :=
  (hf.integral_norm_condExp_pertWeightGrad_sub_sq_le hop hdN hδ4 hε2).trans
    (add_le_add (add_le_add (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (integral_norm_condExp_sq_le_of_le
        ((𝒢 t).mono (fwdIdx k).castSucc_le_succ) (hf.𝒢_le t (fwdIdx k).succ)
        (integrable_norm_sq_of_integrable_norm_pow_four (hδ4 k)))
        (constCbDelta_nonneg N C_df C_d2f L_f L_df k)) le_rfl) le_rfl)

end PassBiasProofs

end Papers.arxiv_2602_20646
