module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.ProbAPI

/-!
# Finite Bessel Inequality, Discrete Step Lower Bound, and Regime 2 Cross-Term Bound

Helper $L^2$ finite Bessel inequality, discrete step lower bound $\Phi_r$, and the clientwise
cross-term bound for Regime 2 ($K L \eta_l > 1$) of Lemma 3 (`lemma:one_round_progress`).

## Main declarations

* `integral_inner_eq_zero_of_integral_norm_sq_eq_zero`, `finite_bessel_sq_le`: vanishing of
  inner-product expectations under zero squared norm and finite Bessel inequality in $L^2$.
* `discrete_step_lower_bound`: discrete lower bound
  `(r / (4 * K ^ 2)) * s ^ 2 ≤ h ^ 2 * ∑ j < r, (s + ∑ t < j, w t) ^ 2 + ∑ j < r, w j ^ 2`
  for `1 ≤ r ≤ K` and `K * h > 1`.
* `regime2_clientwise_cross_bound`: clientwise bound on
  `∑ k, ∑ m, ∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob` in Regime 2 ($K \ge 2$, $K L \eta_l > 1$).

## Source correspondence

* `theory.tex` (`sec:theory`): Lemma `\label{lemma:one_round_progress}` (lines 279--664),
  replacing the false `E⟪\mathcal{P}_t \bar{g}_t, \mathcal{P}_t \bar{\xi}_t⟫ = 0` step
  (`theory.tex:529-542`) in Regime 2 ($K L \eta_l > 1$).
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section BesselAndDiscrete

/-- If `X, Z` are square-integrable and `∫ ω, ‖Z ω‖ ^ 2 ∂prob = 0`, then
`∫ ω, ⟪X ω, Z ω⟫ ∂prob = 0`. -/
theorem integral_inner_eq_zero_of_integral_norm_sq_eq_zero {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {prob : Measure Ω}
    {X Z : Ω → E} (hX : MemLp X 2 prob) (hZ : MemLp Z 2 prob)
    (hZ0 : ∫ ω, ‖Z ω‖ ^ 2 ∂prob = 0) :
    ∫ ω, ⟪X ω, Z ω⟫ ∂prob = 0 := by
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) prob := hX.integrable_norm_pow (by norm_num)
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) prob := hZ.integrable_norm_pow (by norm_num)
  have hXZ : Integrable (fun ω ↦ ⟪X ω, Z ω⟫) prob := by
    have hsm : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Z ω⟫) prob :=
      (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
        (hX.aestronglyMeasurable.prodMk hZ.aestronglyMeasurable)
    exact (hX.norm.integrable_mul hZ.norm).mono' hsm (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (X ω) (Z ω))
  have hquad : ∀ t : ℝ, 0 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂prob + 2 * t * ∫ ω, ⟪X ω, Z ω⟫ ∂prob := by
    intro t
    have hnn : 0 ≤ ∫ ω, ‖X ω + t • Z ω‖ ^ 2 ∂prob := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ ‖X ω + t • Z ω‖ ^ 2) =
        fun ω ↦ ‖X ω‖ ^ 2 + (2 * t) * ⟪X ω, Z ω⟫ + (t ^ 2) * ‖Z ω‖ ^ 2 := by
      ext ω
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hi1 := integral_add (hX_sq.add (hXZ.const_mul (2 * t))) (hZ_sq.const_mul (t ^ 2))
    have hi2 := integral_add hX_sq (hXZ.const_mul (2 * t))
    dsimp only [Pi.add_apply] at hi1 hi2
    rw [hexp, hi1, hi2, integral_const_mul, integral_const_mul, hZ0, mul_zero, add_zero] at hnn
    linarith
  by_contra hne
  have hbad := hquad (- (∫ ω, ‖X ω‖ ^ 2 ∂prob + 1) / (2 * ∫ ω, ⟪X ω, Z ω⟫ ∂prob))
  have hsimp : 2 * (- (∫ ω, ‖X ω‖ ^ 2 ∂prob + 1) / (2 * ∫ ω, ⟪X ω, Z ω⟫ ∂prob)) *
      ∫ ω, ⟪X ω, Z ω⟫ ∂prob = -(∫ ω, ‖X ω‖ ^ 2 ∂prob + 1) := by
    field_simp [hne]
  linarith

private lemma integrable_inner_of_memLp {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {prob : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 prob) (hg : MemLp g 2 prob) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) prob := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫) prob :=
    (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  exact (hf.norm.integrable_mul hg.norm).mono' hsm (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f ω) (g ω))

/-- Finite Bessel inequality in $L^2$: for mutually orthogonal square-integrable vectors
`Z : ι → Ω → E` on a finset `S` and any `X` with `MemLp X 2 prob`,
`∑ m ∈ S, c m ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂prob`, where
`c m := if v m = 0 then 0 else (∫ ω, ⟪X ω, Z m ω⟫ ∂prob) / √(v m)` and
`v m := ∫ ω, ‖Z m ω‖ ^ 2 ∂prob`. -/
theorem finite_bessel_sq_le {E Ω ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {prob : Measure Ω}
    (S : Finset ι) {Z : ι → Ω → E} (hZ : ∀ m ∈ S, MemLp (Z m) 2 prob)
    (hOrth : ∀ m ∈ S, ∀ n ∈ S, m ≠ n → ∫ ω, ⟪Z m ω, Z n ω⟫ ∂prob = 0)
    {X : Ω → E} (hX : MemLp X 2 prob) :
    ∑ m ∈ S, (if ∫ ω, ‖Z m ω‖ ^ 2 ∂prob = 0 then (0 : ℝ)
        else (∫ ω, ⟪X ω, Z m ω⟫ ∂prob) / Real.sqrt (∫ ω, ‖Z m ω‖ ^ 2 ∂prob)) ^ 2 ≤
      ∫ ω, ‖X ω‖ ^ 2 ∂prob := by
  classical
  let v : ι → ℝ := fun m ↦ ∫ ω, ‖Z m ω‖ ^ 2 ∂prob
  let α : ι → ℝ := fun m ↦ if v m = 0 then 0 else (∫ ω, ⟪X ω, Z m ω⟫ ∂prob) / v m
  let R : Ω → E := fun ω ↦ X ω - ∑ m ∈ S, α m • Z m ω
  have hnn : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂prob := integral_nonneg fun _ ↦ sq_nonneg _
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) prob := hX.integrable_norm_pow (by norm_num)
  have hXZ : ∀ m ∈ S, Integrable (fun ω ↦ ⟪X ω, Z m ω⟫) prob := fun m hm ↦
    integrable_inner_of_memLp hX (hZ m hm)
  have hZZ : ∀ m ∈ S, ∀ n ∈ S, Integrable (fun ω ↦ ⟪Z m ω, Z n ω⟫) prob := fun m hm n hn ↦
    integrable_inner_of_memLp (hZ m hm) (hZ n hn)
  have hexp : (fun ω ↦ ‖R ω‖ ^ 2) = fun ω ↦
      ‖X ω‖ ^ 2 - 2 * ∑ m ∈ S, α m * ⟪X ω, Z m ω⟫ +
        ∑ m ∈ S, ∑ n ∈ S, (α m * α n) * ⟪Z m ω, Z n ω⟫ := by
    ext ω
    simp only [R]
    rw [norm_sub_sq_real]
    conv_lhs => rhs; rw [← real_inner_self_eq_norm_sq, sum_inner]
    have h1 : ⟪X ω, ∑ m ∈ S, α m • Z m ω⟫ = ∑ m ∈ S, α m * ⟪X ω, Z m ω⟫ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun m _ ↦ real_inner_smul_right _ _ _
    have h2 : ∑ m ∈ S, ⟪α m • Z m ω, ∑ n ∈ S, α n • Z n ω⟫ =
        ∑ m ∈ S, ∑ n ∈ S, (α m * α n) * ⟪Z m ω, Z n ω⟫ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h1, h2]
  have hint1 : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ∑ m ∈ S, α m * ⟪X ω, Z m ω⟫) prob :=
    hX_sq.sub ((integrable_finsetSum S fun m hm ↦ (hXZ m hm).const_mul (α m)).const_mul 2)
  have hint2 : Integrable (fun ω ↦ ∑ m ∈ S, ∑ n ∈ S, (α m * α n) * ⟪Z m ω, Z n ω⟫) prob :=
    integrable_finsetSum S fun m hm ↦ integrable_finsetSum S fun n hn ↦
      (hZZ m hm n hn).const_mul (α m * α n)
  have hi_top := integral_add hint1 hint2
  have hi_sub := integral_sub hX_sq
    ((integrable_finsetSum S fun m hm ↦ (hXZ m hm).const_mul (α m)).const_mul 2)
  rw [hexp, hi_top, hi_sub, integral_const_mul,
    integral_finsetSum S fun m hm ↦ (hXZ m hm).const_mul (α m),
    integral_finsetSum S fun m hm ↦ integrable_finsetSum S fun n hn ↦
      (hZZ m hm n hn).const_mul (α m * α n)] at hnn
  have hcross_sum :
      (∑ m ∈ S, ∫ ω, (∑ n ∈ S, (α m * α n) * ⟪Z m ω, Z n ω⟫) ∂prob) =
        ∑ m ∈ S, (α m ^ 2 * v m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum S fun n hn ↦ (hZZ m hm n hn).const_mul (α m * α n)]
    rw [Finset.sum_eq_single m (fun n hn hne ↦ by
      rw [integral_const_mul, hOrth m hm n hn hne.symm, mul_zero]) (fun h ↦ absurd hm h)]
    rw [integral_const_mul]
    simp_rw [real_inner_self_eq_norm_sq]
    simp only [v, sq]
  have hlin_sum : (∑ m ∈ S, ∫ ω, α m * ⟪X ω, Z m ω⟫ ∂prob) =
      ∑ m ∈ S, α m * ∫ ω, ⟪X ω, Z m ω⟫ ∂prob :=
    Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
  rw [hcross_sum, hlin_sum] at hnn
  have hterm : ∀ m ∈ S, α m * ∫ ω, ⟪X ω, Z m ω⟫ ∂prob =
      (if v m = 0 then (0 : ℝ) else (∫ ω, ⟪X ω, Z m ω⟫ ∂prob) / Real.sqrt (v m)) ^ 2 ∧
      α m ^ 2 * v m =
      (if v m = 0 then (0 : ℝ) else (∫ ω, ⟪X ω, Z m ω⟫ ∂prob) / Real.sqrt (v m)) ^ 2 := by
    intro m _
    by_cases hvm : v m = 0
    · simp [α, hvm]
    · have hv_pos : 0 < v m := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hvm)
      simp only [α, hvm, ↓reduceIte, div_pow, Real.sq_sqrt hv_pos.le]
      constructor <;> field_simp [hvm]
  have h1 : (∑ m ∈ S, α m * ∫ ω, ⟪X ω, Z m ω⟫ ∂prob) =
      ∑ m ∈ S, (if v m = 0 then (0 : ℝ)
        else (∫ ω, ⟪X ω, Z m ω⟫ ∂prob) / Real.sqrt (v m)) ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ (hterm m hm).1
  have h2 : (∑ m ∈ S, α m ^ 2 * v m) =
      ∑ m ∈ S, (if v m = 0 then (0 : ℝ)
        else (∫ ω, ⟪X ω, Z m ω⟫ ∂prob) / Real.sqrt (v m)) ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ (hterm m hm).2
  rw [h1, h2] at hnn
  linarith

private lemma sq_sum_range_le (w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, w i) ^ 2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, w i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_sq, Finset.sum_range_succ, Nat.cast_succ]
    have hcross : 2 * (∑ i ∈ Finset.range n, w i) * w n ≤
        (∑ i ∈ Finset.range n, w i ^ 2) + (n : ℝ) * w n ^ 2 := by
      have h1 : 2 * (∑ i ∈ Finset.range n, w i) * w n =
          ∑ i ∈ Finset.range n, 2 * w i * w n := by
        rw [Finset.mul_sum, Finset.sum_mul]
      have h2 : ∑ i ∈ Finset.range n, 2 * w i * w n ≤
          ∑ i ∈ Finset.range n, (w i ^ 2 + w n ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (w i - w n)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      linarith
    nlinarith

/-- Discrete lower bound $\Phi_r$: for `1 ≤ r ≤ K`, `0 < h`, `1 < K * h`, any `s : ℝ`, and
`w : ℕ → ℝ`,
`(r / (4 * K ^ 2)) * s ^ 2 ≤ h ^ 2 * ∑ j < r, (s + ∑ t < j, w t) ^ 2 + ∑ j < r, w j ^ 2`.
-/
theorem discrete_step_lower_bound {K r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K)
    {h : ℝ} (hh : 0 < h) (hKh : 1 < (K : ℝ) * h) (s : ℝ) (w : ℕ → ℝ) :
    (r : ℝ) / (4 * (K : ℝ) ^ 2) * s ^ 2 ≤
      h ^ 2 * ∑ j ∈ Finset.range r, (s + ∑ t ∈ Finset.range j, w t) ^ 2 +
        ∑ j ∈ Finset.range r, w j ^ 2 := by
  have hK1 : 1 ≤ K := hr1.trans hrK
  have hK1_r : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK1
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
  have hrleK : (r : ℝ) ≤ K := Nat.cast_le.2 hrK
  by_cases hh1 : 1 ≤ h
  · have h0 : s ^ 2 ≤ ∑ j ∈ Finset.range r, (s + ∑ t ∈ Finset.range j, w t) ^ 2 := by
      have hmem : 0 ∈ Finset.range r := Finset.mem_range.2 hr1
      simpa using Finset.single_le_sum (f := fun j ↦ (s + ∑ t ∈ Finset.range j, w t) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem
    have h1 : s ^ 2 ≤ h ^ 2 * ∑ j ∈ Finset.range r, (s + ∑ t ∈ Finset.range j, w t) ^ 2 := by
      have hsq : 1 ≤ h ^ 2 := by nlinarith
      nlinarith [sq_nonneg s]
    have h2 : (r : ℝ) / (4 * (K : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hw_nn : 0 ≤ ∑ j ∈ Finset.range r, w j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg s]
  · have hh_lt : h < 1 := lt_of_not_ge hh1
    have hinv_gt : 1 < 1 / h := (one_lt_div hh).2 hh_lt
    let q : ℕ := min r (Nat.floor (1 / h))
    have hfl_ge : 1 ≤ Nat.floor (1 / h) := (Nat.one_le_floor_iff (1 / h)).2 hinv_gt.le
    have hq1 : 1 ≤ q := le_min hr1 hfl_ge
    have hqr : q ≤ r := min_le_left r _
    have hqfl : q ≤ Nat.floor (1 / h) := min_le_right r _
    have hq_le_inv : (q : ℝ) ≤ 1 / h :=
      (Nat.cast_le.2 hqfl).trans (Nat.floor_le (by positivity))
    have hqh_le : (q : ℝ) * h ≤ 1 := by
      calc (q : ℝ) * h ≤ (1 / h) * h := mul_le_mul_of_nonneg_right hq_le_inv hh.le
        _ = 1 := one_div_mul_cancel hh.ne'
    have hpt : ∀ j ∈ Finset.range q, s ^ 2 ≤
        2 * (s + ∑ t ∈ Finset.range j, w t) ^ 2 +
          2 * (q : ℝ) * ∑ t ∈ Finset.range q, w t ^ 2 := by
      intro j hj
      have hjq : j < q := Finset.mem_range.1 hj
      have hj_le : (j : ℝ) ≤ q := Nat.cast_le.2 hjq.le
      let A := s + ∑ t ∈ Finset.range j, w t
      let B := ∑ t ∈ Finset.range j, w t
      have hs_eq : s = A - B := by simp [A, B]
      have h2ab : s ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
        rw [hs_eq]
        nlinarith [sq_nonneg (A + B)]
      have hB2 : B ^ 2 ≤ (j : ℝ) * ∑ t ∈ Finset.range j, w t ^ 2 := sq_sum_range_le w j
      have hsub_sum : ∑ t ∈ Finset.range j, w t ^ 2 ≤ ∑ t ∈ Finset.range q, w t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjq.le)
          fun _ _ _ ↦ sq_nonneg _
      have hB2' : B ^ 2 ≤ (q : ℝ) * ∑ t ∈ Finset.range q, w t ^ 2 :=
        hB2.trans (mul_le_mul hj_le hsub_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg q))
      linarith
    have hsum_q : (q : ℝ) * s ^ 2 ≤
        2 * ∑ j ∈ Finset.range q, (s + ∑ t ∈ Finset.range j, w t) ^ 2 +
          2 * (q : ℝ) ^ 2 * ∑ t ∈ Finset.range q, w t ^ 2 := by
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_q (by positivity : 0 ≤ h ^ 2 / 2)
    have hqh_sq_le : ((q : ℝ) * h) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ (q : ℝ) * h := mul_nonneg (Nat.cast_nonneg q) hh.le
      nlinarith
    have hsum_u_le : ∑ j ∈ Finset.range q, (s + ∑ t ∈ Finset.range j, w t) ^ 2 ≤
        ∑ j ∈ Finset.range r, (s + ∑ t ∈ Finset.range j, w t) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hqr) fun _ _ _ ↦ sq_nonneg _
    have hsum_w_le : ∑ t ∈ Finset.range q, w t ^ 2 ≤ ∑ t ∈ Finset.range r, w t ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hqr) fun _ _ _ ↦ sq_nonneg _
    have hstep1 : (q : ℝ) * h ^ 2 / 2 * s ^ 2 ≤
        h ^ 2 * ∑ j ∈ Finset.range r, (s + ∑ t ∈ Finset.range j, w t) ^ 2 +
          ∑ t ∈ Finset.range r, w t ^ 2 := by
      have hw_nn : 0 ≤ ∑ t ∈ Finset.range q, w t ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hu_nn : 0 ≤ ∑ j ∈ Finset.range q, (s + ∑ t ∈ Finset.range j, w t) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ha : h ^ 2 / 2 * (2 * ∑ j ∈ Finset.range q, (s + ∑ t ∈ Finset.range j, w t) ^ 2 +
          2 * (q : ℝ) ^ 2 * ∑ t ∈ Finset.range q, w t ^ 2) =
          h ^ 2 * ∑ j ∈ Finset.range q, (s + ∑ t ∈ Finset.range j, w t) ^ 2 +
            ((q : ℝ) * h) ^ 2 * ∑ t ∈ Finset.range q, w t ^ 2 := by ring
      rw [ha] at hmul
      nlinarith [sq_nonneg h]
    have hcoeff : (r : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (q : ℝ) * h ^ 2 / 2 := by
      by_cases hrf : r ≤ Nat.floor (1 / h)
      · have hqr_eq : q = r := min_eq_left hrf
        rw [hqr_eq]
        have hinvK : (K : ℝ)⁻¹ < h := by
          rw [← one_div]
          exact (div_lt_iff₀ hKpos).2 (by linarith)
        have hinvK_sq : ((K : ℝ) ^ 2)⁻¹ ≤ h ^ 2 := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (by positivity) hinvK.le 2
        calc (r : ℝ) / (4 * (K : ℝ) ^ 2)
            = (r : ℝ) / 4 * ((K : ℝ) ^ 2)⁻¹ := by ring
          _ ≤ (r : ℝ) / 2 * ((K : ℝ) ^ 2)⁻¹ := by gcongr; linarith
          _ ≤ (r : ℝ) / 2 * h ^ 2 := by gcongr
          _ = (r : ℝ) * h ^ 2 / 2 := by ring
      · have hfr : Nat.floor (1 / h) < r := lt_of_not_ge hrf
        have hqfl_eq : q = Nat.floor (1 / h) := min_eq_right hfr.le
        have hq_ge : 1 / (2 * h) ≤ q := by
          have hlt : 1 / h < (q : ℝ) + 1 := by
            rw [hqfl_eq]
            exact Nat.lt_floor_add_one (1 / h)
          have hq1_r : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq1
          have h2q : 1 / h ≤ 2 * (q : ℝ) := by linarith
          have hdiv := div_le_div_of_nonneg_right h2q (by norm_num : (0 : ℝ) ≤ 2)
          have hdiv_eq : 1 / h / 2 = 1 / (2 * h) := by ring
          linarith
        have hKh_div : 1 / (4 * (K : ℝ)) ≤ h / 4 := by
          have hinvK : 1 / (K : ℝ) ≤ h := (div_le_iff₀' hKpos).2 hKh.le
          have h4eq : 1 / (4 * (K : ℝ)) = (1 / (K : ℝ)) / 4 := by ring
          linarith
        calc (r : ℝ) / (4 * (K : ℝ) ^ 2)
            = ((r : ℝ) / K) * (1 / (4 * (K : ℝ))) := by ring
          _ ≤ 1 * (1 / (4 * (K : ℝ))) := by
              gcongr
              exact (div_le_one hKpos).2 hrleK
          _ = 1 / (4 * (K : ℝ)) := one_mul _
          _ ≤ h / 4 := hKh_div
          _ = (1 / (2 * h)) * h ^ 2 / 2 := by
              field_simp [hh.ne']
              ring
          _ ≤ (q : ℝ) * h ^ 2 / 2 := by gcongr
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg s)).trans hstep1

/-- Clientwise cross-term bound in Regime 2 (`2 ≤ K`, `1 < K * L * ηl`):
`∑ k, ∑ m, ∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob ≤ 3 * K * L ^ 2 * ∑ k, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob`. -/
theorem regime2_clientwise_cross_bound {r K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} (hK : 2 ≤ K) {L ηl : ℝ} (hL : 0 < L) (hηl : 0 < ηl)
    (hKLηl : 1 < (K : ℝ) * L * ηl)
    {Z δProj Δ : Fin K → Ω → EuclideanSpace ℝ (Fin r)}
    (hZ : ∀ m, MemLp (Z m) 2 prob) (hδ : ∀ k, MemLp (δProj k) 2 prob)
    (hΔ : ∀ k, MemLp (Δ k) 2 prob)
    (hZ_orth : ∀ m n, m ≠ n → ∫ ω, ⟪Z m ω, Z n ω⟫ ∂prob = 0)
    (hδ_le : ∀ k ω, ‖δProj k ω‖ ≤ L * ‖Δ k ω‖)
    (hδ_orth : ∀ k m : Fin K, k.1 ≤ m.1 → ∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob = 0)
    (hΔ_eq : ∀ k m : Fin K, m.1 < k.1 →
      ∫ ω, ⟪Δ k ω, Z m ω⟫ ∂prob = -ηl * (∫ ω, ‖Z m ω‖ ^ 2 ∂prob +
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ m.1 < j.1 ∧ j.1 < k.1),
          ∫ ω, ⟪δProj j ω, Z m ω⟫ ∂prob)) :
    ∑ k : Fin K, ∑ m : Fin K, ∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob ≤
      3 * (K : ℝ) * L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  let v : Fin K → ℝ := fun m ↦ ∫ ω, ‖Z m ω‖ ^ 2 ∂prob
  let W : Fin K → Fin K → ℝ := fun k m ↦
    if v m = 0 then 0 else (∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob) / Real.sqrt (v m)
  let M : Fin K → Fin K → ℝ := fun k m ↦
    if v m = 0 then 0 else -(∫ ω, ⟪Δ k ω, Z m ω⟫ ∂prob) / (ηl * Real.sqrt (v m))
  have hv_nn : ∀ m, 0 ≤ v m := fun m ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hW_inner : ∀ k m : Fin K,
      ∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob = Real.sqrt (v m) * W k m := by
    intro k m
    by_cases hvm : v m = 0
    · simp [W, hvm, integral_inner_eq_zero_of_integral_norm_sq_eq_zero (hδ k) (hZ m) hvm]
    · have hv_pos : 0 < v m := lt_of_le_of_ne (hv_nn m) (Ne.symm hvm)
      have hs_ne : Real.sqrt (v m) ≠ 0 := (Real.sqrt_pos.2 hv_pos).ne'
      simp only [W, hvm, ↓reduceIte]
      field_simp [hs_ne]
  have hW_zero : ∀ k m : Fin K, k.1 ≤ m.1 → W k m = 0 := by
    intro k m hkm
    by_cases hvm : v m = 0
    · simp [W, hvm]
    · simp [W, hvm, hδ_orth k m hkm]
  have hM_eq : ∀ k m : Fin K, m.1 < k.1 →
      M k m = Real.sqrt (v m) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ m.1 < j.1 ∧ j.1 < k.1), W j m := by
    intro k m hmk
    by_cases hvm : v m = 0
    · simp [M, W, hvm]
    · have hv_pos : 0 < v m := lt_of_le_of_ne (hv_nn m) (Ne.symm hvm)
      have hs_ne : Real.sqrt (v m) ≠ 0 := (Real.sqrt_pos.2 hv_pos).ne'
      simp only [M, hvm, ↓reduceIte, hΔ_eq k m hmk]
      have hsum_w : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ m.1 < j.1 ∧ j.1 < k.1),
          ∫ ω, ⟪δProj j ω, Z m ω⟫ ∂prob =
          Real.sqrt (v m) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ m.1 < j.1 ∧ j.1 < k.1), W j m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ hW_inner j m
      have hv_eq : ∫ ω, ‖Z m ω‖ ^ 2 ∂prob = Real.sqrt (v m) * Real.sqrt (v m) :=
        (Real.mul_self_sqrt hv_pos.le).symm
      rw [hsum_w, hv_eq]
      field_simp [hηl.ne', hs_ne]
  have hBessel_W : ∀ k : Fin K,
      ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1), W k m ^ 2 ≤
        L ^ 2 * ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := by
    intro k
    have hb := finite_bessel_sq_le (Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1))
      (fun m _ ↦ hZ m) (fun m _ n _ hmn ↦ hZ_orth m n hmn) (hδ k)
    have hΔ_sq : ∫ ω, ‖δProj k ω‖ ^ 2 ∂prob ≤ L ^ 2 * ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := by
      have hi1 := (hδ k).integrable_norm_pow (by norm_num)
      have hi2 := ((hΔ k).integrable_norm_pow (by norm_num)).const_mul (L ^ 2)
      rw [← integral_const_mul]
      refine integral_mono hi1 hi2 fun ω ↦ ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hδ_le k ω) 2
      simpa [mul_pow] using h1
    exact hb.trans hΔ_sq
  have hBessel_M : ∀ k : Fin K,
      ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1), (ηl * M k m) ^ 2 ≤
        ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := by
    intro k
    have hb := finite_bessel_sq_le (Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1))
      (fun m _ ↦ hZ m) (fun m _ n _ hmn ↦ hZ_orth m n hmn) (hΔ k)
    have hcongr : ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1), (ηl * M k m) ^ 2 =
        ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1),
          (if v m = 0 then (0 : ℝ) else (∫ ω, ⟪Δ k ω, Z m ω⟫ ∂prob) / Real.sqrt (v m)) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hvm : v m = 0
      · simp [M, hvm]
      · have hv_pos : 0 < v m := lt_of_le_of_ne (hv_nn m) (Ne.symm hvm)
        have hs_ne : Real.sqrt (v m) ≠ 0 := (Real.sqrt_pos.2 hv_pos).ne'
        simp only [M, hvm, ↓reduceIte]
        have h1 : ηl * (-(∫ ω, ⟪Δ k ω, Z m ω⟫ ∂prob) / (ηl * Real.sqrt (v m))) =
            -((∫ ω, ⟪Δ k ω, Z m ω⟫ ∂prob) / Real.sqrt (v m)) := by
          field_simp [hηl.ne', hs_ne]
        rw [h1, neg_sq]
    rw [hcongr]
    exact hb
  have hcol_lb : ∀ m : Fin K, m.1 < K - 1 →
      ((K - 1 - m.1 : ℕ) : ℝ) / (4 * (K : ℝ) ^ 2) * v m ≤
        (L * ηl) ^ 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), M k m ^ 2 +
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2 := by
    intro m hm
    let rLen : ℕ := K - 1 - m.1
    have hr1 : 1 ≤ rLen := by omega
    have hrK : rLen ≤ K := by omega
    let w : ℕ → ℝ := fun t ↦ if ht : m.1 + 1 + t < K then W ⟨m.1 + 1 + t, ht⟩ m else 0
    have hdisc := discrete_step_lower_bound hr1 hrK (mul_pos hL hηl) (by linarith)
      (Real.sqrt (v m)) w
    rw [Real.sq_sqrt (hv_nn m)] at hdisc
    have hbij_W : ∑ j ∈ Finset.range rLen, w j ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2 := by
      refine Finset.sum_bij (fun (j : ℕ) hj ↦ (⟨m.1 + 1 + j, by
          have := Finset.mem_range.1 hj; dsimp only [rLen] at this; omega⟩ : Fin K))
        (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩)
        (fun j1 _ j2 _ h ↦ by have := Fin.mk.inj h; omega)
        (fun k hk ↦ ⟨k.1 - m.1 - 1, Finset.mem_range.2 (by
          have := (Finset.mem_filter.1 hk).2; have := k.2; dsimp only [rLen]; omega),
          Fin.ext (by
            have := (Finset.mem_filter.1 hk).2; dsimp only; omega)⟩)
        (fun j hj ↦ by
          have hlt : m.1 + 1 + j < K := by
            have := Finset.mem_range.1 hj; dsimp only [rLen] at this; omega
          simp [w, hlt])
    have hbij_M : ∑ j ∈ Finset.range rLen, (Real.sqrt (v m) + ∑ t ∈ Finset.range j, w t) ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), M k m ^ 2 := by
      refine Finset.sum_bij (fun (j : ℕ) hj ↦ (⟨m.1 + 1 + j, by
          have := Finset.mem_range.1 hj; dsimp only [rLen] at this; omega⟩ : Fin K))
        (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩)
        (fun j1 _ j2 _ h ↦ by have := Fin.mk.inj h; omega)
        (fun k hk ↦ ⟨k.1 - m.1 - 1, Finset.mem_range.2 (by
          have := (Finset.mem_filter.1 hk).2; have := k.2; dsimp only [rLen]; omega),
          Fin.ext (by
            have := (Finset.mem_filter.1 hk).2; dsimp only; omega)⟩)
        (fun j hj ↦ ?_)
      have hlt : m.1 + 1 + j < K := by
        have := Finset.mem_range.1 hj; dsimp only [rLen] at this; omega
      have hmk : m.1 < (⟨m.1 + 1 + j, hlt⟩ : Fin K).1 := by dsimp only; omega
      rw [hM_eq ⟨m.1 + 1 + j, hlt⟩ m hmk]
      congr 2
      refine Finset.sum_bij (fun (t : ℕ) ht ↦ (⟨m.1 + 1 + t, by
          have := Finset.mem_range.1 ht; omega⟩ : Fin K))
        (fun t ht ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have := Finset.mem_range.1 ht; dsimp only; omega⟩)
        (fun t1 _ t2 _ h ↦ by have := Fin.mk.inj h; omega)
        (fun u hu ↦ ⟨u.1 - m.1 - 1, Finset.mem_range.2 (by
          have := (Finset.mem_filter.1 hu).2; dsimp only at this ⊢; omega),
          Fin.ext (by
            have := (Finset.mem_filter.1 hu).2; dsimp only at this ⊢; omega)⟩)
        (fun t ht ↦ by
          have hlt2 : m.1 + 1 + t < K := by
            have := Finset.mem_range.1 ht; omega
          simp [w, hlt2])
    rw [hbij_W, hbij_M] at hdisc
    exact hdisc
  have hyoung : ∀ k m : Fin K, m.1 < k.1 →
      Real.sqrt (v m) * W k m ≤ (1 / (8 * (K : ℝ))) * v m + 2 * (K : ℝ) * W k m ^ 2 := by
    intro k m _
    have hnn : 0 ≤ (Real.sqrt (v m) / (2 * Real.sqrt (2 * (K : ℝ))) -
        Real.sqrt (2 * (K : ℝ)) * W k m) ^ 2 := sq_nonneg _
    have hsq1 : (2 * Real.sqrt (2 * (K : ℝ))) ^ 2 = 8 * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hsq2 : (Real.sqrt (2 * (K : ℝ))) ^ 2 = 2 * (K : ℝ) := Real.sq_sqrt (by positivity)
    have h2pos : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hsplit : Real.sqrt (v m) * W k m =
        2 * (Real.sqrt (v m) / (2 * Real.sqrt (2 * (K : ℝ)))) *
          (Real.sqrt (2 * (K : ℝ)) * W k m) := by
      field_simp [h2pos.ne']
    have hsub : (Real.sqrt (v m) / (2 * Real.sqrt (2 * (K : ℝ))) -
        Real.sqrt (2 * (K : ℝ)) * W k m) ^ 2 =
        v m / (8 * (K : ℝ)) - Real.sqrt (v m) * W k m + 2 * (K : ℝ) * W k m ^ 2 := by
      rw [sub_sq, div_pow, hsq1, Real.sq_sqrt (hv_nn m), mul_pow, hsq2, ← hsplit]
    have hdiv : (1 / (8 * (K : ℝ))) * v m = v m / (8 * (K : ℝ)) := by ring
    linarith
  have hdouble_split :
      (∑ k : Fin K, ∑ m : Fin K, ∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob) =
        ∑ m : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1),
          Real.sqrt (v m) * W k m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
      (fun k : Fin K ↦ m.1 < k.1)]
    have hzero_p : ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ ¬ m.1 < k.1),
        ∫ ω, ⟪δProj k ω, Z m ω⟫ ∂prob = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact hδ_orth k m (not_lt.1 (Finset.mem_filter.1 hk).2)
    rw [hzero_p, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ hW_inner k m
  have hsum_young :
      (∑ m : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1),
        Real.sqrt (v m) * W k m) ≤
        ∑ m : Fin K, (((Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1)).card : ℝ) /
          (8 * (K : ℝ)) * v m +
          2 * (K : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), Real.sqrt (v m) * W k m
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1),
            ((1 / (8 * (K : ℝ))) * v m + 2 * (K : ℝ) * W k m ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hyoung k m (Finset.mem_filter.1 hk).2
      _ = ((Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1)).card : ℝ) / (8 * (K : ℝ)) * v m +
            2 * (K : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hcard_eq : ∀ m : Fin K,
      (Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1)).card = K - 1 - m.1 := by
    intro m
    have hbij : (Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1)).card =
        (Finset.range (K - 1 - m.1)).card := by
      refine Finset.card_bij (fun k hk ↦ k.1 - m.1 - 1)
        (fun k hk ↦ Finset.mem_range.2 (by
          have := (Finset.mem_filter.1 hk).2; have := k.2; omega))
        (fun k1 hk1 k2 hk2 h ↦ Fin.ext (by
          have h1 := (Finset.mem_filter.1 hk1).2
          have h2 := (Finset.mem_filter.1 hk2).2
          omega))
        (fun j hj ↦ ⟨⟨m.1 + 1 + j, by have := Finset.mem_range.1 hj; omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
    rw [hbij, Finset.card_range]
  have hv_bound : ∀ m : Fin K,
      ((Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1)).card : ℝ) / (8 * (K : ℝ)) * v m ≤
        ((K : ℝ) / 2) *
          ((L * ηl) ^ 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), M k m ^ 2 +
            ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2) := by
    intro m
    rw [hcard_eq m]
    by_cases hm : m.1 < K - 1
    · have h1 := hcol_lb m hm
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (K : ℝ) / 2)
      have hconst : (K : ℝ) / 2 * (((K - 1 - m.1 : ℕ) : ℝ) / (4 * (K : ℝ) ^ 2) * v m) =
          ((K - 1 - m.1 : ℕ) : ℝ) / (8 * (K : ℝ)) * v m := by
        field_simp [hKpos.ne']
        ring
      linarith
    · have h0 : K - 1 - m.1 = 0 := by omega
      rw [h0, Nat.cast_zero, zero_div, zero_mul]
      refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hswap_W :
      (∑ m : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2) ≤
        L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := by
    calc ∑ m : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2
        = ∑ m : Fin K, ∑ k : Fin K, if m.1 < k.1 then W k m ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_filter]
      _ = ∑ k : Fin K, ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1), W k m ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ k : Fin K, L ^ 2 * ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob :=
          Finset.sum_le_sum fun k _ ↦ hBessel_W k
      _ = L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := (Finset.mul_sum _ _ _).symm
  have hswap_M :
      (∑ m : Fin K, (L * ηl) ^ 2 *
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), M k m ^ 2) ≤
        L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := by
    calc ∑ m : Fin K, (L * ηl) ^ 2 *
            ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), M k m ^ 2
        = ∑ m : Fin K, ∑ k : Fin K, if m.1 < k.1 then L ^ 2 * (ηl * M k m) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ k : Fin K, L ^ 2 *
            ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ m.1 < k.1), (ηl * M k m) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ ≤ ∑ k : Fin K, L ^ 2 * ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hBessel_M k) (sq_nonneg L)
      _ = L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob := (Finset.mul_sum _ _ _).symm
  have hsum_all :
      (∑ m : Fin K, (((Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1)).card : ℝ) /
          (8 * (K : ℝ)) * v m +
          2 * (K : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2)) ≤
        ((K : ℝ) / 2) * (L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob +
          L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob) +
          2 * (K : ℝ) * (L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob) := by
    calc ∑ m : Fin K, (((Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1)).card : ℝ) /
            (8 * (K : ℝ)) * v m +
            2 * (K : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2)
        ≤ ∑ m : Fin K, (((K : ℝ) / 2) * ((L * ηl) ^ 2 *
              ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), M k m ^ 2 +
              ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2) +
            2 * (K : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ add_le_add (hv_bound m) le_rfl
      _ = ((K : ℝ) / 2) * ((∑ m : Fin K, (L * ηl) ^ 2 *
              ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), M k m ^ 2) +
            (∑ m : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2)) +
            2 * (K : ℝ) *
              (∑ m : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ m.1 < k.1), W k m ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ((K : ℝ) / 2) * (L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob +
              L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob) +
            2 * (K : ℝ) * (L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ k ω‖ ^ 2 ∂prob) := by
          gcongr
  rw [hdouble_split]
  refine (hsum_young.trans hsum_all).trans_eq ?_
  ring

end BesselAndDiscrete

end Papers.arxiv_2604_25467

end
