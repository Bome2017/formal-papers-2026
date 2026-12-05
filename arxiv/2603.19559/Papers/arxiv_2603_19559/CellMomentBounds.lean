module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2603_19559.CompandingQuantizer
public import Papers.arxiv_2603_19559.ScalarHighRate

/-!
# Companding Quantizer Weighted First-Moment and Mixed-Cell Bounds

This module formalizes the weighted first-moment bound for companding quantizers (Appendix A.3,
Lemma 3, `\label{lem:first_moment}`) and the bivariate mixed-cell rectangle bounds (Appendix A.4,
Lemma 4, `\label{lem:mixed_cell_bound}`, and Proposition 2, `\label{prop:mixed_terms}`) from
`arXiv:2603.19559v1` under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2603.19559».integral_sub_midpoint_mul_sub_repro`,
  `Papers.«arxiv-2603.19559».integral_cell_sub_cellMidpoint_mul_sub_reproPoint`: exact cell
  midpoint-reproduction cross-moment identity.
- `Papers.«arxiv-2603.19559».integral_cell_taylor_decomp`,
  `Papers.«arxiv-2603.19559».abs_integral_cell_first_moment_le`,
  `Papers.«arxiv-2603.19559».abs_sub_linear_le_of_norm_deriv_deriv_le`: single-cell Taylor
  decomposition, first-moment bound, and second-order mean-value remainder bound.
- `Papers.«arxiv-2603.19559».exists_interior_cell_first_moment_bound`,
  `Papers.«arxiv-2603.19559».abs_tail_first_moment_le`,
  `Papers.«arxiv-2603.19559».lem_first_moment_compactSupport`: interior-cell, tail, and global
  $O(1 / K^2)$ first-moment bounds (Lemma 3, `\label{lem:first_moment}`).
- `Papers.«arxiv-2603.19559».mixed_cell_four_term_decomp`,
  `Papers.«arxiv-2603.19559».abs_integral_rect_mixed_cell_le`,
  `Papers.«arxiv-2603.19559».exists_mixed_cell_rect_bound`,
  `Papers.«arxiv-2603.19559».abs_integral_rect_sq_left_mixed_le`,
  `Papers.«arxiv-2603.19559».abs_integral_rect_sq_mul_sq_le`: four-term rectangle decomposition and
  $O(\Delta_i^3 \delta_j^3)$ mixed-cell bounds (Lemma 4 and Proposition 2).
-/

@[expose] public section
namespace Papers.arxiv_2603_19559
open MeasureTheory Filter Topology Set

/-! ### Appendix A.3 Lemma 3: Weighted First-Moment Bound for Companders -/

/-- Exact cell midpoint-reproduction cross-moment identity
$\int_a^b (x - \frac{a + b}{2})(x - r)\,\mathrm{d}x = \frac{(b - a)^3}{12}$. -/
theorem integral_sub_midpoint_mul_sub_repro (a b r : ℝ) :
    (∫ x in a..b, (x - (a + b) / 2) * (x - r)) = (b - a) ^ 3 / 12 := by
  let m : ℝ := (a + b) / 2
  have h_id : (fun x : ℝ ↦ (x - m) * (x - r)) = fun x : ℝ ↦ (x - m) ^ 2 + (m - r) * (x - m) := by
    ext x; ring
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (x - m) ^ 2) volume a b :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (m - r) * (x - m)) volume a b :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
  change (∫ x in a..b, (x - m) * (x - r)) = (b - a) ^ 3 / 12
  rw [h_id, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_sub_repro_sq a b m, integral_sub_repro a b m]; dsimp [m]; ring

/-- Specialized midpoint-reproduction cross-moment identity on a companding cell:
$\int_{x_{i-1}}^{x_i} (x - m_i)(x - r_i)\,\mathrm{d}x = \Delta_i^3 / 12$. -/
theorem integral_cell_sub_cellMidpoint_mul_sub_reproPoint (lam : ℝ → ℝ) (K i : ℕ) :
    (∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
      (x - cellMidpoint lam K i) * (x - reproPoint lam K i)) =
    cellWidth lam K i ^ 3 / 12 :=
  integral_sub_midpoint_mul_sub_repro
    (cellBoundary lam K (i - 1)) (cellBoundary lam K i) (reproPoint lam K i)

/-- Single-cell Taylor decomposition of $\int_a^b q(x)(x - r)\,\mathrm{d}x$ around
$m = (a + b) / 2$ into $T_{i,0} + T_{i,1} + T_{i,2}$. -/
theorem integral_cell_taylor_decomp {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) (q0 q1 r : ℝ) :
    (∫ x in a..b, q x * (x - r)) =
      q0 * ((b - a) * ((a + b) / 2 - r)) + q1 * ((b - a) ^ 3 / 12) +
      ∫ x in a..b, (q x - q0 - q1 * (x - (a + b) / 2)) * (x - r) := by
  let m : ℝ := (a + b) / 2
  have hq_u : ContinuousOn q (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have h_id_sub : ContinuousOn (fun x : ℝ ↦ x - r) (Set.uIcc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have h_id_m : ContinuousOn (fun x : ℝ ↦ x - m) (Set.uIcc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have hint0 : IntervalIntegrable (fun x : ℝ ↦ q0 * (x - r)) volume a b :=
    (continuousOn_const.mul h_id_sub).intervalIntegrable
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ q1 * ((x - m) * (x - r))) volume a b :=
    (continuousOn_const.mul (h_id_m.mul h_id_sub)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (q x - q0 - q1 * (x - m)) * (x - r)) volume a b :=
    (((hq_u.sub continuousOn_const).sub (continuousOn_const.mul h_id_m)).mul
      h_id_sub).intervalIntegrable
  have h_split : (fun x : ℝ ↦ q x * (x - r)) =
      fun x : ℝ ↦ (q0 * (x - r) + q1 * ((x - m) * (x - r))) +
        (q x - q0 - q1 * (x - m)) * (x - r) := by ext x; ring
  change (∫ x in a..b, q x * (x - r)) = q0 * ((b - a) * (m - r)) + q1 * ((b - a) ^ 3 / 12) +
    ∫ x in a..b, (q x - q0 - q1 * (x - m)) * (x - r)
  rw [h_split, intervalIntegral.integral_add (hint0.add hint1) hint2,
    intervalIntegral.integral_add hint0 hint1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sub_repro a b r,
    integral_sub_midpoint_mul_sub_repro a b r]

private theorem abs_sub_le_of_mem_Icc {a b x r : ℝ}
    (hx : x ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b) : |x - r| ≤ b - a := by
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hr.1, hr.2]

private theorem abs_intervalIntegral_le_of_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x ↦ |f x|) volume a b) (hC : ∀ x ∈ Set.Icc a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * (b - a) :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hf (intervalIntegrable_const (c := C)) hC).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))

/-- Single-cell weighted first-moment bound: if $r \in [a, b]$ and the second-order Taylor
remainder around $m = (a + b) / 2$ satisfies $|q(x) - q(m) - q_1(x - m)| \le B_2 (x - m)^2$ on
$[a, b]$, then $|\int_a^b q(x)(x - r)\,\mathrm{d}x| \le
|q(m)|(b - a)|m - r| + |q_1| \frac{(b - a)^3}{12} + B_2 \frac{(b - a)^4}{12}$. -/
theorem abs_integral_cell_first_moment_le {q : ℝ → ℝ} {a b q1 B2 r : ℝ}
    (hab : a ≤ b) (hr : r ∈ Set.Icc a b) (hB2 : 0 ≤ B2) (hq : ContinuousOn q (Set.Icc a b))
    (hrem : ∀ x ∈ Set.Icc a b,
      |q x - q ((a + b) / 2) - q1 * (x - (a + b) / 2)| ≤ B2 * (x - (a + b) / 2) ^ 2) :
    |∫ x in a..b, q x * (x - r)| ≤
      |q ((a + b) / 2)| * (b - a) * |(a + b) / 2 - r| +
      |q1| * ((b - a) ^ 3 / 12) + B2 * ((b - a) ^ 4 / 12) := by
  let m : ℝ := (a + b) / 2; have hba : 0 ≤ b - a := sub_nonneg.2 hab
  rw [integral_cell_taylor_decomp hab hq (q m) q1 r]
  have h0 : |q m * ((b - a) * (m - r))| = |q m| * (b - a) * |m - r| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hba, mul_assoc]
  have h1 : |q1 * ((b - a) ^ 3 / 12)| = |q1| * ((b - a) ^ 3 / 12) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hba 3) (by norm_num))]
  have hq_u : ContinuousOn q (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have h_id_sub : ContinuousOn (fun x : ℝ ↦ x - r) (Set.uIcc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have h_id_m : ContinuousOn (fun x : ℝ ↦ x - m) (Set.uIcc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have h_rem_int :
      IntervalIntegrable (fun x : ℝ ↦ |(q x - q m - q1 * (x - m)) * (x - r)|) volume a b :=
    ((((hq_u.sub continuousOn_const).sub (continuousOn_const.mul h_id_m)).mul
      h_id_sub).abs).intervalIntegrable
  have h_dom_int : IntervalIntegrable (fun x : ℝ ↦ (B2 * (b - a)) * (x - m) ^ 2) volume a b :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable a b
  have h2 : |∫ x in a..b, (q x - q m - q1 * (x - m)) * (x - r)| ≤ B2 * ((b - a) ^ 4 / 12) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab h_rem_int h_dom_int fun x hx ↦ ?_).trans_eq ?_)
    · rw [abs_mul]
      exact (mul_le_mul (hrem x hx) (abs_sub_le_of_mem_Icc hx hr) (abs_nonneg _)
        (mul_nonneg hB2 (sq_nonneg _))).trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul, integral_sub_repro_sq a b m]; dsimp [m]; ring
  have h_tri1 := abs_add_le (q m * ((b - a) * (m - r)) + q1 * ((b - a) ^ 3 / 12))
    (∫ x in a..b, (q x - q m - q1 * (x - m)) * (x - r))
  have h_tri2 := abs_add_le (q m * ((b - a) * (m - r))) (q1 * ((b - a) ^ 3 / 12))
  dsimp [m] at h0 h2 h_tri1 h_tri2; linarith

/-- Second-order mean-value remainder bound on an interval: if $q$ and $q'$ are differentiable at
every point of $[a, b]$ with $\|q''(x)\| \le B_2$ on $[a, b]$, then for any $m, x \in [a, b]$,
$|q(x) - q(m) - q'(m)(x - m)| \le B_2 (x - m)^2$. -/
theorem abs_sub_linear_le_of_norm_deriv_deriv_le {q : ℝ → ℝ} {a b B2 : ℝ} (hB2 : 0 ≤ B2)
    (hd1 : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ q x)
    (hd2 : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv q) x)
    (hbound : ∀ x ∈ Set.Icc a b, ‖deriv (deriv q) x‖ ≤ B2)
    {m x : ℝ} (hm : m ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    |q x - q m - deriv q m * (x - m)| ≤ B2 * (x - m) ^ 2 := by
  let J : Set ℝ := Set.uIcc m x; have hJ_sub : J ⊆ Set.Icc a b := Set.uIcc_subset_Icc hm hx
  let f : ℝ → ℝ := fun t ↦ q t - deriv q m * (t - m)
  have hf_hasDeriv : ∀ t ∈ J, HasDerivAt f (deriv q t - deriv q m) t := by
    intro t ht
    have hq_t : HasDerivAt (fun u : ℝ ↦ q u) (deriv q t) t := (hd1 t (hJ_sub ht)).hasDerivAt
    have hlin_t : HasDerivAt (fun u : ℝ ↦ deriv q m * (u - m)) (deriv q m * 1) t :=
      ((hasDerivAt_id t).sub_const m).const_mul (deriv q m)
    have hsub := hq_t.sub hlin_t; rw [mul_one] at hsub; exact hsub
  have hf_diff : ∀ t ∈ J, DifferentiableAt ℝ f t := fun t ht ↦ (hf_hasDeriv t ht).differentiableAt
  have hf_deriv_bound : ∀ t ∈ J, ‖deriv f t‖ ≤ B2 * ‖x - m‖ := by
    intro t ht; rw [(hf_hasDeriv t ht).deriv]
    have h_step := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ hd2 u hu) hbound (convex_Icc a b) hm (hJ_sub ht)
    have h_tm : ‖t - m‖ ≤ ‖x - m‖ := by
      simp only [Real.norm_eq_abs]; rcases ht with ⟨ht1, ht2⟩
      rcases le_total m x with hmx | hxm
      · rw [min_eq_left hmx] at ht1; rw [max_eq_right hmx] at ht2
        rw [abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg (sub_nonneg.2 hmx)]; linarith
      · rw [min_eq_right hxm] at ht1; rw [max_eq_left hxm] at ht2
        rw [abs_of_nonpos (sub_nonpos.2 ht2), abs_of_nonpos (sub_nonpos.2 hxm)]; linarith
    exact h_step.trans (mul_le_mul_of_nonneg_left h_tm hB2)
  have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le
    hf_diff hf_deriv_bound (convex_uIcc m x) Set.left_mem_uIcc Set.right_mem_uIcc
  have h_eq : f x - f m = q x - q m - deriv q m * (x - m) := by dsimp [f]; ring
  have h_rhs : B2 * ‖x - m‖ * ‖x - m‖ = B2 * (x - m) ^ 2 := by
    rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]
  rw [h_eq, Real.norm_eq_abs, h_rhs] at h_mvt; exact h_mvt

private theorem sum_Icc_sub {f : ℕ → ℝ} {i0 : ℕ} :
    ∀ {i1 : ℕ}, i0 ≤ i1 → (∑ i ∈ Finset.Icc i0 i1, (f i - f (i - 1))) = f i1 - f (i0 - 1) := by
  intro i1 hi; induction i1, hi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), ih, Nat.add_sub_cancel]; ring

/-- Step 1 of Appendix A.3 Lemma 3 (`\label{lem:first_moment}`): for any point density $\lambda$,
twice continuously differentiable $q : \mathbb{R} \to \mathbb{R}$, and $M > 0$, there exist
$C_{\mathrm{cell}} > 0$, $C_{\mathrm{sum}} > 0$, and $K_M \ge 2$ such that for all $K \ge K_M$:
1. every interior cell $I_i$ ($1 < i < K$) intersecting $[-M, M]$ satisfies
   $|\int_{x_{i-1}}^{x_i} q(x)(x - r_i)\,\mathrm{d}x| \le C_{\mathrm{cell}} \Delta_i^3$ and
   $|\int_{x_{i-1}}^{x_i} q(x)(x - r_i)\,\mathrm{d}x| \le (C_{\mathrm{sum}} / K^2) \Delta_i$, and
2. for any contiguous range $1 < i_0 \le i_1 < K$ of cells intersecting $[-M, M]$,
   $|\sum_{i=i_0}^{i_1} \int_{x_{i-1}}^{x_i} q(x)(x - r_i)\,\mathrm{d}x| \le
   C_{\mathrm{sum}}(2M + 2) / K^2$. -/
theorem exists_interior_cell_first_moment_bound {lam q : ℝ → ℝ} (hlam : IsPointDensity lam)
    (hq : ContDiff ℝ 2 q) {M : ℝ} (hM : 0 < M) :
    ∃ (C_cell C_sum : ℝ) (K_M : ℕ), 0 < C_cell ∧ 0 < C_sum ∧ 2 ≤ K_M ∧
      ∀ K ≥ K_M,
        (∀ i, 1 < i → i < K → (quantCell lam K i ∩ Set.Icc (-M) M).Nonempty →
          |∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
            q x * (x - reproPoint lam K i)| ≤ C_cell * cellWidth lam K i ^ 3 ∧
          |∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
            q x * (x - reproPoint lam K i)| ≤ (C_sum / (K : ℝ) ^ 2) * cellWidth lam K i) ∧
        (∀ i0 i1, 1 < i0 → i0 ≤ i1 → i1 < K →
          (∀ i ∈ Finset.Icc i0 i1, (quantCell lam K i ∩ Set.Icc (-M) M).Nonempty) →
          |∑ i ∈ Finset.Icc i0 i1,
            ∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
              q x * (x - reproPoint lam K i)| ≤
            (C_sum * (2 * M + 2)) / (K : ℝ) ^ 2) := by
  let I_big : Set ℝ := Set.Icc (-M - 1) (M + 1)
  have hI_ne : I_big.Nonempty := ⟨0, by linarith, by linarith⟩
  have hq_cont : Continuous q := hq.continuous
  have hq_diff : Differentiable ℝ q := hq.differentiable (by decide)
  have hq1 : ContDiff ℝ 1 (deriv q) := hq.deriv'
  have hq1_cont : Continuous (deriv q) := hq1.continuous
  have hq1_diff : Differentiable ℝ (deriv q) := hq1.differentiable one_ne_zero
  have hq2_cont : Continuous (deriv (deriv q)) := hq1.continuous_deriv le_rfl
  obtain ⟨x_min, _, hx_min⟩ := isCompact_Icc.exists_isMinOn hI_ne hlam.continuous.continuousOn
  obtain ⟨x0, _, hx0⟩ := isCompact_Icc.exists_isMaxOn hI_ne hq_cont.abs.continuousOn
  obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn hI_ne hq1_cont.abs.continuousOn
  obtain ⟨x2, _, hx2⟩ := isCompact_Icc.exists_isMaxOn hI_ne hq2_cont.norm.continuousOn
  set lam_min : ℝ := lam x_min; have hlam_min_pos : 0 < lam_min := hlam.pos x_min
  let B0 : ℝ := |q x0| + 1; let B1 : ℝ := |deriv q x1| + 1; let B2 : ℝ := ‖deriv (deriv q) x2‖ + 1
  have hB0_pos : 0 < B0 := by positivity
  have hB1_pos : 0 < B1 := by positivity
  have hB2_pos : 0 < B2 := by positivity
  have hB0_le : ∀ x ∈ I_big, |q x| ≤ B0 :=
    fun x hx ↦ (hx0 hx).trans (le_add_of_nonneg_right zero_le_one)
  have hB1_le : ∀ x ∈ I_big, |deriv q x| ≤ B1 :=
    fun x hx ↦ (hx1 hx).trans (le_add_of_nonneg_right zero_le_one)
  have hB2_le : ∀ x ∈ I_big, ‖deriv (deriv q) x‖ ≤ B2 :=
    fun x hx ↦ (hx2 hx).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C_M, K_M, hCM_pos, hKM_ge, h_cell_bounds⟩ :=
    exists_reproPoint_sub_cellMidpoint_bound hlam hM
  let C_cell : ℝ := B0 * C_M + B1 / 12 + B2 * (2 * M + 2) / 12
  have hC_cell_pos : 0 < C_cell := by positivity
  let C_sum : ℝ := C_cell / lam_min ^ 2; have hC_sum_pos : 0 < C_sum := by positivity
  refine ⟨C_cell, C_sum, K_M, hC_cell_pos, hC_sum_pos, hKM_ge, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) (le_trans hKM_ge hK))
  obtain ⟨_, h_int_cell⟩ := h_cell_bounds K hK
  have h_single : ∀ i, 1 < i → i < K → (quantCell lam K i ∩ Set.Icc (-M) M).Nonempty →
      |∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
        q x * (x - reproPoint lam K i)| ≤ C_cell * cellWidth lam K i ^ 3 ∧
      |∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
        q x * (x - reproPoint lam K i)| ≤ (C_sum / (K : ℝ) ^ 2) * cellWidth lam K i := by
    intro i hi1 hiK hne; obtain ⟨hsub_I, hrm_bd, _, _⟩ := h_int_cell i hi1 hiK hne
    set a := cellBoundary lam K (i - 1); set b := cellBoundary lam K i
    set r := reproPoint lam K i; set m := cellMidpoint lam K i; set Δ := cellWidth lam K i
    have hab : a ≤ b := (cellBoundary_lt_cellBoundary hlam hi1 hiK).le
    have hΔ_pos : 0 < Δ := cellWidth_pos hlam hi1 hiK
    have hr_mem : r ∈ Set.Icc a b :=
      ⟨(reproPoint_mem_quantCell hlam hi1 hiK).1, (reproPoint_mem_quantCell hlam hi1 hiK).2.le⟩
    have hm_mem : m ∈ Set.Icc a b := by change (a + b) / 2 ∈ Set.Icc a b; constructor <;> linarith
    have hrem : ∀ x ∈ Set.Icc a b, |q x - q m - deriv q m * (x - m)| ≤ B2 * (x - m) ^ 2 :=
      fun x hx ↦ abs_sub_linear_le_of_norm_deriv_deriv_le hB2_pos.le
        (fun y _ ↦ hq_diff y) (fun y _ ↦ hq1_diff y)
        (fun y hy ↦ hB2_le y (hsub_I hy)) hm_mem hx
    have h_bd1 := abs_integral_cell_first_moment_le hab hr_mem hB2_pos.le hq_cont.continuousOn hrem
    have ha_big : a ∈ I_big := hsub_I ⟨le_rfl, hab⟩; have hb_big : b ∈ I_big := hsub_I ⟨hab, le_rfl⟩
    have hΔ_le_len : Δ ≤ 2 * M + 2 := by change b - a ≤ 2 * M + 2; linarith [ha_big.1, hb_big.2]
    have h_qm : |q m| ≤ B0 := hB0_le m (hsub_I hm_mem)
    have h_q1m : |deriv q m| ≤ B1 := hB1_le m (hsub_I hm_mem)
    have h_mr : |m - r| ≤ C_M * Δ ^ 2 := by rw [abs_sub_comm]; exact hrm_bd
    have h_term0 : |q m| * Δ * |m - r| ≤ (B0 * C_M) * Δ ^ 3 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right h_qm hΔ_pos.le) h_mr
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h_term1 : |deriv q m| * (Δ ^ 3 / 12) ≤ (B1 / 12) * Δ ^ 3 :=
      (mul_le_mul_of_nonneg_right h_q1m (by positivity)).trans_eq (by ring)
    have h_term2 : B2 * (Δ ^ 4 / 12) ≤ (B2 * (2 * M + 2) / 12) * Δ ^ 3 := by
      rw [show Δ ^ 4 = Δ * Δ ^ 3 by ring]
      have h1 := mul_le_mul_of_nonneg_right hΔ_le_len (pow_nonneg hΔ_pos.le 3); nlinarith
    have h_cell_cube : |∫ x in a..b, q x * (x - r)| ≤ C_cell * Δ ^ 3 := by
      dsimp [C_cell]
      change |∫ x in a..b, q x * (x - r)| ≤
        |q m| * Δ * |m - r| + |deriv q m| * (Δ ^ 3 / 12) + B2 * (Δ ^ 4 / 12) at h_bd1
      linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_cellWidth_eq hlam hi1 hiK
    have hξ_big : ξ ∈ I_big := hsub_I ⟨hξ_mem.1, hξ_mem.2.le⟩
    have hΔ_le_inv : Δ ≤ 1 / ((K : ℝ) * lam_min) := by
      rw [show Δ = cellWidth lam K i from rfl, hξ_eq]
      exact one_div_le_one_div_of_le (mul_pos hK_pos hlam_min_pos)
        (mul_le_mul_of_nonneg_left (hx_min hξ_big) hK_pos.le)
    have hΔ2_le : Δ ^ 2 ≤ 1 / ((K : ℝ) ^ 2 * lam_min ^ 2) :=
      (pow_le_pow_left₀ hΔ_pos.le hΔ_le_inv 2).trans_eq (by ring)
    have h_cell_K2 : |∫ x in a..b, q x * (x - r)| ≤ (C_sum / (K : ℝ) ^ 2) * Δ :=
      (h_cell_cube.trans_eq (by ring : C_cell * Δ ^ 3 = C_cell * (Δ ^ 2 * Δ))).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ2_le hΔ_pos.le)
          hC_cell_pos.le).trans_eq (by dsimp [C_sum]; ring))
    exact ⟨h_cell_cube, h_cell_K2⟩
  refine ⟨h_single, fun i0 i1 hi01 hi0_le_i1 hi1K h_all_ne ↦ ?_⟩
  have h_term : ∀ i ∈ Finset.Icc i0 i1,
      |∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i, q x * (x - reproPoint lam K i)| ≤
        (C_sum / (K : ℝ) ^ 2) * cellWidth lam K i := fun i hi ↦
    (h_single i (lt_of_lt_of_le hi01 (Finset.mem_Icc.1 hi).1)
      (lt_of_le_of_lt (Finset.mem_Icc.1 hi).2 hi1K) (h_all_ne i hi)).2
  have h_sum_le :
      |∑ i ∈ Finset.Icc i0 i1,
        ∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
          q x * (x - reproPoint lam K i)| ≤
        (C_sum / (K : ℝ) ^ 2) * (cellBoundary lam K i1 - cellBoundary lam K (i0 - 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_term).trans_eq ?_)
    rw [← Finset.mul_sum]
    exact congrArg ((C_sum / (K : ℝ) ^ 2) * ·) (sum_Icc_sub hi0_le_i1)
  have hi0_big := (h_int_cell i0 hi01 (lt_of_le_of_lt hi0_le_i1 hi1K)
    (h_all_ne i0 (Finset.mem_Icc.2 ⟨le_rfl, hi0_le_i1⟩))).1
    ⟨le_rfl, (cellBoundary_lt_cellBoundary hlam hi01 (lt_of_le_of_lt hi0_le_i1 hi1K)).le⟩
  have hi1_big := (h_int_cell i1 (lt_of_lt_of_le hi01 hi0_le_i1) hi1K
    (h_all_ne i1 (Finset.mem_Icc.2 ⟨hi0_le_i1, le_rfl⟩))).1
    ⟨(cellBoundary_lt_cellBoundary hlam (lt_of_lt_of_le hi01 hi0_le_i1) hi1K).le, le_rfl⟩
  have h_span : cellBoundary lam K i1 - cellBoundary lam K (i0 - 1) ≤ 2 * M + 2 := by
    linarith [hi0_big.1, hi1_big.2]
  exact h_sum_le.trans ((mul_le_mul_of_nonneg_left h_span (by positivity)).trans_eq (by ring))

/-- Step 2 of Appendix A.3 Lemma 3 (`\label{lem:first_moment}`): under
`HasRegularCompandingTail`, the tail first-moment integral over any measurable set $A$ satisfies
$|\int_A q(x)(x - Q_{K,\lambda}(x))\,\mathrm{d}x| \le
\frac{1}{2 c K} \int_A \frac{|q(x)|}{\lambda(x)}\,\mathrm{d}x$ for all $K \ge 2$. -/
theorem abs_tail_first_moment_le {lam q : ℝ → ℝ} (hlam : IsPointDensity lam)
    (htail : HasRegularCompandingTail lam) (hq_meas : Measurable q)
    {A : Set ℝ} (hq_int : IntegrableOn (fun x ↦ |q x| / lam x) A) :
    ∃ c > 0, ∀ K ≥ 2,
      |∫ x in A, q x * (x - compandingQuantizer lam K x)| ≤
        (1 / (2 * c * (K : ℝ))) * ∫ x in A, |q x| / lam x := by
  obtain ⟨c, hc_pos, h_err⟩ := abs_sub_compandingQuantizer_le hlam htail
  refine ⟨c, hc_pos, fun K hK ↦ ?_⟩
  have h_pt : ∀ x : ℝ,
      ‖q x * (x - compandingQuantizer lam K x)‖ ≤ (1 / (2 * c * (K : ℝ))) * (|q x| / lam x) := by
    intro x; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (h_err K hK x) (abs_nonneg (q x))).trans_eq (by ring)
  have h_meas_prod : Measurable (fun x ↦ q x * (x - compandingQuantizer lam K x)) :=
    hq_meas.mul (measurable_id.sub (measurable_compandingQuantizer hlam K))
  have h_int_prod : IntegrableOn (fun x ↦ q x * (x - compandingQuantizer lam K x)) A :=
    (hq_int.const_mul (1 / (2 * c * (K : ℝ)))).mono'
      h_meas_prod.aestronglyMeasurable (Eventually.of_forall h_pt)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono h_int_prod.norm (hq_int.const_mul _) h_pt).trans_eq (integral_const_mul _ _))

private theorem cellBoundary_le_cellBoundary {lam : ℝ → ℝ} (hlam : IsPointDensity lam)
    {K u v : ℕ} (hu0 : 0 < u) (hvK : v < K) (huv : u ≤ v) :
    cellBoundary lam K u ≤ cellBoundary lam K v := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_trans hu0 (lt_of_le_of_lt huv hvK))
  rw [← (strictMono_compressorCDF hlam).le_iff_le,
    compressorCDF_cellBoundary hlam hu0 (lt_of_le_of_lt huv hvK),
    compressorCDF_cellBoundary hlam (lt_of_lt_of_le hu0 huv) hvK, div_le_div_iff_of_pos_right hK]
  exact Nat.cast_le.2 huv

/-- Appendix A.3 Lemma 3 (`\label{lem:first_moment}`) for compactly supported $C^2$ weights: if
$q : \mathbb{R} \to \mathbb{R}$ is twice continuously differentiable and vanishes outside
$[-M, M]$ ($M > 0$), then there exist $C > 0$ and $K_0 \ge 2$ such that for all $K \ge K_0$,
$|\int_{\mathbb{R}} q(x)(x - Q_{K,\lambda}(x))\,\mathrm{d}x| \le C / K^2$. -/
theorem lem_first_moment_compactSupport {lam q : ℝ → ℝ} (hlam : IsPointDensity lam)
    (hq : ContDiff ℝ 2 q) {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ x, x ∉ Set.Icc (-M) M → q x = 0) :
    ∃ (C : ℝ) (K_0 : ℕ), 0 < C ∧ 2 ≤ K_0 ∧ ∀ K ≥ K_0,
      |∫ x : ℝ, q x * (x - compandingQuantizer lam K x)| ≤ C / (K : ℝ) ^ 2 := by
  obtain ⟨_, K_M1, _, hKM1_ge, h_cell_bounds⟩ := exists_reproPoint_sub_cellMidpoint_bound hlam hM
  obtain ⟨_, C_sum, K_M2, _, hC_sum_pos, hKM2_ge, h_first_mom⟩ :=
    exists_interior_cell_first_moment_bound hlam hq hM
  let C : ℝ := C_sum * (2 * M + 2); have hC_pos : 0 < C := by positivity
  let K_0 : ℕ := max K_M1 K_M2; have hK0_ge : 2 ≤ K_0 := le_trans hKM1_ge (le_max_left _ _)
  refine ⟨C, K_0, hC_pos, hK0_ge, fun K hK ↦ ?_⟩
  have hK1 : K_M1 ≤ K := le_trans (le_max_left _ _) hK
  have hK2 : K_M2 ≤ K := le_trans (le_max_right _ _) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) (le_trans hK0_ge hK))
  obtain ⟨h_cov, _⟩ := h_cell_bounds K hK1
  obtain ⟨i0, ⟨hi01, hi0K⟩, hi0_mem⟩ := h_cov (-M) ⟨le_rfl, by linarith⟩
  obtain ⟨i1, ⟨hi11, hi1K⟩, hi1_mem⟩ := h_cov M ⟨by linarith, le_rfl⟩
  have hi0_le_i1 : i0 ≤ i1 := by
    have hcdf := strictMono_compressorCDF hlam
      (hi0_mem.1.trans_lt ((by linarith : -M < M).trans hi1_mem.2))
    rw [compressorCDF_cellBoundary hlam (Nat.sub_pos_of_lt hi01)
      (lt_trans (Nat.sub_lt (zero_lt_one.trans hi01) zero_lt_one) hi0K),
      compressorCDF_cellBoundary hlam (zero_lt_one.trans hi11) hi1K,
      div_lt_div_iff_of_pos_right hK_pos] at hcdf
    have : i0 - 1 < i1 := Nat.cast_lt.1 hcdf; omega
  set a0 : ℝ := cellBoundary lam K (i0 - 1); set b1 : ℝ := cellBoundary lam K i1
  have ha0_le_M : a0 ≤ -M := hi0_mem.1; have hM_le_b1 : M ≤ b1 := hi1_mem.2.le
  let F : ℝ → ℝ := fun x ↦ q x * (x - compandingQuantizer lam K x)
  have hF_ind : F = (Set.Icc a0 b1).indicator F := by
    ext x; by_cases hx : x ∈ Set.Icc a0 b1
    · exact (Set.indicator_of_mem hx F).symm
    · rw [Set.indicator_of_notMem hx]
      have hxM : x ∉ Set.Icc (-M) M := fun h ↦ hx ⟨ha0_le_M.trans h.1, h.2.trans hM_le_b1⟩
      change q x * (x - compandingQuantizer lam K x) = 0; rw [hsupp x hxM, zero_mul]
  have h_int_eq_Icc : (∫ x : ℝ, F x) = ∫ x in Set.Icc a0 b1, F x := by
    nth_rw 1 [hF_ind]; exact integral_indicator measurableSet_Icc
  have hF_int_on : ∀ u v : ℝ, IntegrableOn F (Set.Icc u v) := by
    intro u v
    obtain ⟨S, _, hS⟩ := exists_finset_range_compandingQuantizer_subset hlam (by omega : 1 ≤ K)
    have hS_ne : S.Nonempty := ⟨compandingQuantizer lam K 0, hS ⟨0, rfl⟩⟩
    let C_S : ℝ := S.sup' hS_ne fun s ↦ |s|
    have hQ_bd : ∀ x, |compandingQuantizer lam K x| ≤ C_S :=
      fun x ↦ Finset.le_sup' (fun s ↦ |s|) (hS ⟨x, rfl⟩)
    have h_dom : Continuous (fun x : ℝ ↦ |q x| * (|x| + C_S)) := by fun_prop
    have h_meas : Measurable F :=
      hq.continuous.measurable.mul (measurable_id.sub (measurable_compandingQuantizer hlam K))
    refine h_dom.integrableOn_Icc.mono' h_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    change ‖q x * (x - compandingQuantizer lam K x)‖ ≤ |q x| * (|x| + C_S)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub x (compandingQuantizer lam K x)).trans (add_le_add_right (hQ_bd x) |x|))
      (abs_nonneg _)
  have h_sum_split : ∀ {k : ℕ}, i0 ≤ k → k ≤ i1 →
      (∫ x in Set.Icc a0 (cellBoundary lam K k), F x) =
        ∑ i ∈ Finset.Icc i0 k, ∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
          q x * (x - reproPoint lam K i) := by
    intro k hk0 hk1
    have h_cell_eq : ∀ i, 1 < i → i < K →
        (∫ x in Set.Icc (cellBoundary lam K (i - 1)) (cellBoundary lam K i), F x) =
          ∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
            q x * (x - reproPoint lam K i) := by
      intro i hi1' hiK'
      have hab_i : cellBoundary lam K (i - 1) ≤ cellBoundary lam K i :=
        (cellBoundary_lt_cellBoundary hlam hi1' hiK').le
      rw [integral_Icc_eq_integral_Ico, intervalIntegral.integral_of_le hab_i,
        ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico]
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      change q x * (x - compandingQuantizer lam K x) = q x * (x - reproPoint lam K i)
      rw [compandingQuantizer_eq_reproPoint hlam hi1' hiK' hx]
    induction k, hk0 using Nat.le_induction with
    | base => rw [Finset.Icc_self, Finset.sum_singleton]; exact h_cell_eq i0 hi01 hi0K
    | succ m hm ih =>
      have h_b_le1 : a0 ≤ cellBoundary lam K m :=
        cellBoundary_le_cellBoundary hlam (by omega) (by omega) (by omega)
      have h_b_le2 : cellBoundary lam K m ≤ cellBoundary lam K (m + 1) :=
        cellBoundary_le_cellBoundary hlam (by omega) (by omega) (by omega)
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h_b_le1).2 (hF_int_on _ _))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h_b_le2).2 (hF_int_on _ _))
      rw [intervalIntegral.integral_of_le h_b_le1, intervalIntegral.integral_of_le h_b_le2,
        intervalIntegral.integral_of_le (h_b_le1.trans h_b_le2), ← integral_Icc_eq_integral_Ioc,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h_adj
      rw [← h_adj, ih (le_of_lt hk1), Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
      congr 1; simpa [Nat.add_sub_cancel] using h_cell_eq (m + 1) (by omega) (by omega)
  have h_all_ne : ∀ i ∈ Finset.Icc i0 i1, (quantCell lam K i ∩ Set.Icc (-M) M).Nonempty := by
    intro i hi; rw [Finset.mem_Icc] at hi; rcases eq_or_lt_of_le hi.1 with rfl | hgt
    · exact ⟨-M, hi0_mem, le_rfl, by linarith⟩
    · refine ⟨cellBoundary lam K (i - 1),
        ⟨le_rfl, cellBoundary_lt_cellBoundary hlam (by omega) (by omega)⟩,
        hi0_mem.2.le.trans (cellBoundary_le_cellBoundary hlam (by omega) (by omega) (by omega)),
        (cellBoundary_le_cellBoundary hlam (by omega) (by omega) (by omega)).trans hi1_mem.1⟩
  rw [show (∫ x : ℝ, q x * (x - compandingQuantizer lam K x)) = ∫ x : ℝ, F x from rfl,
    h_int_eq_Icc, h_sum_split hi0_le_i1 le_rfl]
  exact (h_first_mom K hK2).2 i0 i1 hi01 hi0_le_i1 hi1K h_all_ne

/-! ### Appendix A.4 Lemma 4 & Proposition 2: Bivariate Mixed-Cell Bounds -/

/-- Exact four-term decomposition of a bivariate function $\varphi(x, y)$ around a cell
reproduction pair $(r, s)$. -/
theorem mixed_cell_four_term_decomp (φ : ℝ → ℝ → ℝ) (r s x y : ℝ) :
    φ x y = φ r s + (φ x s - φ r s) + (φ r y - φ r s) + (φ x y - φ x s - φ r y + φ r s) := by
  ring

private theorem nonneg_mul_sub_of_abs_le {f : ℝ → ℝ} {a b r B : ℝ}
    (hr : r ∈ Set.Icc a b) (hf : ∀ x ∈ Set.Icc a b, |f x| ≤ B * |x - r|) :
    0 ≤ B * (b - a) := by
  have hab : a ≤ b := hr.1.trans hr.2
  have h1 := (abs_nonneg (f a)).trans (hf a ⟨le_rfl, hab⟩)
  have h2 := (abs_nonneg (f b)).trans (hf b ⟨hab, le_rfl⟩)
  have h_ar : |a - r| = r - a := by rw [abs_of_nonpos (sub_nonpos.2 hr.1)]; ring
  have h_br : |b - r| = b - r := abs_of_nonneg (sub_nonneg.2 hr.2)
  rw [h_ar] at h1; rw [h_br] at h2; linarith

private theorem mul_abs_sub_sq_le {a b r x B : ℝ}
    (hr : r ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hB : 0 ≤ B * (b - a)) :
    (B * |x - r|) * |x - r| ≤ B * (b - a) ^ 2 := by
  have hba : 0 ≤ b - a := sub_nonneg.2 (hr.1.trans hr.2)
  have hxr : |x - r| ≤ b - a := abs_sub_le_of_mem_Icc hx hr
  have h_sq : |x - r| * |x - r| ≤ (b - a) ^ 2 := by
    rw [← sq]; exact pow_le_pow_left₀ (abs_nonneg _) hxr 2
  rcases le_or_gt 0 B with hB0 | hB_neg
  · exact (by ring : (B * |x - r|) * |x - r| = B * (|x - r| * |x - r|)).trans_le
      (mul_le_mul_of_nonneg_left h_sq hB0)
  · have hba0 : b - a = 0 := by
      by_contra h_ne; have hba_pos : 0 < b - a := lt_of_le_of_ne hba (Ne.symm h_ne); nlinarith
    have hxr0 : |x - r| = 0 := le_antisymm (hba0 ▸ hxr) (abs_nonneg _); simp [hba0, hxr0]

private theorem abs_integral_mul_sub_le {g : ℝ → ℝ} {a b r B : ℝ}
    (hab : a ≤ b) (hr : r ∈ Set.Icc a b) (hg : ContinuousOn g (Set.Icc a b))
    (hB : ∀ x ∈ Set.Icc a b, |g x| ≤ B * |x - r|) :
    |∫ x in a..b, g x * (x - r)| ≤ B * (b - a) ^ 3 := by
  have hB_ba : 0 ≤ B * (b - a) := nonneg_mul_sub_of_abs_le hr hB
  have hg_u : ContinuousOn g (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have h_id_u : ContinuousOn (fun x : ℝ ↦ x - r) (Set.uIcc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have h_int : IntervalIntegrable (fun x ↦ |g x * (x - r)|) volume a b :=
    ((hg_u.mul h_id_u).abs).intervalIntegrable
  refine (abs_intervalIntegral_le_of_bound (C := B * (b - a) ^ 2) hab h_int fun x hx ↦ ?_).trans_eq
    (by ring)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg _)).trans (mul_abs_sub_sq_le hr hx hB_ba)

/-- Single-rectangle mixed-cell bound (Appendix A.4 Lemma 4, `\label{lem:mixed_cell_bound}`):
for a rectangle $[a, b] \times [c, d]$ containing reproduction points $(r, s)$, the iterated
mixed-moment integral $|\int_a^b \int_c^d \varphi(x, y)(x - r)(y - s)\,\mathrm{d}y\,\mathrm{d}x|$
is bounded by the sum of the four decomposed Taylor contributions around $(r, s)$. -/
theorem abs_integral_rect_mixed_cell_le {φ : ℝ → ℝ → ℝ} {a b c d r s B0 Bx By Bxy : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d)
    (hB0 : |φ r s| ≤ B0)
    (hBx_cont : ContinuousOn (fun x ↦ φ x s) (Set.Icc a b))
    (hBy_cont : ContinuousOn (fun y ↦ φ r y) (Set.Icc c d))
    (hφ_cont : ∀ x ∈ Set.Icc a b, ContinuousOn (fun y ↦ φ x y) (Set.Icc c d))
    (hφ_int_cont : ContinuousOn (fun x ↦ ∫ y in c..d, φ x y * (y - s)) (Set.Icc a b))
    (hBx : ∀ x ∈ Set.Icc a b, |φ x s - φ r s| ≤ Bx * |x - r|)
    (hBy : ∀ y ∈ Set.Icc c d, |φ r y - φ r s| ≤ By * |y - s|)
    (hBxy : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      |φ x y - φ x s - φ r y + φ r s| ≤ Bxy * |x - r| * |y - s|) :
    |∫ x in a..b, ∫ y in c..d, φ x y * (x - r) * (y - s)| ≤
      B0 * ((b - a) * |(a + b) / 2 - r|) * ((d - c) * |(c + d) / 2 - s|) +
      Bx * (b - a) ^ 3 * ((d - c) * |(c + d) / 2 - s|) +
      By * ((b - a) * |(a + b) / 2 - r|) * (d - c) ^ 3 +
      Bxy * (b - a) ^ 3 * (d - c) ^ 3 := by
  have hba : 0 ≤ b - a := sub_nonneg.2 hab; have hdc : 0 ≤ d - c := sub_nonneg.2 hcd
  let Iy : ℝ := (d - c) * ((c + d) / 2 - s); let Ix : ℝ := (b - a) * ((a + b) / 2 - r)
  have hIy_eq : (∫ y in c..d, (y - s)) = Iy := integral_sub_repro c d s
  have hIx_eq : (∫ x in a..b, (x - r)) = Ix := integral_sub_repro a b r
  have hIy_abs : |Iy| = (d - c) * |(c + d) / 2 - s| := by
    dsimp [Iy]; rw [abs_mul, abs_of_nonneg hdc]
  have hIx_abs : |Ix| = (b - a) * |(a + b) / 2 - r| := by
    dsimp [Ix]; rw [abs_mul, abs_of_nonneg hba]
  let J_y : ℝ := ∫ y in c..d, (φ r y - φ r s) * (y - s)
  let R_int : ℝ → ℝ := fun x ↦ ∫ y in c..d, (φ x y - φ x s - φ r y + φ r s) * (y - s)
  have h_By_u : ContinuousOn (fun y ↦ φ r y) (Set.uIcc c d) := by rwa [Set.uIcc_of_le hcd]
  have h_ys_u : ContinuousOn (fun y : ℝ ↦ y - s) (Set.uIcc c d) :=
    (continuous_id.sub continuous_const).continuousOn
  have h_Jy_bd : |J_y| ≤ By * (d - c) ^ 3 :=
    abs_integral_mul_sub_le hcd hs (hBy_cont.sub continuousOn_const) hBy
  have h_y_split : ∀ x ∈ Set.Icc a b,
      (∫ y in c..d, φ x y * (y - s)) = φ r s * Iy + (φ x s - φ r s) * Iy + J_y + R_int x := by
    intro x hx
    have h_φx_u : ContinuousOn (fun y ↦ φ x y) (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]; exact hφ_cont x hx
    have h1 : IntervalIntegrable (fun y : ℝ ↦ φ r s * (y - s)) volume c d :=
      (continuousOn_const.mul h_ys_u).intervalIntegrable
    have h2 : IntervalIntegrable (fun y : ℝ ↦ (φ x s - φ r s) * (y - s)) volume c d :=
      (continuousOn_const.mul h_ys_u).intervalIntegrable
    have h3 : IntervalIntegrable (fun y : ℝ ↦ (φ r y - φ r s) * (y - s)) volume c d :=
      ((h_By_u.sub continuousOn_const).mul h_ys_u).intervalIntegrable
    have h4 :
        IntervalIntegrable (fun y : ℝ ↦ (φ x y - φ x s - φ r y + φ r s) * (y - s)) volume c d :=
      ((((h_φx_u.sub continuousOn_const).sub h_By_u).add continuousOn_const).mul
        h_ys_u).intervalIntegrable
    have h_split_y : (fun y : ℝ ↦ φ x y * (y - s)) =
        fun y : ℝ ↦ ((φ r s * (y - s) + (φ x s - φ r s) * (y - s)) + (φ r y - φ r s) * (y - s)) +
          (φ x y - φ x s - φ r y + φ r s) * (y - s) := by ext y; ring
    rw [h_split_y, intervalIntegral.integral_add ((h1.add h2).add h3) h4,
      intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIy_eq]
  have h_inner_decomp : ∀ x ∈ Set.Icc a b,
      (∫ y in c..d, φ x y * (x - r) * (y - s)) =
        ((φ r s * Iy) * (x - r) + Iy * ((φ x s - φ r s) * (x - r)) + J_y * (x - r)) +
        (x - r) * R_int x := by
    intro x hx
    have h_factor : (fun y : ℝ ↦ φ x y * (x - r) * (y - s)) =
        fun y : ℝ ↦ (x - r) * (φ x y * (y - s)) := by ext y; ring
    rw [h_factor, intervalIntegral.integral_const_mul, h_y_split x hx]; ring
  have hR_cont : ContinuousOn R_int (Set.Icc a b) := by
    have h_eq : Set.EqOn
        (fun x ↦ (∫ y in c..d, φ x y * (y - s)) - (φ r s * Iy + (φ x s - φ r s) * Iy + J_y))
        R_int (Set.Icc a b) := by intro x hx; dsimp only; linarith [h_y_split x hx]
    exact (hφ_int_cont.sub (((continuousOn_const.add
      ((hBx_cont.sub continuousOn_const).mul continuousOn_const)).add
      continuousOn_const))).congr h_eq.symm
  have h_xr_u : ContinuousOn (fun x : ℝ ↦ x - r) (Set.uIcc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have h_Bx_u : ContinuousOn (fun x ↦ φ x s) (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have h_R_u : ContinuousOn R_int (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hint_x1 : IntervalIntegrable (fun x : ℝ ↦ (φ r s * Iy) * (x - r)) volume a b :=
    (continuousOn_const.mul h_xr_u).intervalIntegrable
  have hint_x2 : IntervalIntegrable (fun x : ℝ ↦ Iy * ((φ x s - φ r s) * (x - r))) volume a b :=
    (continuousOn_const.mul ((h_Bx_u.sub continuousOn_const).mul h_xr_u)).intervalIntegrable
  have hint_x3 : IntervalIntegrable (fun x : ℝ ↦ J_y * (x - r)) volume a b :=
    (continuousOn_const.mul h_xr_u).intervalIntegrable
  have hint_x4 : IntervalIntegrable (fun x : ℝ ↦ (x - r) * R_int x) volume a b :=
    (h_xr_u.mul h_R_u).intervalIntegrable
  have h_outer_congr :
      (∫ x in a..b, ∫ y in c..d, φ x y * (x - r) * (y - s)) =
        (φ r s * Iy) * Ix + Iy * (∫ x in a..b, (φ x s - φ r s) * (x - r)) +
        J_y * Ix + ∫ x in a..b, (x - r) * R_int x := by
    have h_congr := intervalIntegral.integral_congr (μ := volume)
      (f := fun x ↦ ∫ y in c..d, φ x y * (x - r) * (y - s))
      (g := fun x ↦ ((φ r s * Iy) * (x - r) + Iy * ((φ x s - φ r s) * (x - r)) + J_y * (x - r)) +
        (x - r) * R_int x) (by rw [Set.uIcc_of_le hab]; exact h_inner_decomp)
    rw [h_congr, intervalIntegral.integral_add ((hint_x1.add hint_x2).add hint_x3) hint_x4,
      intervalIntegral.integral_add (hint_x1.add hint_x2) hint_x3,
      intervalIntegral.integral_add hint_x1 hint_x2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hIx_eq]
  have h_Jx_bd : |∫ x in a..b, (φ x s - φ r s) * (x - r)| ≤ Bx * (b - a) ^ 3 :=
    abs_integral_mul_sub_le hab hr (hBx_cont.sub continuousOn_const) hBx
  have h_R_bd : |∫ x in a..b, (x - r) * R_int x| ≤ Bxy * (b - a) ^ 3 * (d - c) ^ 3 := by
    have h_a_dc : 0 ≤ (Bxy * |a - r|) * (d - c) :=
      nonneg_mul_sub_of_abs_le hs (fun y hy ↦ hBxy a ⟨le_rfl, hab⟩ y hy)
    have h_b_dc : 0 ≤ (Bxy * |b - r|) * (d - c) :=
      nonneg_mul_sub_of_abs_le hs (fun y hy ↦ hBxy b ⟨hab, le_rfl⟩ y hy)
    have h_ar : |a - r| = r - a := by rw [abs_of_nonpos (sub_nonpos.2 hr.1)]; ring
    have h_br : |b - r| = b - r := abs_of_nonneg (sub_nonneg.2 hr.2)
    rw [h_ar] at h_a_dc; rw [h_br] at h_b_dc
    have hBxy_dc3_ba : 0 ≤ (Bxy * (d - c) ^ 3) * (b - a) :=
      (mul_nonneg (by linarith : 0 ≤ (Bxy * (d - c)) * (b - a)) (sq_nonneg (d - c))).trans_eq
        (by ring)
    have h_pt_R : ∀ x ∈ Set.Icc a b, |(x - r) * R_int x| ≤ Bxy * (b - a) ^ 2 * (d - c) ^ 3 := by
      intro x hx
      have hRx : |R_int x| ≤ Bxy * |x - r| * (d - c) ^ 3 :=
        abs_integral_mul_sub_le hcd hs
          ((((hφ_cont x hx).sub continuousOn_const).sub hBy_cont).add continuousOn_const)
          (hBxy x hx)
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_left hRx (abs_nonneg _)).trans_eq
        (by ring : |x - r| * (Bxy * |x - r| * (d - c) ^ 3) =
          ((Bxy * (d - c) ^ 3) * |x - r|) * |x - r|)).trans
        ((mul_abs_sub_sq_le hr hx hBxy_dc3_ba).trans_eq (by ring))
    exact (abs_intervalIntegral_le_of_bound hab hint_x4.abs h_pt_R).trans_eq (by ring)
  rw [h_outer_congr]
  have h_t1 : |(φ r s * Iy) * Ix| ≤
      B0 * ((b - a) * |(a + b) / 2 - r|) * ((d - c) * |(c + d) / 2 - s|) := by
    rw [abs_mul, abs_mul, hIy_abs, hIx_abs]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB0 (by positivity)) (by positivity)).trans_eq (by ring)
  have h_t2 : |Iy * (∫ x in a..b, (φ x s - φ r s) * (x - r))| ≤
      Bx * (b - a) ^ 3 * ((d - c) * |(c + d) / 2 - s|) := by
    rw [abs_mul, hIy_abs]
    exact (mul_le_mul_of_nonneg_left h_Jx_bd (by positivity)).trans_eq (by ring)
  have h_t3 : |J_y * Ix| ≤ By * ((b - a) * |(a + b) / 2 - r|) * (d - c) ^ 3 := by
    rw [abs_mul, hIx_abs]
    exact (mul_le_mul_of_nonneg_right h_Jy_bd (by positivity)).trans_eq (by ring)
  have h_tri1 := abs_add_le
    ((φ r s * Iy) * Ix + Iy * (∫ x in a..b, (φ x s - φ r s) * (x - r)) + J_y * Ix)
    (∫ x in a..b, (x - r) * R_int x)
  have h_tri2 := abs_add_le
    ((φ r s * Iy) * Ix + Iy * (∫ x in a..b, (φ x s - φ r s) * (x - r))) (J_y * Ix)
  have h_tri3 := abs_add_le ((φ r s * Iy) * Ix) (Iy * (∫ x in a..b, (φ x s - φ r s) * (x - r)))
  linarith

/-- Uniform $O(\Delta_i^3 \delta_j^3)$ mixed-cell bound on interior companding rectangles
intersecting $[-M, M]^2$ (Step 1 of Appendix A.4 Lemma 4, `\label{lem:mixed_cell_bound}`). -/
theorem exists_mixed_cell_rect_bound {lamX lamY : ℝ → ℝ}
    (hlamX : IsPointDensity lamX) (hlamY : IsPointDensity lamY) {M : ℝ} (hM : 0 < M) :
    ∃ (C_MX C_MY : ℝ) (K_MX K_MY : ℕ),
      0 < C_MX ∧ 0 < C_MY ∧ 2 ≤ K_MX ∧ 2 ≤ K_MY ∧
      ∀ {φ : ℝ → ℝ → ℝ} {B0 Bx By Bxy : ℝ} {K_X K_Y i j : ℕ},
        0 ≤ B0 → 0 ≤ Bx → 0 ≤ By → 0 ≤ Bxy →
        K_MX ≤ K_X → K_MY ≤ K_Y → 1 < i → i < K_X → 1 < j → j < K_Y →
        (quantCell lamX K_X i ∩ Set.Icc (-M) M).Nonempty →
        (quantCell lamY K_Y j ∩ Set.Icc (-M) M).Nonempty →
        (∀ x ∈ Set.Icc (-M - 1) (M + 1), ∀ y ∈ Set.Icc (-M - 1) (M + 1), |φ x y| ≤ B0) →
        ContinuousOn (fun x ↦ φ x (reproPoint lamY K_Y j))
          (Set.Icc (cellBoundary lamX K_X (i - 1)) (cellBoundary lamX K_X i)) →
        ContinuousOn (fun y ↦ φ (reproPoint lamX K_X i) y)
          (Set.Icc (cellBoundary lamY K_Y (j - 1)) (cellBoundary lamY K_Y j)) →
        (∀ x ∈ Set.Icc (cellBoundary lamX K_X (i - 1)) (cellBoundary lamX K_X i),
          ContinuousOn (fun y ↦ φ x y)
            (Set.Icc (cellBoundary lamY K_Y (j - 1)) (cellBoundary lamY K_Y j))) →
        ContinuousOn
          (fun x ↦ ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
            φ x y * (y - reproPoint lamY K_Y j))
          (Set.Icc (cellBoundary lamX K_X (i - 1)) (cellBoundary lamX K_X i)) →
        (∀ x ∈ Set.Icc (-M - 1) (M + 1),
          |φ x (reproPoint lamY K_Y j) - φ (reproPoint lamX K_X i) (reproPoint lamY K_Y j)| ≤
            Bx * |x - reproPoint lamX K_X i|) →
        (∀ y ∈ Set.Icc (-M - 1) (M + 1),
          |φ (reproPoint lamX K_X i) y - φ (reproPoint lamX K_X i) (reproPoint lamY K_Y j)| ≤
            By * |y - reproPoint lamY K_Y j|) →
        (∀ x ∈ Set.Icc (-M - 1) (M + 1), ∀ y ∈ Set.Icc (-M - 1) (M + 1),
          |φ x y - φ x (reproPoint lamY K_Y j) - φ (reproPoint lamX K_X i) y +
            φ (reproPoint lamX K_X i) (reproPoint lamY K_Y j)| ≤
            Bxy * |x - reproPoint lamX K_X i| * |y - reproPoint lamY K_Y j|) →
        |∫ x in cellBoundary lamX K_X (i - 1)..cellBoundary lamX K_X i,
          ∫ y in cellBoundary lamY K_Y (j - 1)..cellBoundary lamY K_Y j,
            φ x y * (x - reproPoint lamX K_X i) * (y - reproPoint lamY K_Y j)| ≤
          (B0 * C_MX * C_MY + Bx * C_MY + By * C_MX + Bxy) *
            cellWidth lamX K_X i ^ 3 * cellWidth lamY K_Y j ^ 3 := by
  obtain ⟨C_MX, K_MX, hCMX_pos, hKMX_ge, hX_bounds⟩ :=
    exists_reproPoint_sub_cellMidpoint_bound hlamX hM
  obtain ⟨C_MY, K_MY, hCMY_pos, hKMY_ge, hY_bounds⟩ :=
    exists_reproPoint_sub_cellMidpoint_bound hlamY hM
  refine ⟨C_MX, C_MY, K_MX, K_MY, hCMX_pos, hCMY_pos, hKMX_ge, hKMY_ge, ?_⟩
  intro φ B0 Bx By Bxy K_X K_Y i j hB0_pos _ hBy_pos _
    hKX hKY hi1 hiKX hj1 hjKY hneX hneY hB0 hBx_cont hBy_cont hφ_cont hφ_int_cont hBx hBy hBxy
  obtain ⟨hsubX, hrmX, _, _⟩ := (hX_bounds K_X hKX).2 i hi1 hiKX hneX
  obtain ⟨hsubY, hrmY, _, _⟩ := (hY_bounds K_Y hKY).2 j hj1 hjKY hneY
  set a := cellBoundary lamX K_X (i - 1); set b := cellBoundary lamX K_X i
  set c := cellBoundary lamY K_Y (j - 1); set d := cellBoundary lamY K_Y j
  set r := reproPoint lamX K_X i; set s := reproPoint lamY K_Y j
  set Δ := cellWidth lamX K_X i; set δ := cellWidth lamY K_Y j
  have hΔ_eq : b - a = Δ := rfl; have hδ_eq : d - c = δ := rfl
  have hab : a ≤ b := (cellBoundary_lt_cellBoundary hlamX hi1 hiKX).le
  have hcd : c ≤ d := (cellBoundary_lt_cellBoundary hlamY hj1 hjKY).le
  have hΔ_pos : 0 < Δ := cellWidth_pos hlamX hi1 hiKX
  have hδ_pos : 0 < δ := cellWidth_pos hlamY hj1 hjKY
  have hr_mem : r ∈ Set.Icc a b :=
    ⟨(reproPoint_mem_quantCell hlamX hi1 hiKX).1, (reproPoint_mem_quantCell hlamX hi1 hiKX).2.le⟩
  have hs_mem : s ∈ Set.Icc c d :=
    ⟨(reproPoint_mem_quantCell hlamY hj1 hjKY).1, (reproPoint_mem_quantCell hlamY hj1 hjKY).2.le⟩
  have h_rect := abs_integral_rect_mixed_cell_le hab hcd hr_mem hs_mem
    (hB0 r (hsubX hr_mem) s (hsubY hs_mem)) hBx_cont hBy_cont hφ_cont hφ_int_cont
    (fun x hx ↦ hBx x (hsubX hx)) (fun y hy ↦ hBy y (hsubY hy))
    (fun x hx y hy ↦ hBxy x (hsubX hx) y (hsubY hy))
  rw [hΔ_eq, hδ_eq] at h_rect
  have h_mrX : Δ * |(a + b) / 2 - r| ≤ C_MX * Δ ^ 3 := by
    rw [abs_sub_comm]; change Δ * |r - cellMidpoint lamX K_X i| ≤ C_MX * Δ ^ 3
    exact (mul_le_mul_of_nonneg_left hrmX hΔ_pos.le).trans_eq (by ring)
  have h_mrY : δ * |(c + d) / 2 - s| ≤ C_MY * δ ^ 3 := by
    rw [abs_sub_comm]; change δ * |s - cellMidpoint lamY K_Y j| ≤ C_MY * δ ^ 3
    exact (mul_le_mul_of_nonneg_left hrmY hδ_pos.le).trans_eq (by ring)
  have h_t1 : B0 * (Δ * |(a + b) / 2 - r|) * (δ * |(c + d) / 2 - s|) ≤
      (B0 * C_MX * C_MY) * Δ ^ 3 * δ ^ 3 := by
    have h1 : (Δ * |(a + b) / 2 - r|) * (δ * |(c + d) / 2 - s|) ≤
        (C_MX * Δ ^ 3) * (C_MY * δ ^ 3) :=
      mul_le_mul h_mrX h_mrY (by positivity) (by positivity)
    exact ((by ring : B0 * (Δ * |(a + b) / 2 - r|) * (δ * |(c + d) / 2 - s|) =
      B0 * ((Δ * |(a + b) / 2 - r|) * (δ * |(c + d) / 2 - s|))).trans_le
      (mul_le_mul_of_nonneg_left h1 hB0_pos)).trans_eq (by ring)
  have h_t2 : Bx * Δ ^ 3 * (δ * |(c + d) / 2 - s|) ≤ (Bx * C_MY) * Δ ^ 3 * δ ^ 3 :=
    (mul_le_mul_of_nonneg_left h_mrY (by positivity)).trans_eq (by ring)
  have h_t3 : By * (Δ * |(a + b) / 2 - r|) * δ ^ 3 ≤ (By * C_MX) * Δ ^ 3 * δ ^ 3 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_mrX hBy_pos) (by positivity)).trans_eq (by ring)
  have h_sum : |∫ x in a..b, ∫ y in c..d, φ x y * (x - r) * (y - s)| ≤
      (B0 * C_MX * C_MY) * Δ ^ 3 * δ ^ 3 + (Bx * C_MY) * Δ ^ 3 * δ ^ 3 +
      (By * C_MX) * Δ ^ 3 * δ ^ 3 + Bxy * Δ ^ 3 * δ ^ 3 := by linarith
  exact h_sum.trans_eq (by ring)

/-- Single-rectangle cubic mixed-moment bound (part (ii) of Proposition 2,
`\label{prop:mixed_terms}`): on $[a, b] \times [c, d]$ with $(r, s) \in [a, b] \times [c, d]$,
if $|\psi(x, s)| \le B_0$ and $|\psi(x, y) - \psi(x, s)| \le B_y |y - s|$, then
$|\int_a^b \int_c^d \psi(x, y)(x - r)^2(y - s)\,\mathrm{d}y\,\mathrm{d}x| \le
(b - a)^3 (B_0 (d - c)|\frac{c + d}{2} - s| + B_y (d - c)^3)$. -/
theorem abs_integral_rect_sq_left_mixed_le {ψ : ℝ → ℝ → ℝ} {a b c d r s B0 By : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d)
    (hψ_cont : ∀ x ∈ Set.Icc a b, ContinuousOn (fun y ↦ ψ x y) (Set.Icc c d))
    (hψ_int_cont : ContinuousOn (fun x ↦ ∫ y in c..d, ψ x y * (y - s)) (Set.Icc a b))
    (hB0 : ∀ x ∈ Set.Icc a b, |ψ x s| ≤ B0)
    (hBy : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |ψ x y - ψ x s| ≤ By * |y - s|) :
    |∫ x in a..b, ∫ y in c..d, ψ x y * (x - r) ^ 2 * (y - s)| ≤
      (b - a) ^ 3 * (B0 * (d - c) * |(c + d) / 2 - s| + By * (d - c) ^ 3) := by
  have hdc : 0 ≤ d - c := sub_nonneg.2 hcd
  have h_ys_u : ContinuousOn (fun y : ℝ ↦ y - s) (Set.uIcc c d) :=
    (continuous_id.sub continuous_const).continuousOn
  have h_inner_bd : ∀ x ∈ Set.Icc a b,
      |∫ y in c..d, ψ x y * (x - r) ^ 2 * (y - s)| ≤
        (b - a) ^ 2 * (B0 * (d - c) * |(c + d) / 2 - s| + By * (d - c) ^ 3) := by
    intro x hx
    have hxr_sq : (x - r) ^ 2 ≤ (b - a) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_Icc hx hr) 2
    have h_factor : (fun y : ℝ ↦ ψ x y * (x - r) ^ 2 * (y - s)) =
        fun y : ℝ ↦ (x - r) ^ 2 * (ψ x y * (y - s)) := by ext y; ring
    rw [h_factor, intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg (x - r))]
    have h_ψx_u : ContinuousOn (fun y ↦ ψ x y) (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]; exact hψ_cont x hx
    have h1 : IntervalIntegrable (fun y : ℝ ↦ ψ x s * (y - s)) volume c d :=
      (continuousOn_const.mul h_ys_u).intervalIntegrable
    have h2 : IntervalIntegrable (fun y : ℝ ↦ (ψ x y - ψ x s) * (y - s)) volume c d :=
      ((h_ψx_u.sub continuousOn_const).mul h_ys_u).intervalIntegrable
    have h_split : (fun y : ℝ ↦ ψ x y * (y - s)) =
        fun y : ℝ ↦ ψ x s * (y - s) + (ψ x y - ψ x s) * (y - s) := by ext y; ring
    have h_rem_bd : |∫ y in c..d, (ψ x y - ψ x s) * (y - s)| ≤ By * (d - c) ^ 3 :=
      abs_integral_mul_sub_le hcd hs ((hψ_cont x hx).sub continuousOn_const) (hBy x hx)
    have h_y_bd :
        |∫ y in c..d, ψ x y * (y - s)| ≤ B0 * (d - c) * |(c + d) / 2 - s| + By * (d - c) ^ 3 := by
      rw [h_split, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        integral_sub_repro c d s]
      have h_tri := abs_add_le
        (ψ x s * ((d - c) * ((c + d) / 2 - s))) (∫ y in c..d, (ψ x y - ψ x s) * (y - s))
      have h_c1 : |ψ x s * ((d - c) * ((c + d) / 2 - s))| ≤ B0 * (d - c) * |(c + d) / 2 - s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hB0 x hx) hdc) (abs_nonneg _)
      linarith
    exact mul_le_mul hxr_sq h_y_bd (abs_nonneg _) (sq_nonneg _)
  have h_outer_cont :
      ContinuousOn (fun x ↦ |∫ y in c..d, ψ x y * (x - r) ^ 2 * (y - s)|) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have h_inner_cont :
        ContinuousOn (fun x ↦ ∫ y in c..d, ψ x y * (x - r) ^ 2 * (y - s)) (Set.Icc a b) := by
      have h_eq : (fun x ↦ ∫ y in c..d, ψ x y * (x - r) ^ 2 * (y - s)) =
          fun x ↦ (x - r) ^ 2 * ∫ y in c..d, ψ x y * (y - s) := by
        ext x
        have h_factor : (fun y : ℝ ↦ ψ x y * (x - r) ^ 2 * (y - s)) =
            fun y : ℝ ↦ (x - r) ^ 2 * (ψ x y * (y - s)) := by ext y; ring
        rw [h_factor, intervalIntegral.integral_const_mul]
      rw [h_eq]; exact (((continuous_id.sub continuous_const).pow 2).continuousOn).mul hψ_int_cont
    exact h_inner_cont.abs
  exact (abs_intervalIntegral_le_of_bound hab h_outer_cont.intervalIntegrable h_inner_bd).trans_eq
    (by ring)

/-- Single-rectangle quartic mixed-moment bound (part (iii) of Proposition 2,
`\label{prop:mixed_terms}`): on $[a, b] \times [c, d]$ with $(r, s) \in [a, b] \times [c, d]$,
if $|f_{X,Y}(x, y)| \le B_0$ on $[a, b] \times [c, d]$, then
$|\int_a^b \int_c^d f_{X,Y}(x, y)(x - r)^2(y - s)^2\,\mathrm{d}y\,\mathrm{d}x| \le
B_0 (b - a)^3 (d - c)^3$. -/
theorem abs_integral_rect_sq_mul_sq_le {fXY : ℝ → ℝ → ℝ} {a b c d r s B0 : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d)
    (hf_cont : ∀ x ∈ Set.Icc a b, ContinuousOn (fun y ↦ fXY x y) (Set.Icc c d))
    (hf_int_cont :
      ContinuousOn (fun x ↦ ∫ y in c..d, fXY x y * (x - r) ^ 2 * (y - s) ^ 2) (Set.Icc a b))
    (hB0 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, |fXY x y| ≤ B0) :
    |∫ x in a..b, ∫ y in c..d, fXY x y * (x - r) ^ 2 * (y - s) ^ 2| ≤
      B0 * (b - a) ^ 3 * (d - c) ^ 3 := by
  have hB0_nonneg : 0 ≤ B0 := (abs_nonneg _).trans (hB0 r hr s hs)
  have h_ys2_u : ContinuousOn (fun y : ℝ ↦ (y - s) ^ 2) (Set.uIcc c d) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn
  have h_inner_bd : ∀ x ∈ Set.Icc a b,
      |∫ y in c..d, fXY x y * (x - r) ^ 2 * (y - s) ^ 2| ≤ B0 * (b - a) ^ 2 * (d - c) ^ 3 := by
    intro x hx
    have hxr_sq : (x - r) ^ 2 ≤ (b - a) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_Icc hx hr) 2
    have h_fx_u : ContinuousOn (fun y ↦ fXY x y) (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]; exact hf_cont x hx
    have h_int_y :
        IntervalIntegrable (fun y ↦ |fXY x y * (x - r) ^ 2 * (y - s) ^ 2|) volume c d :=
      (((h_fx_u.mul continuousOn_const).mul h_ys2_u).abs).intervalIntegrable
    refine (abs_intervalIntegral_le_of_bound (C := B0 * (b - a) ^ 2 * (d - c) ^ 2) hcd h_int_y
      fun y hy ↦ ?_).trans_eq (by ring)
    have hys_sq : (y - s) ^ 2 ≤ (d - c) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_Icc hy hs) 2
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x - r)), abs_of_nonneg (sq_nonneg (y - s))]
    exact mul_le_mul (mul_le_mul (hB0 x hx y hy) hxr_sq (sq_nonneg _) hB0_nonneg)
      hys_sq (sq_nonneg _) (by positivity)
  have h_outer_u :
      ContinuousOn (fun x ↦ |∫ y in c..d, fXY x y * (x - r) ^ 2 * (y - s) ^ 2|) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]; exact hf_int_cont.abs
  exact (abs_intervalIntegral_le_of_bound hab h_outer_u.intervalIntegrable h_inner_bd).trans_eq
    (by ring)

end Papers.arxiv_2603_19559
