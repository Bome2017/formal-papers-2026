module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A Capacitary
   Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs",
   arXiv:2606.19650 (v1), https://arxiv.org/abs/2606.19650. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Criticality
public import Mathlib.Topology.Instances.Nat
public import Papers.arxiv_2606_19650.CapacitaryNonexistence

/-!
# Pseudo-Metric Annular Nonexistence Theorem and Half-Line Model Verification

This module formalizes the Monticelli–Punzo–Somaglia pseudo-metric annular-volume nonexistence
theorem for semilinear elliptic inequalities without potential (`w ≡ 0`), deduced as a special
case of the main capacitary nonexistence criterion via radial `quinticCutoff` test functions on
pseudo-metric balls, together with its asymptotic `=O[Filter.atTop]` reformulation and joint
hypothesis verification on the infinite half-line weighted graph `(ℕ, pathWeight, 1)`, from
Mohamed Jleli and Bessem Samet, *A Capacitary Approach to Semilinear Elliptic Inequalities with
Potentials on Weighted Graphs* (`arXiv:2606.19650v1`). All results are proved under standard Lean
axioms.

## Main declarations

- **Pseudo-metric annular volume equivalence and nonexistence theorem**:
  `Papers.arxiv_2606_19650.eventually_vertexSetMeasure_annulus_le_iff_isBigO`,
  `Papers.arxiv_2606_19650.eq_zero_of_semilinear_ineq_of_pseudometric`,
  `Papers.arxiv_2606_19650.eq_zero_of_semilinear_ineq_of_pseudometric_isBigO`.
- **Half-line model verification on $(\mathbb{N}, \mathrm{pathWeight}, 1)$**:
  `Papers.arxiv_2606_19650.isLocallyFiniteWeight_pathWeight`,
  `Papers.arxiv_2606_19650.connected_supportGraph_pathWeight`,
  `Papers.arxiv_2606_19650.hasGuHuangSunCondition_pathWeight`,
  `Papers.arxiv_2606_19650.pseudometric_hypotheses_pathWeight`,
  `Papers.arxiv_2606_19650.eq_zero_of_semilinear_ineq_pathWeight`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`):
- Section 1: Gu–Huang–Sun uniform lower transition-probability condition,
  potential-free semilinear elliptic inequality, and Monticelli–Punzo–Somaglia
  pseudo-metric annular-volume nonexistence theorem under hypotheses `(H1)`–`(H4)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2606_19650

open WeightedGraph

/-! ### Pseudo-Metric Cutoff Estimates and Annular Nonexistence Theorem -/

section PseudoMetricNonexistence

variable {V : Type*}

private lemma neg_muLaplacian_quinticCutoff_le_sum [PseudoMetricSpace V]
    {ω : V → V → ℝ} {μ : V → ℝ} (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hμ : ∀ x, 0 < μ x) {J R : ℝ} {x₀ : V}
    (hJ_pos : 0 < J) (hjump : ∀ x y, (supportGraph ω hω).Adj x y → dist x y ≤ J)
    (hR_pos : 0 < R) (x : V) :
    -muLaplacian ω μ (fun y ↦ quinticCutoff (dist y x₀ / R)) x ≤
      ((-deriv quinticCutoff (dist x x₀ / R)) / R) * muLaplacian ω μ (fun y ↦ dist y x₀) x +
        (5 * J ^ 2 / R ^ 2) * (weightedDegree ω x / μ x) := by
  let φR : V → ℝ := fun y ↦ quinticCutoff (dist y x₀ / R)
  let a : ℝ := dist x x₀ / R
  have h1 : -muLaplacian ω μ φR x =
      (1 / μ x) * ∑ y ∈ (hfin.finite x).toFinset, ω x y * (φR x - φR y) := by
    rw [muLaplacian_eq_sum_toFinset hfin, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, muLaplacian_eq_sum_toFinset hfin, weightedDegree_eq_sum_toFinset hfin]
  have hpt : ∑ y ∈ (hfin.finite x).toFinset, ω x y * (φR x - φR y) ≤
      ∑ y ∈ (hfin.finite x).toFinset,
        (ω x y * (((-deriv quinticCutoff a) / R) * (dist y x₀ - dist x x₀)) +
          ω x y * (5 * J ^ 2 / R ^ 2)) := by
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hadj : (supportGraph ω hω).Adj x y := (supportGraph_adj ω hω x y).mpr
      (lt_of_le_of_ne (hω.nonneg x y) ((hfin.finite x).mem_toFinset.mp hy).symm)
    have hdist_sq : (dist y x₀ - dist x x₀) ^ 2 ≤ J ^ 2 := by
      have habs : |dist y x₀ - dist x x₀| ≤ J :=
        (abs_dist_sub_le y x x₀).trans (by rw [dist_comm y x]; exact hjump x y hadj)
      exact sq_le_sq.mpr (by rwa [abs_of_pos hJ_pos])
    have hcut : φR x - φR y ≤
        ((-deriv quinticCutoff a) / R) * (dist y x₀ - dist x x₀) + 5 * J ^ 2 / R ^ 2 := by
      calc quinticCutoff a - quinticCutoff (dist y x₀ / R)
          ≤ (-deriv quinticCutoff a) * (dist y x₀ / R - a) +
              5 * (dist y x₀ / R - a) ^ 2 := quinticCutoff_sub_le a (dist y x₀ / R)
        _ = ((-deriv quinticCutoff a) / R) * (dist y x₀ - dist x x₀) +
              5 * (dist y x₀ - dist x x₀) ^ 2 / R ^ 2 := by dsimp [a]; ring
        _ ≤ ((-deriv quinticCutoff a) / R) * (dist y x₀ - dist x x₀) +
              5 * J ^ 2 / R ^ 2 := by gcongr
    exact (mul_le_mul_of_nonneg_left hcut (hω.nonneg x y)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hpt (one_div_nonneg.mpr (hμ x).le)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ y ∈ (hfin.finite x).toFinset,
        ω x y * ((-deriv quinticCutoff a / R) * (dist y x₀ - dist x x₀)) =
      (-deriv quinticCutoff a / R) *
        ∑ y ∈ (hfin.finite x).toFinset, ω x y * (dist y x₀ - dist x x₀) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma posPart_neg_muLaplacian_quinticCutoff_le [PseudoMetricSpace V]
    {ω : V → V → ℝ} {μ : V → ℝ} (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hμ : ∀ x, 0 < μ x) {C_deg J C_lap R₀ α R : ℝ} {x₀ : V}
    (hC_deg_pos : 0 < C_deg) (hdeg : ∀ x, weightedDegree ω x ≤ C_deg * μ x)
    (hJ_pos : 0 < J) (hjump : ∀ x y, (supportGraph ω hω).Adj x y → dist x y ≤ J)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hC_lap_pos : 0 < C_lap)
    (hlap : ∀ x ∈ (Set.univ : Set V) \ Metric.ball x₀ R₀,
      muLaplacian ω μ (fun y ↦ dist y x₀) x ≤ C_lap / (dist x x₀) ^ α)
    (hR_one : 1 ≤ R) (hR_2J : 2 * J ≤ R) (hR_R0J : R₀ + J ≤ R) (x : V) :
    posPart (-muLaplacian ω μ (fun y ↦ quinticCutoff (dist y x₀ / R)) x) ≤
      ((4 * C_lap + 5 * J ^ 2 * C_deg) / R ^ (1 + α)) *
        (Metric.ball x₀ (2 * R) \ Metric.ball x₀ (R - J)).indicator 1 x := by
  let φR : V → ℝ := fun y ↦ quinticCutoff (dist y x₀ / R)
  let ER : Set V := Metric.ball x₀ (2 * R) \ Metric.ball x₀ (R - J)
  let C_est : ℝ := 4 * C_lap + 5 * J ^ 2 * C_deg
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_one
  have hC_est_pos : 0 < C_est := by positivity
  by_cases hx_out : 2 * R ≤ dist x x₀
  · rw [Set.indicator_of_notMem (fun hm : x ∈ ER ↦ (not_lt.mpr hx_out) hm.1), mul_zero]
    have hφx : φR x = 0 := quinticCutoff_of_two_le ((le_div_iff₀ hR_pos).mpr (by linarith))
    refine (posPart_of_nonpos ?_).le
    rw [muLaplacian_eq_sum_toFinset hfin, ← mul_neg, ← Finset.sum_neg_distrib]
    refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hμ x).le)
      (Finset.sum_nonpos fun y _ ↦ ?_)
    rw [show -(ω x y * (φR y - φR x)) = ω x y * (-φR y) by rw [hφx]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (hω.nonneg x y) (neg_nonpos.mpr (quinticCutoff_nonneg _))
  · push Not at hx_out
    by_cases hx_in : dist x x₀ < R - J
    · rw [Set.indicator_of_notMem (fun hm : x ∈ ER ↦ hm.2 hx_in), mul_zero]
      have hφx : φR x = 1 := quinticCutoff_of_le_one ((div_le_one hR_pos).mpr (by linarith))
      have hlap0 : muLaplacian ω μ φR x = 0 := by
        rw [muLaplacian_eq_sum_toFinset hfin]
        suffices ∑ y ∈ (hfin.finite x).toFinset, ω x y * (φR y - φR x) = 0 by rw [this, mul_zero]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hadj : (supportGraph ω hω).Adj x y := (supportGraph_adj ω hω x y).mpr
          (lt_of_le_of_ne (hω.nonneg x y) ((hfin.finite x).mem_toFinset.mp hy).symm)
        have hdy : dist y x₀ ≤ R := (dist_triangle y x x₀).trans
          (by rw [dist_comm y x]; linarith [hjump x y hadj])
        have hφy : φR y = 1 := quinticCutoff_of_le_one ((div_le_one hR_pos).mpr hdy)
        rw [hφy, hφx, sub_self, mul_zero]
      rw [hlap0, neg_zero, posPart_zero]
    · have hxE : x ∈ ER := ⟨Metric.mem_ball.mpr hx_out, fun hm ↦ hx_in (Metric.mem_ball.mp hm)⟩
      push Not at hx_in
      rw [Set.indicator_of_mem hxE, Pi.one_apply, mul_one, posPart_le_iff]
      refine ⟨?_, div_nonneg hC_est_pos.le (Real.rpow_nonneg hR_pos.le _)⟩
      let a : ℝ := dist x x₀ / R
      have hx_compl : x ∈ (Set.univ : Set V) \ Metric.ball x₀ R₀ :=
        ⟨trivial, fun hm ↦ (not_lt.mpr (by linarith : R₀ ≤ dist x x₀)) hm⟩
      have hderiv_nn : 0 ≤ (-deriv quinticCutoff a) / R :=
        div_nonneg (neg_nonneg.mpr (deriv_quinticCutoff_nonpos a)) hR_pos.le
      have hderiv_le : (-deriv quinticCutoff a) / R ≤ 2 / R := div_le_div_of_nonneg_right
        ((le_abs_self _).trans (by rw [abs_neg]; exact abs_deriv_quinticCutoff_le a)) hR_pos.le
      have hd_pow_ge : R ^ α / 2 ≤ (dist x x₀) ^ α := by
        have h2 : (2 : ℝ) ^ α ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα.2
        have h3 : R ^ α / 2 ≤ (R / 2) ^ α := by
          rw [Real.div_rpow hR_pos.le (by norm_num)]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hR_pos.le α)
            (Real.rpow_pos_of_pos (by norm_num) α) h2
        exact h3.trans (Real.rpow_le_rpow (by positivity) (by linarith) hα.1)
      have hpiece1 : ((-deriv quinticCutoff a) / R) *
          muLaplacian ω μ (fun y ↦ dist y x₀) x ≤ 4 * C_lap / R ^ (1 + α) := by
        have h2 : ((-deriv quinticCutoff a) / R) * (C_lap / (dist x x₀) ^ α) ≤
            (2 / R) * (C_lap / (R ^ α / 2)) :=
          mul_le_mul hderiv_le (div_le_div_of_nonneg_left hC_lap_pos.le
            (half_pos (Real.rpow_pos_of_pos hR_pos α)) hd_pow_ge)
            (div_nonneg hC_lap_pos.le (Real.rpow_nonneg dist_nonneg α)) (by positivity)
        have h3 : (2 / R) * (C_lap / (R ^ α / 2)) = 4 * C_lap / R ^ (1 + α) := by
          rw [Real.rpow_add hR_pos, Real.rpow_one]
          have hRα : R ^ α ≠ 0 := (Real.rpow_pos_of_pos hR_pos α).ne'
          field_simp [hR_pos.ne', hRα]; ring
        exact ((mul_le_mul_of_nonneg_left (hlap x hx_compl) hderiv_nn).trans h2).trans_eq h3
      have hpiece2 : (5 * J ^ 2 / R ^ 2) * (weightedDegree ω x / μ x) ≤
          5 * J ^ 2 * C_deg / R ^ (1 + α) := by
        have hR_pow_le : R ^ (1 + α) ≤ R ^ 2 := by
          rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) from (Real.rpow_natCast R 2).symm]
          exact Real.rpow_le_rpow_of_exponent_le hR_one (by linarith [hα.2])
        exact ((mul_le_mul_of_nonneg_left ((div_le_iff₀ (hμ x)).mpr (hdeg x))
          (by positivity)).trans_eq (by ring)).trans (div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos hR_pos (1 + α)) hR_pow_le)
      exact ((neg_muLaplacian_quinticCutoff_le_sum hω hfin hμ hJ_pos hjump hR_pos x).trans
        (add_le_add hpiece1 hpiece2)).trans_eq (by ring)

/-- Under finite pseudo-metric balls centered at $x_0$ and nonnegative weights $v, \mu \ge 0$, the
`ENNReal`-valued `vertexSetMeasure` annular volume bound on $B_{2R}(x_0) \setminus B_R(x_0)$ is
equivalent to the real asymptotic big-$O$ bound on the `.toReal` annular weighted measure
$\sum_{x \in B_{2R}(x_0) \setminus B_R(x_0)} v(x)^{-1 / (\sigma - 1)} \mu(x) =
O(R^{(1 + \alpha)\sigma / (\sigma - 1)})$ as $R \to \infty$. -/
theorem eventually_vertexSetMeasure_annulus_le_iff_isBigO [PseudoMetricSpace V]
    {v μ : V → ℝ} (hv : ∀ x, 0 ≤ v x) (hμ : ∀ x, 0 ≤ μ x) (x₀ : V)
    (hballs : ∀ r > 0, (Metric.ball x₀ r).Finite) (α σ : ℝ) :
    (∃ C > 0, ∀ᶠ R in Filter.atTop,
      vertexSetMeasure (fun x ↦ (v x) ^ (-(1 : ℝ) / (σ - 1)) * μ x)
        (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R) ≤
          ENNReal.ofReal (C * R ^ ((1 + α) * σ / (σ - 1)))) ↔
      (fun R ↦ (vertexSetMeasure (fun x ↦ (v x) ^ (-(1 : ℝ) / (σ - 1)) * μ x)
        (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R)).toReal) =O[Filter.atTop]
          (fun R ↦ R ^ ((1 + α) * σ / (σ - 1))) := by
  let ρ : V → ℝ := fun x ↦ (v x) ^ (-(1 : ℝ) / (σ - 1)) * μ x
  have hρ : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg (Real.rpow_nonneg (hv x) _) (hμ x)
  let A : ℝ → Set V := fun R ↦ Metric.ball x₀ (2 * R) \ Metric.ball x₀ R
  let p : ℝ := (1 + α) * σ / (σ - 1)
  constructor
  · rintro ⟨C, hC_pos, hev⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with R hR hR1
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hrpow_pos : 0 < R ^ p := Real.rpow_pos_of_pos hR_pos p
    have hfinA : (A R).Finite := (hballs (2 * R) (by positivity)).subset Set.sdiff_subset
    have hsum_nn : 0 ≤ ∑ x ∈ hfinA.toFinset, ρ x := Finset.sum_nonneg fun x _ ↦ hρ x
    rw [vertexSetMeasure_eq_ofReal_sum_of_finite hρ hfinA] at hR ⊢
    rw [ENNReal.toReal_ofReal hsum_nn, Real.norm_of_nonneg hsum_nn,
      Real.norm_of_nonneg hrpow_pos.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hC_pos hrpow_pos).le).mp hR
  · intro hO
    obtain ⟨C, hC_pos, hev⟩ := Asymptotics.isBigO_iff'.mp hO
    refine ⟨C, hC_pos, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with R hR hR1
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hrpow_pos : 0 < R ^ p := Real.rpow_pos_of_pos hR_pos p
    have hfinA : (A R).Finite := (hballs (2 * R) (by positivity)).subset Set.sdiff_subset
    have hsum_nn : 0 ≤ ∑ x ∈ hfinA.toFinset, ρ x := Finset.sum_nonneg fun x _ ↦ hρ x
    rw [vertexSetMeasure_eq_ofReal_sum_of_finite hρ hfinA] at hR ⊢
    rw [ENNReal.toReal_ofReal hsum_nn, Real.norm_of_nonneg hsum_nn,
      Real.norm_of_nonneg hrpow_pos.le] at hR
    exact ENNReal.ofReal_le_ofReal hR

/-- **Monticelli–Punzo–Somaglia pseudo-metric annular nonexistence theorem**: let $(V, \omega, \mu)$
be a connected, locally finite weighted graph equipped with a pseudo-metric satisfying:
- bounded weighted degree $\sum_{y \sim x} \omega_{xy} \le C \mu(x)$;
- finite jump size $\sup_{x \sim y} d(x, y) < \infty$ and finite metric balls $B_r(x)$ for all
  $x \in V$ and $r > 0$;
- distance-Laplacian bound $\Delta d(\cdot, x_0)(x) \le C / d(x, x_0)^\alpha$ outside $B_{R_0}(x_0)$
  for some $x_0 \in V$, $R_0 > 1$, and $\alpha \in [0, 1]$;
- weighted annular volume growth
  $\sum_{x \in B_{2R}(x_0) \setminus B_R(x_0)} v(x)^{-1 / (\sigma - 1)} \mu(x) =
  O(R^{(1 + \alpha)\sigma / (\sigma - 1)})$ as $R \to \infty$.

Then for $v > 0$ and $\sigma > 1$, every nonnegative solution $u \ge 0$ of
$\Delta u + v u^\sigma \le 0$ is identically zero on $V$. -/
theorem eq_zero_of_semilinear_ineq_of_pseudometric [PseudoMetricSpace V] {ω : V → V → ℝ} {μ : V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hconn : (supportGraph ω hω).Connected) (hμ : ∀ x, 0 < μ x)
    (hH1 : ∃ C > 0, ∀ x, weightedDegree ω x ≤ C * μ x)
    (hH2_jump : BddAbove {r : ℝ | ∃ x y, (supportGraph ω hω).Adj x y ∧ r = dist x y})
    (hH2_balls : ∀ x : V, ∀ r > 0, (Metric.ball x r).Finite)
    {x₀ : V} {R₀ α : ℝ} (hR₀ : 1 < R₀) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hH3 : ∃ C > 0, ∀ x ∈ (Set.univ : Set V) \ Metric.ball x₀ R₀,
      muLaplacian ω μ (fun y ↦ dist y x₀) x ≤ C / (dist x x₀) ^ α)
    {v : V → ℝ} {σ : ℝ} (hv : ∀ x, 0 < v x) (hσ : 1 < σ)
    (hH4 : ∃ C > 0, ∀ᶠ R in Filter.atTop,
      vertexSetMeasure (fun x ↦ (v x) ^ (-(1 : ℝ) / (σ - 1)) * μ x)
        (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R) ≤
          ENNReal.ofReal (C * R ^ ((1 + α) * σ / (σ - 1))))
    {u : V → ℝ} (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_sol : ∀ x, muLaplacian ω μ u x + v x * (u x) ^ σ ≤ 0) :
    ∀ x, u x = 0 := by
  obtain ⟨C_deg, hC_deg_pos, hdeg⟩ := hH1
  obtain ⟨j₀, hj₀⟩ := hH2_jump
  obtain ⟨C_lap, hC_lap_pos, hlap⟩ := hH3
  obtain ⟨C_vol, hC_vol_pos, hvol_ev⟩ := hH4
  let J : ℝ := max j₀ 1
  have hJ_one : 1 ≤ J := le_max_right j₀ 1
  have hJ_pos : 0 < J := zero_lt_one.trans_le hJ_one
  have hjump : ∀ x y, (supportGraph ω hω).Adj x y → dist x y ≤ J := fun x y hadj ↦
    (hj₀ ⟨x, y, hadj, rfl⟩).trans (le_max_left j₀ 1)
  let R_thr : ℝ := max (R₀ + J) (2 * J)
  have hR_thr_gt_one : 1 < R_thr :=
    lt_of_lt_of_le (by linarith : 1 < R₀ + J) (le_max_left _ _)
  have hR_thr_pos : 0 < R_thr := zero_lt_one.trans hR_thr_gt_one
  let φ : ℝ → V → ℝ := fun R x ↦ quinticCutoff (dist x x₀ / R)
  let E : ℝ → Set V := fun R ↦ Metric.ball x₀ (2 * R) \ Metric.ball x₀ (R - J)
  refine eq_zero_of_semilinear_ineq_of_capacitary hω hfin hconn hμ hv hσ
    (w := 0) (H := fun _ ↦ 1) (fun _ ↦ one_pos) (fun x ↦ by simp)
    (γ := 1 + α) (R₀ := R_thr) (C := 4 * C_lap + 5 * J ^ 2 * C_deg) (φ := φ) (E := E)
    (by linarith [hα.1]) hR_thr_pos (by positivity)
    (fun R hR ↦ ?_) (fun R _ x ↦ ⟨quinticCutoff_nonneg _, quinticCutoff_le_one _⟩)
    (fun x ↦ ?_) (fun R hR x ↦ ?_) (fun K hK ↦ ?_) ?_ hu_nonneg
    (fun x ↦ by simpa using hu_sol x)
  · have hR_pos : 0 < R := hR_thr_pos.trans_le hR
    refine (hH2_balls x₀ (2 * R) (by positivity)).subset fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_ball]
    by_contra hnot
    push Not at hnot
    exact hx (quinticCutoff_of_two_le ((le_div_iff₀ hR_pos).mpr (by linarith)))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max (dist x x₀) 1)] with R hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ 1) hR)
    exact (quinticCutoff_of_le_one ((div_le_one hR_pos).mpr (le_trans (le_max_left _ 1) hR))).symm
  · rw [muHLaplacian_one]
    exact posPart_neg_muLaplacian_quinticCutoff_le hω hfin hμ hC_deg_pos hdeg hJ_pos hjump
      hα hC_lap_pos hlap (hR_thr_gt_one.le.trans hR) (le_trans (le_max_right _ _) hR)
      (le_trans (le_max_left _ _) hR) x
  · classical
    let M : ℝ := ∑ y ∈ hK.toFinset, dist y x₀
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    refine ⟨M + J + 1, by positivity, fun R hR ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyE, hyK⟩
    have hyM : dist y x₀ ≤ M :=
      Finset.single_le_sum (f := fun z ↦ dist z x₀) (fun _ _ ↦ dist_nonneg)
        (hK.mem_toFinset.mpr hyK)
    exact hyE.2 (by rw [Metric.mem_ball]; linarith)
  · obtain ⟨R_vol, hR_vol⟩ := Filter.eventually_atTop.mp hvol_ev
    let p : ℝ := (1 + α) * σ / (σ - 1)
    have hp_pos : 0 < p :=
      div_pos (mul_pos (by linarith [hα.1]) (zero_lt_one.trans hσ)) (sub_pos.mpr hσ)
    refine ⟨2 * C_vol, by positivity, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max (2 * max R_vol 1) (2 * J))] with R hR
    have hR_2vol : 2 * max R_vol 1 ≤ R := le_trans (le_max_left _ _) hR
    have hR_2J : 2 * J ≤ R := le_trans (le_max_right _ _) hR
    have hR_pos : 0 < R := by
      have : (1 : ℝ) ≤ max R_vol 1 := le_max_right R_vol 1
      linarith
    have hR_ge_vol : R_vol ≤ R := by linarith [le_max_left R_vol 1, le_max_right R_vol 1]
    have hR_half_ge_vol : R_vol ≤ R / 2 := by linarith [le_max_left R_vol 1]
    rw [show (fun x ↦ μ x * (1 : ℝ) * (v x) ^ (-(1 : ℝ) / (σ - 1))) =
        (fun x ↦ (v x) ^ (-(1 : ℝ) / (σ - 1)) * μ x) from funext fun _ ↦ by ring]
    have hsub : E R ⊆ (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R) ∪
        (Metric.ball x₀ (2 * (R / 2)) \ Metric.ball x₀ (R / 2)) := fun x hx ↦ by
      by_cases hxR : x ∈ Metric.ball x₀ R
      · refine Or.inr ⟨by simpa [show 2 * (R / 2) = R by ring] using hxR, fun hm ↦ hx.2 ?_⟩
        rw [Metric.mem_ball] at hm ⊢; linarith
      · exact Or.inl ⟨hx.1, hxR⟩
    have hhalf_pow : (R / 2) ^ p ≤ R ^ p :=
      Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le
    have h3 : ENNReal.ofReal (C_vol * R ^ p) + ENNReal.ofReal (C_vol * (R / 2) ^ p) ≤
        ENNReal.ofReal (2 * C_vol * R ^ p) := by
      refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hhalf_pow hC_vol_pos.le))).trans_eq ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hC_vol_pos.le (Real.rpow_nonneg hR_pos.le p))
        (mul_nonneg hC_vol_pos.le (Real.rpow_nonneg hR_pos.le p))]
      congr 1; ring
    exact (((vertexSetMeasure_mono hsub).trans (vertexSetMeasure_union_le _ _ _)).trans
      (add_le_add (hR_vol R hR_ge_vol) (hR_vol (R / 2) hR_half_ge_vol))).trans h3

/-- Asymptotic `=O[Filter.atTop]` corollary of `eq_zero_of_semilinear_ineq_of_pseudometric`
formulated directly via the real annular measure `.toReal`. -/
theorem eq_zero_of_semilinear_ineq_of_pseudometric_isBigO [PseudoMetricSpace V]
    {ω : V → V → ℝ} {μ : V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hconn : (supportGraph ω hω).Connected) (hμ : ∀ x, 0 < μ x)
    (hH1 : ∃ C > 0, ∀ x, weightedDegree ω x ≤ C * μ x)
    (hH2_jump : BddAbove {r : ℝ | ∃ x y, (supportGraph ω hω).Adj x y ∧ r = dist x y})
    (hH2_balls : ∀ x : V, ∀ r > 0, (Metric.ball x r).Finite)
    {x₀ : V} {R₀ α : ℝ} (hR₀ : 1 < R₀) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hH3 : ∃ C > 0, ∀ x ∈ (Set.univ : Set V) \ Metric.ball x₀ R₀,
      muLaplacian ω μ (fun y ↦ dist y x₀) x ≤ C / (dist x x₀) ^ α)
    {v : V → ℝ} {σ : ℝ} (hv : ∀ x, 0 < v x) (hσ : 1 < σ)
    (hH4 : (fun R ↦ (vertexSetMeasure (fun x ↦ (v x) ^ (-(1 : ℝ) / (σ - 1)) * μ x)
      (Metric.ball x₀ (2 * R) \ Metric.ball x₀ R)).toReal) =O[Filter.atTop]
        (fun R ↦ R ^ ((1 + α) * σ / (σ - 1))))
    {u : V → ℝ} (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_sol : ∀ x, muLaplacian ω μ u x + v x * (u x) ^ σ ≤ 0) :
    ∀ x, u x = 0 :=
  eq_zero_of_semilinear_ineq_of_pseudometric hω hfin hconn hμ hH1 hH2_jump hH2_balls hR₀ hα hH3
    hv hσ ((eventually_vertexSetMeasure_annulus_le_iff_isBigO (fun x ↦ (hv x).le)
      (fun x ↦ (hμ x).le) x₀ (hH2_balls x₀) α σ).mpr hH4) hu_nonneg hu_sol

end PseudoMetricNonexistence

/-! ### Half-Line Graph Verification on $(\mathbb{N}, \mathrm{pathWeight}, 1)$ -/

section HalfLineWitness

/-- The nearest-neighbor unit edge weight `pathWeight` on $\mathbb{N}$ is locally finite. -/
theorem isLocallyFiniteWeight_pathWeight : IsLocallyFiniteWeight pathWeight := by
  rw [isLocallyFiniteWeight_iff]; intro m
  refine ({m - 1, m + 1} : Finset ℕ).finite_toSet.subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq, pathWeight_def] at hn
  split_ifs at hn with h
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; omega
  · exact absurd rfl hn

/-- The support graph of `pathWeight` on $\mathbb{N}$ is connected. -/
theorem connected_supportGraph_pathWeight :
    (supportGraph pathWeight isGraphWeight_pathWeight).Connected := by
  rw [show supportGraph pathWeight isGraphWeight_pathWeight = SimpleGraph.natRayGraph from
    supportGraph_simpleGraphWeight SimpleGraph.natRayGraph]
  exact SimpleGraph.natRayGraph_connected

/-- The half-line weighted graph $(\mathbb{N}, \mathrm{pathWeight}, 1)$ satisfies the
Gu–Huang–Sun lower transition-probability condition with $p_0 = 2$. -/
theorem hasGuHuangSunCondition_pathWeight :
    HasGuHuangSunCondition pathWeight isGraphWeight_pathWeight (fun _ ↦ 1) := by
  rw [hasGuHuangSunCondition_iff]
  refine ⟨2, by norm_num, fun m n hadj ↦ ?_⟩
  rw [show supportGraph pathWeight isGraphWeight_pathWeight = SimpleGraph.natRayGraph from
    supportGraph_simpleGraphWeight SimpleGraph.natRayGraph] at hadj
  rw [pathWeight_eq_simpleGraphWeight, simpleGraphWeight_of_adj hadj]; norm_num

/-- **Simultaneous verification of all pseudo-metric nonexistence hypotheses on the infinite
half-line graph**: on the countably infinite connected locally finite weighted graph
$(\mathbb{N}, \mathrm{pathWeight}, 1)$ equipped with the standard metric $d(m, n) = |m - n|$,
centered at $x_0 = 0$ with $R_0 = 2$, $\alpha = 1$, $v \equiv 1$, and any exponent $\sigma > 1$,
all structural, metric, distance-Laplacian, and annular-volume conditions hold simultaneously. -/
theorem pseudometric_hypotheses_pathWeight {σ : ℝ} (hσ : 1 < σ) :
    IsGraphWeight pathWeight ∧
      IsLocallyFiniteWeight pathWeight ∧
      (supportGraph pathWeight isGraphWeight_pathWeight).Connected ∧
      (∃ C > 0, ∀ n : ℕ, weightedDegree pathWeight n ≤ C * 1) ∧
      BddAbove {r : ℝ | ∃ m n : ℕ,
        (supportGraph pathWeight isGraphWeight_pathWeight).Adj m n ∧ r = dist m n} ∧
      (∀ x : ℕ, ∀ r > 0, (Metric.ball x r).Finite) ∧
      (∃ C > 0, ∀ x ∈ (Set.univ : Set ℕ) \ Metric.ball (0 : ℕ) 2,
        muLaplacian pathWeight (fun _ ↦ 1) (fun y : ℕ ↦ dist y 0) x ≤
          C / (dist x (0 : ℕ)) ^ (1 : ℝ)) ∧
      (∃ C > 0, ∀ᶠ R in Filter.atTop,
        vertexSetMeasure (fun _ : ℕ ↦ (1 : ℝ) ^ (-(1 : ℝ) / (σ - 1)) * 1)
          (Metric.ball (0 : ℕ) (2 * R) \ Metric.ball (0 : ℕ) R) ≤
            ENNReal.ofReal (C * R ^ ((1 + (1 : ℝ)) * σ / (σ - 1)))) := by
  have hsupp_eq : supportGraph pathWeight isGraphWeight_pathWeight = SimpleGraph.natRayGraph :=
    supportGraph_simpleGraphWeight SimpleGraph.natRayGraph
  have hdist0 : ∀ k : ℕ, dist k (0 : ℕ) = (k : ℝ) := fun k ↦ by
    rw [Nat.dist_eq, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg k)]
  refine ⟨isGraphWeight_pathWeight, isLocallyFiniteWeight_pathWeight,
    connected_supportGraph_pathWeight, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨2, by norm_num, fun n ↦ ?_⟩
    rw [weightedDegree_def,
      tsum_eq_sum (s := SimpleGraph.natRayGraph.neighborFinset n) fun k hk ↦ by
        by_contra hne; apply hk; rw [SimpleGraph.mem_neighborFinset]
        rw [pathWeight_def] at hne; split_ifs at hne with h
        · rwa [SimpleGraph.natRayGraph_adj]
        · exact absurd rfl hne]
    cases n with
    | zero =>
      rw [SimpleGraph.natRayGraph_neighborFinset_zero, Finset.sum_singleton, pathWeight_def]
      norm_num
    | succ m =>
      rw [SimpleGraph.natRayGraph_neighborFinset_succ, Finset.sum_pair (by omega),
        pathWeight_def, pathWeight_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
      norm_num
  · refine ⟨1, ?_⟩
    rintro r ⟨m, n, hadj, rfl⟩
    rw [hsupp_eq, SimpleGraph.natRayGraph_adj] at hadj; rw [Nat.dist_eq]
    rcases hadj with rfl | rfl <;> (push_cast; norm_num)
  · exact fun x r _ ↦ (Nat.closedBall_eq_Icc x r ▸ Set.finite_Icc _ _).subset
      Metric.ball_subset_closedBall
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hx_ge : (2 : ℝ) ≤ dist x (0 : ℕ) := by by_contra hlt; push Not at hlt; exact hx.2 hlt
    rw [hdist0 x] at hx_ge ⊢
    have hx2 : 2 ≤ x := by exact_mod_cast hx_ge
    obtain ⟨m, _, rfl⟩ : ∃ m, 1 ≤ m ∧ x = m + 1 := ⟨x - 1, by omega, by omega⟩
    have hsub : {k : ℕ | pathWeight (m + 1) k ≠ 0} ⊆ ({m, m + 2} : Finset ℕ) := fun k hk ↦ by
      rw [Set.mem_ofPred_eq, pathWeight_def] at hk
      split_ifs at hk with h
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; omega
      · exact absurd rfl hk
    rw [muLaplacian_eq_sum_of_support_subset _ _ _ _ hsub, Finset.sum_pair (by omega),
      pathWeight_def, pathWeight_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h,
      hdist0 m, hdist0 (m + 1), hdist0 (m + 2)]; push_cast
    rw [show 1 / (1 : ℝ) * (1 * ((m : ℝ) - ((m : ℝ) + 1)) +
        1 * ((m : ℝ) + 2 - ((m : ℝ) + 1))) = 0 by ring]
    exact div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)
  · refine ⟨3, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    rw [show (fun _ : ℕ ↦ (1 : ℝ) ^ (-(1 : ℝ) / (σ - 1)) * 1) = fun _ ↦ (1 : ℝ) from
      by ext _; simp]
    let N : ℕ := ⌊2 * R⌋₊ + 1
    have hsub : Metric.ball (0 : ℕ) (2 * R) \ Metric.ball (0 : ℕ) R ⊆ (Finset.range N : Set ℕ) :=
      fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (by have := hk.1; rwa [Metric.mem_ball, hdist0 k] at this : (k : ℝ) < 2 * R).le)))
    have hmeas_le : vertexSetMeasure (fun _ : ℕ ↦ (1 : ℝ))
          (Metric.ball (0 : ℕ) (2 * R) \ Metric.ball (0 : ℕ) R) ≤ ENNReal.ofReal (N : ℝ) :=
      (vertexSetMeasure_mono hsub).trans_eq
        (by rw [vertexSetMeasure_coe_finset (fun _ ↦ zero_le_one) (Finset.range N)]; simp [N])
    have hN_le : (N : ℝ) ≤ 3 * R := by
      dsimp [N]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * R)]
    have hR_le_pow : R ≤ R ^ ((1 + (1 : ℝ)) * σ / (σ - 1)) := by
      conv_lhs => rw [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_le hR (by rw [one_le_div (sub_pos.mpr hσ)]; linarith)
    exact hmeas_le.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- On the infinite half-line graph $(\mathbb{N}, \mathrm{pathWeight}, 1)$, for every exponent
$\sigma > 1$, every nonnegative solution $u : \mathbb{N} \to [0, \infty)$ of
$\Delta u + u^\sigma \le 0$ is identically zero. -/
theorem eq_zero_of_semilinear_ineq_pathWeight {σ : ℝ} (hσ : 1 < σ) {u : ℕ → ℝ}
    (hu_nonneg : ∀ n, 0 ≤ u n)
    (hu_sol : ∀ n, muLaplacian pathWeight (fun _ ↦ 1) u n + (u n) ^ σ ≤ 0) :
    ∀ n, u n = 0 := by
  obtain ⟨hω, hfin, hconn, hH1, hH2_jump, hH2_balls, hH3, hH4⟩ :=
    pseudometric_hypotheses_pathWeight hσ
  exact eq_zero_of_semilinear_ineq_of_pseudometric hω hfin hconn (fun _ ↦ one_pos)
    hH1 hH2_jump hH2_balls (by norm_num : (1 : ℝ) < 2)
    ⟨zero_le_one, le_rfl⟩ hH3 (v := fun _ ↦ 1) (fun _ ↦ one_pos) hσ hH4 hu_nonneg
    (fun n ↦ by simpa using hu_sol n)

end HalfLineWitness

end Papers.arxiv_2606_19650
