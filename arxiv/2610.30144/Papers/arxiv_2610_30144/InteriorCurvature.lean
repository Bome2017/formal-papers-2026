module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.SecondOrderExpansion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Uniform Interior Curvature Bound and High-Temperature Metric Limit

Proves the uniform interior curvature bound (`lem:explicit-curvature`), exactness of the Fisher
metric for $C = 0$, and the
high-temperature limit $\gamma^{-1} H_{\gamma, p} \to (\mathrm{Diag}(p) - p p^{\mathsf
T})^\dagger$ for `arXiv:2610.30144`.

## Main declarations

* `Papers.arxiv_2610_30144.condSoftmax_ge_of_mem_interiorSimplexEps`,
  `Papers.arxiv_2610_30144.localCovarianceM_quadraticForm_ge_of_mem_interiorSimplexEps`, and
  `Papers.arxiv_2610_30144.tcDivergence_le_of_mem_interiorSimplexEps`: uniform interior curvature
  bounds (`lem:explicit-curvature`).
* `Papers.arxiv_2610_30144.inv_smul_localMetricH_zero_cost_quadraticForm` and
  `Papers.arxiv_2610_30144.tendsto_inv_smul_localMetricH_atTop`: $C = 0$ exactness and
  high-temperature Fisher limit.

## Source correspondence

* `appendix.tex`.

## Formalization Notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2610_30144

section UniformInteriorCurvature

variable {m : ℕ}

/-- Entrywise lower bound on the optimal conditional softmax distribution for
$q, p \in \Delta_m(\epsilon)$ when $0 \le C_{ji} \le M_C$ (`lem:explicit-curvature`,
`appendix.tex:337-346`). -/
theorem condSoftmax_ge_of_mem_interiorSimplexEps {C : Matrix (Fin m) (Fin m) ℝ} {M_C : ℝ}
    (hC : ∀ j i, 0 ≤ C j i ∧ C j i ≤ M_C) {γ : ℝ} (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplexEps m ε) (hp : p ∈ interiorSimplexEps m ε)
    (j i : Fin m) :
    ε * Real.exp (-2 * M_C / γ) ≤ condSoftmax C γ (semiDualPotential C γ q p) j i := by
  have hq_int : q ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hε hq
  have hp_int : p ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hε hp
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp_int)
  obtain ⟨hq0, hq1⟩ := mem_interiorSimplex_iff.1 hq_int
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp_int
  obtain ⟨hq_eps, _⟩ := mem_interiorSimplexEps_iff.1 hq
  let K : Matrix (Fin m) (Fin m) ℝ := gibbsKernel C γ
  set κ : ℝ := Real.exp (-M_C / γ)
  have hK_bounds : ∀ j' i', κ ≤ K j' i' ∧ K j' i' ≤ 1 := fun j' i' ↦
    ⟨by simpa [K, gibbsKernel_apply, κ] using
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hC j' i').2) hγ.le),
     by simp only [K, gibbsKernel_apply, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hC j' i').1) hγ.le⟩
  obtain ⟨a, b, ha_pos, hb_pos, ha_row, hb_col⟩ :=
    Matrix.exists_sinkhorn_scaling (gibbsKernel_pos C γ) hq0 hp0 (hq1.trans hp1.symm)
  let P_sink : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j' i' ↦ a j' * K j' i' * b i'
  have hP_sink_scal : Matrix.IsDiagonalScaling P_sink K a b :=
    (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl
  set u := semiDualPotential C γ q p
  have hP_opt_scal : Matrix.IsDiagonalScaling (optimalPlan C γ q p) K
      (fun j' ↦ Real.exp (u j' / γ)) (fun i' ↦ p i' / ∑ k, Real.exp ((u k - C k i') / γ)) := by
    refine (Matrix.isDiagonalScaling_def _ _ _ _).2 fun j' i' ↦ ?_
    rw [optimalPlan_eq_mul_condSoftmax hq_int hp_int C hγ j' i', condSoftmax_def]
    simp only [K, gibbsKernel_apply]
    have hexp : Real.exp ((u j' - C j' i') / γ) =
        Real.exp (u j' / γ) * Real.exp (-C j' i' / γ) := by
      rw [← Real.exp_add]; congr 1; field_simp [hγ.ne']; ring
    rw [hexp]; ring
  have hP_eq : P_sink = optimalPlan C γ q p :=
    hP_sink_scal.eq_of_hasMarginals hP_opt_scal (gibbsKernel_pos C γ) ha_pos hb_pos
      (fun _ ↦ Real.exp_pos _)
      (fun i' ↦ div_pos (hp0 i') (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))
      (hP_sink_scal.hasMarginals q p ha_row hb_col)
      (Matrix.mem_transportPolytope.1
        (optimalPlan_mem_transportPolytope (interiorSimplex_subset_simplex m hq_int)
          (interiorSimplex_subset_simplex m hp_int) C γ)).2
  have hsoft_eq : condSoftmax C γ u j i = (a j * K j i) / ∑ k, a k * K k i := by
    have hcell : a j * K j i * b i = p i * condSoftmax C γ u j i := by
      have h := congrFun (congrFun hP_eq j) i
      dsimp only [P_sink, Matrix.of_apply] at h
      rwa [optimalPlan_eq_mul_condSoftmax hq_int hp_int C hγ j i] at h
    rw [← hb_col i, ← Finset.sum_mul] at hcell
    have hden_pos : 0 < ∑ k, a k * K k i :=
      Finset.sum_pos (fun k _ ↦ mul_pos (ha_pos k) (gibbsKernel_pos C γ k i)) Finset.univ_nonempty
    exact (eq_div_iff hden_pos.ne').2 (mul_right_cancel₀ (hb_pos i).ne' (by linarith))
  set A : ℝ := ∑ k, a k
  set B : ℝ := ∑ l, b l
  have hA_pos : 0 < A := Finset.sum_pos (fun k _ ↦ ha_pos k) Finset.univ_nonempty
  have hB_pos : 0 < B := Finset.sum_pos (fun l _ ↦ hb_pos l) Finset.univ_nonempty
  have hAB : κ * (A * B) ≤ 1 := by
    calc κ * (A * B) = ∑ j', ∑ i', a j' * κ * b i' := by
          dsimp only [A, B]; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ by ring
      _ ≤ ∑ j', ∑ i', a j' * K j' i' * b i' :=
          Finset.sum_le_sum fun j' _ ↦ Finset.sum_le_sum fun i' _ ↦
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hK_bounds j' i').1 (ha_pos j').le) (hb_pos i').le
      _ = ∑ j', q j' := Finset.sum_congr rfl fun j' _ ↦ ha_row j'
      _ = 1 := hq1
  have haj : ε / B ≤ a j := by
    rw [div_le_iff₀ hB_pos]
    calc ε ≤ q j := hq_eps j
      _ = ∑ i', a j * K j i' * b i' := (ha_row j).symm
      _ ≤ ∑ i', a j * 1 * b i' :=
          Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hK_bounds j i').2 (ha_pos j).le) (hb_pos i').le
      _ = a j * B := by
          dsimp only [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ by ring
  have hden_le : ∑ k, a k * K k i ≤ A :=
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hK_bounds k i).2 (ha_pos k).le).trans
      (by simp [A])
  have hexp2 : Real.exp (-2 * M_C / γ) = κ ^ 2 := by
    dsimp only [κ]; rw [sq, ← Real.exp_add]; congr 1; simp only [div_eq_mul_inv]; ring
  rw [hsoft_eq, hexp2]
  calc ε * κ ^ 2 = (ε * κ) * κ := by ring
    _ ≤ (ε * κ) * (1 / (A * B)) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (mul_pos hA_pos hB_pos)).2 (by linarith)) (by positivity)
    _ = ((ε / B) * κ) / A := by field_simp [hA_pos.ne', hB_pos.ne']
    _ ≤ (a j * K j i) / ∑ k, a k * K k i := div_le_div₀
        (mul_nonneg (ha_pos j).le (gibbsKernel_pos C γ j i).le)
        (mul_le_mul haj (hK_bounds j i).1 (Real.exp_pos _).le (ha_pos j).le)
        (Finset.sum_pos (fun k _ ↦ mul_pos (ha_pos k) (gibbsKernel_pos C γ k i))
          Finset.univ_nonempty) hden_le

/-- Uniform lower bound on the conditional-softmax covariance quadratic form over $\mathcal{T}$
for $q, p \in \Delta_m(\epsilon)$ (`lem:explicit-curvature`, `appendix.tex:347-354`). -/
theorem localCovarianceM_quadraticForm_ge_of_mem_interiorSimplexEps
    {C : Matrix (Fin m) (Fin m) ℝ} {M_C : ℝ}
    (hC : ∀ j i, 0 ≤ C j i ∧ C j i ≤ M_C) {γ : ℝ} (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplexEps m ε) (hp : p ∈ interiorSimplexEps m ε)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    ε * Real.exp (-2 * M_C / γ) * l2NormSq v ≤
      ∑ j, ∑ k, v j * (localCovarianceM C γ p (semiDualPotential C γ q p) j k * v k) := by
  have hp_int : p ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hε hp
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp_int)
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp_int
  have hv_sum : ∑ j, v j = 0 := mem_tangentSpace_iff.1 hv
  set u := semiDualPotential C γ q p
  set c := ε * Real.exp (-2 * M_C / γ)
  rw [localCovarianceM_quadraticForm C hγ p u v]
  have hcol (i : Fin m) :
      c * l2NormSq v ≤
        ∑ j, condSoftmax C γ u j i * (v j - ∑ l, condSoftmax C γ u l i * v l) ^ 2 := by
    set μ := ∑ l, condSoftmax C γ u l i * v l
    have h1 : c * ∑ j, (v j - μ) ^ 2 ≤ ∑ j, condSoftmax C γ u j i * (v j - μ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (condSoftmax_ge_of_mem_interiorSimplexEps hC hγ hε hq hp j i) (sq_nonneg _)
    have h2 : l2NormSq v ≤ ∑ j, (v j - μ) ^ 2 := by
      have hexp : ∑ j, (v j - μ) ^ 2 = l2NormSq v + (m : ℝ) * μ ^ 2 := by
        have hterm (j : Fin m) : (v j - μ) ^ 2 = v j ^ 2 - 2 * μ * v j + μ ^ 2 := by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hv_sum, l2NormSq_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have : 0 ≤ (m : ℝ) * μ ^ 2 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  calc c * l2NormSq v = ∑ i, p i * (c * l2NormSq v) := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ i, p i * ∑ j, condSoftmax C γ u j i * (v j - ∑ l, condSoftmax C γ u l i * v l) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcol i) (hp0 i).le

/-- Pointwise operator upper bound on $H_{\gamma, p}(u_r)$ over $\mathcal{T}$ for
$r, p \in \Delta_m(\epsilon)$ (`lem:explicit-curvature`). -/
theorem localMetricH_quadraticForm_le_of_mem_interiorSimplexEps
    {C : Matrix (Fin m) (Fin m) ℝ} {M_C : ℝ}
    (hC : ∀ j i, 0 ≤ C j i ∧ C j i ≤ M_C) {γ : ℝ} (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) {r p : Fin m → ℝ}
    (hr : r ∈ interiorSimplexEps m ε) (hp : p ∈ interiorSimplexEps m ε)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    ∑ j, ∑ k, v j * (localMetricH C γ p (semiDualPotential C γ r p) j k * v k) ≤
      (γ * Real.exp (2 * M_C / γ) / ε) * l2NormSq v := by
  have hp_int : p ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hε hp
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp_int)
  set u := semiDualPotential C γ r p
  set M := localCovarianceM C γ p u
  set w := (matrixMoorePenrose M).mulVec v
  have hMw : M.mulVec w = v := localCovarianceM_mulVec_matrixMoorePenrose C hγ hp_int u hv
  have hwMv : (∑ j, ∑ k, w j * (M j k * w k)) = ∑ j, w j * v j := by
    rw [symm_quadraticForm_eq_dot_mulVec (localCovarianceM_transpose C γ p u) w, hMw]
  have hlow := localCovarianceM_quadraticForm_ge_of_mem_interiorSimplexEps hC hγ hε hr hp
    (matrixMoorePenrose_localCovarianceM_mulVec_mem_tangentSpace C hγ hp_int u v)
  rw [hwMv] at hlow
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) w v
  rw [← l2NormSq_def w, ← l2NormSq_def v] at hcs
  set κ2 : ℝ := ε * Real.exp (-2 * M_C / γ)
  have hκ2_pos : 0 < κ2 := by positivity
  have hinv_κ2 : κ2⁻¹ = Real.exp (2 * M_C / γ) / ε := by
    have hexp : (Real.exp (-2 * M_C / γ))⁻¹ = Real.exp (2 * M_C / γ) := by
      rw [← Real.exp_neg]; congr 1; ring
    dsimp only [κ2]; rw [mul_inv, hexp, inv_mul_eq_div]
  have hwv_le : ∑ j, w j * v j ≤ (Real.exp (2 * M_C / γ) / ε) * l2NormSq v := by
    have hwv_nonneg : 0 ≤ ∑ j, w j * v j := (mul_nonneg hκ2_pos.le (l2NormSq_nonneg w)).trans hlow
    rcases eq_or_lt_of_le hwv_nonneg with hwv0 | hwv_pos
    · rw [← hwv0]; exact mul_nonneg (by positivity) (l2NormSq_nonneg v)
    · have h5 : κ2 * ∑ j, w j * v j ≤ l2NormSq v := by
        have : κ2 * (∑ j, w j * v j) ^ 2 ≤ (∑ j, w j * v j) * l2NormSq v := by
          nlinarith [l2NormSq_nonneg v]
        nlinarith
      rw [← hinv_κ2, inv_mul_eq_div, le_div_iff₀' hκ2_pos]; exact h5
  rw [localMetricH_quadraticForm_eq_mul_localCovarianceM C hγ hp_int u hv]
  change γ * ∑ j, ∑ k, w j * (M j k * w k) ≤ (γ * Real.exp (2 * M_C / γ) / ε) * l2NormSq v
  rw [hwMv]
  calc γ * ∑ j, w j * v j ≤ γ * ((Real.exp (2 * M_C / γ) / ε) * l2NormSq v) :=
        mul_le_mul_of_nonneg_left hwv_le hγ.le
    _ = (γ * Real.exp (2 * M_C / γ) / ε) * l2NormSq v := by ring

/-- Uniform interior quadratic upper bound (`lem:explicit-curvature`): for all $q, p \in
\Delta_m(\epsilon)$,
$D_\gamma^{\mathrm{TC}}(q \Vert p) \le \frac{1}{2}\frac{\gamma e^{2 M_C/\gamma}}{\epsilon}
\|q - p\|_2^2$. -/
theorem tcDivergence_le_of_mem_interiorSimplexEps {C : Matrix (Fin m) (Fin m) ℝ} {M_C : ℝ}
    (hC : ∀ j i, 0 ≤ C j i ∧ C j i ≤ M_C) {γ : ℝ} (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplexEps m ε) (hp : p ∈ interiorSimplexEps m ε) :
    tcDivergence C γ (semiDualPotential C γ p p) q p ≤
      2⁻¹ * (γ * Real.exp (2 * M_C / γ) / ε) * l2NormSq (q - p) := by
  have hp_int : p ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hε hp
  have hq_int : q ∈ interiorSimplex m := interiorSimplexEps_subset_interiorSimplex hε hq
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp_int)
  obtain ⟨hq_eps, hq1⟩ := mem_interiorSimplexEps_iff.1 hq
  obtain ⟨hp_eps, hp1⟩ := mem_interiorSimplexEps_iff.1 hp
  set up := semiDualPotential C γ p p
  let v : Fin m → ℝ := q - p
  have hv_mem : v ∈ tangentSpace m :=
    sub_mem_tangentSpace (interiorSimplex_subset_simplex m hq_int)
      (interiorSimplex_subset_simplex m hp_int)
  let r : ℝ → Fin m → ℝ := fun t ↦ p + t • v
  have hr_sum (t : ℝ) : ∑ j, r t j = 1 := by
    simp only [r, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hq1, hp1]; ring
  have hr_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : r t ∈ interiorSimplexEps m ε :=
    mem_interiorSimplexEps_iff.2 ⟨fun j ↦ by
      simp only [r, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith [hq_eps j, hp_eps j, ht.1, ht.2], hr_sum t⟩
  let φ : ℝ → ℝ := fun t ↦ tcDivergence C γ up (r t) p
  let ψ : ℝ → ℝ := fun t ↦ vecDot (semiDualPotential C γ (r t) p - up) v
  have hderivs {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt φ (ψ t₀) t₀ ∧
        HasDerivAt ψ
          (∑ j, ∑ k, v j * (localMetricH C γ p (semiDualPotential C γ (r t₀) p) j k * v k))
          t₀ := by
    have hr₀_int := interiorSimplexEps_subset_interiorSimplex hε (hr_mem ht₀)
    obtain ⟨U, dU, hUr₀, hU_grad, hU_deriv, hdU_tang⟩ :=
      exists_localPotentialChart hr₀_int hp_int C hγ
    have hr_line : HasDerivAt r v t₀ := by
      simpa [r] using (hasDerivAt_const t₀ p).fun_add ((hasDerivAt_id t₀).smul_const v)
    have hev_chart : ∀ᶠ t in 𝓝 t₀,
        r t ∈ interiorSimplex m ∧ gradLogPartitionA C γ p (U (r t)) = r t := by
      have h1 := hr_line.continuousAt.preimage_mem_nhds
        ((isOpen_pos_orthant m).mem_nhds (mem_interiorSimplex_iff.1 hr₀_int).1)
      have h2 : Filter.Tendsto r (𝓝 t₀) (𝓝[{x : Fin m → ℝ | ∑ j, x j = 1}] (r t₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_line.continuousAt
          (Filter.Eventually.of_forall hr_sum)
      filter_upwards [h1, h2 hU_grad] with t ht1 ht2
      exact ⟨mem_interiorSimplex_iff.2 ⟨ht1, hr_sum t⟩, ht2⟩
    have hU_comp : HasDerivAt (fun t ↦ U (r t))
        ((localMetricH C γ p (semiDualPotential C γ (r t₀) p)).mulVec v) t₀ := by
      have hc := hU_deriv.comp_hasDerivAt t₀ hr_line
      rw [hdU_tang hv_mem] at hc
      exact hc
    have hUj_deriv (j : Fin m) : HasDerivAt (fun t ↦ U (r t) j)
        ((localMetricH C γ p (semiDualPotential C γ (r t₀) p)).mulVec v j) t₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        j).hasFDerivAt.comp_hasDerivAt t₀ hU_comp
    have hrj_deriv (j : Fin m) : HasDerivAt (fun t ↦ r t j) (v j) t₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
        j).hasFDerivAt.comp_hasDerivAt t₀ hr_line
    have hψ_eq : ψ =ᶠ[𝓝 t₀] fun t ↦ ∑ j, (U (r t) j - up j) * v j := by
      filter_upwards [hev_chart] with t ⟨ht_int, ht_g⟩
      obtain ⟨c, hc⟩ := gradLogPartitionA_eq_implies_sub_const C hγ hp_int
        (ht_g.trans (gradLogPartitionA_semiDualPotential ht_int hp_int C hγ).symm)
      simp only [ψ, vecDot_def, Pi.sub_apply]
      have hterm (j : Fin m) :
          (U (r t) j - up j) * v j = (semiDualPotential C γ (r t) p j - up j) * v j + c * v j := by
        have := hc j; linear_combination v j * this
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, mem_tangentSpace_iff.1 hv_mem,
        mul_zero, add_zero]
    have hψ_deriv :
        HasDerivAt ψ
          (∑ j, ∑ k, v j * (localMetricH C γ p (semiDualPotential C γ (r t₀) p) j k * v k))
          t₀ := by
      have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((hUj_deriv j).sub_const (up j)).mul_const (v j)
      refine (hsum_d.congr_of_eventuallyEq hψ_eq).congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hprod_deriv : HasDerivAt (fun t ↦ vecDot (U (r t) - up) (r t - r t₀)) (ψ t₀) t₀ := by
      simpa [ψ, vecDot_def] using HasDerivAt.fun_sum fun j _ ↦
        (((hUj_deriv j).sub_const (up j)).mul ((hrj_deriv j).sub_const (r t₀ j))).congr_deriv
          (by simp [hUr₀])
    have hbreg_deriv :
        HasDerivAt (fun t ↦ logPartitionA C γ p (U (r t)) -
            logPartitionA C γ p (semiDualPotential C γ (r t₀) p) -
            vecDot (r t₀) (U (r t) - semiDualPotential C γ (r t₀) p)) 0 t₀ := by
      have h1 : HasDerivAt (fun t ↦ logPartitionA C γ p (U (r t)))
          (vecDot (r t₀) ((localMetricH C γ p (semiDualPotential C γ (r t₀) p)).mulVec v)) t₀ := by
        refine ((hasFDerivAt_logPartitionA C hγ p
          (U (r t₀))).comp_hasDerivAt t₀ hU_comp).congr_deriv ?_
        simp only [hUr₀, gradLogPartitionA_semiDualPotential hr₀_int hp_int C hγ, vecDot_def,
          sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h2 : HasDerivAt (fun t ↦ vecDot (r t₀) (U (r t) - semiDualPotential C γ (r t₀) p))
          (vecDot (r t₀) ((localMetricH C γ p (semiDualPotential C γ (r t₀) p)).mulVec v)) t₀ := by
        simpa [vecDot_def] using HasDerivAt.fun_sum fun j _ ↦
          ((hUj_deriv j).sub_const _).const_mul (r t₀ j)
      have hd := (h1.sub_const (logPartitionA C γ p (semiDualPotential C γ (r t₀) p))).fun_sub h2
      simpa using hd
    refine ⟨?_, hψ_deriv⟩
    simpa using ((hprod_deriv.const_add (φ t₀)).fun_sub hbreg_deriv).congr_of_eventuallyEq
      (by filter_upwards [hev_chart] with t ⟨ht_int, ht_g⟩
          exact tcDivergence_eq_anchor_bregman ht_int hr₀_int hp_int C hγ ht_g)
  set L : ℝ := (γ * Real.exp (2 * M_C / γ) / ε) * l2NormSq v
  have hψ_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ψ t ≤ L * t := by
    have hd_all (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt (fun x ↦ L * x - ψ x)
          (L - ∑ j, ∑ k, v j * (localMetricH C γ p (semiDualPotential C γ (r s) p) j k * v k))
          s :=
      (by simpa using (hasDerivAt_id s).const_mul L : HasDerivAt (fun x : ℝ ↦ L * x) L s).fun_sub
        (hderivs hs).2
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hd_all s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_all s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd_all s (interior_subset hs)).deriv]
        have := localMetricH_quadraticForm_le_of_mem_interiorSimplexEps hC hγ hε
          (hr_mem (interior_subset hs)) hp hv_mem
        dsimp only [L]; linarith)
    have hge := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    have h0 : L * 0 - ψ 0 = 0 := by simp [ψ, r, up, vecDot_def]
    linarith
  have hφ_le : φ 1 ≤ 2⁻¹ * L := by
    have hd_all (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt (fun x ↦ 2⁻¹ * L * x ^ 2 - φ x) (L * s - ψ s) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2⁻¹ * L * x ^ 2) (L * s) s := by
        convert ((by simpa using (hasDerivAt_id s).fun_pow 2 :
          HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s).const_mul (2⁻¹ * L)) using 1; ring
      exact h1.fun_sub (hderivs hs).1
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hd_all s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_all s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd_all s (interior_subset hs)).deriv]; linarith [hψ_le (interior_subset hs)])
    have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have h0 : 2⁻¹ * L * (0 : ℝ) ^ 2 - φ 0 = 0 := by simp [φ, r]
    linarith
  have hr1 : r 1 = q := by ext j; simp [r, v]
  simpa [φ, hr1, L, v, mul_assoc] using hφ_le

end UniformInteriorCurvature

section HighTemperatureAndZeroCost

variable {m : ℕ}

/-- When $C = 0$, the self-optimal conditional softmax equals $p$:
$s_{ji}(\nu_{\gamma, p}) = p_j$ for all $j, i$. -/
theorem condSoftmax_zero_cost_self {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) {γ : ℝ} (hγ : 0 < γ) (j i₀ : Fin m) :
    condSoftmax 0 γ (semiDualPotential 0 γ p p) j i₀ = p j := by
  obtain ⟨_, hp1⟩ := mem_interiorSimplex_iff.1 hp
  set u := semiDualPotential 0 γ p p
  have hgrad := congrFun
    (gradLogPartitionA_semiDualPotential hp hp (0 : Matrix (Fin m) (Fin m) ℝ) hγ) j
  simp only [gradLogPartitionA_def] at hgrad
  have hindep (i' : Fin m) : condSoftmax 0 γ u j i' = condSoftmax 0 γ u j i₀ := by
    simp [condSoftmax_def]
  change ∑ i, p i * condSoftmax 0 γ u j i = p j at hgrad
  simp_rw [hindep, ← Finset.sum_mul, hp1, one_mul] at hgrad
  exact hgrad

/-- Exactness for $C = 0$:
$M_{\gamma, p}(\nu_{\gamma, p}) = \mathrm{Diag}(p) - p p^{\mathsf T}$ for every $\gamma > 0$. -/
theorem localCovarianceM_zero_cost_eq_multinomialCov {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) {γ : ℝ} (hγ : 0 < γ) :
    localCovarianceM 0 γ p (semiDualPotential 0 γ p p) = multinomialCov p := by
  obtain ⟨_, hp1⟩ := mem_interiorSimplex_iff.1 hp
  ext j k
  rw [localCovarianceM_apply_of_pos 0 hγ, multinomialCov_apply]
  simp_rw [condSoftmax_zero_cost_self hp hγ]
  rw [← Finset.sum_mul, hp1, one_mul]

/-- Exactness of $\gamma^{-1} H_{\gamma, p}$ for $C = 0$:
$\gamma^{-1} H_{\gamma, p}(\nu_{\gamma, p}) = (\mathrm{Diag}(p) - p p^{\mathsf T})^\dagger$. -/
theorem inv_smul_localMetricH_zero_cost_eq {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) {γ : ℝ} (hγ : 0 < γ) :
    γ⁻¹ • localMetricH 0 γ p (semiDualPotential 0 γ p p) =
      matrixMoorePenrose (multinomialCov p) := by
  rw [localMetricH_def, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul,
    localCovarianceM_zero_cost_eq_multinomialCov hp hγ]

/-- Explicit Fisher metric quadratic form of $(\mathrm{Diag}(p) - p p^{\mathsf T})^\dagger$ on
$\mathcal{T}$: $v^{\mathsf T} \Sigma(p)^\dagger v = \sum_j v_j^2 / p_j$. -/
theorem quadraticForm_matrixMoorePenrose_multinomialCov {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (∑ j, ∑ k, v j * (matrixMoorePenrose (multinomialCov p) j k * v k)) =
      ∑ j, v j ^ 2 / p j := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hv_sum : ∑ j, v j = 0 := mem_tangentSpace_iff.1 hv
  let c : ℝ := (∑ l, v l / p l) / (m : ℝ)
  let w : Fin m → ℝ := fun j ↦ v j / p j - c
  have hSigma_w : (multinomialCov p).mulVec w = v := by
    ext j
    simp only [Matrix.mulVec, dotProduct, multinomialCov_apply, w]
    have hdiag : (∑ k, (if j = k then p j else 0) * (v k / p k - c)) = v j - p j * c := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (by simp)]
      simp only [↓reduceIte]; field_simp [(hp0 j).ne']
    have hoff : (∑ k, (p j * p k) * (v k / p k - c)) = -p j * c := by
      have hterm (k : Fin m) : (p j * p k) * (v k / p k - c) = p j * v k - p j * c * p k := by
        field_simp [(hp0 k).ne']
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, hp1]; ring
    simp only [sub_mul, Finset.sum_sub_distrib, hdiag, hoff]; ring
  have hpinv_v : (matrixMoorePenrose (multinomialCov p)).mulVec v = w := by
    rw [← hSigma_w, ← localCovarianceM_zero_cost_eq_multinomialCov hp zero_lt_one]
    exact matrixMoorePenrose_mulVec_localCovarianceM 0 zero_lt_one hp _
      (sub_mean_mem_tangentSpace fun j ↦ v j / p j)
  have hdot : (∑ j, ∑ k, v j * (matrixMoorePenrose (multinomialCov p) j k * v k)) =
      ∑ j, v j * w j := by
    simp only [← hpinv_v, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [hdot]
  simp only [w, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv_sum, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Fisher metric quadratic form for $C = 0$:
for $p \in \Delta_m^\circ$, $\gamma > 0$, and $v \in \mathcal{T}$,
$v^{\mathsf T} (\gamma^{-1} H_{\gamma, p}(\nu_{\gamma, p})) v = \sum_j v_j^2 / p_j$. -/
theorem inv_smul_localMetricH_zero_cost_quadraticForm {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) {γ : ℝ} (hγ : 0 < γ)
    {v : Fin m → ℝ} (hv : v ∈ tangentSpace m) :
    (∑ j, ∑ k, v j * ((γ⁻¹ • localMetricH 0 γ p (semiDualPotential 0 γ p p)) j k * v k)) =
      ∑ j, v j ^ 2 / p j := by
  rw [inv_smul_localMetricH_zero_cost_eq hp hγ]
  exact quadraticForm_matrixMoorePenrose_multinomialCov hp hv

/-- High-temperature convergence of the self-plan $\Pi_\gamma^{p, p} \to p p^{\mathsf T}$
as $\gamma \to \infty$ (`appendix.tex:407`). -/
theorem tendsto_optimalPlan_self_atTop {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) :
    Filter.Tendsto (fun γ ↦ optimalPlan C γ p p) Filter.atTop
      (𝓝 (Matrix.vecMulVec p p)) := by
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  let P₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec p p
  have hP₀_mem : P₀ ∈ Matrix.transportPolytope p p :=
    Matrix.mem_transportPolytope.2 ⟨fun j i ↦ mul_nonneg (hp0 j).le (hp0 i).le,
      (Matrix.hasMarginals_def _ _ _).2
        ⟨fun j ↦ by simp [P₀, Matrix.vecMulVec_apply, ← Finset.mul_sum, hp1],
         fun i ↦ by simp [P₀, Matrix.vecMulVec_apply, ← Finset.sum_mul, hp1]⟩⟩
  let B : ℝ := ∑ j, ∑ i, |C j i|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hhell (γ : ℝ) (hγ : 0 < γ) (j i : Fin m) :
      (Real.sqrt (optimalPlan C γ p p j i) - Real.sqrt (p j * p i)) ^ 2 ≤ 2 * B / γ := by
    set P := optimalPlan C γ p p
    obtain ⟨hP0, hPm⟩ :=
      Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hp' hp' C γ)
    have hle :=
      isMinOn_iff.1 (optimalPlan_isMinOn_entropicTransportObjective hp' hp' C γ) P₀ hP₀_mem
    rw [Matrix.entropicTransportObjective_def, Matrix.entropicTransportObjective_def,
      Matrix.relEntropy_self, mul_zero, add_zero] at hle
    have hP₀_pos : ∀ j' i', 0 < P₀ j' i' := fun j' i' ↦ mul_pos (hp0 j') (hp0 i')
    have hrel_bound : Matrix.relEntropy P P₀ ≤ 2 * B / γ := by
      have hp_le1 (l : Fin m) : p l ≤ 1 :=
        (Finset.single_le_sum (fun k _ ↦ (hp0 k).le) (Finset.mem_univ l)).trans hp1.le
      have hcost_diff :
          (∑ j', ∑ i', C j' i' * P₀ j' i') - (∑ j', ∑ i', C j' i' * P j' i') ≤ 2 * B := by
        calc (∑ j', ∑ i', C j' i' * P₀ j' i') - (∑ j', ∑ i', C j' i' * P j' i')
          _ ≤ ∑ j', ∑ i', (|C j' i'| * 1 + |C j' i'| * 1) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_le_sum fun j' _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_le_sum fun i' _ ↦ ?_
              have hP_le1 : P j' i' ≤ 1 :=
                (Finset.single_le_sum (fun l _ ↦ hP0 j' l) (Finset.mem_univ i')).trans
                  (((Matrix.hasMarginals_def _ _ _).1 hPm).1 j' ▸ hp_le1 j')
              have hP₀_le1 : P₀ j' i' ≤ 1 := by
                dsimp only [P₀, Matrix.vecMulVec_apply]
                nlinarith [hp0 j', hp0 i', hp_le1 j', hp_le1 i']
              have h1 := neg_abs_le (C j' i')
              have h2 := le_abs_self (C j' i')
              nlinarith [hP0 j' i', (hP₀_pos j' i').le]
          _ = 2 * B := by dsimp only [B]; simp_rw [mul_one, ← two_mul, ← Finset.mul_sum]
      rw [le_div_iff₀ hγ]; linarith
    have hsingle : (Real.sqrt (P j i) - Real.sqrt (P₀ j i)) ^ 2 ≤
        ∑ j', ∑ i', (Real.sqrt (P j' i') - Real.sqrt (P₀ j' i')) ^ 2 :=
      (Finset.single_le_sum (f := fun i' ↦ (Real.sqrt (P j i') - Real.sqrt (P₀ j i')) ^ 2)
        (fun i' _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum
          (f := fun j' ↦ ∑ i', (Real.sqrt (P j' i') - Real.sqrt (P₀ j' i')) ^ 2)
          (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ sq_nonneg _) (Finset.mem_univ j))
    exact hsingle.trans ((Matrix.sum_sum_sq_sqrt_sub_sqrt_le_relEntropy hP0 hP₀_pos
      (hPm.sum_sum_eq.trans (Matrix.mem_transportPolytope.1 hP₀_mem).2.sum_sum_eq.symm)).trans
      hrel_bound)
  refine tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun i ↦ ?_
  have hsqrt_tendsto :
      Filter.Tendsto (fun γ ↦ Real.sqrt (optimalPlan C γ p p j i))
        Filter.atTop (𝓝 (Real.sqrt (p j * p i))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (2 * B / ε ^ 2 + 2), fun γ hγ ↦ ?_⟩
    have hγ_pos : 0 < γ := zero_lt_one.trans_le ((le_max_left _ _).trans hγ)
    have hγ2 : 2 * B / ε ^ 2 + 2 ≤ γ := (le_max_right _ _).trans hγ
    have hlt : 2 * B / γ < ε ^ 2 := by
      rw [div_lt_iff₀ hγ_pos]
      have h2 : 2 * B / ε ^ 2 < γ - 1 := by linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at h2
      nlinarith [sq_pos_of_pos hε]
    have habs : |Real.sqrt (optimalPlan C γ p p j i) - Real.sqrt (p j * p i)| < |ε| :=
      sq_lt_sq.1 ((hhell γ hγ_pos j i).trans_lt hlt)
    rw [Real.dist_eq]; rwa [abs_of_pos hε] at habs
  have hlim_sq := hsqrt_tendsto.pow 2
  rw [Real.sq_sqrt (mul_nonneg (hp0 j).le (hp0 i).le)] at hlim_sq
  simpa [Matrix.vecMulVec_apply] using hlim_sq.congr'
    (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ _
        exact Real.sq_sqrt ((Matrix.mem_transportPolytope.1
          (optimalPlan_mem_transportPolytope hp' hp' C γ)).1 j i))

/-- High-temperature convergence of $s_{ji}(\nu_{\gamma, p}) \to p_j$ as $\gamma \to \infty$
(`appendix.tex:407`). -/
theorem tendsto_condSoftmax_self_atTop {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) (j i : Fin m) :
    Filter.Tendsto (fun γ ↦ condSoftmax C γ (semiDualPotential C γ p p) j i)
      Filter.atTop (𝓝 (p j)) := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hdiv : Filter.Tendsto (fun γ ↦ (p i)⁻¹ * optimalPlan C γ p p j i)
      Filter.atTop (𝓝 (p j)) := by
    convert tendsto_const_nhds.mul
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_optimalPlan_self_atTop hp C) j) i) using 2
    rw [Matrix.vecMulVec_apply]
    field_simp [(hp0 i).ne']
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [optimalPlan_eq_mul_condSoftmax hp hp C hγ j i]; field_simp [(hp0 i).ne']

/-- High-temperature convergence $M_{\gamma, p}(\nu_{\gamma, p}) \to
\mathrm{Diag}(p) - p p^{\mathsf T}$ as $\gamma \to \infty$ (`appendix.tex:408`). -/
theorem tendsto_localCovarianceM_atTop {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) :
    Filter.Tendsto (fun γ ↦ localCovarianceM C γ p (semiDualPotential C γ p p))
      Filter.atTop (𝓝 (multinomialCov p)) := by
  obtain ⟨_, hp1⟩ := mem_interiorSimplex_iff.1 hp
  refine tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ ?_
  have hterm (i : Fin m) :
      Filter.Tendsto
        (fun γ ↦ p i *
          ((if j = k then condSoftmax C γ (semiDualPotential C γ p p) j i else 0) -
            condSoftmax C γ (semiDualPotential C γ p p) j i *
              condSoftmax C γ (semiDualPotential C γ p p) k i))
        Filter.atTop (𝓝 (p i * ((if j = k then p j else 0) - p j * p k))) := by
    refine (tendsto_const_nhds (x := p i)).mul (Filter.Tendsto.sub ?_ ?_)
    · by_cases hjk : j = k
      · subst hjk; simpa using tendsto_condSoftmax_self_atTop hp C j i
      · simp [hjk]
    · exact (tendsto_condSoftmax_self_atTop hp C j i).mul (tendsto_condSoftmax_self_atTop hp C k i)
  have hsum_lim :
      ∀ s : Finset (Fin m), Filter.Tendsto
        (fun γ ↦ ∑ i ∈ s, p i *
          ((if j = k then condSoftmax C γ (semiDualPotential C γ p p) j i else 0) -
            condSoftmax C γ (semiDualPotential C γ p p) j i *
              condSoftmax C γ (semiDualPotential C γ p p) k i))
        Filter.atTop (𝓝 (∑ i ∈ s, p i * ((if j = k then p j else 0) - p j * p k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  have hsum :
      Filter.Tendsto
        (fun γ ↦ ∑ i : Fin m, p i *
          ((if j = k then condSoftmax C γ (semiDualPotential C γ p p) j i else 0) -
            condSoftmax C γ (semiDualPotential C γ p p) j i *
              condSoftmax C γ (semiDualPotential C γ p p) k i))
        Filter.atTop (𝓝 (multinomialCov p j k)) := by
    convert hsum_lim Finset.univ using 2
    rw [multinomialCov_apply, ← Finset.sum_mul, hp1, one_mul]
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  exact (localCovarianceM_apply_of_pos C hγ p _ j k).symm

private def onesMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ _ ↦ 1

private lemma inv_add_onesMatrix_eq [NeZero m] {M : Matrix (Fin m) (Fin m) ℝ}
    (hM_symm : Mᵀ = M)
    (hM_ones : M.mulVec (onesVec m) = 0)
    (hMinv_ones : (matrixMoorePenrose M).mulVec (onesVec m) = 0)
    (hMinv_left : ∀ v ∈ tangentSpace m, (matrixMoorePenrose M).mulVec (M.mulVec v) = v) :
    (M + onesMatrix m)⁻¹ =
      matrixMoorePenrose M + ((m : ℝ) ^ 2)⁻¹ • onesMatrix m ∧
      (M + onesMatrix m).det ≠ 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  set A := M + onesMatrix m
  set B := matrixMoorePenrose M + ((m : ℝ) ^ 2)⁻¹ • onesMatrix m
  have hones_mulVec (v : Fin m → ℝ) : (onesMatrix m).mulVec v = (∑ k, v k) • onesVec m := by
    ext j; simp [onesMatrix, Matrix.mulVec, dotProduct]
  have hBA_vec (v : Fin m → ℝ) : B.mulVec (A.mulVec v) = v := by
    let c : ℝ := (∑ k, v k) / (m : ℝ)
    let w : Fin m → ℝ := fun j ↦ v j - c
    have hw_mem : w ∈ tangentSpace m := sub_mean_mem_tangentSpace v
    have hv_decomp : v = w + c • onesVec m := by ext j; simp [w]
    have hw_sum : ∑ k, w k = 0 := mem_tangentSpace_iff.1 hw_mem
    have hAv : A.mulVec v = M.mulVec w + ((m : ℝ) * c) • onesVec m := by
      rw [hv_decomp]
      simp only [A, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        hM_ones, hones_mulVec]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
        hw_sum, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hMw_sum : ∑ k, M.mulVec w k = 0 := by
      have hdot : dotProduct (onesVec m) (M.mulVec w) = 0 := by
        calc dotProduct (onesVec m) (M.mulVec w)
          _ = dotProduct (Mᵀ.mulVec (onesVec m)) w := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
                Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [hM_symm, hM_ones, zero_dotProduct]
      simpa [dotProduct] using hdot
    rw [hAv]
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      hMinv_left w hw_mem, hMinv_ones, hones_mulVec]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      hMw_sum, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hvj := congrFun hv_decomp j
    simp only [Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at hvj
    calc (w j + ((m : ℝ) ^ 2)⁻¹ * 0) + ((m : ℝ) * c) * (((m : ℝ) ^ 2)⁻¹ * (m : ℝ))
      _ = w j + c := by field_simp [hm_ne]; ring
      _ = v j := hvj.symm
  have hBA_mat : B * A = 1 := by
    ext j k
    have hcol := congrFun (hBA_vec (Pi.single k 1)) j
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
    simpa [Matrix.mul_apply, Matrix.one_apply] using hcol
  have hdet_mul : B.det * A.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hBA_mat
  exact ⟨Matrix.inv_eq_left_inv hBA_mat, right_ne_zero_of_mul_eq_one hdet_mul⟩

/-- High-temperature convergence of the normalized local metric (`\label{eq:high-hessian-app}`,
`appendix.tex:409-411`):
$\gamma^{-1} H_{\gamma, p}(\nu_{\gamma, p}) \to (\mathrm{Diag}(p) - p p^{\mathsf T})^\dagger$
as $\gamma \to \infty$. -/
theorem tendsto_inv_smul_localMetricH_atTop {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) :
    Filter.Tendsto (fun γ ↦ γ⁻¹ • localMetricH C γ p (semiDualPotential C γ p p))
      Filter.atTop (𝓝 (matrixMoorePenrose (multinomialCov p))) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  have hcov0 := (localCovarianceM_zero_cost_eq_multinomialCov hp zero_lt_one).symm
  let J : Matrix (Fin m) (Fin m) ℝ := onesMatrix m
  let S : Matrix (Fin m) (Fin m) ℝ := ((m : ℝ) ^ 2)⁻¹ • J
  have hinf := inv_add_onesMatrix_eq (localCovarianceM_transpose 0 1 p (semiDualPotential 0 1 p p))
    (localCovarianceM_mulVec_onesVec 0 1 p (semiDualPotential 0 1 p p))
    (matrixMoorePenrose_localCovarianceM_mulVec_onesVec 0 zero_lt_one hp _)
    (fun v hv ↦ matrixMoorePenrose_mulVec_localCovarianceM 0 zero_lt_one hp _ hv)
  rw [← hcov0] at hinf
  obtain ⟨hinv_inf, hdet_ne⟩ := hinf
  have hcont_det : Continuous (fun X : Matrix (Fin m) (Fin m) ℝ ↦ X.det) :=
    Continuous.matrix_det continuous_id
  have hcont_adj : Continuous (fun X : Matrix (Fin m) (Fin m) ℝ ↦ X.adjugate) := by
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    simp_rw [Matrix.adjugate_apply]
    refine hcont_det.comp (continuous_pi fun i ↦ continuous_pi fun l ↦ ?_)
    simp only [Matrix.updateRow_apply]
    by_cases hik : i = k
    · subst hik; simpa using continuous_const
    · simp only [hik, ↓reduceIte]; exact (continuous_apply l).comp (continuous_apply i)
  have hcont_inv : ContinuousAt Inv.inv (multinomialCov p + J) := by
    rw [show (Inv.inv : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) =
        fun X ↦ X.det⁻¹ • X.adjugate from
      funext fun X ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (hcont_det.continuousAt.inv₀ hdet_ne).smul hcont_adj.continuousAt
  have htend_sub :
      Filter.Tendsto
        (fun γ ↦ (localCovarianceM C γ p (semiDualPotential C γ p p) + J)⁻¹ - S)
        Filter.atTop (𝓝 (matrixMoorePenrose (multinomialCov p))) := by
    have heq_lim : (multinomialCov p + J)⁻¹ - S = matrixMoorePenrose (multinomialCov p) := by
      rw [hinv_inf, add_sub_cancel_right]
    rw [← heq_lim]
    exact (hcont_inv.tendsto.comp ((tendsto_localCovarianceM_atTop hp C).add
      tendsto_const_nhds)).sub (tendsto_const_nhds (x := S))
  refine htend_sub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hinv_γ := (inv_add_onesMatrix_eq
    (localCovarianceM_transpose C γ p (semiDualPotential C γ p p))
    (localCovarianceM_mulVec_onesVec C γ p (semiDualPotential C γ p p))
    (matrixMoorePenrose_localCovarianceM_mulVec_onesVec C hγ hp _)
    (fun v hv ↦ matrixMoorePenrose_mulVec_localCovarianceM C hγ hp _ hv)).1
  rw [hinv_γ, add_sub_cancel_right, localMetricH_def, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]

end HighTemperatureAndZeroCost

end Papers.arxiv_2610_30144

end
