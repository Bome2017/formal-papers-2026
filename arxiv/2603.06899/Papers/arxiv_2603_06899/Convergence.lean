module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cash Cherry, Samy Wu Fung, Luis Tenorio,
   Ebru Bozdağ, "A Gauss–Newton Method with No Additional PDE Solves Beyond Gradient Evaluation
   for Large-Scale PDE-Constrained Inverse Problems", arXiv:2603.06899 (v1),
   https://arxiv.org/abs/2603.06899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_06899.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Global Convergence Analysis of Gradient-Only Gauss–Newton (GOGN)

Formalization under standard Lean axioms of the spectral boundedness, descent geometry, search
cosine lower bounds, Zoutendijk summability, Wolfe step-length existence, and global
stationary-point convergence for the Gradient-Only Gauss–Newton (GOGN) method. Zero-misfit
discontinuity counterexamples and 2D multi-source convergence witnesses are formalized in
`Papers.arxiv_2603_06899.Witnesses`.

## Main declarations

- **GOGN Gram spectral bounds**: `gognGram_isSymm`,
  `gognGram_inSpectralInterval_of_sum_norm_sq_le`, `continuousOn_gognRow_of_pos`,
  `continuousOn_gognJacobian_of_pos`, `exists_isMaxOn_gognGram_norm_of_pos`,
  `exists_lsGognGram_inSpectralInterval_of_contDiffOn`,
  `exists_lsGognGram_inSpectralInterval_of_contDiff`,
  `exists_gognGram_inSpectralInterval_of_lipschitzGrad`.
- **Spectral sandwich, matrix inverse spectrum & descent bounds**:
  `gognHessian_inSpectralInterval`, `inSpectralInterval_inv`,
  `gognHessian_inv_inSpectralInterval`, `gognStep_eq_zero_of_grad_eq_zero`,
  `inner_grad_gognStep_eq_neg_quadForm`, `inner_grad_gognStep_le`,
  `inner_grad_gognStep_lt_zero`, `norm_gognStep_le`.
- **Search-angle cosine bounds & sublevel invariance**: `searchCosine`, `searchCosine_def`,
  `searchCosine_apply`, `gogn_searchCosine_ge`, `gogn_zoutendijk_ratio_ge`,
  `gogn_antitone_and_mem_sublevelSet_of_armijo`, `gogn_strict_decrease_of_armijo`.
- **Zoutendijk summability, global convergence & Wolfe step existence**:
  `gogn_summable_searchCosine_sq_mul_grad_norm_sq`, `gogn_tendsto_grad_norm_zero_of_gram_bound`,
  `lsGogn_tendsto_grad_norm_zero`, `lsGogn_tendsto_grad_norm_zero_strongWolfe`,
  `exists_lsGogn_strongWolfe_step`, `empirical_gogn_tendsto_grad_norm_zero`,
  `empirical_gogn_tendsto_grad_norm_zero_strongWolfe`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.06899v1`, §3.4):
- `\label{eq:reg_spectral_bounds}` and the Gram/Hessian/inverse spectral inequalities:
  `exists_isMaxOn_gognGram_norm_of_pos`, `exists_lsGognGram_inSpectralInterval_of_contDiffOn`,
  `exists_lsGognGram_inSpectralInterval_of_contDiff`,
  `exists_gognGram_inSpectralInterval_of_lipschitzGrad`, `gognHessian_inSpectralInterval`,
  `inSpectralInterval_inv`, `gognHessian_inv_inSpectralInterval`.
- Descent, search-angle cosine, and Zoutendijk estimates in the proof of
  `\label{thm:GOGN_convergence}`: `inner_grad_gognStep_le`, `inner_grad_gognStep_lt_zero`,
  `norm_gognStep_le`, `searchCosine`, `gogn_searchCosine_ge`,
  `gogn_antitone_and_mem_sublevelSet_of_armijo`, `gogn_summable_searchCosine_sq_mul_grad_norm_sq`.
- `\label{thm:GOGN_convergence}`: `lsGogn_tendsto_grad_norm_zero`,
  `lsGogn_tendsto_grad_norm_zero_strongWolfe`, `exists_lsGogn_strongWolfe_step`,
  `empirical_gogn_tendsto_grad_norm_zero`, `empirical_gogn_tendsto_grad_norm_zero_strongWolfe`.

## Formalization Notes

In §3.4 (`arXiv:2603.06899v1`), the intermediate proof step states that continuity of `∇ (φ i)` on
the compact sublevel set `C` makes `gognJacobian` continuous on `C` and attains
`max_{m ∈ C} ‖gognJacobian mᵀ * gognJacobian m‖₂`. When `C` contains zero-misfit points
`φ i m = 0`, `gognJacobian` need not admit any continuous extension to `C` and the Gram matrix norm
need not attain its supremum on `C` (formalized in `Papers.arxiv_2603_06899.Witnesses`:
`not_exists_continuousOn_gognJacobian_on_sublevelSet` and
`not_exists_isMaxOn_gognGram_on_sublevelSet`); see `README.md#formalization-notes`. Replacing
that intermediate step by a finite uniform spectral bound
(`exists_lsGognGram_inSpectralInterval_of_contDiffOn` and
`exists_gognGram_inSpectralInterval_of_lipschitzGrad`) establishes `\label{thm:GOGN_convergence}`
unconditionally without any `φ i m > 0` hypothesis.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_06899

/-! ### 1. GOGN Gram Spectral Bounds and Positive-Misfit Continuity -/

section GramSpectralBounds
variable {p n N : ℕ}

private lemma continuousOn_sum_univ {α : Type*} [TopologicalSpace α] {k : ℕ}
    {f : Fin k → α → ℝ} {s : Set α} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i, f i x) s := by
  suffices ∀ t : Finset (Fin k), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s from this Finset.univ
  intro t; induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hit ih =>
    exact ((hf i).add ih).congr fun x _ ↦ Finset.sum_insert hit

/-- Symmetry of the GOGN Gram matrix $J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m)$. -/
theorem gognGram_isSymm (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : ((gognJacobian φ m)ᵀ * gognJacobian φ m).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Any upper bound $M_J$ on $\sum_{i=1}^N \|g_i(m)\|^2$ places the GOGN Gram matrix
$J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m)$ in the Loewner spectral interval $[0, M_J]$. -/
theorem gognGram_inSpectralInterval_of_sum_norm_sq_le
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {m : EuclideanSpace ℝ (Fin p)} {M_J : ℝ}
    (hbound : ∑ i, ‖gognRow φ i m‖ ^ 2 ≤ M_J) :
    InSpectralInterval 0 M_J ((gognJacobian φ m)ᵀ * gognJacobian φ m) := by
  rw [inSpectralInterval_iff_quadForm (gognGram_isSymm φ m)]
  intro v
  have hlo : 0 ≤ v ⬝ᵥ (((gognJacobian φ m)ᵀ * gognJacobian φ m) *ᵥ v) := by
    simpa only [star_trivial] using (gognJacobian_gram_posSemidef φ m).dotProduct_mulVec_nonneg v
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)
  exact ⟨by simpa only [zero_mul] using hlo,
    (gognJacobian_gram_quadForm_le_sum_norm_sq φ m v).trans
      (mul_le_mul_of_nonneg_right hbound hv_nn)⟩

/-- Continuity of row `i` of the GOGN Jacobian on a set `C` where `φ i` is strictly positive and
both `φ i` and `∇ (φ i)` are continuous on `C`. -/
theorem continuousOn_gognRow_of_pos {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} {i : Fin N}
    (hφ : ContinuousOn (φ i) C) (hgrad : ContinuousOn (∇ (φ i)) C)
    (hpos : ∀ m ∈ C, 0 < φ i m) : ContinuousOn (gognRow φ i) C := by
  have hsqrt : ContinuousOn (fun m ↦ Real.sqrt (2 * φ i m)) C :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hφ)
  have hne : ∀ m ∈ C, Real.sqrt (2 * φ i m) ≠ 0 := fun m hm ↦
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos two_pos (hpos m hm)))
  exact ((hsqrt.inv₀ hne).smul hgrad).congr fun m hm ↦ gognRow_of_pos (hpos m hm)

/-- Continuity of `gognJacobian φ` on a set `C` where all misfits `φ i` are strictly positive and
both `φ i` and `∇ (φ i)` are continuous on `C`. -/
theorem continuousOn_gognJacobian_of_pos {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))}
    (hφ : ∀ i, ContinuousOn (φ i) C) (hgrad : ∀ i, ContinuousOn (∇ (φ i)) C)
    (hpos : ∀ i, ∀ m ∈ C, 0 < φ i m) : ContinuousOn (gognJacobian φ) C := by
  change ContinuousOn (fun m (i : Fin N) (j : Fin p) ↦ gognJacobian φ m i j) C
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [gognJacobian_apply]
  exact (continuous_apply j).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn
    (continuousOn_gognRow_of_pos (hφ i) (hgrad i) (hpos i)))

/-- Under positive-misfit continuity on a nonempty compact set `C`, `∑ i, ‖gognRow φ i m‖ ^ 2`
attains its maximum on `C`, placing `(gognJacobian φ m)ᵀ * gognJacobian φ m` uniformly in `[0, M_J]`
across `C`. -/
theorem exists_isMaxOn_gognGram_norm_of_pos {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} (hC : IsCompact C) (hne : C.Nonempty)
    (hφ : ∀ i, ContinuousOn (φ i) C) (hgrad : ∀ i, ContinuousOn (∇ (φ i)) C)
    (hpos : ∀ i, ∀ m ∈ C, 0 < φ i m) :
    ∃ mStar ∈ C,
      (∀ m ∈ C, ∑ i, ‖gognRow φ i m‖ ^ 2 ≤ ∑ i, ‖gognRow φ i mStar‖ ^ 2) ∧
      ∀ m ∈ C, InSpectralInterval 0 (∑ i, ‖gognRow φ i mStar‖ ^ 2)
        ((gognJacobian φ m)ᵀ * gognJacobian φ m) := by
  have hcont : ContinuousOn (fun m ↦ ∑ i, ‖gognRow φ i m‖ ^ 2) C :=
    continuousOn_sum_univ fun i ↦
      (continuous_norm.comp_continuousOn
        (continuousOn_gognRow_of_pos (hφ i) (hgrad i) (hpos i))).pow 2
  obtain ⟨mStar, hmStar, hmax⟩ := hC.exists_isMaxOn hne hcont
  exact ⟨mStar, hmStar, fun m hm ↦ hmax hm,
    fun m hm ↦ gognGram_inSpectralInterval_of_sum_norm_sq_le (hmax hm)⟩

/-- Unconditional uniform spectral bound on `(lsGognJacobian G d m)ᵀ * lsGognJacobian G d m` across
a compact set `C` contained in an open set `U` where all forward operators `G i` are $C^1$ (holding
without any positive-misfit assumption `experimentMisfit G d i m > 0`). -/
theorem exists_lsGognGram_inSpectralInterval_of_contDiffOn
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {C U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : IsOpen U) (hCU : C ⊆ U) (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) (hC : IsCompact C) :
    ∃ M_J ≥ 0, ∀ m ∈ C,
      InSpectralInterval 0 M_J ((lsGognJacobian G d m)ᵀ * lsGognJacobian G d m) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ hm ↦ False.elim hm⟩
  · let ψ : EuclideanSpace ℝ (Fin p) → ℝ := fun m ↦ ∑ i, ‖fderiv ℝ (G i) m‖ ^ 2
    have hψ_cont : ContinuousOn ψ C :=
      continuousOn_sum_univ fun i ↦
        ((continuous_norm.comp_continuousOn
          ((hG i).continuousOn_fderiv_of_isOpen hU le_rfl)).pow 2).mono hCU
    obtain ⟨mStar, _, hmax⟩ := hC.exists_isMaxOn hne hψ_cont
    refine ⟨ψ mStar, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun m hm ↦ ?_⟩
    rw [lsGognJacobian_eq_gognJacobian]
    refine gognGram_inSpectralInterval_of_sum_norm_sq_le ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      (hmax hm))
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_gognRow_experimentMisfit_le d
        (((hG i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hCU hm)))) 2

/-- Unconditional uniform spectral bound on `(lsGognJacobian G d m)ᵀ * lsGognJacobian G d m` across
any compact set `C` when all forward operators `G i` are globally $C^1$. -/
theorem exists_lsGognGram_inSpectralInterval_of_contDiff
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin p))}
    (hG : ∀ i, ContDiff ℝ 1 (G i)) (hC : IsCompact C) :
    ∃ M_J ≥ 0, ∀ m ∈ C,
      InSpectralInterval 0 M_J ((lsGognJacobian G d m)ᵀ * lsGognJacobian G d m) :=
  exists_lsGognGram_inSpectralInterval_of_contDiffOn d isOpen_univ (Set.subset_univ _)
    (fun i ↦ (hG i).contDiffOn) hC

private lemma exists_ball_subset_of_isCompact_subset_isOpen
    {C U : Set (EuclideanSpace ℝ (Fin p))} (hC : IsCompact C) (hne : C.Nonempty)
    (hU : IsOpen U) (hCU : C ⊆ U) : ∃ δ > 0, ∀ m ∈ C, Metric.ball m δ ⊆ U := by
  classical
  have hex : ∀ x : C, ∃ r > 0, Metric.ball (x : EuclideanSpace ℝ (Fin p)) r ⊆ U :=
    fun x ↦ Metric.isOpen_iff.mp hU x.1 (hCU x.2)
  let r : C → ℝ := fun x ↦ Classical.choose (hex x)
  have hr_pos : ∀ x : C, 0 < r x := fun x ↦ (Classical.choose_spec (hex x)).1
  have hr_sub : ∀ x : C, Metric.ball (x : EuclideanSpace ℝ (Fin p)) (r x) ⊆ U :=
    fun x ↦ (Classical.choose_spec (hex x)).2
  obtain ⟨s, hs_cov⟩ := hC.elim_finite_subcover
    (fun x : C ↦ Metric.ball (x : EuclideanSpace ℝ (Fin p)) (r x / 2))
    (fun _ ↦ Metric.isOpen_ball) fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x₀, hx₀_in⟩ := Set.mem_iUnion.mp (hs_cov hy₀)
  obtain ⟨hx₀_s, _⟩ := Set.mem_iUnion.mp hx₀_in
  have hs_ne : s.Nonempty := ⟨x₀, hx₀_s⟩
  refine ⟨s.inf' hs_ne (fun x ↦ r x / 2),
    (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ half_pos (hr_pos x), fun m hm z hz ↦ ?_⟩
  obtain ⟨x, hx_in⟩ := Set.mem_iUnion.mp (hs_cov hm)
  obtain ⟨hx_s, hm_ball⟩ := Set.mem_iUnion.mp hx_in
  refine hr_sub x (Metric.mem_ball.mpr ?_)
  calc dist z x.1 ≤ dist z m + dist m x.1 := dist_triangle z m x.1
    _ < r x / 2 + r x / 2 := add_lt_add
        (lt_of_lt_of_le (Metric.mem_ball.mp hz) (Finset.inf'_le _ hx_s))
        (Metric.mem_ball.mp hm_ball)
    _ = r x := add_halves (r x)

private lemma self_bounding_norm_sq_div_le {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {δ G : ℝ} {L : NNReal}
    (hδ : 0 < δ) (hG : ‖∇ ψ m‖ ≤ G) (hG_nn : 0 ≤ G)
    (hpos : 0 < ψ m) (hnonneg : ∀ x ∈ Metric.ball m δ, 0 ≤ ψ x)
    (hdiff : ∀ x ∈ Metric.ball m δ, DifferentiableAt ℝ ψ x)
    (hlip : LipschitzOnWith L (∇ ψ) (Metric.ball m δ)) :
    ‖∇ ψ m‖ ^ 2 / (2 * ψ m) ≤ (L : ℝ) + 1 + (2 / δ) * G := by
  let g := ∇ ψ m
  let L' : ℝ := (L : ℝ) + 1
  have hL'_pos : 0 < L' := by dsimp [L']; positivity
  have h2G_nn : 0 ≤ (2 / δ) * G := mul_nonneg (div_nonneg zero_le_two hδ.le) hG_nn
  by_cases hg0 : g = 0
  · change ‖g‖ ^ 2 / (2 * ψ m) ≤ L' + (2 / δ) * G
    rw [hg0, norm_zero, zero_pow two_ne_zero, zero_div]; linarith
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let u : EuclideanSpace ℝ (Fin p) := ‖g‖⁻¹ • g
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
    have hgu : ⟪g, u⟫_ℝ = ‖g‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hg_pos.ne']
    have hlip_norm : ∀ x ∈ Metric.ball m δ, ∀ y ∈ Metric.ball m δ,
        ‖∇ ψ x - ∇ ψ y‖ ≤ L' * ‖x - y‖ := fun x hx y hy ↦ by
      have h1 := hlip.dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [L']; linarith) (norm_nonneg _))
    have hstep_bound : ∀ t : ℝ, 0 ≤ t → t < δ → t * ‖g‖ - (L' / 2) * t ^ 2 ≤ ψ m := by
      intro t ht0 htδ
      let y := m - t • u
      have hym : y - m = -(t • u) := sub_sub_cancel_left m (t • u)
      have hy_norm : ‖y - m‖ = t := by
        rw [hym, norm_neg, norm_smul, Real.norm_of_nonneg ht0, hu_norm, mul_one]
      have hy_ball : y ∈ Metric.ball m δ := by
        rw [Metric.mem_ball, dist_eq_norm, hy_norm]; exact htδ
      have hdesc := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
        (convex_ball m δ) hdiff hlip_norm (Metric.mem_ball_self hδ) hy_ball
      have hinner : ⟪g, y - m⟫_ℝ = -(t * ‖g‖) := by
        rw [hym, inner_neg_right, inner_smul_right, hgu]
      rw [hinner, hy_norm] at hdesc; linarith [hnonneg y hy_ball]
    change ‖g‖ ^ 2 / (2 * ψ m) ≤ L' + (2 / δ) * G
    by_cases hshort : ‖g‖ / L' ≤ δ / 2
    · have hb := hstep_bound (‖g‖ / L') (div_nonneg hg_pos.le hL'_pos.le) (by linarith)
      have hsimp : (‖g‖ / L') * ‖g‖ - (L' / 2) * (‖g‖ / L') ^ 2 = ‖g‖ ^ 2 / (2 * L') := by
        field_simp [hL'_pos.ne']; ring
      rw [hsimp, div_le_iff₀ (mul_pos two_pos hL'_pos)] at hb
      have hdiv : ‖g‖ ^ 2 / (2 * ψ m) ≤ L' := by
        rw [div_le_iff₀ (mul_pos two_pos hpos)]; linarith
      linarith
    · push Not at hshort
      have hg_gt : L' * (δ / 2) < ‖g‖ := by
        rw [mul_comm]; exact (lt_div_iff₀ hL'_pos).mp hshort
      have hb := hstep_bound (δ / 2) (by positivity) (by linarith)
      have hφ_lo : (δ / 4) * ‖g‖ ≤ ψ m := by
        have hmul : (δ / 4) * (L' * (δ / 2)) ≤ (δ / 4) * ‖g‖ :=
          mul_le_mul_of_nonneg_left hg_gt.le (by positivity)
        linarith
      have hmul_g : (δ / 4) * ‖g‖ ^ 2 ≤ G * ψ m := calc
        (δ / 4) * ‖g‖ ^ 2 = ((δ / 4) * ‖g‖) * ‖g‖ := by ring
        _ ≤ ψ m * ‖g‖ := mul_le_mul_of_nonneg_right hφ_lo hg_pos.le
        _ ≤ ψ m * G := mul_le_mul_of_nonneg_left hG hpos.le
        _ = G * ψ m := mul_comm _ _
      have hdiv : ‖g‖ ^ 2 / (2 * ψ m) ≤ (2 / δ) * G := by
        rw [div_le_iff₀ (mul_pos two_pos hpos),
          show (2 / δ) * G * (2 * ψ m) = (4 / δ) * (G * ψ m) by ring]
        have hscale := mul_le_mul_of_nonneg_left hmul_g (show 0 ≤ 4 / δ by positivity)
        have hcancel : (4 / δ) * ((δ / 4) * ‖g‖ ^ 2) = ‖g‖ ^ 2 := by field_simp [hδ.ne']
        rwa [hcancel] at hscale
      linarith

/-- Unconditional uniform spectral bound on `(gognJacobian φ m)ᵀ * gognJacobian φ m` across a
compact set `C` contained in an open set `U` where each component misfit `φ i` is nonnegative and
differentiable with Lipschitz-continuous gradient (requiring no positive-misfit assumption). -/
theorem exists_gognGram_inSpectralInterval_of_lipschitzGrad
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ}
    {C U : Set (EuclideanSpace ℝ (Fin p))} {Lφ : Fin N → NNReal}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hnonneg : ∀ i, ∀ x ∈ U, 0 ≤ φ i x)
    (hdiff : ∀ i, DifferentiableOn ℝ (φ i) U)
    (hlip : ∀ i, LipschitzOnWith (Lφ i) (∇ (φ i)) U) :
    ∃ M_J ≥ 0, ∀ m ∈ C,
      InSpectralInterval 0 M_J ((gognJacobian φ m)ᵀ * gognJacobian φ m) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ hm ↦ False.elim hm⟩
  · obtain ⟨δ, hδ, hball_sub⟩ := exists_ball_subset_of_isCompact_subset_isOpen hC hne hU hCU
    have hex_G : ∀ i : Fin N, ∃ G_i ≥ 0, ∀ m ∈ C, ‖∇ (φ i) m‖ ≤ G_i := fun i ↦ by
      obtain ⟨m_i, _, hmax_i⟩ := hC.exists_isMaxOn hne
        (continuous_norm.comp_continuousOn ((hlip i).continuousOn.mono hCU))
      exact ⟨‖∇ (φ i) m_i‖, norm_nonneg _, fun m hm ↦ hmax_i hm⟩
    classical
    let Gmax : Fin N → ℝ := fun i ↦ Classical.choose (hex_G i)
    have hG_nn : ∀ i, 0 ≤ Gmax i := fun i ↦ (Classical.choose_spec (hex_G i)).1
    have hG_le : ∀ i, ∀ m ∈ C, ‖∇ (φ i) m‖ ≤ Gmax i :=
      fun i ↦ (Classical.choose_spec (hex_G i)).2
    let B : Fin N → ℝ := fun i ↦ (Lφ i : ℝ) + 1 + (2 / δ) * Gmax i
    have hB_nn : ∀ i, 0 ≤ B i := fun i ↦ by
      have h1 : 0 ≤ (2 / δ) * Gmax i := mul_nonneg (div_nonneg zero_le_two hδ.le) (hG_nn i)
      dsimp [B]; positivity
    refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ ↦ hB_nn i, fun m hm ↦ ?_⟩
    refine gognGram_inSpectralInterval_of_sum_norm_sq_le (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hle : φ i m ≤ 0
    · rw [gognRow_of_nonpos hle, norm_zero, zero_pow two_ne_zero]; exact hB_nn i
    · have hpos : 0 < φ i m := not_le.mp hle
      rw [gognRow_of_pos hpos, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt (mul_nonneg zero_le_two hpos.le), ← div_eq_inv_mul]
      exact self_bounding_norm_sq_div_le hδ (hG_le i m hm) (hG_nn i) hpos
        (fun x hx ↦ hnonneg i x (hball_sub m hm hx))
        (fun x hx ↦ (hdiff i).differentiableAt (hU.mem_nhds (hball_sub m hm hx)))
        ((hlip i).mono (hball_sub m hm))

end GramSpectralBounds

/-! ### 2. GOGN Hessian Spectral Sandwich, Matrix Inverse Spectrum, and Descent Bounds -/

section SpectralAndDescent
variable {p N : ℕ}

private lemma ofLp_dotProduct_self (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Loewner spectral sandwich for the regularized GOGN Hessian: if
$0 \preceq J^{\mathrm{GO}}(m)^\top J^{\mathrm{GO}}(m) \preceq M_J I$ and
$\mu I \preceq \nabla^2 R(m) \preceq M I$, then
$\mu I \preceq H^{\mathrm{GO}}(m) \preceq (M + M_J) I$. -/
theorem gognHessian_inSpectralInterval
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {μ M M_J : ℝ}
    (hJ : InSpectralInterval 0 M_J ((gognJacobian φ m)ᵀ * gognJacobian φ m))
    (hR : InSpectralInterval μ M (Optimization.hessianMatrix R m)) :
    InSpectralInterval μ (M + M_J) (gognHessian φ R m) := by
  rw [gognHessian_def]; simpa only [zero_add, add_comm M_J M] using hJ.add hR

/-- Inversion reverses a positive Loewner spectral interval: for any matrix
$H \in \mathbb{R}^{p \times p}$ satisfying $\mu I \preceq H \preceq \Lambda I$ with
$0 < \mu \le \Lambda$, its inverse satisfies $\Lambda^{-1} I \preceq H^{-1} \preceq \mu^{-1} I$. -/
theorem inSpectralInterval_inv {μ Λ : ℝ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : InSpectralInterval μ Λ H) (hμ : 0 < μ) (hμΛ : μ ≤ Λ) :
    InSpectralInterval Λ⁻¹ μ⁻¹ H⁻¹ := by
  have hΛ : 0 < Λ := lt_of_lt_of_le hμ hμΛ
  have hSymm : H.IsSymm := hH.isSymm
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp (hH.isUnit hμ)
  have hInvSymm : (H⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  have hquad := (inSpectralInterval_iff_quadForm hSymm).mp hH
  rw [inSpectralInterval_iff_quadForm hInvSymm]
  intro v
  let w : Fin p → ℝ := H⁻¹ *ᵥ v
  have hHw : H *ᵥ w = v := by
    change H *ᵥ (H⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hvHw : v ⬝ᵥ w = w ⬝ᵥ (H *ᵥ w) := by rw [hHw, dotProduct_comm]
  constructor
  · let c : ℝ := Λ / 2
    have hc : 0 < c := by dsimp [c]; positivity
    let S : Matrix (Fin p) (Fin p) ℝ := H - c • 1
    have hSSymm : S.IsSymm := hSymm.sub (Matrix.isSymm_one.smul c)
    have hS_bounds : ∀ x : Fin p → ℝ,
        -c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) ∧ x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x) := fun x ↦ by
      have hx := hquad x
      have hx_lo : 0 ≤ x ⬝ᵥ (H *ᵥ x) :=
        (mul_nonneg hμ.le (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j))).trans hx.1
      have hSx : x ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (H *ᵥ x) - c * (x ⬝ᵥ x) := by
        simp [S, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
      rw [hSx]; exact ⟨by linarith, by dsimp [c] at *; linarith [hx.2]⟩
    let u : Fin p → ℝ := S *ᵥ w
    let z : Fin p → ℝ := c • w
    have hhi := (hS_bounds (u + z)).2
    have hlo := (hS_bounds (u - z)).1
    have hSymm_uz : z ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (S *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSSymm.eq, dotProduct_comm]
    have hSz : S *ᵥ z = c • u := by simp [z, u, Matrix.mulVec_smul]
    have hpol_lhs : (u + z) ⬝ᵥ (S *ᵥ (u + z)) - (u - z) ⬝ᵥ (S *ᵥ (u - z)) =
        4 * c * (u ⬝ᵥ u) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub, hSymm_uz, hSz, dotProduct_smul, smul_eq_mul]
      ring
    have hpol_rhs : (u + z) ⬝ᵥ (u + z) + (u - z) ⬝ᵥ (u - z) =
        2 * (u ⬝ᵥ u) + 2 * c ^ 2 * (w ⬝ᵥ w) := by
      simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
        dotProduct_comm z u, z, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hu_le : u ⬝ᵥ u ≤ c ^ 2 * (w ⬝ᵥ w) := by nlinarith [hhi, hlo, hpol_lhs, hpol_rhs, hc]
    have hu_exp : u ⬝ᵥ u = v ⬝ᵥ v - Λ * (v ⬝ᵥ w) + c ^ 2 * (w ⬝ᵥ w) := by
      have hu_eq : u = v - c • w := by simp [u, S, Matrix.sub_mulVec, Matrix.smul_mulVec, hHw]
      simp only [hu_eq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm w v]
      dsimp [c]; ring
    exact (inv_mul_le_iff₀ hΛ).mpr (by linarith [hu_le, hu_exp])
  · have hdiff_nn : 0 ≤ (v - μ • w) ⬝ᵥ (v - μ • w) :=
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg ((v - μ • w) j)
    have hexp : (v - μ • w) ⬝ᵥ (v - μ • w) =
        v ⬝ᵥ v - 2 * μ * (v ⬝ᵥ w) + μ * (μ * (w ⬝ᵥ w)) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm w v]
      ring
    have hmul_lo : μ * (μ * (w ⬝ᵥ w)) ≤ μ * (v ⬝ᵥ w) :=
      mul_le_mul_of_nonneg_left (hvHw ▸ (hquad w).1) hμ.le
    exact (le_inv_mul_iff₀ hμ).mpr (by linarith [hdiff_nn, hexp, hmul_lo])

/-- Inverse spectral bounds $(M + M_J)^{-1} I \preceq (H^{\mathrm{GO}}(m))^{-1} \preceq \mu^{-1} I$
for the GOGN Hessian when $\mu I \preceq H^{\mathrm{GO}}(m) \preceq (M + M_J) I$. -/
theorem gognHessian_inv_inSpectralInterval
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {μ M M_J : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hH : InSpectralInterval μ (M + M_J) (gognHessian φ R m)) :
    InSpectralInterval (M + M_J)⁻¹ μ⁻¹ (gognHessian φ R m)⁻¹ :=
  inSpectralInterval_inv hH hμ (by linarith)

/-- At a stationary point `∇ (empiricalObjective φ R) m = 0`, the GOGN step vanishes. -/
theorem gognStep_eq_zero_of_grad_eq_zero
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hg : ∇ (empiricalObjective φ R) m = 0) :
    gognStep φ R m = 0 := by
  rw [gognStep_def, hg, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]

/-- Exact quadratic-form representation of the directional slope
`⟪∇ F(m), p^GO(m)⟫ = -∇ F(m)ᵀ (H^GO(m))⁻¹ ∇ F(m)`. -/
theorem inner_grad_gognStep_eq_neg_quadForm
    (φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ) (R : EuclideanSpace ℝ (Fin p) → ℝ)
    (m : EuclideanSpace ℝ (Fin p)) :
    ⟪∇ (empiricalObjective φ R) m, gognStep φ R m⟫_ℝ =
      -((∇ (empiricalObjective φ R) m).ofLp ⬝ᵥ
        ((gognHessian φ R m)⁻¹ *ᵥ (∇ (empiricalObjective φ R) m).ofLp)) := by
  rw [gognStep_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- Quantitative descent bound for the GOGN step:
$\langle \nabla F(m), p^{\mathrm{GO}}(m) \rangle \le -\frac{1}{M + M_J} \|\nabla F(m)\|^2$. -/
theorem inner_grad_gognStep_le
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {μ M M_J : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hH : InSpectralInterval μ (M + M_J) (gognHessian φ R m)) :
    ⟪∇ (empiricalObjective φ R) m, gognStep φ R m⟫_ℝ ≤
      -(1 / (M + M_J)) * ‖∇ (empiricalObjective φ R) m‖ ^ 2 := by
  let g := ∇ (empiricalObjective φ R) m
  have hInv := gognHessian_inv_inSpectralInterval hμ hμM hMJ hH
  have hlo := ((inSpectralInterval_iff_quadForm hInv.isSymm).mp hInv g.ofLp).1
  rw [ofLp_dotProduct_self] at hlo
  rw [inner_grad_gognStep_eq_neg_quadForm, one_div]
  change -(g.ofLp ⬝ᵥ ((gognHessian φ R m)⁻¹ *ᵥ g.ofLp)) ≤ -(M + M_J)⁻¹ * ‖g‖ ^ 2
  linarith

/-- Strict descent property $\langle \nabla F(m), p^{\mathrm{GO}}(m) \rangle < 0$ at every
non-stationary point $\nabla F(m) \neq 0$. -/
theorem inner_grad_gognStep_lt_zero
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {μ M M_J : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hH : InSpectralInterval μ (M + M_J) (gognHessian φ R m))
    (hg : ∇ (empiricalObjective φ R) m ≠ 0) :
    ⟪∇ (empiricalObjective φ R) m, gognStep φ R m⟫_ℝ < 0 := by
  have hle := inner_grad_gognStep_le hμ hμM hMJ hH
  have hpos : 0 < (1 / (M + M_J)) * ‖∇ (empiricalObjective φ R) m‖ ^ 2 :=
    mul_pos (div_pos one_pos (by linarith)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  linarith

/-- Euclidean norm upper bound $\|p^{\mathrm{GO}}(m)\| \le \frac{1}{\mu} \|\nabla F(m)\|$. -/
theorem norm_gognStep_le
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {μ M M_J : ℝ}
    (hμ : 0 < μ) (hH : InSpectralInterval μ (M + M_J) (gognHessian φ R m)) :
    ‖gognStep φ R m‖ ≤ (1 / μ) * ‖∇ (empiricalObjective φ R) m‖ := by
  let d := gognStep φ R m
  let g := ∇ (empiricalObjective φ R) m
  by_cases hd0 : d = 0
  · change ‖d‖ ≤ (1 / μ) * ‖g‖
    rw [hd0, norm_zero]; exact mul_nonneg (div_nonneg zero_le_one hμ.le) (norm_nonneg _)
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hdet : IsUnit (gognHessian φ R m).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hH.isUnit hμ)
    have hHd : gognHessian φ R m *ᵥ d.ofLp = -g.ofLp := by
      change gognHessian φ R m *ᵥ (gognStep φ R m).ofLp = -g.ofLp
      rw [gognStep_ofLp, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hlo := ((inSpectralInterval_iff_quadForm hH.isSymm).mp hH d.ofLp).1
    have hquad_eq : d.ofLp ⬝ᵥ (gognHessian φ R m *ᵥ d.ofLp) = -⟪g, d⟫_ℝ := by
      rw [hHd, dotProduct_neg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    rw [ofLp_dotProduct_self, hquad_eq] at hlo
    have hcs : -⟪g, d⟫_ℝ ≤ ‖g‖ * ‖d‖ := by linarith [(abs_le.mp (abs_real_inner_le_norm g d)).1]
    have hμd_le : μ * ‖d‖ ≤ ‖g‖ := by nlinarith [hlo.trans hcs]
    change ‖d‖ ≤ (1 / μ) * ‖g‖
    rw [one_div_mul_eq_div, le_div_iff₀ hμ, mul_comm]; exact hμd_le

end SpectralAndDescent

/-! ### 3. Search-Angle Cosine Bounds and Sublevel Set Invariance -/

section SearchCosineAndSublevel
variable {p N : ℕ}

/-- Cosine of the angle between the steepest-descent direction `-g` and search direction `d`:
$\cos \theta = \frac{-\langle g, d \rangle}{\|d\| \, \|g\|}$. -/
noncomputable def searchCosine (g d : EuclideanSpace ℝ (Fin p)) : ℝ :=
  -⟪g, d⟫_ℝ / (‖d‖ * ‖g‖)

theorem searchCosine_def (g d : EuclideanSpace ℝ (Fin p)) :
    searchCosine g d = -⟪g, d⟫_ℝ / (‖d‖ * ‖g‖) := rfl

@[simp, grind =]
theorem searchCosine_apply (g d : EuclideanSpace ℝ (Fin p)) :
    searchCosine g d = -⟪g, d⟫_ℝ / (‖d‖ * ‖g‖) := rfl

/-- Uniform positive lower bound $\cos \theta \ge \frac{\mu}{M + M_J} > 0$ and Zoutendijk ratio
identity $\cos^2 \theta \, \|\nabla F(m)\|^2 = \langle \nabla F(m), p^{\mathrm{GO}}(m) \rangle^2
/ \|p^{\mathrm{GO}}(m)\|^2$ at any non-stationary point $\nabla F(m) \neq 0$. -/
theorem gogn_searchCosine_ge
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {μ M M_J : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hH : InSpectralInterval μ (M + M_J) (gognHessian φ R m))
    (hg : ∇ (empiricalObjective φ R) m ≠ 0) :
    μ / (M + M_J) ≤ searchCosine (∇ (empiricalObjective φ R) m) (gognStep φ R m) ∧
      0 < searchCosine (∇ (empiricalObjective φ R) m) (gognStep φ R m) ∧
      (searchCosine (∇ (empiricalObjective φ R) m) (gognStep φ R m)) ^ 2 *
          ‖∇ (empiricalObjective φ R) m‖ ^ 2 =
        ⟪∇ (empiricalObjective φ R) m, gognStep φ R m⟫_ℝ ^ 2 / ‖gognStep φ R m‖ ^ 2 := by
  let g := ∇ (empiricalObjective φ R) m
  let d := gognStep φ R m
  have hM_pos : 0 < M + M_J := by linarith
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hdesc_lt : ⟪g, d⟫_ℝ < 0 := inner_grad_gognStep_lt_zero hμ hμM hMJ hH hg
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr fun hd0 ↦ by
    rw [hd0, inner_zero_right] at hdesc_lt; exact lt_irrefl 0 hdesc_lt
  have hnum : (1 / (M + M_J)) * ‖g‖ ^ 2 ≤ -⟪g, d⟫_ℝ := by
    linarith [inner_grad_gognStep_le hμ hμM hMJ hH]
  have hden : ‖d‖ * ‖g‖ ≤ (1 / μ) * ‖g‖ ^ 2 := by
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right (norm_gognStep_le hμ hH) hg_pos.le
  have hcos_ge : μ / (M + M_J) ≤ searchCosine g d := by
    rw [searchCosine_def, le_div_iff₀ (mul_pos hd_pos hg_pos)]
    calc (μ / (M + M_J)) * (‖d‖ * ‖g‖)
        ≤ (μ / (M + M_J)) * ((1 / μ) * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hden (div_nonneg hμ.le hM_pos.le)
      _ = (1 / (M + M_J)) * ‖g‖ ^ 2 := by field_simp [hμ.ne', hM_pos.ne']
      _ ≤ -⟪g, d⟫_ℝ := hnum
  have hratio : (searchCosine g d) ^ 2 * ‖g‖ ^ 2 = ⟪g, d⟫_ℝ ^ 2 / ‖d‖ ^ 2 := by
    rw [searchCosine_def]; field_simp [hd_pos.ne', hg_pos.ne']
  exact ⟨hcos_ge, (div_pos hμ hM_pos).trans_le hcos_ge, hratio⟩

/-- Quantitative Zoutendijk lower bound
$(\frac{\mu}{M + M_J})^2 \|\nabla F(m)\|^2 \le \frac{\langle \nabla F(m), p^{\mathrm{GO}}(m)
\rangle^2}{\|p^{\mathrm{GO}}(m)\|^2}$ at any non-stationary point. -/
theorem gogn_zoutendijk_ratio_ge
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {μ M M_J : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hH : InSpectralInterval μ (M + M_J) (gognHessian φ R m))
    (hg : ∇ (empiricalObjective φ R) m ≠ 0) :
    (μ / (M + M_J)) ^ 2 * ‖∇ (empiricalObjective φ R) m‖ ^ 2 ≤
      ⟪∇ (empiricalObjective φ R) m, gognStep φ R m⟫_ℝ ^ 2 / ‖gognStep φ R m‖ ^ 2 := by
  obtain ⟨hcos_ge, _, hratio⟩ := gogn_searchCosine_ge hμ hμM hMJ hH hg
  rw [← hratio]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hμ.le (by linarith)) hcos_ge 2) (sq_nonneg _)

/-- Under Armijo sufficient decrease (`0 ≤ c₁`), GOGN iterates produce a nonincreasing objective
sequence and remain inside the initial sublevel set `Optimization.sublevelSet F m₀`. -/
theorem gogn_antitone_and_mem_sublevelSet_of_armijo
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU_open : IsOpen U) (hCU : Optimization.sublevelSet (empiricalObjective φ R) m₀ ⊆ U)
    (hF_diff : DifferentiableOn ℝ (empiricalObjective φ R) U)
    {μ M M_J : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hJ_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval 0 M_J ((gognJacobian φ x)ᵀ * gognJacobian φ x))
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ : ℝ}
    (hm₀ : m 0 = m₀) (hm_step : ∀ k, m (k + 1) = gognUpdate φ R (m k) (α k)) (hc₁ : 0 ≤ c₁)
    (harm : ∀ k, Optimization.SatisfiesArmijo
      (fun t ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k))) c₁ (α k)) :
    Antitone (fun k ↦ empiricalObjective φ R (m k)) ∧
      ∀ k, m k ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀ := by
  let F := empiricalObjective φ R
  have hstep_le : ∀ k, m k ∈ Optimization.sublevelSet F m₀ → F (m (k + 1)) ≤ F (m k) :=
    fun k hmk ↦ by
      have hdiff_k : DifferentiableAt ℝ F (m k) :=
        hF_diff.differentiableAt (hU_open.mem_nhds (hCU hmk))
      have hd0 : HasDerivAt (fun t : ℝ ↦ F (m k + t • gognStep φ R (m k)))
          ⟪∇ F (m k), gognStep φ R (m k)⟫_ℝ (0 : ℝ) := by
        simpa only [zero_smul, add_zero] using Optimization.hasDerivAt_line_eq_inner_gradient
          (x := m k) (d := gognStep φ R (m k)) (t := 0) (by simpa using hdiff_k)
      have hH_k := gognHessian_inSpectralInterval (hJ_spec (m k) hmk) (hR_spec (m k) hmk)
      have hdesc_le : ⟪∇ F (m k), gognStep φ R (m k)⟫_ℝ ≤ 0 :=
        (inner_grad_gognStep_le hμ hμM hMJ hH_k).trans (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))) (sq_nonneg _))
      have hle0 := (harm k).le_zero hc₁ (hd0.deriv ▸ hdesc_le)
      rw [hm_step k, gognUpdate_apply]
      simpa only [zero_smul, add_zero] using hle0
  have hmem : ∀ k, m k ∈ Optimization.sublevelSet F m₀ := fun k ↦ by
    induction k with
    | zero => rw [hm₀]; exact Optimization.self_mem_sublevelSet F m₀
    | succ k ih =>
      rw [Optimization.mem_sublevelSet_iff] at ih ⊢
      exact (hstep_le k ih).trans ih
  exact ⟨antitone_nat_of_succ_le fun k ↦ hstep_le k (hmem k), hmem⟩

/-- Strict single-step objective decrease `F (gognUpdate φ R m α) < F m` under Armijo (`0 < c₁`)
at any non-stationary point `∇ F m ≠ 0`. -/
theorem gogn_strict_decrease_of_armijo
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m : EuclideanSpace ℝ (Fin p)} (hdiff : DifferentiableAt ℝ (empiricalObjective φ R) m)
    {μ M M_J : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hH : InSpectralInterval μ (M + M_J) (gognHessian φ R m))
    (hg : ∇ (empiricalObjective φ R) m ≠ 0) {α c₁ : ℝ} (hc₁ : 0 < c₁)
    (harm : Optimization.SatisfiesArmijo
      (fun t ↦ empiricalObjective φ R (m + t • gognStep φ R m)) c₁ α) :
    empiricalObjective φ R (gognUpdate φ R m α) < empiricalObjective φ R m := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ empiricalObjective φ R (m + t • gognStep φ R m))
      ⟪∇ (empiricalObjective φ R) m, gognStep φ R m⟫_ℝ (0 : ℝ) := by
    simpa only [zero_smul, add_zero] using Optimization.hasDerivAt_line_eq_inner_gradient
      (x := m) (d := gognStep φ R m) (t := 0) (by simpa using hdiff)
  have hlt := harm.lt_zero hc₁ (hd0.deriv ▸ inner_grad_gognStep_lt_zero hμ hμM hMJ hH hg)
  rw [gognUpdate_apply]; simpa only [zero_smul, add_zero] using hlt

end SearchCosineAndSublevel

/-! ### 4. Global Convergence of GOGN under Wolfe Line Search -/

section GlobalConvergence
variable {p n N : ℕ}

/-- Zoutendijk summability for GOGN iterates under weak Wolfe line search:
$\sum_{k=0}^\infty \cos^2(\theta_k) \|\nabla F(m_k)\|^2 < \infty$, holding whether or not the
sequence reaches a stationary point in finitely many steps. -/
theorem gogn_summable_searchCosine_sq_mul_grad_norm_sq
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)}
    (hC : IsCompact (Optimization.sublevelSet (empiricalObjective φ R) m₀))
    {U : Set (EuclideanSpace ℝ (Fin p))} {L : NNReal}
    (hU_open : IsOpen U) (hCU : Optimization.sublevelSet (empiricalObjective φ R) m₀ ⊆ U)
    (hF_diff : DifferentiableOn ℝ (empiricalObjective φ R) U)
    (hF_lip : LipschitzOnWith L (∇ (empiricalObjective φ R)) U)
    {μ M M_J : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hJ_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval 0 M_J ((gognJacobian φ x)ᵀ * gognJacobian φ x))
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hm₀ : m 0 = m₀) (hm_step : ∀ k, m (k + 1) = gognUpdate φ R (m k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hwolfe : ∀ k, Optimization.SatisfiesWeakWolfe
      (fun t ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k))) c₁ c₂ (α k)) :
    Summable (fun k ↦
      (searchCosine (∇ (empiricalObjective φ R) (m k)) (gognStep φ R (m k))) ^ 2 *
        ‖∇ (empiricalObjective φ R) (m k)‖ ^ 2) := by
  let F := empiricalObjective φ R
  have hmem : ∀ k, m k ∈ Optimization.sublevelSet F m₀ :=
    (gogn_antitone_and_mem_sublevelSet_of_armijo hU_open hCU hF_diff hμ hμM hMJ hJ_spec hR_spec
      hm₀ hm_step hc₁.le fun k ↦ (hwolfe k).satisfiesArmijo).2
  by_cases hstat : ∃ k₀, ∇ F (m k₀) = 0
  · obtain ⟨k₀, hk₀⟩ := hstat
    have hconst : ∀ j, m (k₀ + j) = m k₀ := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc, hm_step (k₀ + j), ih, gognUpdate_apply,
          gognStep_eq_zero_of_grad_eq_zero hk₀, smul_zero, add_zero]
    refine summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦ ?_
    have hle : k₀ ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    have hmk : m k = m k₀ := by rw [← Nat.add_sub_of_le hle, hconst (k - k₀)]
    change (searchCosine (∇ F (m k)) (gognStep φ R (m k))) ^ 2 * ‖∇ F (m k)‖ ^ 2 = 0
    rw [hmk, hk₀, norm_zero, zero_pow two_ne_zero, mul_zero]
  · push Not at hstat
    let d : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ gognStep φ R (m k)
    have hstep_d : ∀ k, m (k + 1) = m k + α k • d k := fun k ↦ by
      rw [hm_step k, gognUpdate_apply]
    have hdiff_k : ∀ k, DifferentiableAt ℝ F (m k) := fun k ↦
      hF_diff.differentiableAt (hU_open.mem_nhds (hCU (hmem k)))
    have hH_k : ∀ k, InSpectralInterval μ (M + M_J) (gognHessian φ R (m k)) := fun k ↦
      gognHessian_inSpectralInterval (hJ_spec (m k) (hmem k)) (hR_spec (m k) (hmem k))
    have hww_k : ∀ k, 0 < α k ∧ F (m (k + 1)) ≤ F (m k) + c₁ * α k * ⟪∇ F (m k), d k⟫_ℝ ∧
        c₂ * ⟪∇ F (m k), d k⟫_ℝ ≤ ⟪∇ F (m (k + 1)), d k⟫_ℝ := fun k ↦ by
      have hw := (Optimization.satisfiesWeakWolfe_line_iff (hdiff_k k)
        (by rw [← hstep_d k]; exact hdiff_k (k + 1))).mp (hwolfe k)
      dsimp only [d]; rwa [← hstep_d k] at hw
    let L' : ℝ := (L : ℝ) + 1
    have hL' : 0 < L' := by dsimp [L']; positivity
    have hlip_step : ∀ k, ‖∇ F (m (k + 1)) - ∇ F (m k)‖ ≤ L' * ‖m (k + 1) - m k‖ := fun k ↦ by
      have h1 := hF_lip.dist_le_mul (m (k + 1)) (hCU (hmem (k + 1))) (m k) (hCU (hmem k))
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [L']; linarith) (norm_nonneg _))
    have hbdd_range : BddBelow (F '' Set.range m) :=
      (hC.image_of_continuousOn (hF_diff.continuousOn.mono hCU)).bddBelow.mono
        (Set.image_mono (Set.range_subset_iff.mpr hmem))
    have hzout := Optimization.summable_sq_div_norm_sq_of_weakWolfe hc₁ hc₂ hL' hstep_d
      (fun k ↦ (hww_k k).1)
      (fun k ↦ inner_grad_gognStep_lt_zero hμ hμM hMJ (hH_k k) (hstat k))
      (fun k ↦ (hww_k k).2.1) (fun k ↦ (hww_k k).2.2) hlip_step hbdd_range
    exact hzout.congr fun k ↦ (gogn_searchCosine_ge hμ hμM hMJ (hH_k k) (hstat k)).2.2.symm

/-- Master global convergence theorem for GOGN iterates on `empiricalObjective φ R`: given a
compact initial sublevel set `C ⊆ U` in an open set `U` where `F` is differentiable with
`L`-Lipschitz gradient, a uniform spectral bound `[0, M_J]` on the GOGN Gram matrix across `C`,
and uniform strong convexity/smoothness `[μ, M]` (`0 < μ ≤ M`) of `hessianMatrix R` on `C`, any
weak-Wolfe (`0 < c₁`, `c₂ < 1`) GOGN sequence satisfies `‖∇ F (m k)‖ → 0`. -/
theorem gogn_tendsto_grad_norm_zero_of_gram_bound
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)}
    (hC : IsCompact (Optimization.sublevelSet (empiricalObjective φ R) m₀))
    {U : Set (EuclideanSpace ℝ (Fin p))} {L : NNReal}
    (hU_open : IsOpen U) (hCU : Optimization.sublevelSet (empiricalObjective φ R) m₀ ⊆ U)
    (hF_diff : DifferentiableOn ℝ (empiricalObjective φ R) U)
    (hF_lip : LipschitzOnWith L (∇ (empiricalObjective φ R)) U)
    {μ M M_J : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hJ_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval 0 M_J ((gognJacobian φ x)ᵀ * gognJacobian φ x))
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hm₀ : m 0 = m₀) (hm_step : ∀ k, m (k + 1) = gognUpdate φ R (m k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hwolfe : ∀ k, Optimization.SatisfiesWeakWolfe
      (fun t ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k))) c₁ c₂ (α k)) :
    Filter.Tendsto (fun k ↦ ‖∇ (empiricalObjective φ R) (m k)‖) Filter.atTop (𝓝 0) := by
  let F := empiricalObjective φ R
  have hmem : ∀ k, m k ∈ Optimization.sublevelSet F m₀ :=
    (gogn_antitone_and_mem_sublevelSet_of_armijo hU_open hCU hF_diff hμ hμM hMJ hJ_spec hR_spec
      hm₀ hm_step hc₁.le fun k ↦ (hwolfe k).satisfiesArmijo).2
  have hterm : Filter.Tendsto (fun k ↦
      (searchCosine (∇ F (m k)) (gognStep φ R (m k))) ^ 2 * ‖∇ F (m k)‖ ^ 2)
      Filter.atTop (𝓝 0) :=
    (gogn_summable_searchCosine_sq_mul_grad_norm_sq hC hU_open hCU hF_diff hF_lip hμ hμM hMJ
      hJ_spec hR_spec hm₀ hm_step hc₁ hc₂ hwolfe).tendsto_atTop_zero
  let c_sq : ℝ := (μ / (M + M_J)) ^ 2
  have hc_sq_pos : 0 < c_sq := sq_pos_of_pos (div_pos hμ (by linarith))
  have hle_term : ∀ k, c_sq * ‖∇ F (m k)‖ ^ 2 ≤
      (searchCosine (∇ F (m k)) (gognStep φ R (m k))) ^ 2 * ‖∇ F (m k)‖ ^ 2 := fun k ↦ by
    by_cases hg0 : ∇ F (m k) = 0
    · rw [hg0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hH_k := gognHessian_inSpectralInterval (hJ_spec (m k) (hmem k)) (hR_spec (m k) (hmem k))
      have hcos := (gogn_searchCosine_ge hμ hμM hMJ hH_k hg0).1
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hμ.le (by linarith)) hcos 2) (sq_nonneg _)
  have hsq_tendsto : Filter.Tendsto (fun k ↦ ‖∇ F (m k)‖ ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hterm.const_mul c_sq⁻¹) (fun _ ↦ sq_nonneg _)
      fun k ↦ (le_inv_mul_iff₀ hc_sq_pos).mpr (hle_term k)
  have hsqrt_tendsto :
      Filter.Tendsto (fun k ↦ Real.sqrt (‖∇ F (m k)‖ ^ 2)) Filter.atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
  exact hsqrt_tendsto.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

private lemma weakWolfe_of_strongWolfe_gogn
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU_open : IsOpen U) (hCU : Optimization.sublevelSet (empiricalObjective φ R) m₀ ⊆ U)
    (hF_diff : DifferentiableOn ℝ (empiricalObjective φ R) U)
    {μ M M_J : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M) (hMJ : 0 ≤ M_J)
    (hJ_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval 0 M_J ((gognJacobian φ x)ᵀ * gognJacobian φ x))
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hm₀ : m 0 = m₀) (hm_step : ∀ k, m (k + 1) = gognUpdate φ R (m k) (α k)) (hc₁ : 0 ≤ c₁)
    (hwolfe : ∀ k, Optimization.SatisfiesStrongWolfe
      (fun t ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k))) c₁ c₂ (α k)) :
    ∀ k, Optimization.SatisfiesWeakWolfe
      (fun t ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k))) c₁ c₂ (α k) := by
  have hmem := (gogn_antitone_and_mem_sublevelSet_of_armijo hU_open hCU hF_diff hμ hμM hMJ
    hJ_spec hR_spec hm₀ hm_step hc₁ fun k ↦ (hwolfe k).satisfiesArmijo).2
  intro k
  refine (hwolfe k).satisfiesWeakWolfe ?_
  have hdiff_k := hF_diff.differentiableAt (hU_open.mem_nhds (hCU (hmem k)))
  have hd0 : HasDerivAt (fun t : ℝ ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k)))
      ⟪∇ (empiricalObjective φ R) (m k), gognStep φ R (m k)⟫_ℝ (0 : ℝ) := by
    simpa only [zero_smul, add_zero] using Optimization.hasDerivAt_line_eq_inner_gradient
      (x := m k) (d := gognStep φ R (m k)) (t := 0) (by simpa using hdiff_k)
  have hH_k := gognHessian_inSpectralInterval (hJ_spec (m k) (hmem k)) (hR_spec (m k) (hmem k))
  rw [hd0.deriv]
  exact (inner_grad_gognStep_le hμ hμM hMJ hH_k).trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))) (sq_nonneg _))

private lemma differentiableOn_leastSquaresObjective
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (d : Fin N → EuclideanSpace ℝ (Fin n)) {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU : IsOpen U)
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) (hR : DifferentiableOn ℝ R U) :
    DifferentiableOn ℝ (leastSquaresObjective G d R) U := by
  have heq : leastSquaresObjective G d R = fun m ↦ (∑ i, experimentMisfit G d i m) + R m :=
    funext fun m ↦ by rw [leastSquaresObjective_def, empiricalObjective_def, empiricalMisfit_def]
  rw [heq]
  refine (DifferentiableOn.fun_sum fun i _ x hx ↦ ?_).add hR
  exact (differentiableAt_experimentMisfit d
    (((hG i).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx))).differentiableWithinAt

/-- Global convergence of the nonlinear least-squares GOGN method under weak Wolfe line search:
when the initial sublevel set `C` is compact, `G i` are $C^1$ and `R` is differentiable with `∇ F`
Lipschitz-continuous on an open set `U` containing `C`, and `hessianMatrix R` lies uniformly in
`[μ, M]` (`0 < μ ≤ M`) on `C`, every weak-Wolfe GOGN iterate sequence satisfies `‖∇ F(m_k)‖ → 0`
as `k → ∞` (with no `φ_i(m) > 0` or `∇ F(m_k) ≠ 0` restriction). -/
theorem lsGogn_tendsto_grad_norm_zero
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {d : Fin N → EuclideanSpace ℝ (Fin n)} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)}
    (hC : IsCompact (Optimization.sublevelSet (leastSquaresObjective G d R) m₀))
    {U : Set (EuclideanSpace ℝ (Fin p))} {L : NNReal}
    (hU_open : IsOpen U)
    (hCU : Optimization.sublevelSet (leastSquaresObjective G d R) m₀ ⊆ U)
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) (hR : DifferentiableOn ℝ R U)
    (hF_lip : LipschitzOnWith L (∇ (leastSquaresObjective G d R)) U)
    {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M)
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (leastSquaresObjective G d R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hm₀ : m 0 = m₀)
    (hm_step : ∀ k, m (k + 1) = lsGognUpdate G d R (m k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hwolfe : ∀ k, Optimization.SatisfiesWeakWolfe
      (fun t ↦ leastSquaresObjective G d R (m k + t • lsGognStep G d R (m k)))
      c₁ c₂ (α k)) :
    Filter.Tendsto (fun k ↦ ‖∇ (leastSquaresObjective G d R) (m k)‖) Filter.atTop (𝓝 0) := by
  have heq : leastSquaresObjective G d R = empiricalObjective (experimentMisfit G d) R :=
    funext (leastSquaresObjective_def G d R)
  obtain ⟨M_J, hMJ, hJ_spec⟩ :=
    exists_lsGognGram_inSpectralInterval_of_contDiffOn d hU_open hCU hG hC
  have hF_diff : DifferentiableOn ℝ (empiricalObjective (experimentMisfit G d) R) U :=
    heq ▸ differentiableOn_leastSquaresObjective d hU_open hG hR
  rw [heq] at hC hCU hF_lip hR_spec ⊢
  refine gogn_tendsto_grad_norm_zero_of_gram_bound hC hU_open hCU hF_diff hF_lip hμ hμM hMJ
    (fun x hx ↦ by simpa only [lsGognJacobian_eq_gognJacobian] using hJ_spec x hx)
    hR_spec hm₀ (fun k ↦ by simpa only [lsGognUpdate_eq_gognUpdate] using hm_step k) hc₁ hc₂
    fun k ↦ by simpa only [heq, lsGognStep_eq_gognStep] using hwolfe k

/-- Global convergence of the nonlinear least-squares GOGN method under strong Wolfe line search. -/
theorem lsGogn_tendsto_grad_norm_zero_strongWolfe
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {d : Fin N → EuclideanSpace ℝ (Fin n)} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)}
    (hC : IsCompact (Optimization.sublevelSet (leastSquaresObjective G d R) m₀))
    {U : Set (EuclideanSpace ℝ (Fin p))} {L : NNReal}
    (hU_open : IsOpen U) (hCU : Optimization.sublevelSet (leastSquaresObjective G d R) m₀ ⊆ U)
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) (hR : DifferentiableOn ℝ R U)
    (hF_lip : LipschitzOnWith L (∇ (leastSquaresObjective G d R)) U)
    {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M)
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (leastSquaresObjective G d R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hm₀ : m 0 = m₀) (hm_step : ∀ k, m (k + 1) = lsGognUpdate G d R (m k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hwolfe : ∀ k, Optimization.SatisfiesStrongWolfe
      (fun t ↦ leastSquaresObjective G d R (m k + t • lsGognStep G d R (m k))) c₁ c₂ (α k)) :
    Filter.Tendsto (fun k ↦ ‖∇ (leastSquaresObjective G d R) (m k)‖) Filter.atTop (𝓝 0) := by
  have heq : leastSquaresObjective G d R = empiricalObjective (experimentMisfit G d) R :=
    funext (leastSquaresObjective_def G d R)
  obtain ⟨M_J, hMJ, hJ_spec⟩ :=
    exists_lsGognGram_inSpectralInterval_of_contDiffOn d hU_open hCU hG hC
  have hF_diff : DifferentiableOn ℝ (empiricalObjective (experimentMisfit G d) R) U :=
    heq ▸ differentiableOn_leastSquaresObjective d hU_open hG hR
  refine lsGogn_tendsto_grad_norm_zero hC hU_open hCU hG hR hF_lip hμ hμM hR_spec hm₀ hm_step
    hc₁ hc₂ fun k ↦ ?_
  have hww := weakWolfe_of_strongWolfe_gogn hU_open (heq ▸ hCU) hF_diff hμ hμM hMJ
    (fun x hx ↦ by simpa only [lsGognJacobian_eq_gognJacobian] using hJ_spec x (heq.symm ▸ hx))
    (fun x hx ↦ hR_spec x (heq.symm ▸ hx)) hm₀
    (fun j ↦ by simpa only [lsGognUpdate_eq_gognUpdate] using hm_step j) hc₁.le
    (fun j ↦ by simpa only [heq, lsGognStep_eq_gognStep] using hwolfe j) k
  simpa only [← heq, ← lsGognStep_eq_gognStep] using hww

/-- Existence of a positive strong-Wolfe step size `α > 0` along the GOGN direction
`lsGognStep G d R m` at any non-stationary point `∇ (leastSquaresObjective G d R) m ≠ 0` when
`R` is bounded below and `hessianMatrix R m` lies in `[μ, M]` (`0 < μ ≤ M`). -/
theorem exists_lsGogn_strongWolfe_step
    {G : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {d : Fin N → EuclideanSpace ℝ (Fin n)} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    (hG : ∀ i, ContDiff ℝ 1 (G i)) (hR : ContDiff ℝ 2 R) (hR_bdd : BddBelow (Set.range R))
    {m : EuclideanSpace ℝ (Fin p)} {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M)
    (hR_spec : InSpectralInterval μ M (Optimization.hessianMatrix R m))
    (hgrad : ∇ (leastSquaresObjective G d R) m ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, Optimization.SatisfiesStrongWolfe
      (fun t ↦ leastSquaresObjective G d R (m + t • lsGognStep G d R m)) c₁ c₂ α := by
  let F := leastSquaresObjective G d R
  have hF_diff : Differentiable ℝ F := differentiableOn_univ.mp
    (differentiableOn_leastSquaresObjective d isOpen_univ
      (fun i ↦ (hG i).contDiffOn) (hR.differentiable (by norm_num)).differentiableOn)
  obtain ⟨b, hb⟩ := hR_bdd
  have hbdd_ray : BddBelow ((fun t : ℝ ↦ F (m + t • lsGognStep G d R m)) '' Set.Ici 0) := by
    refine ⟨b, ?_⟩; rintro _ ⟨t, _, rfl⟩
    change b ≤ leastSquaresObjective G d R (m + t • lsGognStep G d R m)
    rw [leastSquaresObjective_eq_add]
    linarith [dataMisfit_nonneg G d (m + t • lsGognStep G d R m),
      hb ⟨m + t • lsGognStep G d R m, rfl⟩]
  let M_J : ℝ := ∑ i, ‖gognRow (experimentMisfit G d) i m‖ ^ 2
  have hMJ : 0 ≤ M_J := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH := gognHessian_inSpectralInterval
    (gognGram_inSpectralInterval_of_sum_norm_sq_le (M_J := M_J) le_rfl) hR_spec
  have heq : F = empiricalObjective (experimentMisfit G d) R :=
    funext (leastSquaresObjective_def G d R)
  have hlt : ⟪∇ F m, lsGognStep G d R m⟫_ℝ < 0 := by
    rw [heq, lsGognStep_eq_gognStep]
    exact inner_grad_gognStep_lt_zero hμ hμM hMJ hH (heq ▸ hgrad)
  have hfderiv : fderiv ℝ F m (lsGognStep G d R m) = ⟪∇ F m, lsGognStep G d R m⟫_ℝ := by
    rw [← toDual_gradient (f := F) (x := m), InnerProductSpace.toDual_apply_apply]
  exact Optimization.exists_satisfiesStrongWolfe_line_of_bddBelow hF_diff hbdd_ray
    (hfderiv ▸ hlt) hc₁ hc₁_lt hc₁₂

/-- General empirical-risk global convergence of GOGN under weak Wolfe line search when the
component misfits `φ i` are nonnegative and differentiable with Lipschitz-continuous gradients and
`R` is differentiable on the open neighborhood `U` of the compact sublevel set `C`. -/
theorem empirical_gogn_tendsto_grad_norm_zero
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)}
    (hC : IsCompact (Optimization.sublevelSet (empiricalObjective φ R) m₀))
    {U : Set (EuclideanSpace ℝ (Fin p))} {L : NNReal} {Lφ : Fin N → NNReal}
    (hU_open : IsOpen U) (hCU : Optimization.sublevelSet (empiricalObjective φ R) m₀ ⊆ U)
    (hφ_nonneg : ∀ i, ∀ x ∈ U, 0 ≤ φ i x)
    (hφ_diff : ∀ i, DifferentiableOn ℝ (φ i) U)
    (hφ_lip : ∀ i, LipschitzOnWith (Lφ i) (∇ (φ i)) U)
    (hR_diff : DifferentiableOn ℝ R U)
    (hF_lip : LipschitzOnWith L (∇ (empiricalObjective φ R)) U)
    {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M)
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hm₀ : m 0 = m₀) (hm_step : ∀ k, m (k + 1) = gognUpdate φ R (m k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hwolfe : ∀ k, Optimization.SatisfiesWeakWolfe
      (fun t ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k))) c₁ c₂ (α k)) :
    Filter.Tendsto (fun k ↦ ‖∇ (empiricalObjective φ R) (m k)‖) Filter.atTop (𝓝 0) := by
  obtain ⟨M_J, hMJ, hJ_spec⟩ :=
    exists_gognGram_inSpectralInterval_of_lipschitzGrad hC hU_open hCU hφ_nonneg hφ_diff hφ_lip
  have hF_diff : DifferentiableOn ℝ (empiricalObjective φ R) U := by
    rw [funext (empiricalObjective_apply φ R)]
    exact (DifferentiableOn.fun_sum fun i _ ↦ hφ_diff i).add hR_diff
  exact gogn_tendsto_grad_norm_zero_of_gram_bound hC hU_open hCU hF_diff hF_lip hμ hμM hMJ
    hJ_spec hR_spec hm₀ hm_step hc₁ hc₂ hwolfe

/-- General empirical-risk global convergence of GOGN under strong Wolfe line search. -/
theorem empirical_gogn_tendsto_grad_norm_zero_strongWolfe
    {φ : Fin N → EuclideanSpace ℝ (Fin p) → ℝ} {R : EuclideanSpace ℝ (Fin p) → ℝ}
    {m₀ : EuclideanSpace ℝ (Fin p)}
    (hC : IsCompact (Optimization.sublevelSet (empiricalObjective φ R) m₀))
    {U : Set (EuclideanSpace ℝ (Fin p))} {L : NNReal} {Lφ : Fin N → NNReal}
    (hU_open : IsOpen U) (hCU : Optimization.sublevelSet (empiricalObjective φ R) m₀ ⊆ U)
    (hφ_nonneg : ∀ i, ∀ x ∈ U, 0 ≤ φ i x)
    (hφ_diff : ∀ i, DifferentiableOn ℝ (φ i) U)
    (hφ_lip : ∀ i, LipschitzOnWith (Lφ i) (∇ (φ i)) U)
    (hR_diff : DifferentiableOn ℝ R U)
    (hF_lip : LipschitzOnWith L (∇ (empiricalObjective φ R)) U)
    {μ M : ℝ} (hμ : 0 < μ) (hμM : μ ≤ M)
    (hR_spec : ∀ x ∈ Optimization.sublevelSet (empiricalObjective φ R) m₀,
      InSpectralInterval μ M (Optimization.hessianMatrix R x))
    {m : ℕ → EuclideanSpace ℝ (Fin p)} {α : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hm₀ : m 0 = m₀) (hm_step : ∀ k, m (k + 1) = gognUpdate φ R (m k) (α k))
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hwolfe : ∀ k, Optimization.SatisfiesStrongWolfe
      (fun t ↦ empiricalObjective φ R (m k + t • gognStep φ R (m k))) c₁ c₂ (α k)) :
    Filter.Tendsto (fun k ↦ ‖∇ (empiricalObjective φ R) (m k)‖) Filter.atTop (𝓝 0) := by
  obtain ⟨M_J, hMJ, hJ_spec⟩ :=
    exists_gognGram_inSpectralInterval_of_lipschitzGrad hC hU_open hCU hφ_nonneg hφ_diff hφ_lip
  have hF_diff : DifferentiableOn ℝ (empiricalObjective φ R) U := by
    rw [funext (empiricalObjective_apply φ R)]
    exact (DifferentiableOn.fun_sum fun i _ ↦ hφ_diff i).add hR_diff
  exact empirical_gogn_tendsto_grad_norm_zero hC hU_open hCU hφ_nonneg hφ_diff hφ_lip hR_diff hF_lip
    hμ hμM hR_spec hm₀ hm_step hc₁ hc₂
    (weakWolfe_of_strongWolfe_gogn hU_open hCU hF_diff hμ hμM hMJ hJ_spec hR_spec hm₀ hm_step
      hc₁.le hwolfe)

end GlobalConvergence

end Papers.arxiv_2603_06899
