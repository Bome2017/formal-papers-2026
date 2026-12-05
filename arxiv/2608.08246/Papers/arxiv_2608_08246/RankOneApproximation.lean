module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.HigherConstructions

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Best Rank-One Approximation Ratios for Real and Sign Tensors

This module formalizes the spectral-to-Frobenius norm ratio consequences for real $k$-tensors and
$\{-1, 1\}$ sign tensors, proved in Lean with standard axioms: the rank-one Frobenius distance
identity $\|\mathcal{X}\|_2^2 - \|\mathcal{X}\|_\sigma^2$, attainment of $\mathrm{App}_k$, the
formula $\mathrm{App}_k^\pm = \Lambda_k / \sqrt{d_1 \cdots d_k}$, the theorem of Li, Nakatsukasa,
Soma, and Uschmajew on $(\min_\nu \prod_{\mu \ne \nu} d_\mu)^{-1/2}$ and orthogonal-tensor
rigidity, the square trilinear sign-ratio classification and $(1 + 2 / n^3)^{1/4}$ discrete gap,
and subcritical $(1 + o(1))$ asymptotics for $\mathrm{App}_k$ and $\mathrm{App}_k^\pm$.

## Main declarations

* `Papers.arxiv_2608_08246.best_rank_one_distance_sq_eq`,
  `Papers.arxiv_2608_08246.signBestRankOneAppRatio_eq_kszLambdaMulti_div`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio_le_signBestRankOneAppRatio`,
  `Papers.arxiv_2608_08246.exists_ne_zero_ratio_eq_bestRankOneAppRatio`: rank-one distance
  identity, $\Lambda_k$ formula for $\mathrm{App}_k^\pm$, $\mathrm{App}_k \le \mathrm{App}_k^\pm$,
  and attainment of $\mathrm{App}_k$.
* `Papers.arxiv_2608_08246.minComplProd`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio_ge_inv_sqrt_minComplProd`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio_ge_rpow_neg_half_minComplProd`,
  `Papers.arxiv_2608_08246.minComplProd_eq_of_monotone`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio_ge_of_monotone`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio_eq_iff_exists_isOrthogonalTensor`,
  `Papers.arxiv_2608_08246.ratio_eq_inv_sqrt_minComplProd_iff_smul_isOrthogonalTensor`: theorem of
  Li, Nakatsukasa, Soma, and Uschmajew.
* `Papers.arxiv_2608_08246.signBestRankOneAppRatio_trilinear_diag`,
  `Papers.arxiv_2608_08246.asymptotic_bestRankOneAppRatio_trilinear`,
  `Papers.arxiv_2608_08246.asymptotic_bestRankOneAppRatio_higher`: square trilinear sign-ratio
  gap and trilinear / higher-order subcritical asymptotic theorems.
* `Papers.arxiv_2608_08246.bestRankOneAppRatio_quadrilinear_two_two_four_four`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio_two_four_four`,
  `Papers.arxiv_2608_08246.bestRankOneAppRatio_twelve_one_twelve`,
  `Papers.arxiv_2608_08246.signBestRankOneAppRatio_three_two_two_gap`,
  `Papers.arxiv_2608_08246.asymptotic_bestRankOneAppRatio_trilinear_floor_logb`: intended-domain
  benchmarks and concrete sequence witnesses.

## Source correspondence

* Appendix A: best rank-one approximation identity, theorem of Li--Nakatsukasa--Soma--Uschmajew,
  relation between $\mathrm{App}_k^\pm$ and $\Lambda_k$, square trilinear sign-ratio classification
  and gap, and trilinear and higher-order subcritical asymptotic theorems.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace Topology

namespace Papers.arxiv_2608_08246

/-! ### 1. Rank-one distance identity, attainment of $\mathrm{App}_k$, and sign-ratio formula -/

section RankOneIdentityAndSignRatio

private abbrev SphereTuple {k : ℕ} (d : Fin k → ℕ) : Type :=
  ∀ j : Fin k, Metric.sphere (0 : EuclideanSpace ℝ (Fin (d j))) 1

private theorem norm_coe_sphere {n : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2

private theorem tensorFrobeniusNorm_pos_of_ne_zero {k : ℕ} {d : Fin k → ℕ}
    {X : (∀ j : Fin k, Fin (d j)) → ℝ} (hX : X ≠ 0) : 0 < tensorFrobeniusNorm X :=
  (tensorFrobeniusNorm_nonneg X).lt_of_ne' (mt tensorFrobeniusNorm_eq_zero_iff.mp hX)

private theorem bddBelow_ratio_image {k : ℕ} (d : Fin k → ℕ) :
    BddBelow ((fun X ↦ tensorSpectralNorm X / tensorFrobeniusNorm X) ''
      {X : (∀ j : Fin k, Fin (d j)) → ℝ | X ≠ 0}) :=
  ⟨0, fun _ ⟨X, _, hEq⟩ ↦ hEq ▸ div_nonneg (tensorSpectralNorm_nonneg X)
    (tensorFrobeniusNorm_nonneg X)⟩

private theorem multilinearFormOfTensor_sub {k : ℕ} {d : Fin k → ℕ}
    (X Y : (∀ j : Fin k, Fin (d j)) → ℝ) :
    multilinearFormOfTensor (X - Y) = multilinearFormOfTensor X - multilinearFormOfTensor Y := by
  have hneg : -Y = (-1 : ℝ) • Y := by ext; simp
  rw [sub_eq_add_neg, hneg, multilinearFormOfTensor_add, multilinearFormOfTensor_smul,
    neg_one_smul, ← sub_eq_add_neg]

private theorem sum_prod_sq_eq_prod_norm_sq {k : ℕ} {d : Fin k → ℕ}
    (z : ∀ j : Fin k, EuclideanSpace ℝ (Fin (d j))) :
    (∑ idx : ∀ j : Fin k, Fin (d j), (∏ j : Fin k, (z j).ofLp (idx j)) ^ 2) =
      ∏ j : Fin k, ‖z j‖ ^ 2 := by
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j (i : Fin (d j)) ↦ ((z j).ofLp i) ^ 2)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private theorem tensorSpectralNorm_le_tensorFrobeniusNorm {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) : tensorSpectralNorm X ≤ tensorFrobeniusNorm X := by
  rw [tensorSpectralNorm_def]
  refine (multilinearFormOfTensor X).opNorm_le_bound (tensorFrobeniusNorm_nonneg X) fun z ↦ ?_
  rw [Real.norm_eq_abs, multilinearFormOfTensor_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx : ∀ j : Fin k, Fin (d j) ↦ X idx)
    (fun idx : ∀ j : Fin k, Fin (d j) ↦ ∏ j : Fin k, (z j).ofLp (idx j))
  rw [← tensorFrobeniusNorm_sq, sum_prod_sq_eq_prod_norm_sq, Finset.prod_pow, ← mul_pow] at hcs
  have hrhs_nn : 0 ≤ tensorFrobeniusNorm X * ∏ j : Fin k, ‖z j‖ :=
    mul_nonneg (tensorFrobeniusNorm_nonneg X) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have habs_sq : |∑ idx, X idx * ∏ j : Fin k, (z j).ofLp (idx j)| ^ 2 ≤
      (tensorFrobeniusNorm X * ∏ j : Fin k, ‖z j‖) ^ 2 := by rwa [sq_abs]
  exact nonneg_le_nonneg_of_sq_le_sq hrhs_nn (by simpa [sq] using habs_sq)

private theorem abs_multilinearFormOfTensor_sphere_le {k : ℕ} {d : Fin k → ℕ}
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) (u : SphereTuple d) :
    |multilinearFormOfTensor X (fun j ↦ (u j).1)| ≤ tensorSpectralNorm X := by
  have h := (multilinearFormOfTensor X).le_opNorm (fun j ↦ (u j).1)
  have hprod : (∏ j : Fin k, ‖(u j : EuclideanSpace ℝ (Fin (d j)))‖) = 1 :=
    Finset.prod_eq_one fun j _ ↦ norm_coe_sphere (u j)
  rwa [Real.norm_eq_abs, ← tensorSpectralNorm_def, hprod, mul_one] at h

private theorem exists_sphereTuple_abs_eq_tensorSpectralNorm {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    ∃ u : SphereTuple d,
      |multilinearFormOfTensor X (fun j ↦ (u j).1)| = tensorSpectralNorm X := by
  let u₀ : SphereTuple d := fun j ↦ ⟨EuclideanSpace.single ⟨0, hd j⟩ (1 : ℝ), by simp⟩
  let g : SphereTuple d → ℝ := fun u ↦ |multilinearFormOfTensor X (fun j ↦ (u j).1)|
  have hg_cont : Continuous g := by
    dsimp only [g]; simp only [multilinearFormOfTensor_apply]; fun_prop
  obtain ⟨uₘ, _, huₘ_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨u₀, Set.mem_univ u₀⟩ hg_cont.continuousOn
  refine ⟨uₘ, le_antisymm (abs_multilinearFormOfTensor_sphere_le X uₘ) ?_⟩
  rw [tensorSpectralNorm_def]
  refine (multilinearFormOfTensor X).opNorm_le_bound (abs_nonneg _) fun z ↦ ?_
  rw [Real.norm_eq_abs]; by_cases hzero : ∃ j₀ : Fin k, z j₀ = 0
  · rcases hzero with ⟨j₀, hj₀⟩
    have heval : multilinearFormOfTensor X z = 0 := by
      rw [multilinearFormOfTensor_apply]; exact Finset.sum_eq_zero fun idx _ ↦ by
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
    rw [heval, abs_zero, Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
  · push Not at hzero
    have hz_pos : ∀ j : Fin k, 0 < ‖z j‖ := fun j ↦ norm_pos_iff.mpr (hzero j)
    let u : SphereTuple d := fun j ↦ ⟨‖z j‖⁻¹ • z j, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hz_pos j)), inv_mul_cancel₀ (hz_pos j).ne']⟩
    have hz_eq : z = fun j ↦ ‖z j‖ • (u j).1 := by
      funext j; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (hz_pos j).ne', one_smul]
    have hprod_nn : 0 ≤ ∏ j : Fin k, ‖z j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    conv_lhs => rw [hz_eq, (multilinearFormOfTensor X).map_smul_univ]
    rw [smul_eq_mul, abs_mul, abs_of_nonneg hprod_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (isMaxOn_iff.mp huₘ_max u (Set.mem_univ u)) hprod_nn

/-- Best rank-one Frobenius approximation identity: for positive mode dimensions $d_j > 0$,
$\inf_{\lambda \in \mathbb{R}, \|u^{(j)}\|_2 = 1}
\|\mathcal{X} - \lambda \, u^{(1)} \otimes \cdots \otimes u^{(k)}\|_2^2 =
\|\mathcal{X}\|_2^2 - \|\mathcal{X}\|_\sigma^2$. -/
theorem best_rank_one_distance_sq_eq {k : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    sInf ((fun p : ℝ × (∀ j : Fin k, Metric.sphere (0 : EuclideanSpace ℝ (Fin (d j))) 1) ↦
      tensorFrobeniusNorm (X - p.1 • (fun idx : ∀ j : Fin k, Fin (d j) ↦
        ∏ j : Fin k, (p.2 j : EuclideanSpace ℝ (Fin (d j))).ofLp (idx j))) ^ 2) '' Set.univ) =
      tensorFrobeniusNorm X ^ 2 - tensorSpectralNorm X ^ 2 := by
  let F : ℝ × SphereTuple d → ℝ := fun p ↦ tensorFrobeniusNorm (X - p.1 •
    (fun idx : ∀ j : Fin k, Fin (d j) ↦ ∏ j : Fin k, (p.2 j).1.ofLp (idx j))) ^ 2
  have hF_expand : ∀ p : ℝ × SphereTuple d, F p = tensorFrobeniusNorm X ^ 2 -
      (multilinearFormOfTensor X (fun j ↦ (p.2 j).1)) ^ 2 +
      (p.1 - multilinearFormOfTensor X (fun j ↦ (p.2 j).1)) ^ 2 := fun ⟨c, u⟩ ↦ by
    dsimp only [F]
    rw [tensorFrobeniusNorm_sq, tensorFrobeniusNorm_sq, multilinearFormOfTensor_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hunit : (∑ idx : ∀ j : Fin k, Fin (d j), (∏ j : Fin k, (u j).1.ofLp (idx j)) ^ 2) = 1 :=
      (sum_prod_sq_eq_prod_norm_sq _).trans
        (Finset.prod_eq_one fun j _ ↦ by rw [norm_coe_sphere (u j), one_pow])
    have hterm : ∀ idx : ∀ j : Fin k, Fin (d j),
        (X idx - c * ∏ j : Fin k, (u j).1.ofLp (idx j)) ^ 2 =
          (X idx ^ 2 - 2 * (c * (X idx * ∏ j : Fin k, (u j).1.ofLp (idx j)))) +
            c ^ 2 * (∏ j : Fin k, (u j).1.ofLp (idx j)) ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hunit]; ring
  have hF_ge : ∀ p : ℝ × SphereTuple d,
      tensorFrobeniusNorm X ^ 2 - tensorSpectralNorm X ^ 2 ≤ F p := fun p ↦ by
    rw [hF_expand p]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_multilinearFormOfTensor_sphere_le X p.2) 2
    rw [sq_abs] at h; linarith [sq_nonneg (p.1 - multilinearFormOfTensor X (fun j ↦ (p.2 j).1))]
  obtain ⟨uₘ, huₘ⟩ := exists_sphereTuple_abs_eq_tensorSpectralNorm hd X
  let pₘ : ℝ × SphereTuple d := (multilinearFormOfTensor X (fun j ↦ (uₘ j).1), uₘ)
  have hF_opt : F pₘ = tensorFrobeniusNorm X ^ 2 - tensorSpectralNorm X ^ 2 := by
    rw [hF_expand pₘ]
    have hsq : (multilinearFormOfTensor X (fun j ↦ (uₘ j).1)) ^ 2 = tensorSpectralNorm X ^ 2 := by
      rw [← sq_abs (multilinearFormOfTensor X _), huₘ]
    dsimp only [pₘ]; linarith
  have hbdd : BddBelow (F '' Set.univ) :=
    ⟨tensorFrobeniusNorm X ^ 2 - tensorSpectralNorm X ^ 2, fun _ ⟨p, _, hp⟩ ↦ hp ▸ hF_ge p⟩
  exact le_antisymm ((csInf_le hbdd ⟨pₘ, Set.mem_univ pₘ, rfl⟩).trans_eq hF_opt)
    (le_csInf ⟨F pₘ, ⟨pₘ, Set.mem_univ pₘ, rfl⟩⟩ fun _ ⟨p, _, hp⟩ ↦ hp ▸ hF_ge p)

/-- Exact relation between the sign-restricted best rank-one approximation ratio and $\Lambda_k$:
$\mathrm{App}_k^\pm(d_1, \dots, d_k) = \Lambda_k(d_1, \dots, d_k) / \sqrt{d_1 \cdots d_k}$. -/
theorem signBestRankOneAppRatio_eq_kszLambdaMulti_div {k : ℕ} (d : Fin k → ℕ) :
    signBestRankOneAppRatio d = kszLambdaMulti d / √(∏ j : Fin k, (d j : ℝ)) := by
  rw [signBestRankOneAppRatio_def]
  obtain ⟨A₀, hA₀, hnorm₀⟩ := exists_isUnimodularForm_norm_eq_kszLambdaMulti d
  let E₀ : (∀ j : Fin k, Fin (d j)) → ℝ := tensorOfMultilinearForm A₀
  have hE₀ : IsSignTensor E₀ := (isUnimodularForm_def A₀).mp hA₀
  have hval₀ : tensorSpectralNorm E₀ / tensorFrobeniusNorm E₀ =
      kszLambdaMulti d / √(∏ j : Fin k, (d j : ℝ)) := by
    rw [tensorSpectralNorm_def, multilinearFormOfTensor_tensorOfMultilinearForm, hnorm₀,
      hE₀.tensorFrobeniusNorm]
  have hle : ∀ E : (∀ j : Fin k, Fin (d j)) → ℝ, IsSignTensor E →
      kszLambdaMulti d / √(∏ j : Fin k, (d j : ℝ)) ≤
        tensorSpectralNorm E / tensorFrobeniusNorm E := fun E hE ↦ by
    rw [tensorSpectralNorm_def, hE.tensorFrobeniusNorm]
    exact div_le_div_of_nonneg_right
      (kszLambdaMulti_le_norm hE.isUnimodularForm_multilinearFormOfTensor) (Real.sqrt_nonneg _)
  have hbdd : BddBelow ((fun E ↦ tensorSpectralNorm E / tensorFrobeniusNorm E) ''
      {E : (∀ j : Fin k, Fin (d j)) → ℝ | IsSignTensor E}) :=
    ⟨kszLambdaMulti d / √(∏ j : Fin k, (d j : ℝ)), fun _ ⟨E, hE, hp⟩ ↦ hp ▸ hle E hE⟩
  exact le_antisymm ((csInf_le hbdd ⟨E₀, hE₀, rfl⟩).trans_eq hval₀)
    (le_csInf ⟨_, ⟨E₀, hE₀, rfl⟩⟩ fun _ ⟨E, hE, hp⟩ ↦ hp ▸ hle E hE)

/-- For positive mode dimensions $d_j > 0$,
$\mathrm{App}_k(\mathbb{R}; d_1, \dots, d_k) \le \mathrm{App}_k^\pm(d_1, \dots, d_k)$. -/
theorem bestRankOneAppRatio_le_signBestRankOneAppRatio {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) : bestRankOneAppRatio d ≤ signBestRankOneAppRatio d := by
  rw [bestRankOneAppRatio_def, signBestRankOneAppRatio_def]
  have hsub : {E : (∀ j : Fin k, Fin (d j)) → ℝ | IsSignTensor E} ⊆
      {X : (∀ j : Fin k, Fin (d j)) → ℝ | X ≠ 0} := fun E hE hzero ↦ by
    have h1 := hE.abs_apply (fun j ↦ ⟨0, hd j⟩); simp [hzero] at h1
  exact csInf_le_csInf (bddBelow_ratio_image d)
    ⟨_, ⟨fun _ ↦ 1, isSignTensor_const_one, rfl⟩⟩ (Set.image_mono hsub)

private theorem tensorFrobeniusNorm_ofLp {k : ℕ} {d : Fin k → ℕ}
    (Y : EuclideanSpace ℝ (∀ j : Fin k, Fin (d j))) : tensorFrobeniusNorm Y.ofLp = ‖Y‖ := by
  have hsq : tensorFrobeniusNorm Y.ofLp ^ 2 = ‖Y‖ ^ 2 := by
    rw [tensorFrobeniusNorm_sq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (tensorFrobeniusNorm_nonneg _) (norm_nonneg _)).mp hsq

/-- For positive mode dimensions $d_j > 0$, there exists a nonzero tensor $\mathcal{X}$ attaining
$\mathrm{App}_k(\mathbb{R}; d_1, \dots, d_k)$. -/
theorem exists_ne_zero_ratio_eq_bestRankOneAppRatio {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) : ∃ X : (∀ j : Fin k, Fin (d j)) → ℝ,
      X ≠ 0 ∧ tensorSpectralNorm X / tensorFrobeniusNorm X = bestRankOneAppRatio d := by
  let Idx := ∀ j : Fin k, Fin (d j)
  let y₀ : EuclideanSpace ℝ Idx := EuclideanSpace.single (fun j ↦ ⟨0, hd j⟩) (1 : ℝ)
  let f : EuclideanSpace ℝ Idx → ℝ := fun Y ↦ tensorSpectralNorm Y.ofLp
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ by
    dsimp only [f]; rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    calc |tensorSpectralNorm Y₁.ofLp - tensorSpectralNorm Y₂.ofLp|
        ≤ ‖multilinearFormOfTensor Y₁.ofLp - multilinearFormOfTensor Y₂.ofLp‖ := by
          rw [tensorSpectralNorm_def, tensorSpectralNorm_def]; exact abs_norm_sub_norm_le _ _
      _ = tensorSpectralNorm (Y₁ - Y₂).ofLp := by
          rw [tensorSpectralNorm_def, WithLp.ofLp_sub, multilinearFormOfTensor_sub]
      _ ≤ tensorFrobeniusNorm (Y₁ - Y₂).ofLp := tensorSpectralNorm_le_tensorFrobeniusNorm _
      _ = ‖Y₁ - Y₂‖ := tensorFrobeniusNorm_ofLp (Y₁ - Y₂)
  obtain ⟨Yₘ, hYₘ_mem, hYₘ_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ Idx) 1).exists_isMinOn
    ⟨y₀, by simp [y₀]⟩ hf_lip.continuous.continuousOn
  have hYₘ_norm : tensorFrobeniusNorm Yₘ.ofLp = 1 :=
    (tensorFrobeniusNorm_ofLp Yₘ).trans (mem_sphere_zero_iff_norm.mp hYₘ_mem)
  have hYₘ_ne : Yₘ.ofLp ≠ 0 := fun h0 ↦ by
    rw [h0, tensorFrobeniusNorm_zero] at hYₘ_norm; norm_num at hYₘ_norm
  refine ⟨Yₘ.ofLp, hYₘ_ne, ?_⟩; rw [bestRankOneAppRatio_def]
  have hle_all : ∀ X : Idx → ℝ, X ≠ 0 → tensorSpectralNorm Yₘ.ofLp / tensorFrobeniusNorm Yₘ.ofLp ≤
      tensorSpectralNorm X / tensorFrobeniusNorm X := fun X hX ↦ by
    have hF_pos := tensorFrobeniusNorm_pos_of_ne_zero hX
    let Z : EuclideanSpace ℝ Idx := WithLp.toLp 2 ((tensorFrobeniusNorm X)⁻¹ • X)
    have hZ_mem : Z ∈ Metric.sphere (0 : EuclideanSpace ℝ Idx) 1 := by
      rw [mem_sphere_zero_iff_norm, ← tensorFrobeniusNorm_ofLp]
      change tensorFrobeniusNorm ((tensorFrobeniusNorm X)⁻¹ • X) = 1
      rw [tensorFrobeniusNorm_smul, abs_of_pos (inv_pos.mpr hF_pos), inv_mul_cancel₀ hF_pos.ne']
    have hmin := isMinOn_iff.mp hYₘ_min Z hZ_mem; dsimp only [f, Z] at hmin
    rw [WithLp.ofLp_toLp, tensorSpectralNorm_smul, abs_of_pos (inv_pos.mpr hF_pos),
      inv_mul_eq_div] at hmin
    rwa [hYₘ_norm, div_one]
  exact le_antisymm (le_csInf ⟨_, ⟨Yₘ.ofLp, hYₘ_ne, rfl⟩⟩ fun _ ⟨X, hX, hp⟩ ↦ hp ▸ hle_all X hX)
    (csInf_le (bddBelow_ratio_image d) ⟨Yₘ.ofLp, hYₘ_ne, rfl⟩)

end RankOneIdentityAndSignRatio

/-! ### 2. Li--Nakatsukasa--Soma--Uschmajew lower bound and orthogonal-tensor rigidity -/

section LiNakatsukasaSomaUschmajew

/-- Minimum complementary mode-dimension product $\min_{1 \le \nu \le k} \prod_{\mu \ne \nu} d_\mu$
for $k \ge 1$. -/
def minComplProd {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
    (fun ν : Fin k ↦ ∏ μ ∈ Finset.univ.erase ν, d μ)

/-- Unfolding lemma for `minComplProd`. -/
theorem minComplProd_def {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ) :
    minComplProd hk d =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        (fun ν : Fin k ↦ ∏ μ ∈ Finset.univ.erase ν, d μ) := by rfl

private theorem exists_complProd_eq_minComplProd {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ) :
    ∃ ν₀ : Fin k, (∏ μ ∈ Finset.univ.erase ν₀, d μ) = minComplProd hk d := by
  obtain ⟨ν₀, _, hν₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
    (fun ν : Fin k ↦ ∏ μ ∈ Finset.univ.erase ν, d μ)
  exact ⟨ν₀, hν₀.symm.trans (minComplProd_def hk d).symm⟩

/-- When all mode dimensions $d_j$ are positive, `minComplProd hk d` is positive. -/
theorem minComplProd_pos {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ} (hd : ∀ j, 0 < d j) :
    0 < minComplProd hk d := by
  obtain ⟨ν₀, hν₀⟩ := exists_complProd_eq_minComplProd hk d
  rw [← hν₀]; exact Finset.prod_pos fun μ _ ↦ hd μ

private theorem minComplProd_le_erase {k : ℕ} (hk : 0 < k) (d : Fin k → ℕ) (ν : Fin k) :
    minComplProd hk d ≤ ∏ μ ∈ Finset.univ.erase ν, d μ := by
  rw [minComplProd_def]; exact Finset.inf'_le _ (Finset.mem_univ ν)

private theorem minComplProd_eq_erase_of_forall_le {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ}
    {ν₀ : Fin k} (hmax : ∀ j : Fin k, d j ≤ d ν₀) :
    minComplProd hk d = ∏ μ ∈ Finset.univ.erase ν₀, d μ := by
  apply le_antisymm (minComplProd_le_erase hk d ν₀)
  rw [minComplProd_def]; refine Finset.le_inf' _ _ fun ν _ ↦ ?_
  by_cases hν : ν = ν₀
  · subst hν; exact le_rfl
  · have hmem₁ : ν ∈ Finset.univ.erase ν₀ := Finset.mem_erase.mpr ⟨hν, Finset.mem_univ ν⟩
    have hmem₂ : ν₀ ∈ Finset.univ.erase ν := Finset.mem_erase.mpr ⟨Ne.symm hν, Finset.mem_univ ν₀⟩
    have herase_comm : (Finset.univ.erase ν₀).erase ν = (Finset.univ.erase ν).erase ν₀ := by
      ext μ; simp [and_comm]
    rw [← Finset.mul_prod_erase (Finset.univ.erase ν₀) d hmem₁,
      ← Finset.mul_prod_erase (Finset.univ.erase ν) d hmem₂, herase_comm]
    exact Nat.mul_le_mul_right _ (hmax ν)

/-- If $d_1 \le \cdots \le d_k$ ($k \ge 1$), the minimum complementary product equals
$d_1 \cdots d_{k-1}$. -/
theorem minComplProd_eq_of_monotone {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ} (hmono : Monotone d) :
    minComplProd hk d = ∏ j ∈ Finset.univ.erase ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, d j :=
  minComplProd_eq_erase_of_forall_le hk fun j ↦
    hmono (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.isLt))

private theorem univ_erase_eq_map_succAbove {m : ℕ} (ν : Fin (m + 1)) :
    Finset.univ.erase ν = Finset.univ.map ν.succAboveEmb := by
  ext μ
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
    Fin.coe_succAboveEmb]
  refine ⟨fun hne ↦ ?_, fun ⟨l, hl⟩ ↦ hl ▸ Fin.succAbove_ne ν l⟩
  rcases Fin.eq_self_or_eq_succAbove ν μ with rfl | ⟨l, rfl⟩
  · exact absurd rfl hne
  · exact ⟨l, rfl⟩

private theorem prod_univ_erase_eq_prod_succAbove {M : Type*} [CommMonoid M] {m : ℕ}
    (ν : Fin (m + 1)) (f : Fin (m + 1) → M) :
    (∏ μ ∈ Finset.univ.erase ν, f μ) = ∏ l : Fin m, f (ν.succAbove l) := by
  rw [univ_erase_eq_map_succAbove, Finset.prod_map, Fin.coe_succAboveEmb]

private theorem insertNth_eta {m : ℕ} {α : Fin (m + 1) → Type*} (ν : Fin (m + 1))
    (g : ∀ μ : Fin (m + 1), α μ) :
    ν.insertNth (g ν) (fun l ↦ g (ν.succAbove l)) = g := by
  funext μ; rcases Fin.eq_self_or_eq_succAbove ν μ with rfl | ⟨l, rfl⟩
  · exact Fin.insertNth_apply_same _ _ _
  · exact Fin.insertNth_apply_succAbove _ _ _ l

private abbrev ComplIdx {m : ℕ} (d : Fin (m + 1) → ℕ) (ν : Fin (m + 1)) : Type :=
  ∀ l : Fin m, Fin (d (ν.succAbove l))

private abbrev ComplVec {m : ℕ} (d : Fin (m + 1) → ℕ) (ν : Fin (m + 1)) : Type :=
  ∀ l : Fin m, EuclideanSpace ℝ (Fin (d (ν.succAbove l)))

private abbrev ComplSphere {m : ℕ} (d : Fin (m + 1) → ℕ) (ν : Fin (m + 1)) : Type :=
  ∀ l : Fin m, Metric.sphere (0 : EuclideanSpace ℝ (Fin (d (ν.succAbove l)))) 1

private def insertNthEquiv {m : ℕ} {d : Fin (m + 1) → ℕ} (ν : Fin (m + 1)) :
    (Fin (d ν) × ComplIdx d ν) ≃ (∀ μ : Fin (m + 1), Fin (d μ)) where
  toFun p := ν.insertNth p.1 p.2
  invFun idx := (idx ν, fun l ↦ idx (ν.succAbove l))
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv idx := insertNth_eta ν idx

private def fiberInsertNthEquiv {m : ℕ} {d : Fin (m + 1) → ℕ} (ν : Fin (m + 1))
    (i : Fin (d ν)) :
    ComplIdx d ν ≃ {idx : ∀ μ : Fin (m + 1), Fin (d μ) // idx ν = i} where
  toFun α := ⟨ν.insertNth (α := fun μ : Fin (m + 1) ↦ Fin (d μ)) i α, by simp⟩
  invFun idx l := idx.1 (ν.succAbove l)
  left_inv α := by ext l; simp
  right_inv := fun ⟨f, hf⟩ ↦ by subst hf; exact Subtype.ext (insertNth_eta ν f)

private noncomputable def modeContract {m : ℕ} {d : Fin (m + 1) → ℕ} (ν : Fin (m + 1))
    (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ) (w : ComplVec d ν) :
    EuclideanSpace ℝ (Fin (d ν)) :=
  WithLp.toLp 2 fun i : Fin (d ν) ↦
    ∑ α : ComplIdx d ν, X (ν.insertNth i α) * ∏ l : Fin m, (w l).ofLp (α l)

private theorem modeContract_ofLp {m : ℕ} {d : Fin (m + 1) → ℕ} (ν : Fin (m + 1))
    (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ) (w : ComplVec d ν) (i : Fin (d ν)) :
    (modeContract ν X w).ofLp i =
      ∑ α : ComplIdx d ν, X (ν.insertNth i α) * ∏ l : Fin m, (w l).ofLp (α l) := rfl

private theorem modeContract_smul_tensor {m : ℕ} {d : Fin (m + 1) → ℕ} (ν : Fin (m + 1))
    (c : ℝ) (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ) (w : ComplVec d ν) :
    modeContract ν (c • X) w = c • modeContract ν X w := by
  ext i; simp [modeContract_ofLp, mul_assoc, Finset.mul_sum]

private theorem modeContract_smul_coords {m : ℕ} {d : Fin (m + 1) → ℕ} (ν : Fin (m + 1))
    (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ) (s : Fin m → ℝ) (w : ComplVec d ν) :
    modeContract ν X (fun l ↦ s l • w l) = (∏ l : Fin m, s l) • modeContract ν X w := by
  ext i; simp only [modeContract_ofLp, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [Finset.prod_mul_distrib]; ring

private theorem modeContract_eq_zero_of_coord_zero {m : ℕ} {d : Fin (m + 1) → ℕ}
    (ν : Fin (m + 1)) (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ)
    {w : ComplVec d ν} {l₀ : Fin m} (hl₀ : w l₀ = 0) : modeContract ν X w = 0 := by
  ext i; rw [modeContract_ofLp, PiLp.zero_apply]
  exact Finset.sum_eq_zero fun α _ ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀]), mul_zero]

private theorem modeContract_norm_sq_eq_fiber_sum {m : ℕ} {d : Fin (m + 1) → ℕ}
    (ν : Fin (m + 1)) (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ)
    (u : ∀ μ : Fin (m + 1), EuclideanSpace ℝ (Fin (d μ))) :
    ∑ i : Fin (d ν), (∑ idx : {idx : ∀ μ : Fin (m + 1), Fin (d μ) // idx ν = i},
        X idx.1 * ∏ μ ∈ Finset.univ.erase ν, (u μ).ofLp (idx.1 μ)) ^ 2 =
      ‖modeContract ν X (fun l ↦ u (ν.succAbove l))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, modeContract_ofLp, ← (fiberInsertNthEquiv ν i).sum_comp]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [fiberInsertNthEquiv, Equiv.coe_fn_mk]
  rw [prod_univ_erase_eq_prod_succAbove]; congr 1
  exact Finset.prod_congr rfl fun l _ ↦ by rw [Fin.insertNth_apply_succAbove]

private theorem multilinearFormOfTensor_insertNth_eq_inner {m : ℕ} {d : Fin (m + 1) → ℕ}
    (ν : Fin (m + 1)) (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d ν))) (w : ComplVec d ν) :
    multilinearFormOfTensor X
        (ν.insertNth (α := fun μ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin (d μ))) y w) =
      ⟪modeContract ν X w, y⟫_ℝ := by
  let zVec : ∀ μ : Fin (m + 1), EuclideanSpace ℝ (Fin (d μ)) := ν.insertNth y w
  change multilinearFormOfTensor X zVec = ⟪modeContract ν X w, y⟫_ℝ
  rw [multilinearFormOfTensor_apply, PiLp.inner_apply, ← (insertNthEquiv ν).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, modeContract_ofLp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let idx := ν.insertNth (α := fun μ : Fin (m + 1) ↦ Fin (d μ)) i α
  change X idx * (∏ μ : Fin (m + 1), (zVec μ).ofLp (idx μ)) = _
  rw [Fin.prod_univ_succAbove _ ν]
  have hsame : (zVec ν).ofLp (idx ν) = y.ofLp i := by
    dsimp only [zVec, idx]; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  have hrest : (∏ l : Fin m, (zVec (ν.succAbove l)).ofLp (idx (ν.succAbove l))) =
      ∏ l : Fin m, (w l).ofLp (α l) := Finset.prod_congr rfl fun l _ ↦ by
    dsimp only [zVec, idx]; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  rw [hsame, hrest]; dsimp only [idx]; ring

private theorem norm_modeContract_le {m : ℕ} {d : Fin (m + 1) → ℕ} (ν : Fin (m + 1))
    (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ) (w : ComplVec d ν) :
    ‖modeContract ν X w‖ ≤ tensorSpectralNorm X * ∏ l : Fin m, ‖w l‖ := by
  set v := modeContract ν X w
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (tensorSpectralNorm_nonneg X) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let y : EuclideanSpace ℝ (Fin (d ν)) := ‖v‖⁻¹ • v
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hinner : ⟪v, y⟫_ℝ = ‖v‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul]
    let zVec : ∀ μ : Fin (m + 1), EuclideanSpace ℝ (Fin (d μ)) := ν.insertNth y w
    have hle := (multilinearFormOfTensor X).le_opNorm zVec
    rw [Real.norm_eq_abs, ← tensorSpectralNorm_def] at hle
    have heval := (multilinearFormOfTensor_insertNth_eq_inner ν X y w).trans hinner
    have hprod : (∏ μ : Fin (m + 1), ‖zVec μ‖) = ∏ l : Fin m, ‖w l‖ := by
      rw [Fin.prod_univ_succAbove _ ν]
      have hsame : ‖zVec ν‖ = 1 := by dsimp [zVec]; rw [Fin.insertNth_apply_same, hy_norm]
      have hrest : (∏ l : Fin m, ‖zVec (ν.succAbove l)‖) = ∏ l : Fin m, ‖w l‖ :=
        Finset.prod_congr rfl fun l _ ↦ by dsimp [zVec]; rw [Fin.insertNth_apply_succAbove]
      rw [hsame, hrest, one_mul]
    rwa [heval, abs_of_pos hv_pos, hprod] at hle

private theorem tensorSpectralNorm_eq_one_of_modeContract_isometry {m : ℕ}
    {d : Fin (m + 1) → ℕ} (hd : ∀ j, 0 < d j) (ν : Fin (m + 1))
    {U : (∀ j : Fin (m + 1), Fin (d j)) → ℝ}
    (hU : ∀ w : ComplVec d ν, ‖modeContract ν U w‖ ^ 2 = ∏ l : Fin m, ‖w l‖ ^ 2) :
    tensorSpectralNorm U = 1 := by
  have hnorm_eq : ∀ w : ComplVec d ν, ‖modeContract ν U w‖ = ∏ l : Fin m, ‖w l‖ := fun w ↦ by
    have hsq := hU w; rw [Finset.prod_pow] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp hsq
  apply le_antisymm
  · rw [tensorSpectralNorm_def]
    refine (multilinearFormOfTensor U).opNorm_le_bound zero_le_one fun z ↦ ?_
    conv_lhs =>
      rw [← insertNth_eta ν z, Real.norm_eq_abs, multilinearFormOfTensor_insertNth_eq_inner]
    calc |⟪modeContract ν U (fun l ↦ z (ν.succAbove l)), z ν⟫_ℝ|
        ≤ ‖modeContract ν U (fun l ↦ z (ν.succAbove l))‖ * ‖z ν‖ := abs_real_inner_le_norm _ _
      _ = (∏ l : Fin m, ‖z (ν.succAbove l)‖) * ‖z ν‖ := by rw [hnorm_eq]
      _ = 1 * ∏ μ : Fin (m + 1), ‖z μ‖ := by rw [one_mul, Fin.prod_univ_succAbove _ ν, mul_comm]
  · let w₀ : ComplVec d ν := fun l ↦ EuclideanSpace.single ⟨0, hd (ν.succAbove l)⟩ (1 : ℝ)
    have hprod_one : (∏ l : Fin m, ‖w₀ l‖) = 1 := Finset.prod_eq_one fun l _ ↦ by simp [w₀]
    have hle := norm_modeContract_le ν U w₀; rwa [hnorm_eq, hprod_one, mul_one] at hle

private theorem integrable_sphereProd_of_continuous {m : ℕ} {r : Fin m → ℕ}
    {f : (∀ l : Fin m, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r l))) 1) → ℝ}
    (hf : Continuous f) : MeasureTheory.Integrable f (sphereProdMeasure r) := by
  have : ∀ l : Fin m, MeasureTheory.IsFiniteMeasure (sphereProbMeasure (r l)) := fun l ↦ by
    rw [sphereProbMeasure_def]; infer_instance
  have : MeasureTheory.IsFiniteMeasure (sphereProdMeasure r) := by
    rw [sphereProdMeasure_def]; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_modeContract_norm_sq {m : ℕ} {d : Fin (m + 1) → ℕ}
    (ν : Fin (m + 1)) (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ) :
    Continuous (fun x : ComplSphere d ν ↦ ‖modeContract ν X (fun l ↦ (x l).1)‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, modeContract_ofLp]; fun_prop

private theorem integral_sphereProd_prod_mul {m : ℕ} {r : Fin m → ℕ}
    (α β : ∀ l : Fin m, Fin (r l)) :
    ∫ x, (∏ l : Fin m, ((x l : EuclideanSpace ℝ (Fin (r l))).ofLp (α l) *
        (x l : EuclideanSpace ℝ (Fin (r l))).ofLp (β l))) ∂sphereProdMeasure r =
      if α = β then (∏ l : Fin m, (r l : ℝ))⁻¹ else 0 := by
  have : ∀ l : Fin m, MeasureTheory.IsFiniteMeasure (sphereProbMeasure (r l)) := fun l ↦ by
    rw [sphereProbMeasure_def]; infer_instance
  rw [sphereProdMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
    (fun l (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r l))) 1) ↦
      u.1.ofLp (α l) * u.1.ofLp (β l))]
  simp_rw [integral_sphereProbMeasure_mul]; split_ifs with hαβ
  · subst hαβ; simp only [↓reduceIte, one_div, Finset.prod_inv_distrib]
  · rcases Function.ne_iff.mp hαβ with ⟨l₀, hl₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])

private theorem integral_sphereProd_modeContract_norm_sq {m : ℕ} {d : Fin (m + 1) → ℕ}
    (ν : Fin (m + 1)) (X : (∀ j : Fin (m + 1), Fin (d j)) → ℝ) :
    ∫ x : ComplSphere d ν, ‖modeContract ν X (fun l ↦ (x l).1)‖ ^ 2
        ∂sphereProdMeasure (fun l ↦ d (ν.succAbove l)) =
      (∏ μ ∈ Finset.univ.erase ν, (d μ : ℝ))⁻¹ * tensorFrobeniusNorm X ^ 2 := by
  have hexp : ∀ x : ComplSphere d ν, ‖modeContract ν X (fun l ↦ (x l).1)‖ ^ 2 =
      ∑ i : Fin (d ν), ∑ α : ComplIdx d ν, ∑ β : ComplIdx d ν,
        (∏ l : Fin m, ((x l).1.ofLp (α l) * (x l).1.ofLp (β l))) *
          (X (ν.insertNth i α) * X (ν.insertNth i β)) := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, modeContract_ofLp, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, mul_comm]
  simp_rw [hexp]; rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
    integrable_sphereProd_of_continuous (by fun_prop)]
  have hslice : ∀ i : Fin (d ν), ∫ x : ComplSphere d ν, (∑ α : ComplIdx d ν, ∑ β : ComplIdx d ν,
      (∏ l : Fin m, ((x l).1.ofLp (α l) * (x l).1.ofLp (β l))) *
        (X (ν.insertNth i α) * X (ν.insertNth i β)))
      ∂sphereProdMeasure (fun l ↦ d (ν.succAbove l)) =
      (∏ l : Fin m, (d (ν.succAbove l) : ℝ))⁻¹ *
        ∑ α : ComplIdx d ν, X (ν.insertNth i α) ^ 2 := fun i ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
      integrable_sphereProd_of_continuous (by fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
      integrable_sphereProd_of_continuous (by fun_prop), Finset.sum_eq_single α]
    · rw [MeasureTheory.integral_mul_const, integral_sphereProd_prod_mul α α]; simp [sq]
    · intro β _ hβα
      rw [MeasureTheory.integral_mul_const, integral_sphereProd_prod_mul α β]; simp [hβα.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
  simp_rw [hslice, ← Finset.mul_sum]
  rw [(prod_univ_erase_eq_prod_succAbove ν fun μ ↦ (d μ : ℝ)).symm, tensorFrobeniusNorm_sq]
  congr 1; rw [← (insertNthEquiv ν).sum_comp, Fintype.sum_prod_type]; rfl

private theorem inv_complProd_mul_frob_sq_le_spec_sq {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (ν : Fin k) (X : (∀ j : Fin k, Fin (d j)) → ℝ) :
    (∏ μ ∈ Finset.univ.erase ν, (d μ : ℝ))⁻¹ * tensorFrobeniusNorm X ^ 2 ≤
      tensorSpectralNorm X ^ 2 := by
  cases k with
  | zero => exact Fin.elim0 ν
  | succ m =>
    have : ∀ l : Fin m, NeZero (d (ν.succAbove l)) := fun l ↦ ⟨(hd (ν.succAbove l)).ne'⟩
    rw [← integral_sphereProd_modeContract_norm_sq ν X]
    have hpt : ∀ x : ComplSphere d ν,
        ‖modeContract ν X (fun l ↦ (x l).1)‖ ^ 2 ≤ tensorSpectralNorm X ^ 2 := fun x ↦ by
      have hprod_one : (∏ l : Fin m, ‖(x l).1‖) = 1 :=
        Finset.prod_eq_one fun l _ ↦ norm_coe_sphere (x l)
      have hle := norm_modeContract_le ν X (fun l ↦ (x l).1)
      rw [hprod_one, mul_one] at hle; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact (MeasureTheory.integral_mono
      (integrable_sphereProd_of_continuous (continuous_modeContract_norm_sq ν X))
      (MeasureTheory.integrable_const _) hpt).trans_eq (by simp)

private theorem inv_sqrt_minComplProd_le_ratio {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) {X : (∀ j : Fin k, Fin (d j)) → ℝ} (hX : X ≠ 0) :
    1 / √(minComplProd hk d : ℝ) ≤ tensorSpectralNorm X / tensorFrobeniusNorm X := by
  obtain ⟨ν₀, hν₀⟩ := exists_complProd_eq_minComplProd hk d
  have hmin_pos : (0 : ℝ) < minComplProd hk d := Nat.cast_pos.mpr (minComplProd_pos hk hd)
  have hfrob_pos := tensorFrobeniusNorm_pos_of_ne_zero hX
  have hsq := inv_complProd_mul_frob_sq_le_spec_sq hd ν₀ X; rw [← Nat.cast_prod, hν₀] at hsq
  have hquot_sq : (1 / √(minComplProd hk d : ℝ)) ^ 2 ≤
      (tensorSpectralNorm X / tensorFrobeniusNorm X) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hmin_pos.le, div_pow,
      div_le_div_iff₀ hmin_pos (pow_pos hfrob_pos 2), one_mul]
    have hmul := mul_le_mul_of_nonneg_left hsq hmin_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hmin_pos.ne', one_mul, mul_comm] at hmul
  exact nonneg_le_nonneg_of_sq_le_sq
    (div_nonneg (tensorSpectralNorm_nonneg X) hfrob_pos.le) (by simpa [sq] using hquot_sq)

/-- Universal lower bound of Li, Nakatsukasa, Soma, and Uschmajew: for $k \ge 1$ and $d_j > 0$,
$(\min_{1 \le \nu \le k} \prod_{\mu \ne \nu} d_\mu)^{-1/2} \le
\mathrm{App}_k(\mathbb{R}; d_1, \dots, d_k)$. -/
theorem bestRankOneAppRatio_ge_inv_sqrt_minComplProd {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) : 1 / √(minComplProd hk d : ℝ) ≤ bestRankOneAppRatio d := by
  rw [bestRankOneAppRatio_def]
  let X₀ : (∀ j : Fin k, Fin (d j)) → ℝ := fun _ ↦ 1
  have hX₀ : X₀ ≠ 0 := fun h0 ↦ by have h := congrFun h0 (fun j ↦ ⟨0, hd j⟩); norm_num [X₀] at h
  exact le_csInf ⟨_, ⟨X₀, hX₀, rfl⟩⟩ fun _ ⟨X, hX, hp⟩ ↦
    hp ▸ inv_sqrt_minComplProd_le_ratio hk hd hX

/-- Negative-half real-power form of the Li--Nakatsukasa--Soma--Uschmajew lower bound. -/
theorem bestRankOneAppRatio_ge_rpow_neg_half_minComplProd {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) :
    ((minComplProd hk d : ℝ) ^ (-(1 : ℝ) / 2)) ≤ bestRankOneAppRatio d := by
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, ← one_div]
  exact bestRankOneAppRatio_ge_inv_sqrt_minComplProd hk hd

/-- Monotone-dimension specialization: if $d_1 \le \cdots \le d_k$ are positive ($k \ge 1$), then
$1 / \sqrt{d_1 \cdots d_{k-1}} \le \mathrm{App}_k(\mathbb{R}; d_1, \dots, d_k)$. -/
theorem bestRankOneAppRatio_ge_of_monotone {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (hmono : Monotone d) :
    1 / √(∏ j ∈ Finset.univ.erase ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, (d j : ℝ)) ≤
      bestRankOneAppRatio d := by
  rw [← Nat.cast_prod, ← minComplProd_eq_of_monotone hk hmono]
  exact bestRankOneAppRatio_ge_inv_sqrt_minComplProd hk hd

private theorem isOrthogonalTensor_norms_and_ratio {k : ℕ} (hk : 0 < k) {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) {U : (∀ j : Fin k, Fin (d j)) → ℝ} (hU : IsOrthogonalTensor U) :
    U ≠ 0 ∧ tensorSpectralNorm U = 1 ∧ tensorFrobeniusNorm U = √(minComplProd hk d : ℝ) ∧
      tensorSpectralNorm U / tensorFrobeniusNorm U = 1 / √(minComplProd hk d : ℝ) := by
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m =>
    rcases (isOrthogonalTensor_def U).mp hU with ⟨ν, hUν⟩
    have hw_iso : ∀ w : ComplVec d ν, ‖modeContract ν U w‖ ^ 2 = ∏ l : Fin m, ‖w l‖ ^ 2 :=
      fun w ↦ by
        let u : ∀ μ : Fin (m + 1), EuclideanSpace ℝ (Fin (d μ)) := ν.insertNth 0 w
        have hrem : (fun l ↦ u (ν.succAbove l)) = w := by
          funext l; dsimp only [u]; rw [Fin.insertNth_apply_succAbove]
        have h1 := hUν u
        rw [modeContract_norm_sq_eq_fiber_sum, hrem, prod_univ_erase_eq_prod_succAbove] at h1
        exact h1.trans (Finset.prod_congr rfl fun l _ ↦ by
          dsimp only [u]; rw [Fin.insertNth_apply_succAbove])
    have hspec := tensorSpectralNorm_eq_one_of_modeContract_isometry hd ν hw_iso
    have : ∀ l : Fin m, NeZero (d (ν.succAbove l)) := fun l ↦ ⟨(hd (ν.succAbove l)).ne'⟩
    have hint := integral_sphereProd_modeContract_norm_sq ν U
    have hconst_one : ∀ x : ComplSphere d ν, ‖modeContract ν U (fun l ↦ (x l).1)‖ ^ 2 = 1 :=
      fun x ↦ (hw_iso _).trans
        (Finset.prod_eq_one fun l _ ↦ by rw [norm_coe_sphere (x l), one_pow])
    simp_rw [hconst_one, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      at hint
    have hprod_pos : 0 < ∏ μ ∈ Finset.univ.erase ν, (d μ : ℝ) :=
      Finset.prod_pos fun μ _ ↦ Nat.cast_pos.mpr (hd μ)
    have hfrob_sq : tensorFrobeniusNorm U ^ 2 = ∏ μ ∈ Finset.univ.erase ν, (d μ : ℝ) := by
      have h := congrArg ((∏ μ ∈ Finset.univ.erase ν, (d μ : ℝ)) * ·) hint.symm
      rwa [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul, mul_one] at h
    have hfrob_eq_prod : tensorFrobeniusNorm U = √(∏ μ ∈ Finset.univ.erase ν, (d μ : ℝ)) := by
      rw [← Real.sqrt_sq (tensorFrobeniusNorm_nonneg U), hfrob_sq]
    have hU_ne : U ≠ 0 := fun h0 ↦ by rw [h0, tensorFrobeniusNorm_zero] at hfrob_sq; linarith
    have hrat := inv_sqrt_minComplProd_le_ratio hk hd hU_ne; rw [hspec, hfrob_eq_prod] at hrat
    have hmin_pos : (0 : ℝ) < minComplProd hk d := Nat.cast_pos.mpr (minComplProd_pos hk hd)
    have hsqrt_le : √(∏ μ ∈ Finset.univ.erase ν, (d μ : ℝ)) ≤ √(minComplProd hk d : ℝ) :=
      (one_div_le_one_div (Real.sqrt_pos.mpr hmin_pos) (Real.sqrt_pos.mpr hprod_pos)).mp hrat
    have hprod_le_min : (∏ μ ∈ Finset.univ.erase ν, d μ) ≤ minComplProd hk d := by
      have hreal := (Real.sqrt_le_sqrt_iff hmin_pos.le).mp hsqrt_le
      rw [← Nat.cast_prod] at hreal; exact_mod_cast hreal
    have hprod_eq_min := le_antisymm hprod_le_min (minComplProd_le_erase hk d ν)
    have hfrob_min : tensorFrobeniusNorm U = √(minComplProd hk d : ℝ) := by
      rw [hfrob_eq_prod, ← Nat.cast_prod, hprod_eq_min]
    exact ⟨hU_ne, hspec, hfrob_min, by rw [hspec, hfrob_min]⟩

/-- Rigidity of nonzero extremizers in the Li--Nakatsukasa--Soma--Uschmajew bound: for $k \ge 1$,
$d_j > 0$, and $\mathcal{X} \ne 0$,
$\|\mathcal{X}\|_\sigma / \|\mathcal{X}\|_2 = (\min_\nu \prod_{\mu \ne \nu} d_\mu)^{-1/2}$ holds if
and only if $\mathcal{X} = c \mathcal{U}$ for some $c \ne 0$ and some orthogonal tensor
$\mathcal{U}$. -/
theorem ratio_eq_inv_sqrt_minComplProd_iff_smul_isOrthogonalTensor {k : ℕ} (hk : 0 < k)
    {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    {X : (∀ j : Fin k, Fin (d j)) → ℝ} (hX : X ≠ 0) :
    tensorSpectralNorm X / tensorFrobeniusNorm X = 1 / √(minComplProd hk d : ℝ) ↔
      ∃ (c : ℝ) (U : (∀ j : Fin k, Fin (d j)) → ℝ),
        c ≠ 0 ∧ IsOrthogonalTensor U ∧ X = c • U := by
  constructor
  · intro hratio
    cases k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ m =>
      obtain ⟨ν₀, hν₀⟩ := exists_complProd_eq_minComplProd hk d
      have hmin_pos : (0 : ℝ) < minComplProd hk d := Nat.cast_pos.mpr (minComplProd_pos hk hd)
      have hfrob_pos := tensorFrobeniusNorm_pos_of_ne_zero hX
      set c := tensorSpectralNorm X
      have hc_eq : c = tensorFrobeniusNorm X / √(minComplProd hk d : ℝ) := by
        have h := (div_eq_iff hfrob_pos.ne').mp hratio
        linarith [show 1 / √(minComplProd hk d : ℝ) * tensorFrobeniusNorm X =
          tensorFrobeniusNorm X / √(minComplProd hk d : ℝ) by ring]
      have hc_pos : 0 < c := by rw [hc_eq]; exact div_pos hfrob_pos (Real.sqrt_pos.mpr hmin_pos)
      have hc_sq : c ^ 2 = (minComplProd hk d : ℝ)⁻¹ * tensorFrobeniusNorm X ^ 2 := by
        rw [hc_eq, div_pow, Real.sq_sqrt hmin_pos.le, div_eq_inv_mul]
      have : ∀ l : Fin m, NeZero (d (ν₀.succAbove l)) := fun l ↦ ⟨(hd (ν₀.succAbove l)).ne'⟩
      let g : ComplSphere d ν₀ → ℝ := fun x ↦ c ^ 2 - ‖modeContract ν₀ X (fun l ↦ (x l).1)‖ ^ 2
      have hcont_norm := continuous_modeContract_norm_sq ν₀ X
      have hg_cont : Continuous g := continuous_const.sub hcont_norm
      have hg_nn : 0 ≤ g := fun x ↦ by
        dsimp only [g]
        have hprod_one : (∏ l : Fin m, ‖(x l).1‖) = 1 :=
          Finset.prod_eq_one fun l _ ↦ norm_coe_sphere (x l)
        have hle := norm_modeContract_le ν₀ X (fun l ↦ (x l).1)
        rw [hprod_one, mul_one] at hle
        exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2)
      have hg_int : ∫ x, g x ∂sphereProdMeasure (fun l ↦ d (ν₀.succAbove l)) = 0 := by
        dsimp only [g]
        rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _)
          (integrable_sphereProd_of_continuous hcont_norm),
          MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
          integral_sphereProd_modeContract_norm_sq, ← Nat.cast_prod, hν₀, hc_sq, sub_self]
      have hg_zero : ∀ x, g x = 0 := funext_iff.mp ((hg_cont.ae_eq_iff_eq
        (sphereProdMeasure (fun l ↦ d (ν₀.succAbove l))) continuous_zero).mp
          ((MeasureTheory.integral_eq_zero_iff_of_nonneg hg_nn
            (integrable_sphereProd_of_continuous hg_cont)).mp hg_int))
      let U : (∀ j : Fin (m + 1), Fin (d j)) → ℝ := c⁻¹ • X
      refine ⟨c, U, hc_pos.ne', ?_, by
        dsimp [U]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩
      rw [isOrthogonalTensor_def]; refine ⟨ν₀, fun u ↦ ?_⟩
      rw [modeContract_norm_sq_eq_fiber_sum, prod_univ_erase_eq_prod_succAbove]
      set w : ComplVec d ν₀ := fun l ↦ u (ν₀.succAbove l)
      by_cases hzero : ∃ l₀ : Fin m, w l₀ = 0
      · rcases hzero with ⟨l₀, hl₀⟩
        have hul₀ : u (ν₀.succAbove l₀) = 0 := hl₀
        rw [modeContract_eq_zero_of_coord_zero ν₀ U hl₀, norm_zero, zero_pow two_ne_zero,
          Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hul₀])]
      · push Not at hzero
        have hw_pos : ∀ l : Fin m, 0 < ‖w l‖ := fun l ↦ norm_pos_iff.mpr (hzero l)
        let x : ComplSphere d ν₀ := fun l ↦ ⟨‖w l‖⁻¹ • w l, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hw_pos l)), inv_mul_cancel₀ (hw_pos l).ne']⟩
        have hw_eq : w = fun l ↦ ‖w l‖ • (x l).1 := by
          funext l; dsimp [x]; rw [smul_smul, mul_inv_cancel₀ (hw_pos l).ne', one_smul]
        have hx_norm_sq : ‖modeContract ν₀ X (fun l ↦ (x l).1)‖ ^ 2 = c ^ 2 :=
          (sub_eq_zero.mp (hg_zero x)).symm
        conv_lhs =>
          rw [hw_eq, show U = c⁻¹ • X from rfl, modeContract_smul_tensor, modeContract_smul_coords]
        rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
          sq_abs, hx_norm_sq, inv_pow, Finset.prod_pow]
        change (c ^ 2)⁻¹ * ((∏ l : Fin m, ‖u (ν₀.succAbove l)‖) ^ 2 * c ^ 2) =
          (∏ l : Fin m, ‖u (ν₀.succAbove l)‖) ^ 2
        field_simp [pow_ne_zero 2 hc_pos.ne']
  · rintro ⟨c, U, hc, hU, rfl⟩
    obtain ⟨_, _, _, hU_ratio⟩ := isOrthogonalTensor_norms_and_ratio hk hd hU
    rw [tensorSpectralNorm_smul, tensorFrobeniusNorm_smul,
      mul_div_mul_left _ _ (abs_ne_zero.mpr hc), hU_ratio]

/-- Equality characterization in the Li--Nakatsukasa--Soma--Uschmajew theorem: for $k \ge 1$ and
$d_j > 0$, $\mathrm{App}_k(\mathbb{R}; d_1, \dots, d_k) =
(\min_\nu \prod_{\mu \ne \nu} d_\mu)^{-1/2}$ if and only if an orthogonal tensor exists. -/
theorem bestRankOneAppRatio_eq_iff_exists_isOrthogonalTensor {k : ℕ} (hk : 0 < k)
    {d : Fin k → ℕ} (hd : ∀ j, 0 < d j) :
    bestRankOneAppRatio d = 1 / √(minComplProd hk d : ℝ) ↔
      ∃ U : (∀ j : Fin k, Fin (d j)) → ℝ, IsOrthogonalTensor U := by
  refine ⟨fun heq ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩
  · obtain ⟨X, hX, hX_eq⟩ := exists_ne_zero_ratio_eq_bestRankOneAppRatio hd
    obtain ⟨_, U, _, hU, _⟩ :=
      (ratio_eq_inv_sqrt_minComplProd_iff_smul_isOrthogonalTensor hk hd hX).mp (heq ▸ hX_eq)
    exact ⟨U, hU⟩
  · obtain ⟨hU_ne, _, _, hU_ratio⟩ := isOrthogonalTensor_norms_and_ratio hk hd hU
    refine le_antisymm ?_ (bestRankOneAppRatio_ge_inv_sqrt_minComplProd hk hd)
    rw [bestRankOneAppRatio_def]
    exact (csInf_le (bddBelow_ratio_image d) ⟨U, hU_ne, rfl⟩).trans_eq hU_ratio

end LiNakatsukasaSomaUschmajew

/-! ### 3. Square trilinear sign ratio classification and discrete gap -/

section SquareTrilinearSignRatio

private theorem signBestRankOneAppRatio_trilinear_eq {r m n : ℕ} :
    signBestRankOneAppRatio ![r, m, n] =
      (1 / √((r : ℝ) * (m : ℝ))) * (kszLambda r m n / √(n : ℝ)) := by
  rw [signBestRankOneAppRatio_eq_kszLambdaMulti_div, kszLambdaMulti_three_eq_kszLambda]
  have hprod : (∏ j : Fin 3, ((![r, m, n] : Fin 3 → ℕ) j : ℝ)) =
      ((r : ℝ) * (m : ℝ)) * (n : ℝ) := by rw [Fin.prod_univ_three]; rfl
  rw [hprod, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg m))]; ring

/-- Square trilinear sign-ratio classification and discrete spectral gap: for $r, n > 0$,
(1) $\mathrm{App}_3^\pm(r, n, n) = 1 / \sqrt{r n}$ iff $n$ is a Hadamard order and $r \le \rho(n)$;
(2) whenever equality fails, $\mathrm{App}_3^\pm(r, n, n) \ge (r n)^{-1/2} (1 + 2 / n^3)^{1/4}$. -/
theorem signBestRankOneAppRatio_trilinear_diag {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (signBestRankOneAppRatio ![r, n, n] = 1 / √((r : ℝ) * (n : ℝ)) ↔
      IsHadamardOrder n ∧ r ≤ TauCeti.radonHurwitz n) ∧
    (signBestRankOneAppRatio ![r, n, n] ≠ 1 / √((r : ℝ) * (n : ℝ)) →
      (1 / √((r : ℝ) * (n : ℝ))) * (1 + 2 / (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4) ≤
        signBestRankOneAppRatio ![r, n, n]) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac_pos : 0 < 1 / √((r : ℝ) * (n : ℝ)) :=
    div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hr_pos hn_pos))
  have hiff_lam : signBestRankOneAppRatio ![r, n, n] = 1 / √((r : ℝ) * (n : ℝ)) ↔
      kszLambda r n n = √(n : ℝ) := by
    rw [signBestRankOneAppRatio_trilinear_eq]
    conv_rhs => rw [← div_eq_one_iff_eq (Real.sqrt_pos.mpr hn_pos).ne']
    exact ⟨fun h ↦ mul_left_cancel₀ hfac_pos.ne' (by linarith), fun h ↦ by rw [h, mul_one]⟩
  refine ⟨hiff_lam.trans (kszLambda_diag_eq_sqrt_iff_isHadamardOrder_and_le_hurwitzRadon hr hn),
    fun hne ↦ ?_⟩
  have hdiv := div_le_div_of_nonneg_right ((kszLambda_diag_eq_sqrt_or_ge_fourth_root_gap hr
    hn).resolve_left (mt hiff_lam.mpr hne)) (Real.sqrt_nonneg (n : ℝ))
  have hsqrt_rpow : √(n : ℝ) = ((n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
    have h4 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
      calc √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
    rw [← h4, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]; norm_num
  have hquot : ((n : ℝ) ^ 2 + 2 / (n : ℝ)) ^ ((1 : ℝ) / 4) / √(n : ℝ) =
      (1 + 2 / (n : ℝ) ^ 3) ^ ((1 : ℝ) / 4) := by
    rw [hsqrt_rpow, ← Real.div_rpow (by positivity) (sq_nonneg _)]; congr 1; field_simp [hn_pos.ne']
  rw [hquot] at hdiv; rw [signBestRankOneAppRatio_trilinear_eq]
  exact mul_le_mul_of_nonneg_left hdiv hfac_pos.le

end SquareTrilinearSignRatio

/-! ### 4. Asymptotic best rank-one approximation ratios -/

section AsymptoticApproximationRatios

private theorem sq_le_two_pow_of_ge_four {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction hn with
  | refl => decide
  | @step k hk ih =>
    have hk4 : 4 ≤ k := hk
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left (by nlinarith) _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private theorem two_mul_logb_two_le_self {n : ℕ} (hn : 4 ≤ n) :
    2 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast sq_le_two_pow_of_ge_four hn
  have hrpow : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) ≤ (2 : ℝ) ^ (n : ℝ) := calc
    (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ))
      = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (2 : ℝ) := by rw [mul_comm, Real.rpow_mul two_pos.le]
    _ = (n : ℝ) ^ 2 := by rw [Real.rpow_two, Real.rpow_logb two_pos (by norm_num) hn_pos]
    _ ≤ (2 : ℝ) ^ n := hsq
    _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hrpow

private theorem fin_add_two_cases' {q : ℕ} (l : Fin (q + 2)) :
    (∃ ν : Fin q, l = Fin.castAdd 2 ν) ∨
      l = Fin.castSucc (Fin.last q) ∨ l = Fin.last (q + 1) :=
  Fin.lastCases (Or.inr (Or.inr rfl)) (fun l₁ ↦ Fin.lastCases (Or.inr (Or.inl rfl))
    (fun ν ↦ Or.inl ⟨ν, by ext; rfl⟩) l₁) l

private theorem higherDims_pos' {q m n : ℕ} {r : Fin q → ℕ}
    (hr : ∀ ν, 0 < r ν) (hm : 0 < m) (hn : 0 < n) (l : Fin (q + 2)) : 0 < higherDims r m n l := by
  rcases fin_add_two_cases' l with ⟨ν, rfl⟩ | rfl | rfl
  · rw [higherDims_castAdd_two]; exact hr ν
  · rw [higherDims_penultimate]; exact hm
  · rw [higherDims_last]; exact hn

private theorem higherDims_le_last {q m n : ℕ} {r : Fin q → ℕ}
    (hr : ∀ ν, r ν ≤ n) (hm : m ≤ n) (l : Fin (q + 2)) :
    higherDims r m n l ≤ higherDims r m n (Fin.last (q + 1)) := by
  rw [higherDims_last]; rcases fin_add_two_cases' l with ⟨ν, rfl⟩ | rfl | rfl
  · rw [higherDims_castAdd_two]; exact hr ν
  · rw [higherDims_penultimate]; exact hm
  · rw [higherDims_last]

private theorem prod_higherDims_nat {q : ℕ} (r : Fin q → ℕ) (m n : ℕ) :
    (∏ l : Fin (q + 2), higherDims r m n l) = ((∏ ν : Fin q, r ν) * m) * n := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, higherDims_last, higherDims_penultimate]
  congr 2; exact Finset.prod_congr rfl fun ν _ ↦ by
    rw [show ν.castSucc.castSucc = Fin.castAdd 2 ν by ext; rfl, higherDims_castAdd_two]

private theorem prod_erase_last_higherDims {q : ℕ} (r : Fin q → ℕ) (m n : ℕ) :
    (∏ μ ∈ Finset.univ.erase (Fin.last (q + 1)), higherDims r m n μ) =
      (∏ ν : Fin q, r ν) * m := by
  rw [prod_univ_erase_eq_prod_succAbove]
  have h1 : (∏ l : Fin (q + 1), higherDims r m n ((Fin.last (q + 1)).succAbove l)) =
      ∏ l : Fin (q + 1), higherDims r m n l.castSucc :=
    Finset.prod_congr rfl fun l _ ↦ by rw [Fin.succAbove_last]
  rw [h1, Fin.prod_univ_castSucc, higherDims_penultimate]; congr 1
  exact Finset.prod_congr rfl fun ν _ ↦ by
    rw [show ν.castSucc.castSucc = Fin.castAdd 2 ν by ext; rfl, higherDims_castAdd_two]

private theorem higherDims_singleton (r m n : ℕ) : higherDims ![r] m n = ![r, m, n] := by
  funext j; fin_cases j
  · exact higherDims_castAdd_two ![r] m n 0
  · exact higherDims_penultimate ![r] m n
  · exact higherDims_last ![r] m n

/-- Higher-order asymptotic best rank-one approximation ratios ($q \ge 1$, $k = q + 2$): if
$r_{\nu, n} > 0$, $1 \le m_n \le n$ for $n \ge 1$, and
$\limsup_{n \to \infty} (\sum_{\nu=1}^q r_{\nu, n}) / \log_2 n < 2$, then both $\mathrm{App}_{q+2}$
and $\mathrm{App}_{q+2}^\pm$ multiplied by $\sqrt{r_{1, n} \cdots r_{q, n} m_n}$ tend to $1$. -/
theorem asymptotic_bestRankOneAppRatio_higher {q : ℕ} (hq : 0 < q)
    {r : Fin q → ℕ → ℕ} {m : ℕ → ℕ}
    (hr : ∀ ν n, 1 ≤ n → 0 < r ν n) (hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ (((∑ ν : Fin q, (r ν n : ℝ)) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2) :
    Filter.Tendsto
      (fun n ↦ bestRankOneAppRatio (higherDims (fun ν ↦ r ν n) (m n) n) *
        √((∏ ν : Fin q, (r ν n : ℝ)) * (m n : ℝ))) Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n ↦ signBestRankOneAppRatio (higherDims (fun ν ↦ r ν n) (m n) n) *
        √((∏ ν : Fin q, (r ν n : ℝ)) * (m n : ℝ))) Filter.atTop (nhds 1) := by
  have hksz := (higher_order_asymptotic_construction hq hr hm hlim).1
  have hsign : Filter.Tendsto
      (fun n ↦ signBestRankOneAppRatio (higherDims (fun ν ↦ r ν n) (m n) n) *
        √((∏ ν : Fin q, (r ν n : ℝ)) * (m n : ℝ))) Filter.atTop (nhds 1) := by
    refine hksz.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hprod_pos : 0 < (∏ ν : Fin q, (r ν n : ℝ)) * (m n : ℝ) :=
      mul_pos (Finset.prod_pos fun ν _ ↦ Nat.cast_pos.mpr (hr ν n hn1))
        (Nat.cast_pos.mpr (hm n hn1).1)
    have hcast_prod : (∏ l : Fin (q + 2), (higherDims (fun ν ↦ r ν n) (m n) n l : ℝ)) =
        ((∏ ν : Fin q, (r ν n : ℝ)) * (m n : ℝ)) * (n : ℝ) := by
      rw [← Nat.cast_prod, prod_higherDims_nat]; push_cast; rfl
    rw [signBestRankOneAppRatio_eq_kszLambdaMulti_div, hcast_prod, Real.sqrt_mul hprod_pos.le]
    field_simp [(Real.sqrt_pos.mpr hprod_pos).ne']
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsign ?_ ?_, hsign⟩
  · filter_upwards [Filter.eventually_lt_of_limsup_lt hlim, Filter.eventually_ge_atTop 4]
      with n hlt hn4
    have hn1 : 1 ≤ n := by omega
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hsum_lt : (∑ ν : Fin q, (r ν n : ℝ)) < 2 * Real.logb 2 (n : ℝ) :=
      (div_lt_iff₀ hlog_pos).mp (EReal.coe_lt_coe_iff.mp hlt)
    have hr_le_n : ∀ ν : Fin q, r ν n ≤ n := fun ν ↦ by
      have hsingle : (r ν n : ℝ) ≤ ∑ μ : Fin q, (r μ n : ℝ) :=
        Finset.single_le_sum (fun μ _ ↦ Nat.cast_nonneg (r μ n)) (Finset.mem_univ ν)
      exact_mod_cast hsingle.trans (hsum_lt.le.trans (two_mul_logb_two_le_self hn4))
    have hmin_eq : minComplProd (Nat.succ_pos (q + 1))
        (higherDims (fun ν ↦ r ν n) (m n) n) = (∏ ν : Fin q, r ν n) * m n := by
      rw [minComplProd_eq_erase_of_forall_le (Nat.succ_pos (q + 1))
        (higherDims_le_last hr_le_n (hm n hn1).2), prod_erase_last_higherDims]
    have hsqrt_pos : 0 < √((∏ ν : Fin q, (r ν n : ℝ)) * (m n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (Finset.prod_pos fun ν _ ↦ Nat.cast_pos.mpr (hr ν n hn1))
        (Nat.cast_pos.mpr (hm n hn1).1))
    have hlo := bestRankOneAppRatio_ge_inv_sqrt_minComplProd (Nat.succ_pos (q + 1))
      (higherDims_pos' (fun ν ↦ hr ν n hn1) (hm n hn1).1 hn1)
    rw [hmin_eq, Nat.cast_mul, Nat.cast_prod] at hlo
    have hmul := mul_le_mul_of_nonneg_right hlo hsqrt_pos.le
    rwa [one_div_mul_cancel hsqrt_pos.ne'] at hmul
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    exact mul_le_mul_of_nonneg_right (bestRankOneAppRatio_le_signBestRankOneAppRatio
      (higherDims_pos' (fun ν ↦ hr ν n hn1) (hm n hn1).1 hn1)) (Real.sqrt_nonneg _)

/-- Trilinear asymptotic best rank-one approximation ratios: if $r_n > 0$ and $1 \le m_n \le n$ for
$n \ge 1$, and $\limsup_{n \to \infty} r_n / \log_2 n < 2$, then both $\mathrm{App}_3$ and
$\mathrm{App}_3^\pm$ multiplied by $\sqrt{r_n m_n}$ tend to $1$. -/
theorem asymptotic_bestRankOneAppRatio_trilinear
    {r m : ℕ → ℕ} (hr : ∀ n, 1 ≤ n → 0 < r n) (hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n)
    (hlim : Filter.limsup (fun n : ℕ ↦ (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2) :
    Filter.Tendsto
      (fun n ↦ bestRankOneAppRatio ![r n, m n, n] * √((r n : ℝ) * (m n : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n ↦ signBestRankOneAppRatio ![r n, m n, n] * √((r n : ℝ) * (m n : ℝ)))
      Filter.atTop (nhds 1) := by
  have h1 := asymptotic_bestRankOneAppRatio_higher Nat.zero_lt_one
    (r := fun _ : Fin 1 ↦ r) (fun _ n hn ↦ hr n hn) hm (by simpa [Fin.sum_univ_one] using hlim)
  have hd : ∀ n, higherDims (fun _ : Fin 1 ↦ r n) (m n) n = ![r n, m n, n] := fun n ↦ by
    simpa [show (fun _ : Fin 1 ↦ r n) = ![r n] by ext i; fin_cases i; rfl] using
      higherDims_singleton (r n) (m n) n
  simpa only [hd, Fin.prod_univ_one] using h1

end AsymptoticApproximationRatios

/-! ### 5. Non-degenerate intended-domain benchmarks and sequence witnesses -/

section BenchmarksAndWitnesses

private theorem trilinearDims_pos {r m n : ℕ} (hr : 0 < r) (hm : 0 < m) (hn : 0 < n)
    (j : Fin 3) : 0 < (![r, m, n] : Fin 3 → ℕ) j := by fin_cases j <;> simp [hr, hm, hn]

private theorem prod_erase_two_trilinear (r m n : ℕ) :
    (∏ j ∈ Finset.univ.erase (2 : Fin 3), (![r, m, n] : Fin 3 → ℕ) j) = r * m := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, prod_univ_erase_eq_prod_succAbove, Fin.prod_univ_two]
  rfl

private theorem minComplProd_trilinear_of_le {r m n : ℕ} (hrn : r ≤ n) (hmn : m ≤ n) :
    minComplProd (by decide : 0 < 3) ![r, m, n] = r * m := by
  have hmax : ∀ j : Fin 3, (![r, m, n] : Fin 3 → ℕ) j ≤ (![r, m, n] : Fin 3 → ℕ) 2 := fun j ↦ by
    fin_cases j <;> simp [hrn, hmn]
  rw [minComplProd_eq_erase_of_forall_le (by decide : 0 < 3) hmax, prod_erase_two_trilinear]

/-- Exact evaluation on the $2 \times 2 \times 4 \times 4$ quadrilinear format: both
$\mathrm{App}_4(\mathbb{R}; 2, 2, 4, 4)$ and $\mathrm{App}_4^\pm(2, 2, 4, 4)$ equal $1 / 4$, and an
orthogonal $4$-tensor of format $(2, 2, 4, 4)$ exists. -/
theorem bestRankOneAppRatio_quadrilinear_two_two_four_four :
    bestRankOneAppRatio (higherDims ![2, 2] 4 4) = 1 / 4 ∧
    signBestRankOneAppRatio (higherDims ![2, 2] 4 4) = 1 / 4 ∧
    ∃ U : (∀ j : Fin 4, Fin (higherDims ![2, 2] 4 4 j)) → ℝ, IsOrthogonalTensor U := by
  have hr_pos : ∀ ν : Fin 2, 0 < (![2, 2] : Fin 2 → ℕ) ν := fun ν ↦ by fin_cases ν <;> decide
  have hr_le : ∀ ν : Fin 2, (![2, 2] : Fin 2 → ℕ) ν ≤ 4 := fun ν ↦ by fin_cases ν <;> decide
  have hd_pos := higherDims_pos' hr_pos (by decide : 0 < 4) (by decide : 0 < 4)
  have hmin : minComplProd (by decide : 0 < 4) (higherDims ![2, 2] 4 4) = 16 := by
    rw [minComplProd_eq_erase_of_forall_le (by decide : 0 < 4)
      (higherDims_le_last hr_le (le_refl 4)), prod_erase_last_higherDims, Fin.prod_univ_two]; decide
  have hsqrt16 : √((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprod64 : (∏ j : Fin 4, (higherDims (![2, 2] : Fin 2 → ℕ) 4 4 j : ℝ)) = 64 := by
    rw [← Nat.cast_prod, prod_higherDims_nat, Fin.prod_univ_two]; norm_num
  have hsign : signBestRankOneAppRatio (higherDims ![2, 2] 4 4) = 1 / 4 := by
    rw [signBestRankOneAppRatio_eq_kszLambdaMulti_div,
      kszLambdaMulti_quadrilinear_two_two_four_four.1, hprod64,
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hlo := bestRankOneAppRatio_ge_inv_sqrt_minComplProd (by decide : 0 < 4) hd_pos
  rw [hmin, hsqrt16] at hlo
  have hbest : bestRankOneAppRatio (higherDims ![2, 2] 4 4) = 1 / 4 :=
    le_antisymm ((bestRankOneAppRatio_le_signBestRankOneAppRatio hd_pos).trans_eq hsign) hlo
  refine ⟨hbest, hsign,
    (bestRankOneAppRatio_eq_iff_exists_isOrthogonalTensor (by decide : 0 < 4) hd_pos).mp ?_⟩
  rw [hmin, hsqrt16, hbest]

/-- Exact evaluation on the $2 \times 4 \times 4$ trilinear format: both
$\mathrm{App}_3(\mathbb{R}; 2, 4, 4)$ and $\mathrm{App}_3^\pm(2, 4, 4)$ equal $1 / \sqrt{8}$. -/
theorem bestRankOneAppRatio_two_four_four :
    bestRankOneAppRatio ![2, 4, 4] = 1 / √(8 : ℝ) ∧
    signBestRankOneAppRatio ![2, 4, 4] = 1 / √(8 : ℝ) := by
  have hsign : signBestRankOneAppRatio ![2, 4, 4] = 1 / √(8 : ℝ) := by
    have h := (signBestRankOneAppRatio_trilinear_diag (r := 2) (n := 4)
      (by decide) (by decide)).1.mpr ⟨isHadamardOrder_four, by simp⟩
    simpa [show (2 : ℝ) * (4 : ℝ) = 8 by norm_num] using h
  have hd_pos := trilinearDims_pos (by decide : 0 < 2) (by decide : 0 < 4) (by decide : 0 < 4)
  have hmono : Monotone (![2, 4, 4] : Fin 3 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hlo := bestRankOneAppRatio_ge_of_monotone (by decide : 0 < 3) hd_pos hmono
  have herase : (∏ j ∈ Finset.univ.erase (⟨3 - 1, Nat.sub_lt (by decide : 0 < 3) zero_lt_one⟩ :
      Fin 3), ((![2, 4, 4] : Fin 3 → ℕ) j : ℝ)) = 8 := by
    rw [← Nat.cast_prod, show (⟨3 - 1, Nat.sub_lt (by decide : 0 < 3) zero_lt_one⟩ : Fin 3) = 2
      from rfl, prod_erase_two_trilinear]; norm_num
  rw [herase] at hlo
  exact ⟨le_antisymm ((bestRankOneAppRatio_le_signBestRankOneAppRatio hd_pos).trans_eq hsign) hlo,
    hsign⟩

/-- Exact evaluation on the Paley order-$12$ Hadamard-row format $12 \times 1 \times 12$: both
$\mathrm{App}_3(\mathbb{R}; 12, 1, 12)$ and $\mathrm{App}_3^\pm(12, 1, 12)$ equal $1 / \sqrt{12}$.
-/
theorem bestRankOneAppRatio_twelve_one_twelve :
    bestRankOneAppRatio ![12, 1, 12] = 1 / √(12 : ℝ) ∧
    signBestRankOneAppRatio ![12, 1, 12] = 1 / √(12 : ℝ) := by
  have hsign : signBestRankOneAppRatio ![12, 1, 12] = 1 / √(12 : ℝ) := by
    rw [signBestRankOneAppRatio_trilinear_eq, kszLambda_n_one_n_eq_sqrt isHadamardOrder_twelve,
      div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]; norm_num
  have hd_pos := trilinearDims_pos (by decide : 0 < 12) (by decide : 0 < 1) (by decide : 0 < 12)
  have hlo := bestRankOneAppRatio_ge_inv_sqrt_minComplProd (by decide : 0 < 3) hd_pos
  rw [minComplProd_trilinear_of_le (le_refl 12) (by decide),
    show ((12 * 1 : ℕ) : ℝ) = 12 by norm_num] at hlo
  exact ⟨le_antisymm ((bestRankOneAppRatio_le_signBestRankOneAppRatio hd_pos).trans_eq hsign) hlo,
    hsign⟩

/-- Non-attaining square trilinear benchmark ($r = 3$, $n = 2$, where $3 > \rho(2) = 2$):
$\mathrm{App}_3^\pm(3, 2, 2) \ne 1 / \sqrt{6}$ and
$\mathrm{App}_3^\pm(3, 2, 2) \ge (1 / \sqrt{6}) (5 / 4)^{1/4}$. -/
theorem signBestRankOneAppRatio_three_two_two_gap :
    signBestRankOneAppRatio ![3, 2, 2] ≠ 1 / √(6 : ℝ) ∧
    (1 / √(6 : ℝ)) * (5 / 4 : ℝ) ^ ((1 : ℝ) / 4) ≤ signBestRankOneAppRatio ![3, 2, 2] := by
  have hdiag := signBestRankOneAppRatio_trilinear_diag (r := 3) (n := 2) (by decide) (by decide)
  have hne : signBestRankOneAppRatio ![3, 2, 2] ≠ 1 / √((3 : ℝ) * (2 : ℝ)) := fun heq ↦ by
    have hle := (hdiag.1.mp heq).2; rw [TauCeti.radonHurwitz_two] at hle; omega
  exact ⟨by simpa [show (3 : ℝ) * (2 : ℝ) = 6 by norm_num] using hne,
    by simpa [show (3 : ℝ) * (2 : ℝ) = 6 by norm_num,
      show (1 : ℝ) + 2 / (2 : ℝ) ^ 3 = 5 / 4 by norm_num] using hdiag.2 hne⟩

/-- Concrete sequence witness for `asymptotic_bestRankOneAppRatio_trilinear` with
$r_n = \max(1, \lfloor \log_2 n \rfloor)$ and $m_n = \max(1, n)$. -/
theorem asymptotic_bestRankOneAppRatio_trilinear_floor_logb :
    let r : ℕ → ℕ := fun n ↦ max 1 ⌊Real.logb 2 (n : ℝ)⌋₊
    let m : ℕ → ℕ := fun n ↦ max 1 n
    (∀ n, 1 ≤ n → 0 < r n) ∧ (∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n) ∧
    Filter.limsup (fun n : ℕ ↦ (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal)) Filter.atTop < 2 ∧
    Filter.Tendsto (fun n ↦ bestRankOneAppRatio ![r n, m n, n] * √((r n : ℝ) * (m n : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n ↦ signBestRankOneAppRatio ![r n, m n, n] * √((r n : ℝ) * (m n : ℝ)))
      Filter.atTop (nhds 1) := by
  let r : ℕ → ℕ := fun n ↦ max 1 ⌊Real.logb 2 (n : ℝ)⌋₊
  let m : ℕ → ℕ := fun n ↦ max 1 n
  have hr : ∀ n, 1 ≤ n → 0 < r n := fun _ _ ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm : ∀ n, 1 ≤ n → 1 ≤ m n ∧ m n ≤ n := fun n hn ↦ ⟨le_max_left 1 n, max_le hn le_rfl⟩
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal) ≤ (1 : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
    have hr_le : (r n : ℝ) ≤ 1 * Real.logb 2 (n : ℝ) := by
      dsimp only [r]; rw [max_eq_right (Nat.le_floor (by simpa using hlog_ge1)), one_mul]
      exact Nat.floor_le hlog_pos.le
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hlog_pos).mpr hr_le)
  have hlim : Filter.limsup (fun n : ℕ ↦ (((r n : ℝ) / Real.logb 2 (n : ℝ)) : EReal))
      Filter.atTop < 2 := (Filter.limsup_le_of_le (by isBoundedDefault) hev_le).trans_lt
    (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hasymp := asymptotic_bestRankOneAppRatio_trilinear hr hm hlim
  exact ⟨hr, hm, hlim, hasymp.1, hasymp.2⟩

end BenchmarksAndWitnesses

end Papers.arxiv_2608_08246
