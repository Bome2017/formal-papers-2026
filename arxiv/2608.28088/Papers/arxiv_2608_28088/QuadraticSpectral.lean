module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "A Refined Parameter Condition
   in the Lyapunov Analysis of IGAHD", arXiv:2608.28088, https://arxiv.org/abs/2608.28088.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28088.QuadraticModal
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.EReal.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Spectral Threshold, Geometric Decay, and Comparison Chain on Convex Quadratics

Fixed-matrix and uniform spectral Schur-stability characterizations, perturbed discrete Stein
contraction, geometric decay and accelerated convergence of IGAHD on finite-dimensional convex
quadratic objectives (including $\alpha = 3$), four-condition parameter comparison chain
$2 \le 2/q \le \Psi(q) < T(q)$, spectral boundary obstruction, and non-vacuity witness in Lean with
standard axioms, following Samir Adly, *A Refined Parameter Condition in the Lyapunov Analysis of
IGAHD* (`arXiv:2608.28088`).

## Main declarations

* `Papers.arxiv_2608_28088.modalPhi`, `Papers.arxiv_2608_28088.fixedQuadThreshold`,
  `Papers.arxiv_2608_28088.coe_lt_fixedQuadThreshold_iff`,
  `Papers.arxiv_2608_28088.fixed_quadratic_schurStable_iff`,
  `Papers.arxiv_2608_28088.fixed_quadratic_convergence`:
  fixed-matrix modal threshold in `EReal` (with empty-set minimum $= +\infty$), necessary and
  sufficient modal Schur stability, geometric objective and gradient decay, asymptotic rates, and
  iterate convergence to a minimizer including at $\alpha = 3$.
* `Papers.arxiv_2608_28088.spectralThreshold`,
  `Papers.arxiv_2608_28088.modalPhi_two_thirds`,
  `Papers.arxiv_2608_28088.modalPhi_sub_nine_halves`,
  `Papers.arxiv_2608_28088.nine_halves_le_modalPhi`,
  `Papers.arxiv_2608_28088.strictAntiOn_modalPhi`,
  `Papers.arxiv_2608_28088.strictMonoOn_modalPhi`,
  `Papers.arxiv_2608_28088.spectralThreshold_le_modalPhi`,
  `Papers.arxiv_2608_28088.uniform_quadratic_schurStable_iff`,
  `Papers.arxiv_2608_28088.uniform_quadratic_convergence`:
  uniform quadratic threshold $T(q_{\max})$ and uniform Schur-stability/convergence theorem over the
  smooth convex quadratic class $Q \succeq 0$, $\lVert Q \rVert \le L$.
* `Papers.arxiv_2608_28088.igahdPsi`, `Papers.arxiv_2608_28088.strictAntiOn_igahdPsi`,
  `Papers.arxiv_2608_28088.igahdPsi_two_thirds`,
  `Papers.arxiv_2608_28088.igahdPsi_two_thirds_lt_nine_halves`,
  `Papers.arxiv_2608_28088.two_le_inv_le_psi_lt_spectralThreshold`,
  `Papers.arxiv_2608_28088.exists_unit_eigenvalue_at_spectralThreshold`,
  `Papers.arxiv_2608_28088.quadWitnessMat`,
  `Papers.arxiv_2608_28088.quadratic_beyond_lyapunov_witness`:
  four-condition comparison chain $2 \le 2/q \le \Psi(q) < T(q)$, boundary unit-modulus eigenvalue
  `-1`, and non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` strictly beyond the refined Lyapunov
  region.

## Source correspondence

From `refined_parameter_condition_igahd.tex`:

* :
  - , ,
    , :
    `modalPhi`, `fixedQuadThreshold`, `coe_lt_fixedQuadThreshold_iff`,
    `fixed_quadratic_schurStable_iff`, `fixed_quadratic_convergence`.
  - , :
    `spectralThreshold`, `modalPhi_two_thirds`, `modalPhi_sub_nine_halves`,
    `nine_halves_le_modalPhi`, `strictAntiOn_modalPhi`, `strictMonoOn_modalPhi`,
    `spectralThreshold_le_modalPhi`, `uniform_quadratic_schurStable_iff`,
    `uniform_quadratic_convergence`.
  - Four-condition parameter comparison chain: `igahdPsi`, `strictAntiOn_igahdPsi`,
    `igahdPsi_two_thirds`, `igahdPsi_two_thirds_lt_nine_halves`,
    `two_le_inv_le_psi_lt_spectralThreshold`, `quadWitnessMat`,
    `quadratic_beyond_lyapunov_witness`.
*  (spectral threshold paragraph):
  `exists_unit_eigenvalue_at_spectralThreshold`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology Matrix Matrix.Norms.L2Operator Asymptotics

namespace Papers.arxiv_2608_28088

/-! ### Fixed-matrix modal threshold, geometric decay, and iterate convergence -/

section FixedQuadratic

/-- Normalized modal threshold function
$$\phi(q) := \frac{4 - 3q}{2q(1 - q)}.$$ -/
noncomputable def modalPhi (q : ℝ) : ℝ :=
  (4 - 3 * q) / (2 * q * (1 - q))

/-- Defining equation for `modalPhi`. -/
theorem modalPhi_def (q : ℝ) :
    modalPhi q = (4 - 3 * q) / (2 * q * (1 - q)) := rfl

/-- Fixed-matrix modal stability threshold in `EReal` (interpreting the minimum over an empty index
set as $\top = +\infty$):
$$\min_{\substack{\lambda \in \sigma(Q) \\ 0 < s\lambda < 1}} \phi(s\lambda).$$ -/
noncomputable def fixedQuadThreshold {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : EReal :=
  sInf ((fun lam : ℝ ↦ (modalPhi (s * lam) : EReal)) ''
    {lam ∈ spectrum ℝ Q | 0 < s * lam ∧ s * lam < 1})

/-- Defining equation for `fixedQuadThreshold`. -/
theorem fixedQuadThreshold_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    fixedQuadThreshold Q s =
      sInf ((fun lam : ℝ ↦ (modalPhi (s * lam) : EReal)) ''
        {lam ∈ spectrum ℝ Q | 0 < s * lam ∧ s * lam < 1}) := rfl

/-- Exact characterization of `((t : ℝ) : EReal) < fixedQuadThreshold Q s`: since `spectrum ℝ Q` is
finite, the `EReal` infimum is `⊤` when no eigenvalue satisfies `0 < s * lam < 1` and is attained
otherwise. -/
theorem coe_lt_fixedQuadThreshold_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    ((t : ℝ) : EReal) < fixedQuadThreshold Q s ↔
      ∀ lam ∈ spectrum ℝ Q, 0 < s * lam → s * lam < 1 → t < modalPhi (s * lam) := by
  rw [fixedQuadThreshold_def]
  let S : Set ℝ := {lam ∈ spectrum ℝ Q | 0 < s * lam ∧ s * lam < 1}
  have hS_fin : S.Finite := (Matrix.finite_real_spectrum (A := Q)).subset fun _ h ↦ h.1
  constructor
  · intro hlt lam hlam hq0 hq1
    have hmem : (modalPhi (s * lam) : EReal) ∈
        (fun μ : ℝ ↦ (modalPhi (s * μ) : EReal)) '' S := ⟨lam, ⟨hlam, hq0, hq1⟩, rfl⟩
    exact EReal.coe_lt_coe_iff.mp (hlt.trans_le (sInf_le hmem))
  · intro hall
    by_cases hne : S.Nonempty
    · classical
      let F : Finset ℝ := hS_fin.toFinset
      have hF_ne : F.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
      obtain ⟨lam₀, hlam₀F, hmin⟩ :=
        Finset.exists_min_image F (fun μ ↦ modalPhi (s * μ)) hF_ne
      have hlam₀S : lam₀ ∈ S := (hS_fin.mem_toFinset).mp hlam₀F
      have ht_lt : ((t : ℝ) : EReal) < (modalPhi (s * lam₀) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (hall lam₀ hlam₀S.1 hlam₀S.2.1 hlam₀S.2.2)
      refine ht_lt.trans_le (le_sInf ?_)
      rintro _ ⟨μ, hμS, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hmin μ ((hS_fin.mem_toFinset).mpr hμS))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      change ((t : ℝ) : EReal) < sInf ((fun μ : ℝ ↦ (modalPhi (s * μ) : EReal)) '' S)
      rw [hne, Set.image_empty, sInf_empty]
      exact EReal.coe_lt_top t

/-- For a fixed symmetric positive semidefinite matrix `Q` with `‖Q‖ ≤ L`, $0 < s \le 1/L$, and
$\beta \ge 0$, the limiting modal matrices associated with all positive eigenvalues of `Q` are
Schur stable if and only if
`((β / √s : ℝ) : EReal) < fixedQuadThreshold Q s`. -/
theorem fixed_quadratic_schurStable_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {L s β : ℝ} (hQ : Q.PosSemidef) (hL : 0 < L) (hQ_norm : ‖Q‖ ≤ L)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (hβ : 0 ≤ β) :
    (∀ lam ∈ spectrum ℝ Q, 0 < lam →
      (modalLimitMat (s * lam) (β * lam * √s)).IsSchurStable) ↔
      ((β / √s : ℝ) : EReal) < fixedQuadThreshold Q s := by
  rw [coe_lt_fixedQuadThreshold_iff]
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hsqrt_sq : √s * √s = s := Real.mul_self_sqrt hs_pos.le
  constructor
  · intro hstab lam hlam hq0 hq1
    have hlam_pos : 0 < lam := pos_of_mul_pos_right hq0 hs_pos.le
    have hd_nonneg : 0 ≤ β * lam * √s := mul_nonneg (mul_nonneg hβ hlam_pos.le) hsqrt_pos.le
    have hd_lt := (isSchurStable_modalLimitMat_iff hq0 hq1 hd_nonneg).mp (hstab lam hlam hlam_pos)
    have hd_eq : β * lam * √s = (s * lam) * (β / √s) := by
      calc β * lam * √s
          = β * lam * (√s * (√s / √s)) := by rw [div_self hsqrt_pos.ne', mul_one]
        _ = (√s * √s) * lam * (β / √s) := by ring
        _ = (s * lam) * (β / √s) := by rw [hsqrt_sq]
    have hphi_eq : (4 - 3 * (s * lam)) / (2 * (1 - s * lam)) = (s * lam) * modalPhi (s * lam) := by
      rw [modalPhi_def]; field_simp [hq0.ne']
    rw [hd_eq, hphi_eq] at hd_lt
    exact lt_of_mul_lt_mul_left hd_lt hq0.le
  · intro hcond lam hlam hlam_pos
    obtain ⟨j, rfl⟩ := (mem_spectrum_real_iff_exists_eigenvalues hQ).mp hlam
    have hj_le : hQ.isHermitian.eigenvalues j ≤ L := (eigenvalues_le_of_norm_le hQ hQ_norm j).2
    have hq_pos : 0 < s * hQ.isHermitian.eigenvalues j := mul_pos hs_pos hlam_pos
    have hq_le_one : s * hQ.isHermitian.eigenvalues j ≤ 1 := by
      calc s * hQ.isHermitian.eigenvalues j ≤ s * L := mul_le_mul_of_nonneg_left hj_le hs_pos.le
        _ ≤ (1 / L) * L := mul_le_mul_of_nonneg_right hs_le hL.le
        _ = 1 := one_div_mul_cancel hL.ne'
    rcases eq_or_lt_of_le hq_le_one with hq_eq | hq_lt
    · rw [hq_eq]; exact isSchurStable_modalLimitMat_one _
    · have hd_nonneg : 0 ≤ β * hQ.isHermitian.eigenvalues j * √s :=
        mul_nonneg (mul_nonneg hβ hlam_pos.le) hsqrt_pos.le
      rw [isSchurStable_modalLimitMat_iff hq_pos hq_lt hd_nonneg]
      have hmul := mul_lt_mul_of_pos_left
        (hcond (hQ.isHermitian.eigenvalues j) hlam hq_pos hq_lt) hq_pos
      have hd_eq : (s * hQ.isHermitian.eigenvalues j) * (β / √s) =
          β * hQ.isHermitian.eigenvalues j * √s := by
        calc (s * hQ.isHermitian.eigenvalues j) * (β / √s)
            = ((√s * √s) * hQ.isHermitian.eigenvalues j) * (β / √s) := by rw [hsqrt_sq]
          _ = β * hQ.isHermitian.eigenvalues j * (√s * (√s / √s)) := by ring
          _ = β * hQ.isHermitian.eigenvalues j * √s := by rw [div_self hsqrt_pos.ne', mul_one]
      have hphi_eq : (s * hQ.isHermitian.eigenvalues j) *
          modalPhi (s * hQ.isHermitian.eigenvalues j) =
          (4 - 3 * (s * hQ.isHermitian.eigenvalues j)) /
            (2 * (1 - s * hQ.isHermitian.eigenvalues j)) := by
        rw [modalPhi_def]; field_simp [hq_pos.ne']
      rwa [hd_eq, hphi_eq] at hmul

private lemma dotProduct_mulVec_le_opNorm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → ℝ) : z ⬝ᵥ (B *ᵥ z) ≤ ‖B‖ * (z ⬝ᵥ z) := by
  let ez : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 z
  have hnorm_sq : ‖ez‖ ^ 2 = z ⬝ᵥ z := by
    simpa [dotProduct, sq, ez] using EuclideanSpace.norm_sq_eq ez
  have hinner : z ⬝ᵥ (B *ᵥ z) = ⟪ez, Matrix.toEuclideanCLM (𝕜 := ℝ) B ez⟫ :=
    (Matrix.inner_toEuclideanCLM B ez ez).symm
  rw [hinner, ← hnorm_sq]
  calc ⟪ez, Matrix.toEuclideanCLM (𝕜 := ℝ) B ez⟫
      ≤ ‖ez‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B ez‖ := real_inner_le_norm _ _
    _ ≤ ‖ez‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖ez‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm ez) (norm_nonneg _)
    _ = ‖B‖ * ‖ez‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

private lemma dotProduct_self_nonneg_fin2 (z : Fin 2 → ℝ) : 0 ≤ z ⬝ᵥ z := by
  rw [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

/-- Perturbed discrete Stein contraction for a time-varying $2 \times 2$ linear recurrence
$Z_{k+1} = A_k Z_k$ whose transition matrices converge to a Schur-stable limit $A_\infty$. -/
private lemma exists_geometric_decay_of_tendsto_isSchurStable
    {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {A_inf : Matrix (Fin 2) (Fin 2) ℝ}
    (htend : Tendsto A atTop (𝓝 A_inf)) (hA : A_inf.IsSchurStable)
    {Z : ℕ → Fin 2 → ℝ} (hZ : ∀ k : ℕ, 1 ≤ k → Z (k + 1) = A k *ᵥ Z k) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ k₁ ≥ 1, ∀ k ≥ k₁, |Z k 0| ≤ C * ρ ^ k := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.steinSeries A_inf 1
  have hP_pos : P.PosDef := hA.posDef_steinSeries Matrix.PosDef.one
  have hP_stein : P - A_infᵀ * P * A_inf = 1 := by
    simpa [Matrix.steinLinearMap_apply] using hA.steinLinearMap_steinSeries 1
  have hP_ge_one : (P - 1).PosSemidef :=
    hA.posSemidef_steinSeries_sub_self Matrix.PosDef.one.posSemidef
  have hlower : ∀ z : Fin 2 → ℝ, z ⬝ᵥ z ≤ z ⬝ᵥ (P *ᵥ z) := fun z ↦ by
    have h0 := hP_ge_one.dotProduct_mulVec_nonneg z
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h0
    linarith
  let M : ℝ := ‖P‖ + 1
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg P]
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hupper : ∀ z : Fin 2 → ℝ, z ⬝ᵥ (P *ᵥ z) ≤ M * (z ⬝ᵥ z) := fun z ↦
    (dotProduct_mulVec_le_opNorm P z).trans
      (by dsimp [M]; linarith [dotProduct_self_nonneg_fin2 z])
  let E : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ (A k)ᵀ * P * A k - (P - 1)
  have hE_tendsto : Tendsto E atTop (𝓝 0) := by
    have hAt : Tendsto (fun k ↦ (A k)ᵀ) atTop (𝓝 A_infᵀ) :=
      (continuous_id.matrix_transpose.tendsto A_inf).comp htend
    have hconj : Tendsto (fun k ↦ (A k)ᵀ * P * A k) atTop (𝓝 (A_infᵀ * P * A_inf)) :=
      (hAt.mul_const P).mul htend
    have hlim : A_infᵀ * P * A_inf - (P - 1) = 0 := by
      ext i j; have h := congr_fun (congr_fun hP_stein i) j; simp at h ⊢; linarith
    have hsub := hconj.sub (tendsto_const_nhds (x := P - 1))
    rwa [hlim] at hsub
  have hE_small : ∀ᶠ k in atTop, ‖E k‖ < 1 / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hE_tendsto).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and hE_small)
  have hk₁_ge : 1 ≤ k₁ := (hk₁ k₁ le_rfl).1
  let r : ℝ := 1 - 1 / (2 * M)
  have hr_pos : 0 < r := by
    have : 1 / (2 * M) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)
    dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith [div_pos one_pos (mul_pos two_pos hM_pos)]
  have hstep : ∀ k ≥ k₁, Z (k + 1) ⬝ᵥ (P *ᵥ Z (k + 1)) ≤ r * (Z k ⬝ᵥ (P *ᵥ Z k)) := by
    intro k hk
    rw [hZ k (hk₁_ge.trans hk)]
    let z := Z k
    have hnn_z : 0 ≤ z ⬝ᵥ z := dotProduct_self_nonneg_fin2 z
    have hconj : (A k *ᵥ z) ⬝ᵥ (P *ᵥ (A k *ᵥ z)) =
        z ⬝ᵥ (P *ᵥ z) - z ⬝ᵥ z + z ⬝ᵥ (E k *ᵥ z) := by
      have h1 : (A k *ᵥ z) ⬝ᵥ (P *ᵥ (A k *ᵥ z)) = z ⬝ᵥ (((A k)ᵀ * P * A k) *ᵥ z) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec z (A k)ᵀ, Matrix.vecMul_transpose]
      have h2 : (A k)ᵀ * P * A k = (P - 1) + E k := by dsimp [E]; abel
      rw [h1, h2, Matrix.add_mulVec, dotProduct_add, Matrix.sub_mulVec, Matrix.one_mulVec,
        dotProduct_sub]
    have hEz : z ⬝ᵥ (E k *ᵥ z) ≤ 1 / 2 * (z ⬝ᵥ z) :=
      (dotProduct_mulVec_le_opNorm (E k) z).trans
        (mul_le_mul_of_nonneg_right (hk₁ k hk).2.le hnn_z)
    have hM_div : 1 / (2 * M) * (z ⬝ᵥ (P *ᵥ z)) ≤ 1 / 2 * (z ⬝ᵥ z) := by
      have hmul := mul_le_mul_of_nonneg_left (hupper z) (by positivity : 0 ≤ 1 / (2 * M))
      have hc : 1 / (2 * M) * (M * (z ⬝ᵥ z)) = 1 / 2 * (z ⬝ᵥ z) := by field_simp [hM_pos.ne']
      rwa [hc] at hmul
    rw [hconj]; dsimp [r]; linarith
  have horbit : ∀ k ≥ k₁, Z k ⬝ᵥ (P *ᵥ Z k) ≤ r ^ (k - k₁) * (Z k₁ ⬝ᵥ (P *ᵥ Z k₁)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.succ_sub hm, pow_succ']
      exact (hstep m hm).trans
        ((mul_le_mul_of_nonneg_left ih hr_pos.le).trans_eq (mul_assoc _ _ _).symm)
  let ρ : ℝ := √r
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr_pos
  have hρ_lt : ρ < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hr_pos.le hr_lt_one
  have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt hr_pos.le
  let V₀ : ℝ := Z k₁ ⬝ᵥ (P *ᵥ Z k₁)
  have hV₀_nn : 0 ≤ V₀ := by
    simpa [V₀] using hP_pos.posSemidef.dotProduct_mulVec_nonneg (Z k₁)
  let C : ℝ := (√V₀ + 1) / ρ ^ k₁
  refine ⟨C, by positivity, ρ, ⟨hρ_pos, hρ_lt⟩, k₁, hk₁_ge, fun k hk ↦ ?_⟩
  have hsq0 : (Z k 0) ^ 2 ≤ Z k ⬝ᵥ (P *ᵥ Z k) := by
    have hdot : Z k ⬝ᵥ Z k = (Z k 0) ^ 2 + (Z k 1) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, sq]
    linarith [hlower (Z k), sq_nonneg (Z k 1)]
  have hr_pow : r ^ (k - k₁) = (ρ ^ (k - k₁)) ^ 2 := by
    rw [← hρ_sq, ← pow_mul, mul_comm, pow_mul]
  have hsq_le : (Z k 0) ^ 2 ≤ (√V₀ * ρ ^ (k - k₁)) ^ 2 :=
    (hsq0.trans (horbit k hk)).trans_eq
      (by rw [hr_pow, mul_pow, Real.sq_sqrt hV₀_nn, mul_comm])
  have habs : |Z k 0| ≤ √V₀ * ρ ^ (k - k₁) :=
    le_of_sq_le_sq (sq_abs (Z k 0) ▸ hsq_le) (by positivity)
  have hsplit : ρ ^ k = ρ ^ (k - k₁) * ρ ^ k₁ := by rw [← pow_add, Nat.sub_add_cancel hk]
  calc |Z k 0| ≤ (√V₀ + 1) * ρ ^ (k - k₁) := by linarith [pow_pos hρ_pos (k - k₁)]
    _ = C * ρ ^ k := by dsimp [C]; rw [hsplit]; field_simp [(pow_pos hρ_pos k₁).ne']

private lemma summable_inv_mul_succ :
    Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hhas : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htele : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
            1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [htele]
      have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    · intro k
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  refine hhas.summable.congr fun k ↦ ?_
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- Summable increment bound and convergence of zero-eigenvalue modes ($\lambda_j = 0$) when
$\alpha \ge 3$. -/
private lemma exists_tendsto_quadModeXi_of_eigenvalue_eq_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) {α : ℝ} (hα : 3 ≤ α)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar s β : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (hj0 : hQ.isHermitian.eigenvalues j = 0) :
    ∃ ξ_inf : ℝ,
      Tendsto (fun k : ℕ ↦ quadModeXi hQ xStar fStar α s β x₀ x₁ k j) atTop (𝓝 ξ_inf) := by
  let ξ : ℕ → ℝ := fun k ↦ quadModeXi hQ xStar fStar α s β x₀ x₁ k j
  let Δ : ℕ → ℝ := fun m ↦ ξ (m + 1) - ξ m
  have hrec : ∀ m : ℕ, 1 ≤ m → Δ m = (1 - α / (m : ℝ)) * Δ (m - 1) := by
    intro m hm
    have hstep := quadModeXi_succ_eq hQ xStar fStar α s β x₀ x₁ hm j
    simp only [hj0, mul_zero, zero_mul, sub_zero] at hstep
    dsimp only [Δ, ξ]
    rw [hstep, Nat.sub_add_cancel hm]
    have h1 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1]; ring
  let N₀ : ℕ := ⌊α⌋₊ + 2
  have hN₀_ge : 2 ≤ N₀ := by omega
  have hα_lt_N₀ : α < (N₀ : ℝ) := by
    dsimp [N₀]; push_cast; linarith [Nat.lt_floor_add_one α]
  let W : ℕ → ℝ := fun m ↦ ((m : ℝ) - 1) * (m : ℝ) * |Δ m|
  have hW_anti : ∀ m ≥ N₀, W m ≤ W N₀ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hk_gt_α : α < ((k + 1 : ℕ) : ℝ) :=
        hα_lt_N₀.trans_le (Nat.cast_le.mpr (by omega : N₀ ≤ k + 1))
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac_pos : 0 < 1 - α / ((k + 1 : ℕ) : ℝ) :=
        sub_pos.mpr ((div_lt_one hk_pos).mpr hk_gt_α)
      have hfac_le :
          1 - α / ((k + 1 : ℕ) : ℝ) ≤ (((k + 1 : ℕ) : ℝ) - 2) / ((k + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have hdiv : 2 ≤ α / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
          rw [div_mul_cancel₀ _ hk_pos.ne']; linarith
        linarith
      have habs_rec : |Δ (k + 1)| = (1 - α / ((k + 1 : ℕ) : ℝ)) * |Δ k| := by
        have hr := hrec (k + 1) hk1
        rw [Nat.add_sub_cancel] at hr
        rw [hr, abs_mul, abs_of_pos hfac_pos]
      have hstepW : W (k + 1) ≤ W k := by
        dsimp only [W]
        rw [habs_rec]
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hN₀_ge.trans hk)
        have hprod_nn : 0 ≤ (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * |Δ k| :=
          mul_nonneg (mul_nonneg (by push_cast; linarith) hk_pos.le) (abs_nonneg _)
        calc (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) *
              ((1 - α / ((k + 1 : ℕ) : ℝ)) * |Δ k|)
            = (1 - α / ((k + 1 : ℕ) : ℝ)) *
                ((((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * |Δ k|) := by ring
          _ ≤ ((((k + 1 : ℕ) : ℝ) - 2) / ((k + 1 : ℕ) : ℝ)) *
                ((((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * |Δ k|) :=
              mul_le_mul_of_nonneg_right hfac_le hprod_nn
          _ = ((k : ℝ) - 1) * (k : ℝ) * |Δ k| := by
              field_simp [hk_pos.ne']; push_cast; ring
      exact hstepW.trans ih
  have hΔ_summable : Summable Δ := by
    rw [← summable_nat_add_iff N₀]
    have hg : Summable (fun k : ℕ ↦
        W N₀ * (1 / ((((k + (N₀ - 2) : ℕ) : ℝ) + 1) * (((k + (N₀ - 2) : ℕ) : ℝ) + 2)))) :=
      ((summable_nat_add_iff (N₀ - 2)).mpr summable_inv_mul_succ).mul_left (W N₀)
    refine Summable.of_norm_bounded hg fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have hWm := hW_anti (k + N₀) (Nat.le_add_left N₀ k)
    have hden_eq : (((k + (N₀ - 2) : ℕ) : ℝ) + 1) * (((k + (N₀ - 2) : ℕ) : ℝ) + 2) =
        (((k + N₀ : ℕ) : ℝ) - 1) * ((k + N₀ : ℕ) : ℝ) := by
      have hN2 : N₀ - 2 + 2 = N₀ := Nat.sub_add_cancel hN₀_ge
      have hkN : k + (N₀ - 2) + 2 = k + N₀ := by omega
      have hcast : ((k + N₀ : ℕ) : ℝ) = ((k + (N₀ - 2) : ℕ) : ℝ) + 2 := by
        exact_mod_cast hkN.symm
      rw [hcast]; ring
    rw [hden_eq, mul_one_div, le_div_iff₀]
    · dsimp [W] at hWm
      linarith
    · have : (2 : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast (hN₀_ge.trans (Nat.le_add_left _ _))
      nlinarith
  have htele : ∀ N : ℕ, ξ N = ξ 0 + ∑ m ∈ Finset.range N, Δ m := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; dsimp [Δ]; ring
  refine ⟨ξ 0 + ∑' m : ℕ, Δ m, ?_⟩
  exact ((tendsto_const_nhds (x := ξ 0)).add hΔ_summable.hasSum.tendsto_sum_nat).congr
    fun N ↦ (htele N).symm

/-- Asymptotic rate consequences of eventual geometric decay for objective residuals and gradient
norms. -/
private lemma asymptotic_rates_of_geometric_decay {f gx gy : ℕ → ℝ} {C ρ : ℝ} {k₀ : ℕ}
    (hC : 0 < C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hk₀ : 1 ≤ k₀)
    (hf_bound : ∀ k ≥ k₀, 0 ≤ f k ∧ f k ≤ C * ρ ^ (2 * k))
    (hgx_nonneg : ∀ k, 0 ≤ gx k) (hgy_nonneg : ∀ k, 0 ≤ gy k)
    (hg_bound : ∀ k ≥ k₀, gx k + gy k ≤ C * ρ ^ k) :
    (f =O[atTop] fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) ∧
      (Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * gx (k + 1) ^ 2) ∧
        Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * gy (k + 1) ^ 2)) ∧
      ((gx =o[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) ∧ (gy =o[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
      (((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ gx i ^ 2) '' Set.Icc 1 k)) =O[atTop]
          fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹) ∧
        ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ gy i ^ 2) '' Set.Icc 1 k)) =O[atTop]
          fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) := by
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := hρ.2
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 < 1 := by nlinarith
  have hfO : f =O[atTop] fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹ := by
    have hev := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ2_0 hρ2_1).eventually
      (Iio_mem_nhds one_pos)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop k₀, hev] with k hk hk1
    have hfk := hf_bound k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by have : 1 ≤ k := hk₀.trans hk; positivity
    rw [Real.norm_of_nonneg hfk.1, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
      inv_eq_one_div, mul_one_div, le_div_iff₀ hk_pos]
    have hpow : ρ ^ (2 * k) = (ρ ^ 2) ^ k := pow_mul ρ 2 k
    calc f k * (k : ℝ) ^ 2 ≤ (C * (ρ ^ 2) ^ k) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (hpow ▸ hfk.2) hk_pos.le
      _ = C * ((k : ℝ) ^ 2 * (ρ ^ 2) ^ k) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hk1.le hC.le
      _ = C := mul_one C
  have hsum_aux : ∀ g : ℕ → ℝ, (∀ k, 0 ≤ g k) → (∀ k ≥ k₀, g k ≤ C * ρ ^ k) →
      Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * g (k + 1) ^ 2) := by
    intro g hg0 hgb
    have hev := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ0.le hρ1).eventually
      (Iio_mem_nhds one_pos)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop k₀))
    rw [← summable_nat_add_iff K₁]
    have hgeom : Summable (fun j : ℕ ↦ (C ^ 2 * ρ ^ (K₁ + 1)) * ρ ^ j) :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
    refine Summable.of_norm_bounded hgeom fun j ↦ ?_
    let m : ℕ := j + K₁ + 1
    have hm := hK₁ m (by omega)
    have hgm := hgb m hm.2
    change ‖(m : ℝ) ^ 2 * g m ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    have hgsq : g m ^ 2 ≤ C ^ 2 * ρ ^ m * ρ ^ m :=
      (sq_le_sq₀ (hg0 m) (by positivity) |>.mpr hgm).trans_eq (by ring)
    calc (m : ℝ) ^ 2 * g m ^ 2
        ≤ (m : ℝ) ^ 2 * (C ^ 2 * ρ ^ m * ρ ^ m) := mul_le_mul_of_nonneg_left hgsq (sq_nonneg _)
      _ = C ^ 2 * ((m : ℝ) ^ 2 * ρ ^ m) * ρ ^ m := by ring
      _ ≤ C ^ 2 * 1 * ρ ^ m := by gcongr; exact hm.1.le
      _ = (C ^ 2 * ρ ^ (K₁ + 1)) * ρ ^ j := by
          rw [show m = K₁ + 1 + j by dsimp [m]; omega, pow_add]; ring
  have hlo_aux : ∀ g : ℕ → ℝ, (∀ k, 0 ≤ g k) → (∀ k ≥ k₀, g k ≤ C * ρ ^ k) →
      (g =o[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    intro g hg0 hgb
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have ht : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) * ρ ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one hρ0.le hρ1).const_mul C
    filter_upwards [eventually_ge_atTop k₀, ht.eventually (Iio_mem_nhds hε)] with k hk hkε
    have hk_pos : (0 : ℝ) < (k : ℝ) := by have : 1 ≤ k := hk₀.trans hk; positivity
    rw [Real.norm_of_nonneg (hg0 k), Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
      inv_eq_one_div, mul_one_div, le_div_iff₀ hk_pos]
    calc g k * (k : ℝ) ≤ (C * ρ ^ k) * (k : ℝ) := mul_le_mul_of_nonneg_right (hgb k hk) hk_pos.le
      _ = C * ((k : ℝ) * ρ ^ k) := by ring
      _ ≤ ε := hkε.le
  have hbest_aux : ∀ g : ℕ → ℝ, (∀ k, 0 ≤ g k) → (∀ k ≥ k₀, g k ≤ C * ρ ^ k) →
      ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ g i ^ 2) '' Set.Icc 1 k)) =O[atTop]
        fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹) := by
    intro g hg0 hgb
    have hev := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hρ2_0 hρ2_1).eventually
      (Iio_mem_nhds one_pos)
    refine Asymptotics.IsBigO.of_bound (C ^ 2) ?_
    filter_upwards [eventually_ge_atTop k₀, hev] with k hk hk1
    have hk1' : 1 ≤ k := hk₀.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    let S_k : Set ℝ := (fun i : ℕ ↦ g i ^ 2) '' Set.Icc 1 k
    have hk_mem : g k ^ 2 ∈ S_k := ⟨k, ⟨hk1', le_rfl⟩, rfl⟩
    have hsInf_nn : 0 ≤ sInf S_k :=
      le_csInf ⟨g k ^ 2, hk_mem⟩ (by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _)
    have hsInf_le : sInf S_k ≤ C ^ 2 * (ρ ^ 2) ^ k :=
      (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ hk_mem).trans
        ((sq_le_sq₀ (hg0 k) (by positivity) |>.mpr (hgb k hk)).trans_eq (by ring))
    change ‖sInf S_k‖ ≤ C ^ 2 * ‖((k : ℝ) ^ 3)⁻¹‖
    rw [Real.norm_of_nonneg hsInf_nn, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
      inv_eq_one_div, mul_one_div, le_div_iff₀ hk_pos]
    calc sInf S_k * (k : ℝ) ^ 3 ≤ (C ^ 2 * (ρ ^ 2) ^ k) * (k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hsInf_le hk_pos.le
      _ = C ^ 2 * ((k : ℝ) ^ 3 * (ρ ^ 2) ^ k) := by ring
      _ ≤ C ^ 2 * 1 := mul_le_mul_of_nonneg_left hk1.le (sq_nonneg C)
      _ = C ^ 2 := mul_one _
  have hgx_b : ∀ k ≥ k₀, gx k ≤ C * ρ ^ k := fun k hk ↦ by linarith [hg_bound k hk, hgy_nonneg k]
  have hgy_b : ∀ k ≥ k₀, gy k ≤ C * ρ ^ k := fun k hk ↦ by linarith [hg_bound k hk, hgx_nonneg k]
  exact ⟨hfO, ⟨hsum_aux gx hgx_nonneg hgx_b, hsum_aux gy hgy_nonneg hgy_b⟩,
    ⟨hlo_aux gx hgx_nonneg hgx_b, hlo_aux gy hgy_nonneg hgy_b⟩,
    ⟨hbest_aux gx hgx_nonneg hgx_b, hbest_aux gy hgy_nonneg hgy_b⟩⟩

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha0.add hs0

/-- **Convergence and geometric decay of IGAHD on a fixed convex quadratic objective**:
for $\alpha \ge 3$ (including $\alpha = 3$), $0 < s \le 1 / L$, $\beta \ge 0$, and a symmetric
positive semidefinite matrix `Q` with `‖Q‖ ≤ L` satisfying
`((β / √s : ℝ) : EReal) < fixedQuadThreshold Q s`, for every initial pair `(x₀, x₁)` the IGAHD
iterates achieve eventual geometric decay of `f_Q(x_k) - fStar` and
`‖∇f_Q(x_k)‖ + ‖∇f_Q(y_k)‖`, satisfy all accelerated objective and gradient asymptotic bounds, and
converge strongly to a global minimizer `xBar ∈ argminSet f_Q`. -/
theorem fixed_quadratic_convergence {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {L α s β : ℝ} (hQ : Q.PosSemidef) (hL : 0 < L) (hQ_norm : ‖Q‖ ≤ L)
    (hα : 3 ≤ α) (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (hβ : 0 ≤ β)
    (hcond : ((β / √s : ℝ) : EReal) < fixedQuadThreshold Q s)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    let fQ := quadObj Q xStar fStar
    let x := igahdX fQ α s β x₀ x₁
    let y := igahdY fQ α s β x₀ x₁
    (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      (0 ≤ fQ (x k) - fStar ∧ fQ (x k) - fStar ≤ C * ρ ^ (2 * k)) ∧
        ‖gradient fQ (x k)‖ + ‖gradient fQ (y k)‖ ≤ C * ρ ^ k) ∧
      ((fun k : ℕ ↦ fQ (x k) - minVal fQ) =O[atTop] fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) ∧
      (Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient fQ (x (k + 1))‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient fQ (y (k + 1))‖ ^ 2)) ∧
      (((fun k : ℕ ↦ ‖gradient fQ (x k)‖) =o[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
        ((fun k : ℕ ↦ ‖gradient fQ (y k)‖) =o[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
      (((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient fQ (x i)‖ ^ 2) '' Set.Icc 1 k)) =O[atTop]
          fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹) ∧
        ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient fQ (y i)‖ ^ 2) '' Set.Icc 1 k)) =O[atTop]
          fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) ∧
      (∃ xBar ∈ argminSet fQ, Tendsto x atTop (𝓝 xBar)) := by
  intro fQ x y
  have hstab := (fixed_quadratic_schurStable_iff hQ hL hQ_norm hs_pos hs_le hβ).mpr hcond
  -- Step 1: Modal geometric decay for every positive eigenvalue mode.
  have hmode : ∀ j : Fin n,
      ∃ Cj > 0, ∃ ρj ∈ Set.Ioo (0 : ℝ) 1, ∃ kj ≥ 1, ∀ k ≥ kj,
        0 < hQ.isHermitian.eigenvalues j →
          |quadModeXi hQ xStar fStar α s β x₀ x₁ k j| ≤ Cj * ρj ^ k ∧
            |quadModeEta hQ xStar fStar α s β x₀ x₁ k j| ≤ Cj * ρj ^ k := by
    intro j
    by_cases hj : 0 < hQ.isHermitian.eigenvalues j
    · have hj_mem : hQ.isHermitian.eigenvalues j ∈ spectrum ℝ Q :=
        hQ.isHermitian.eigenvalues_mem_spectrum_real j
      have hj_le : hQ.isHermitian.eigenvalues j ≤ L := (eigenvalues_le_of_norm_le hQ hQ_norm j).2
      have hqj_le : s * hQ.isHermitian.eigenvalues j ≤ 1 := by
        calc s * hQ.isHermitian.eigenvalues j
            ≤ s * L := mul_le_mul_of_nonneg_left hj_le hs_pos.le
          _ ≤ (1 / L) * L := mul_le_mul_of_nonneg_right hs_le hL.le
          _ = 1 := one_div_mul_cancel hL.ne'
      rcases eq_or_lt_of_le hqj_le with hqj_eq | hqj_lt
      · have hξ_zero : ∀ k ≥ 2, quadModeXi hQ xStar fStar α s β x₀ x₁ k j = 0 := by
          intro k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
          rw [quadModeXi_succ_eq_mul_eta hQ xStar fStar α s β x₀ x₁ (Nat.succ_pos m) j,
            hqj_eq, sub_self, zero_mul]
        have hη_zero : ∀ k ≥ 3, quadModeEta hQ xStar fStar α s β x₀ x₁ k j = 0 := by
          intro k hk
          rw [quadModeEta_eq hQ xStar fStar α s β x₀ x₁ k j, hξ_zero k (by omega),
            hξ_zero (k - 1) (by omega), mul_zero, mul_zero, add_zero]
        refine ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, 3, by omega, fun k hk _ ↦ ?_⟩
        rw [hξ_zero k (by omega), hη_zero k hk, abs_zero]
        exact ⟨by positivity, by positivity⟩
      · let qj := s * hQ.isHermitian.eigenvalues j
        let dj := β * hQ.isHermitian.eigenvalues j * √s
        have hA_stab : (modalLimitMat qj dj).IsSchurStable := hstab _ hj_mem hj
        obtain ⟨C₁, hC₁, ρj, hρj, kj, hkj, hZ_bound⟩ :=
          exists_geometric_decay_of_tendsto_isSchurStable (tendsto_modalStepMat α qj dj) hA_stab
            (Z := fun k ↦ quadModeState hQ xStar fStar α s β x₀ x₁ k j)
            (fun k hk ↦ quadModeState_succ_eq hQ xStar fStar α s β x₀ x₁ hk j)
        have h1mqj : 0 < 1 - qj := sub_pos.mpr hqj_lt
        let Cj : ℝ := C₁ + C₁ * ρj / (1 - qj)
        refine ⟨Cj, by have := hρj.1; positivity, ρj, hρj, kj, hkj, fun k hk _ ↦ ?_⟩
        have hξk : |quadModeXi hQ xStar fStar α s β x₀ x₁ k j| ≤ C₁ * ρj ^ k := by
          simpa [quadModeState_def] using hZ_bound k hk
        have hξk1 : |quadModeXi hQ xStar fStar α s β x₀ x₁ (k + 1) j| ≤ C₁ * ρj ^ (k + 1) := by
          simpa [quadModeState_def] using hZ_bound (k + 1) (by omega)
        have hηk_rel : quadModeXi hQ xStar fStar α s β x₀ x₁ (k + 1) j =
            (1 - qj) * quadModeEta hQ xStar fStar α s β x₀ x₁ k j :=
          quadModeXi_succ_eq_mul_eta hQ xStar fStar α s β x₀ x₁ (hkj.trans hk) j
        have hηk : |quadModeEta hQ xStar fStar α s β x₀ x₁ k j| ≤
            (C₁ * ρj / (1 - qj)) * ρj ^ k := by
          have habs_eq : (1 - qj) * |quadModeEta hQ xStar fStar α s β x₀ x₁ k j| =
              |quadModeXi hQ xStar fStar α s β x₀ x₁ (k + 1) j| := by
            rw [hηk_rel, abs_mul, abs_of_pos h1mqj]
          rw [div_mul_eq_mul_div, le_div_iff₀' h1mqj, habs_eq]
          simpa [pow_succ', mul_assoc, mul_left_comm] using hξk1
        have hρ_pow : 0 ≤ ρj ^ k := pow_nonneg hρj.1.le k
        have hterm_nn : 0 ≤ C₁ * ρj / (1 - qj) := by have := hρj.1; positivity
        exact ⟨hξk.trans (by dsimp [Cj]; nlinarith), hηk.trans (by dsimp [Cj]; nlinarith)⟩
    · exact ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, le_rfl,
        fun _ _ hpos ↦ absurd hpos hj⟩
  -- Step 2: Uniformize `(C, ρ, k₀)` over `Fin n`.
  classical
  choose C_fn hC_fn ρ_fn hρ_fn k_fn hk_fn hbound_fn using hmode
  let k₀ : ℕ := 1 + ∑ j : Fin n, k_fn j
  have hk₀_ge : 1 ≤ k₀ := Nat.le_add_right 1 _
  let S_ρ : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image ρ_fn)
  let ρ : ℝ := S_ρ.max' (Finset.insert_nonempty _ _)
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hhalf_le : (1 / 2 : ℝ) ≤ ρ := Finset.le_max' S_ρ (1 / 2) (Finset.mem_insert_self _ _)
    refine ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hhalf_le, ?_⟩
    rw [Finset.max'_lt_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_im
    · norm_num
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr_im
      exact (hρ_fn j).2
  let M_mode : ℝ := 1 + ∑ j : Fin n, C_fn j
  have hM_mode_pos : 0 < M_mode := by
    have : 0 ≤ ∑ j : Fin n, C_fn j := Finset.sum_nonneg fun j _ ↦ (hC_fn j).le
    dsimp [M_mode]; linarith
  have hmode_unif : ∀ (j : Fin n), 0 < hQ.isHermitian.eigenvalues j → ∀ k ≥ k₀,
      |quadModeXi hQ xStar fStar α s β x₀ x₁ k j| ≤ M_mode * ρ ^ k ∧
        |quadModeEta hQ xStar fStar α s β x₀ x₁ k j| ≤ M_mode * ρ ^ k := by
    intro j hj k hk
    have hkj_le : k_fn j ≤ k₀ := by
      have hs : k_fn j ≤ ∑ i : Fin n, k_fn i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      dsimp [k₀]; omega
    have hspec := hbound_fn j k (hkj_le.trans hk) hj
    have hCj_le : C_fn j ≤ M_mode := by
      have hs : C_fn j ≤ ∑ i : Fin n, C_fn i :=
        Finset.single_le_sum (fun i _ ↦ (hC_fn i).le) (Finset.mem_univ j)
      dsimp [M_mode]; linarith
    have hρj_le : ρ_fn j ≤ ρ := Finset.le_max' S_ρ (ρ_fn j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ρ_fn (Finset.mem_univ j)))
    have hprod_le : C_fn j * (ρ_fn j) ^ k ≤ M_mode * ρ ^ k :=
      mul_le_mul hCj_le (pow_le_pow_left₀ (hρ_fn j).1.le hρj_le k)
        (pow_nonneg (hρ_fn j).1.le k) hM_mode_pos.le
    exact ⟨hspec.1.trans hprod_le, hspec.2.trans hprod_le⟩
  -- Helper bounding `∑ j, lam j ^ 2 * coord j ^ 2` by `((n * L * M_mode) * ρ ^ k) ^ 2`.
  have hgrad_sum_le : ∀ (coord : Fin n → ℝ) (k : ℕ),
      (∀ j, 0 < hQ.isHermitian.eigenvalues j → |coord j| ≤ M_mode * ρ ^ k) →
      √(∑ j : Fin n, (hQ.isHermitian.eigenvalues j) ^ 2 * (coord j) ^ 2) ≤
        ((n : ℝ) * L * M_mode) * ρ ^ k := by
    intro coord k hcoord
    have hrhs_nn : 0 ≤ ((n : ℝ) * L * M_mode) * ρ ^ k := by have := hρ_mem.1; positivity
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    calc (∑ j : Fin n, (hQ.isHermitian.eigenvalues j) ^ 2 * (coord j) ^ 2)
        ≤ ∑ _j : Fin n, L ^ 2 * (M_mode * ρ ^ k) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : 0 < hQ.isHermitian.eigenvalues j
          · have hsq : (coord j) ^ 2 ≤ (M_mode * ρ ^ k) ^ 2 := by
              rw [← sq_abs (coord j)]
              exact sq_le_sq₀ (abs_nonneg _) (by have := hρ_mem.1; positivity) |>.mpr (hcoord j hj)
            have hlsq : (hQ.isHermitian.eigenvalues j) ^ 2 ≤ L ^ 2 :=
              sq_le_sq₀ hj.le hL.le |>.mpr (eigenvalues_le_of_norm_le hQ hQ_norm j).2
            exact mul_le_mul hlsq hsq (sq_nonneg _) (sq_nonneg L)
          · have hl0 : hQ.isHermitian.eigenvalues j = 0 :=
              le_antisymm (not_lt.mp hj) (eigenvalues_le_of_norm_le hQ hQ_norm j).1
            rw [hl0, zero_pow two_ne_zero, zero_mul]; positivity
      _ = (n : ℝ) * (L * M_mode * ρ ^ k) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (((n : ℝ) * L * M_mode) * ρ ^ k) ^ 2 := by
          have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · simp
            · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
              nlinarith
          calc (n : ℝ) * (L * M_mode * ρ ^ k) ^ 2
              ≤ (n : ℝ) ^ 2 * (L * M_mode * ρ ^ k) ^ 2 :=
                mul_le_mul_of_nonneg_right hn_le (sq_nonneg _)
            _ = (((n : ℝ) * L * M_mode) * ρ ^ k) ^ 2 := by ring
  -- Step 3: Geometric bounds on `fQ (x k) - fStar` and `‖∇fQ (x k)‖ + ‖∇fQ (y k)‖`.
  let C : ℝ := 1 / 2 * (n : ℝ) * L * M_mode ^ 2 + 2 * (n : ℝ) * L * M_mode + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hgeom : ∀ k ≥ k₀,
      (0 ≤ fQ (x k) - fStar ∧ fQ (x k) - fStar ≤ C * ρ ^ (2 * k)) ∧
        ‖gradient fQ (x k)‖ + ‖gradient fQ (y k)‖ ≤ C * ρ ^ k := by
    intro k hk
    have hres_nn : 0 ≤ fQ (x k) - fStar := sub_nonneg.mpr (fStar_le_quadObj hQ xStar fStar (x k))
    have hobj_le : fQ (x k) - fStar ≤ (1 / 2 * (n : ℝ) * L * M_mode ^ 2) * ρ ^ (2 * k) := by
      dsimp only [fQ, x]
      rw [quadObj_sub_eq_sum_modes hQ xStar fStar α s β x₀ x₁ k]
      have hsum_le :
          (∑ j : Fin n,
              hQ.isHermitian.eigenvalues j *
                (quadModeXi hQ xStar fStar α s β x₀ x₁ k j) ^ 2) ≤
            ∑ _j : Fin n, L * (M_mode * ρ ^ k) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : 0 < hQ.isHermitian.eigenvalues j
        · have hsq : (quadModeXi hQ xStar fStar α s β x₀ x₁ k j) ^ 2 ≤ (M_mode * ρ ^ k) ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq₀ (abs_nonneg _) (by have := hρ_mem.1; positivity) |>.mpr
              (hmode_unif j hj k hk).1
          exact mul_le_mul (eigenvalues_le_of_norm_le hQ hQ_norm j).2 hsq (sq_nonneg _) hL.le
        · have hl0 : hQ.isHermitian.eigenvalues j = 0 :=
            le_antisymm (not_lt.mp hj) (eigenvalues_le_of_norm_le hQ hQ_norm j).1
          rw [hl0, zero_mul]; positivity
      calc 1 / 2 * ∑ j : Fin n,
              hQ.isHermitian.eigenvalues j * (quadModeXi hQ xStar fStar α s β x₀ x₁ k j) ^ 2
          ≤ 1 / 2 * ∑ _j : Fin n, L * (M_mode * ρ ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (1 / 2 * (n : ℝ) * L * M_mode ^ 2) * ρ ^ (2 * k) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              pow_mul]; ring
    have hgx_le : ‖gradient fQ (x k)‖ ≤ ((n : ℝ) * L * M_mode) * ρ ^ k := by
      rw [← Real.sqrt_sq (norm_nonneg (gradient fQ (x k))),
        norm_gradient_quadObj_igahdX_sq_eq_sum_modes hQ xStar fStar α s β x₀ x₁ k]
      exact hgrad_sum_le _ k fun j hj ↦ (hmode_unif j hj k hk).1
    have hgy_le : ‖gradient fQ (y k)‖ ≤ ((n : ℝ) * L * M_mode) * ρ ^ k := by
      rw [← Real.sqrt_sq (norm_nonneg (gradient fQ (y k))),
        norm_gradient_quadObj_igahdY_sq_eq_sum_modes hQ xStar fStar α s β x₀ x₁ k]
      exact hgrad_sum_le _ k fun j hj ↦ (hmode_unif j hj k hk).2
    have hρ2k_nn : 0 ≤ ρ ^ (2 * k) := pow_nonneg hρ_mem.1.le (2 * k)
    have hρk_nn : 0 ≤ ρ ^ k := pow_nonneg hρ_mem.1.le k
    refine ⟨⟨hres_nn, hobj_le.trans ?_⟩, (add_le_add hgx_le hgy_le).trans ?_⟩
    · dsimp [C]; have : 0 ≤ 2 * (n : ℝ) * L * M_mode + 1 := by positivity
      nlinarith
    · dsimp [C]; have : 0 ≤ 1 / 2 * (n : ℝ) * L * M_mode ^ 2 + 1 := by positivity
      nlinarith
  -- Step 4: Asymptotic rates follow from `asymptotic_rates_of_geometric_decay`.
  have hmin_eq : minVal fQ = fStar := minVal_quadObj hQ xStar fStar
  have hrates := asymptotic_rates_of_geometric_decay hC_pos hρ_mem hk₀_ge
    (f := fun k ↦ fQ (x k) - minVal fQ)
    (gx := fun k ↦ ‖gradient fQ (x k)‖)
    (gy := fun k ↦ ‖gradient fQ (y k)‖)
    (fun k hk ↦ by rw [hmin_eq]; exact (hgeom k hk).1)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun k hk ↦ (hgeom k hk).2)
  -- Step 5: Convergence of `x k` to a minimizer `xBar ∈ argminSet fQ`.
  have hmode_conv : ∀ j : Fin n,
      ∃ ξ_inf : ℝ,
        Tendsto (fun k : ℕ ↦ quadModeXi hQ xStar fStar α s β x₀ x₁ k j) atTop (𝓝 ξ_inf) ∧
          hQ.isHermitian.eigenvalues j * ξ_inf = 0 := by
    intro j
    by_cases hj : 0 < hQ.isHermitian.eigenvalues j
    · refine ⟨0, ?_, mul_zero _⟩
      have hrhs : Tendsto (fun k : ℕ ↦ M_mode * ρ ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul M_mode
      have habs : Tendsto (fun k : ℕ ↦ |quadModeXi hQ xStar fStar α s β x₀ x₁ k j|)
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hrhs
        filter_upwards [eventually_ge_atTop k₀] with k hk
        exact (hmode_unif j hj k hk).1
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
    · have hj0 : hQ.isHermitian.eigenvalues j = 0 :=
        le_antisymm (not_lt.mp hj) (eigenvalues_le_of_norm_le hQ hQ_norm j).1
      obtain ⟨ξ_inf, hlim⟩ :=
        exists_tendsto_quadModeXi_of_eigenvalue_eq_zero hQ hα xStar fStar s β x₀ x₁ hj0
      exact ⟨ξ_inf, hlim, by rw [hj0, zero_mul]⟩
  choose ξ_inf hξ_tendsto hlam_ξ_zero using hmode_conv
  let b := hQ.isHermitian.eigenvectorBasis
  let xBar : EuclideanSpace ℝ (Fin n) := xStar + ∑ j : Fin n, ξ_inf j • b j
  have hinner_xBar : ∀ j : Fin n, ⟪b j, xBar - xStar⟫ = ξ_inf j := by
    intro j
    dsimp [xBar]
    rw [add_sub_cancel_left, inner_sum]
    have hterm : ∀ i : Fin n, ⟪b j, ξ_inf i • b i⟫ = if j = i then ξ_inf i else 0 := fun i ↦ by
      rw [inner_smul_right, b.inner_eq_ite]; split_ifs <;> ring
    simp [hterm]
  have hxBar_min : xBar ∈ argminSet fQ := by
    rw [mem_argminSet_quadObj_iff hQ]
    have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q (xBar - xStar)‖ ^ 2 = 0 := by
      rw [← b.sum_sq_inner_right]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_eigenvectorBasis_toEuclideanCLM hQ.isHermitian, hinner_xBar j, hlam_ξ_zero j,
        zero_pow two_ne_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  have hx_tendsto : Tendsto x atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto : Tendsto (fun k : ℕ ↦ ‖x k - xBar‖ ^ 2) atTop (𝓝 0) := by
      have hrepr : ∀ k : ℕ, ‖x k - xBar‖ ^ 2 =
          ∑ j : Fin n, (quadModeXi hQ xStar fStar α s β x₀ x₁ k j - ξ_inf j) ^ 2 := by
        intro k
        rw [← b.sum_sq_inner_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show x k - xBar = (x k - xStar) - (xBar - xStar) by abel, inner_sub_right,
          hinner_xBar j]
        rfl
      simp_rw [hrepr]
      exact tendsto_sum_zero Finset.univ fun j _ ↦ by
        simpa using ((hξ_tendsto j).sub (tendsto_const_nhds (x := ξ_inf j))).pow 2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨⟨C, hC_pos, ρ, hρ_mem, k₀, hk₀_ge, hgeom⟩, hrates.1, hrates.2.1, hrates.2.2.1,
    hrates.2.2.2, ⟨xBar, hxBar_min, hx_tendsto⟩⟩

end FixedQuadratic

/-! ### Uniform quadratic threshold, four-condition comparison chain, and spectral boundary -/

section UniformAndComparison

/-- Uniform quadratic spectral threshold $T(q_{\max})$:
$$T(q) := \begin{cases}
  \dfrac{4 - 3q}{2q(1 - q)}, & q \le \dfrac{2}{3}, \\[2mm]
  \dfrac{9}{2}, & q > \dfrac{2}{3}.
\end{cases}$$ -/
noncomputable def spectralThreshold (q : ℝ) : ℝ :=
  if q ≤ 2 / 3 then (4 - 3 * q) / (2 * q * (1 - q)) else 9 / 2

/-- Defining equation for `spectralThreshold`. -/
theorem spectralThreshold_def (q : ℝ) :
    spectralThreshold q =
      if q ≤ 2 / 3 then (4 - 3 * q) / (2 * q * (1 - q)) else 9 / 2 := rfl

/-- On $q \le 2/3$, `spectralThreshold q` coincides with `modalPhi q`. -/
theorem spectralThreshold_of_le {q : ℝ} (hq : q ≤ 2 / 3) :
    spectralThreshold q = modalPhi q := by
  rw [spectralThreshold_def, modalPhi_def]; split_ifs; rfl

/-- On $q \ge 2/3$, `spectralThreshold q` equals $9/2$. -/
theorem spectralThreshold_of_ge {q : ℝ} (hq : 2 / 3 ≤ q) :
    spectralThreshold q = 9 / 2 := by
  rw [spectralThreshold_def]
  split_ifs with hle
  · rw [le_antisymm hle hq]; norm_num
  · rfl

/-- Evaluation $\phi(2/3) = 9/2$ at the minimizer of `modalPhi` on $(0, 1)$. -/
@[simp, grind =]
theorem modalPhi_two_thirds : modalPhi (2 / 3) = 9 / 2 := by
  norm_num [modalPhi]

/-- Exact square-completion identity $\phi(q) - 9/2 = (3q - 2)^2 / (2q(1 - q))$ for $q \notin
\{0, 1\}$. -/
theorem modalPhi_sub_nine_halves {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    modalPhi q - 9 / 2 = (3 * q - 2) ^ 2 / (2 * q * (1 - q)) := by
  have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rw [modalPhi_def]; field_simp; ring

/-- Global minimum bound $9/2 \le \phi(q)$ for every $q \in (0, 1)$. -/
theorem nine_halves_le_modalPhi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    9 / 2 ≤ modalPhi q := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hdiff : 0 ≤ modalPhi q - 9 / 2 := by
    rw [modalPhi_sub_nine_halves hq0.ne' hq1.ne]; positivity
  linarith

private lemma modalPhi_sub_modalPhi {a b : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    modalPhi b - modalPhi a =
      (b - a) * (a * b - 4 * (1 - a) * (1 - b)) /
        (2 * a * b * (1 - a) * (1 - b)) := by
  have h1ma : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h1mb : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  rw [modalPhi_def, modalPhi_def]; field_simp; ring

/-- `modalPhi` is strictly decreasing on $(0, 2/3]$. -/
theorem strictAntiOn_modalPhi : StrictAntiOn modalPhi (Set.Ioc 0 (2 / 3)) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := ha0.trans hab
  have ha1 : a < 1 := ha.2.trans_lt (by norm_num)
  have hb1 : b < 1 := hb.2.trans_lt (by norm_num)
  have hdiff := modalPhi_sub_modalPhi ha0.ne' ha1.ne hb0.ne' hb1.ne
  have hnum_neg : (b - a) * (a * b - 4 * (1 - a) * (1 - b)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hab) (by nlinarith [ha.2, hb.2])
  have hden_pos : 0 < 2 * a * b * (1 - a) * (1 - b) := by
    have : 0 < 1 - a := sub_pos.mpr ha1
    have : 0 < 1 - b := sub_pos.mpr hb1
    positivity
  linarith [hdiff ▸ div_neg_of_neg_of_pos hnum_neg hden_pos]

/-- `modalPhi` is strictly increasing on $[2/3, 1)$. -/
theorem strictMonoOn_modalPhi : StrictMonoOn modalPhi (Set.Ico (2 / 3) 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 2 / 3).trans_le ha.1
  have hb0 : 0 < b := ha0.trans hab
  have ha1 : a < 1 := ha.2
  have hb1 : b < 1 := hb.2
  have hdiff := modalPhi_sub_modalPhi ha0.ne' ha1.ne hb0.ne' hb1.ne
  have hnum_pos : 0 < (b - a) * (a * b - 4 * (1 - a) * (1 - b)) :=
    mul_pos (sub_pos.mpr hab) (by nlinarith [ha.1, hb.1, ha1, hb1])
  have hden_pos : 0 < 2 * a * b * (1 - a) * (1 - b) := by
    have : 0 < 1 - a := sub_pos.mpr ha1
    have : 0 < 1 - b := sub_pos.mpr hb1
    positivity
  linarith [hdiff ▸ div_pos hnum_pos hden_pos]

/-- Lower bound `spectralThreshold q_max ≤ modalPhi q` whenever $0 < q \le q_{\max}$ and
$q < 1$. -/
theorem spectralThreshold_le_modalPhi {q q_max : ℝ} (hq0 : 0 < q) (hq_le : q ≤ q_max)
    (hq1 : q < 1) :
    spectralThreshold q_max ≤ modalPhi q := by
  by_cases hqm : q_max ≤ 2 / 3
  · rw [spectralThreshold_of_le hqm]
    exact strictAntiOn_modalPhi.antitoneOn ⟨hq0, hq_le.trans hqm⟩ ⟨hq0.trans_le hq_le, hqm⟩ hq_le
  · push Not at hqm
    rw [spectralThreshold_of_ge hqm.le]
    exact nine_halves_le_modalPhi hq0 hq1

/-- Diagonal matrix witness achieving `modalPhi (s * lam₀) = spectralThreshold (igahdQ s L)`. -/
private lemma exists_diagonal_extremal_mode {n : ℕ} (hn : 1 ≤ n) {L s : ℝ}
    (hL : 0 < L) (hs_pos : 0 < s) :
    ∃ (Q₀ : Matrix (Fin n) (Fin n) ℝ) (lam₀ : ℝ),
      Q₀.PosSemidef ∧ ‖Q₀‖ ≤ L ∧ lam₀ ∈ spectrum ℝ Q₀ ∧
        0 < lam₀ ∧ s * lam₀ < 1 ∧ spectralThreshold (igahdQ s L) = modalPhi (s * lam₀) := by
  let lam₀ : ℝ := if igahdQ s L ≤ 2 / 3 then L else (2 / 3) / s
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; split_ifs <;> [exact hL; positivity]
  have hlam₀_le : lam₀ ≤ L := by
    dsimp [lam₀]
    split_ifs with hqm
    · exact le_rfl
    · push Not at hqm
      rw [igahdQ_def] at hqm
      rw [div_le_iff₀ hs_pos]; linarith
  have hq₀_lt_one : s * lam₀ < 1 := by
    dsimp [lam₀]
    split_ifs with hqm
    · rw [← igahdQ_def]; exact hqm.trans_lt (by norm_num)
    · rw [mul_div_cancel₀ _ hs_pos.ne']; norm_num
  have hthresh_eq : spectralThreshold (igahdQ s L) = modalPhi (s * lam₀) := by
    dsimp [lam₀]
    split_ifs with hqm
    · rw [spectralThreshold_of_le hqm, igahdQ_def]
    · push Not at hqm
      rw [spectralThreshold_of_ge hqm.le, mul_div_cancel₀ _ hs_pos.ne', modalPhi_two_thirds]
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ : Fin n ↦ lam₀
  have hQ₀_psd : Q₀.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hlam₀_pos.le
  have hQ₀_norm : ‖Q₀‖ ≤ L := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hL.le).mpr fun _ ↦ ?_
    rw [Real.norm_of_nonneg hlam₀_pos.le]; exact hlam₀_le
  have hlam₀_mem : lam₀ ∈ spectrum ℝ Q₀ := by rw [spectrum_diagonal]; exact ⟨⟨0, hn⟩, rfl⟩
  exact ⟨Q₀, lam₀, hQ₀_psd, hQ₀_norm, hlam₀_mem, hlam₀_pos, hq₀_lt_one, hthresh_eq⟩

/-- **Uniform Schur-stability characterization over the smooth convex quadratic class**:
for $n \ge 1$, $L > 0$, $0 < s \le 1 / L$, and $\beta \ge 0$, the limiting modal matrix associated
with every positive eigenvalue of every positive semidefinite `Q : Matrix (Fin n) (Fin n) ℝ` with
`‖Q‖ ≤ L` is Schur stable if and only if $\beta / \sqrt{s} < T(q_{\max})$ where
$q_{\max} = \mathrm{igahdQ}(s, L) = sL$. -/
theorem uniform_quadratic_schurStable_iff {n : ℕ} (hn : 1 ≤ n) {L s β : ℝ}
    (hL : 0 < L) (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (hβ : 0 ≤ β) :
    (∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosSemidef → ‖Q‖ ≤ L →
      ∀ lam ∈ spectrum ℝ Q, 0 < lam →
        (modalLimitMat (s * lam) (β * lam * √s)).IsSchurStable) ↔
      β / √s < spectralThreshold (igahdQ s L) := by
  constructor
  · intro hall
    obtain ⟨Q₀, lam₀, hQ₀_psd, hQ₀_norm, hlam₀_mem, hlam₀_pos, hq₀_lt_one, hthresh_eq⟩ :=
      exists_diagonal_extremal_mode hn hL hs_pos
    have hcond₀ := (fixed_quadratic_schurStable_iff hQ₀_psd hL hQ₀_norm hs_pos hs_le hβ).mp
      fun lam hlam hlam_pos ↦ hall Q₀ hQ₀_psd hQ₀_norm lam hlam hlam_pos
    have hlt := (coe_lt_fixedQuadThreshold_iff Q₀ s (β / √s)).mp hcond₀ lam₀ hlam₀_mem
      (mul_pos hs_pos hlam₀_pos) hq₀_lt_one
    rwa [← hthresh_eq] at hlt
  · intro hcond Q hQ hQ_norm
    rw [fixed_quadratic_schurStable_iff hQ hL hQ_norm hs_pos hs_le hβ,
      coe_lt_fixedQuadThreshold_iff]
    intro lam hlam hq0 hq1
    obtain ⟨j, rfl⟩ := (mem_spectrum_real_iff_exists_eigenvalues hQ).mp hlam
    have hj_le : hQ.isHermitian.eigenvalues j ≤ L := (eigenvalues_le_of_norm_le hQ hQ_norm j).2
    have hq_le_max : s * hQ.isHermitian.eigenvalues j ≤ igahdQ s L := by
      rw [igahdQ_def]; exact mul_le_mul_of_nonneg_left hj_le hs_pos.le
    exact hcond.trans_le (spectralThreshold_le_modalPhi hq0 hq_le_max hq1)

/-- **Uniform convergence and geometric decay over the smooth convex quadratic class**:
when $\alpha \ge 3$, $L > 0$, $0 < s \le 1 / L$, $\beta \ge 0$, and
$\beta / \sqrt{s} < T(\mathrm{igahdQ}(s, L))$, all geometric decay, asymptotic rate, and iterate
convergence conclusions of `fixed_quadratic_convergence` hold for every symmetric positive
semidefinite matrix `Q : Matrix (Fin n) (Fin n) ℝ` with `‖Q‖ ≤ L`. -/
theorem uniform_quadratic_convergence {n : ℕ} {L α s β : ℝ}
    (hL : 0 < L) (hα : 3 ≤ α) (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (hβ : 0 ≤ β)
    (hcond : β / √s < spectralThreshold (igahdQ s L))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (hQ_norm : ‖Q‖ ≤ L)
    (xStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    let fQ := quadObj Q xStar fStar
    let x := igahdX fQ α s β x₀ x₁
    let y := igahdY fQ α s β x₀ x₁
    (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      (0 ≤ fQ (x k) - fStar ∧ fQ (x k) - fStar ≤ C * ρ ^ (2 * k)) ∧
        ‖gradient fQ (x k)‖ + ‖gradient fQ (y k)‖ ≤ C * ρ ^ k) ∧
      ((fun k : ℕ ↦ fQ (x k) - minVal fQ) =O[atTop] fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) ∧
      (Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient fQ (x (k + 1))‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gradient fQ (y (k + 1))‖ ^ 2)) ∧
      (((fun k : ℕ ↦ ‖gradient fQ (x k)‖) =o[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
        ((fun k : ℕ ↦ ‖gradient fQ (y k)‖) =o[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹)) ∧
      (((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient fQ (x i)‖ ^ 2) '' Set.Icc 1 k)) =O[atTop]
          fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹) ∧
        ((fun k : ℕ ↦ sInf ((fun i : ℕ ↦ ‖gradient fQ (y i)‖ ^ 2) '' Set.Icc 1 k)) =O[atTop]
          fun k : ℕ ↦ ((k : ℝ) ^ 3)⁻¹)) ∧
      (∃ xBar ∈ argminSet fQ, Tendsto x atTop (𝓝 xBar)) := by
  have hfixed : ((β / √s : ℝ) : EReal) < fixedQuadThreshold Q s := by
    rw [coe_lt_fixedQuadThreshold_iff]
    intro lam hlam hq0 hq1
    obtain ⟨j, rfl⟩ := (mem_spectrum_real_iff_exists_eigenvalues hQ).mp hlam
    have hj_le : hQ.isHermitian.eigenvalues j ≤ L := (eigenvalues_le_of_norm_le hQ hQ_norm j).2
    have hq_le_max : s * hQ.isHermitian.eigenvalues j ≤ igahdQ s L := by
      rw [igahdQ_def]; exact mul_le_mul_of_nonneg_left hj_le hs_pos.le
    exact hcond.trans_le (spectralThreshold_le_modalPhi hq0 hq_le_max hq1)
  exact fixed_quadratic_convergence hQ hL hQ_norm hα hs_pos hs_le hβ hfixed xStar fStar x₀ x₁

/-- Normalized refined Lyapunov threshold function
$$\Psi(q) := \frac{1 + \sqrt{1 + q(1 - q)}}{q} = \frac{1 + \sqrt{C_q}}{q}.$$ -/
noncomputable def igahdPsi (q : ℝ) : ℝ :=
  (1 + √(igahdCq q)) / q

/-- Defining equation for `igahdPsi`. -/
theorem igahdPsi_def (q : ℝ) :
    igahdPsi q = (1 + √(igahdCq q)) / q := rfl

/-- `igahdPsi` is strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_igahdPsi : StrictAntiOn igahdPsi (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := ha0.trans hab
  have hrepr : ∀ q : ℝ, 0 < q → q ≤ 1 →
      igahdPsi q = 1 / q + √(1 / q ^ 2 + 1 / q - 1) := fun q hq0 hq1 ↦ by
    rw [igahdPsi_def, igahdCq_def, add_div]
    congr 1
    have hnum_nn : 0 ≤ 1 + q * (1 - q) := by nlinarith
    have hdiv_eq : (1 + q * (1 - q)) / q ^ 2 = 1 / q ^ 2 + 1 / q - 1 := by
      field_simp [hq0.ne']; ring
    rw [← hdiv_eq, Real.sqrt_div hnum_nn (q ^ 2), Real.sqrt_sq hq0.le]
  rw [hrepr a ha0 ha.2, hrepr b hb0 hb.2]
  have hinv_lt : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha0 hab
  have hsq_lt : 1 / b ^ 2 < 1 / a ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos ha0 2) (pow_lt_pow_left₀ hab ha0.le two_ne_zero)
  have h1b_ge : 1 ≤ 1 / b := one_le_one_div hb0 hb.2
  have hrad_nn : 0 ≤ 1 / b ^ 2 + 1 / b - 1 := by
    have : 0 ≤ 1 / b ^ 2 := by positivity
    linarith
  have hsqrt_lt : √(1 / b ^ 2 + 1 / b - 1) < √(1 / a ^ 2 + 1 / a - 1) :=
    Real.sqrt_lt_sqrt hrad_nn (by linarith)
  linarith

/-- Exact evaluation $\Psi(2/3) = (3 + \sqrt{11}) / 2$. -/
theorem igahdPsi_two_thirds : igahdPsi (2 / 3) = (3 + √11) / 2 := by
  rw [igahdPsi_def, igahdCq_def]
  have hcq : (1 : ℝ) + 2 / 3 * (1 - 2 / 3) = 11 / 9 := by norm_num
  have hsqrt9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcq, Real.sqrt_div (by norm_num) 9, hsqrt9]; ring

/-- Strict inequality $\Psi(2/3) = (3 + \sqrt{11}) / 2 < 9 / 2$. -/
theorem igahdPsi_two_thirds_lt_nine_halves : igahdPsi (2 / 3) < 9 / 2 := by
  rw [igahdPsi_two_thirds]
  have h11 : √(11 : ℝ) < 6 := by
    rw [show (6 : ℝ) = √(6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Full four-condition comparison chain** for $0 < q \le 1$:
$$2 \le \frac{2}{q} \le \Psi(q) < T(q),$$
comparing in dimensionless variables $\beta / \sqrt{s}$ the original parameter bound $2$, the
simpler sufficient bound $2/q$, the refined Lyapunov bound $\Psi(q)$, and the quadratic spectral
threshold $T(q)$. -/
theorem two_le_inv_le_psi_lt_spectralThreshold {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    2 ≤ 2 / q ∧ 2 / q ≤ igahdPsi q ∧ igahdPsi q < spectralThreshold q := by
  have h1 : 2 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
  have h2 : 2 / q ≤ igahdPsi q := by
    rw [igahdPsi_def]
    have hcq : 1 ≤ √(igahdCq q) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_igahdCq hq0.le hq1)
    exact div_le_div_of_nonneg_right (by linarith) hq0.le
  refine ⟨h1, h2, ?_⟩
  by_cases hq23 : q ≤ 2 / 3
  · rw [spectralThreshold_of_le hq23, modalPhi_def, igahdPsi_def, igahdCq_def]
    have h1mq : 0 < 1 - q := by linarith
    have hrhs_pos : 0 < (2 - q) / (2 * (1 - q)) := div_pos (by linarith) (by positivity)
    have hsq_lt : 1 + q * (1 - q) < ((2 - q) / (2 * (1 - q))) ^ 2 := by
      have hdiff : ((2 - q) / (2 * (1 - q))) ^ 2 - (1 + q * (1 - q)) =
          q ^ 2 * (3 - 2 * q) ^ 2 / (4 * (1 - q) ^ 2) := by field_simp [h1mq.ne']; ring
      have h3m2q : 0 < 3 - 2 * q := by linarith
      have hpos : 0 < q ^ 2 * (3 - 2 * q) ^ 2 / (4 * (1 - q) ^ 2) := by positivity
      linarith
    have hsqrt_lt : √(1 + q * (1 - q)) < (2 - q) / (2 * (1 - q)) := by
      rw [← Real.sqrt_sq hrhs_pos.le]
      exact Real.sqrt_lt_sqrt (by nlinarith) hsq_lt
    have hsum_lt : 1 + √(1 + q * (1 - q)) < (4 - 3 * q) / (2 * (1 - q)) := by
      have hid : 1 + (2 - q) / (2 * (1 - q)) = (4 - 3 * q) / (2 * (1 - q)) := by
        field_simp [h1mq.ne']; ring
      linarith
    have hdiv := div_lt_div_of_pos_right hsum_lt hq0
    rwa [div_div, show 2 * (1 - q) * q = 2 * q * (1 - q) by ring] at hdiv
  · push Not at hq23
    rw [spectralThreshold_of_ge hq23.le]
    exact (strictAntiOn_igahdPsi ⟨by norm_num, by norm_num⟩ ⟨hq0, hq1⟩ hq23).trans
      igahdPsi_two_thirds_lt_nine_halves

/-- **Spectral boundary obstruction**: on the boundary $\beta / \sqrt{s} = T(\mathrm{igahdQ}(s, L))$
of the uniform quadratic condition ($n \ge 1$, $L > 0$, $s > 0$), the smooth convex quadratic class
contains a positive semidefinite matrix `Q` with `‖Q‖ ≤ L` and a positive eigenvalue `lam` whose
limiting modal matrix has the unit-modulus eigenvalue `-1` (`‖(-1 : ℂ)‖ = 1`) and is therefore not
Schur stable. -/
theorem exists_unit_eigenvalue_at_spectralThreshold {n : ℕ} (hn : 1 ≤ n) {L s β : ℝ}
    (hL : 0 < L) (hs_pos : 0 < s) (hboundary : β / √s = spectralThreshold (igahdQ s L)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.PosSemidef ∧ ‖Q‖ ≤ L ∧
        ∃ lam ∈ spectrum ℝ Q, 0 < lam ∧
          (-1 : ℂ) ∈ spectrum ℂ ((modalLimitMat (s * lam) (β * lam * √s)).map Complex.ofRealHom) ∧
          ¬(modalLimitMat (s * lam) (β * lam * √s)).IsSchurStable := by
  obtain ⟨Q, lam, hQ_psd, hQ_norm, hlam_mem, hlam_pos, hq_lt_one, hthresh_eq⟩ :=
    exists_diagonal_extremal_mode hn hL hs_pos
  have hq_pos : 0 < s * lam := mul_pos hs_pos hlam_pos
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hsqrt_sq : √s * √s = s := Real.mul_self_sqrt hs_pos.le
  have hd_eq : β * lam * √s = (4 - 3 * (s * lam)) / (2 * (1 - s * lam)) := by
    have h1 : β * lam * √s = (s * lam) * (β / √s) := by
      calc β * lam * √s
          = β * lam * (√s * (√s / √s)) := by rw [div_self hsqrt_pos.ne', mul_one]
        _ = (√s * √s) * lam * (β / √s) := by ring
        _ = (s * lam) * (β / √s) := by rw [hsqrt_sq]
    rw [h1, hboundary, hthresh_eq, modalPhi_def]
    field_simp [hq_pos.ne']
  have hmem_neg_one :
      (-1 : ℂ) ∈ spectrum ℂ ((modalLimitMat (s * lam) (β * lam * √s)).map Complex.ofRealHom) := by
    rw [modalLimitMat_eq_companionMatTwo, mem_spectrum_companionMatTwo_iff]
    have h1mq : (1 - (s * lam) : ℝ) ≠ 0 := (sub_pos.mpr hq_lt_one).ne'
    have hreal_zero :
        (1 : ℝ) + (1 - s * lam) * (2 - β * lam * √s) + (1 - s * lam) * (1 - β * lam * √s) = 0 := by
      rw [hd_eq]; field_simp [h1mq]; ring
    have hcast : ((-1 : ℂ) ^ 2 -
        (((1 - s * lam) * (2 - β * lam * √s) : ℝ) : ℂ) * (-1) +
        (((1 - s * lam) * (1 - β * lam * √s) : ℝ) : ℂ)) =
        ((1 + (1 - s * lam) * (2 - β * lam * √s) +
          (1 - s * lam) * (1 - β * lam * √s) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, hreal_zero, Complex.ofReal_zero]
  have hnot_schur : ¬(modalLimitMat (s * lam) (β * lam * √s)).IsSchurStable := by
    intro hstab
    have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hstab (-1) hmem_neg_one
    norm_num at hlt
  exact ⟨Q, hQ_psd, hQ_norm, lam, hlam_mem, hlam_pos, hmem_neg_one, hnot_schur⟩

end UniformAndComparison

/-! ### Concrete intended-domain non-vacuity witness (`n = 2`) beyond the Lyapunov region -/

section NonVacuityWitness

/-- Concrete rank-one positive semidefinite Hessian $Q = \mathrm{diag}(1, 0)$ on
`EuclideanSpace ℝ (Fin 2)`, possessing both a positive eigenvalue $\lambda_1 = 1$ and a nontrivial
nullspace eigenvalue $\lambda_2 = 0$. -/
def quadWitnessMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 0

/-- Defining equation for `quadWitnessMat`. -/
theorem quadWitnessMat_def :
    quadWitnessMat = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 0 := rfl

/-- **Intended-domain non-vacuity witness strictly beyond the refined Lyapunov region**:
on `EuclideanSpace ℝ (Fin 2)` with $Q = \mathrm{diag}(1, 0)$, $L = 1$, $s = 2/3$,
$\beta = 4\sqrt{2/3}$, and critical inertial parameter $\alpha = 3$, all hypotheses of
`fixed_quadratic_convergence` and `uniform_quadratic_convergence` hold simultaneously while
$\Psi(q_{\max}) = (3 + \sqrt{11}) / 2 < 4 = \beta / \sqrt{s} < 9/2 = T(q_{\max})$, so IGAHD achieves
geometric residual/gradient decay and iterate convergence strictly outside the refined Lyapunov
parameter domain. -/
theorem quadratic_beyond_lyapunov_witness :
    quadWitnessMat.PosSemidef ∧
      ‖quadWitnessMat‖ = 1 ∧
      ((1 : ℝ) ∈ spectrum ℝ quadWitnessMat ∧ (0 : ℝ) ∈ spectrum ℝ quadWitnessMat) ∧
      igahdPsi (igahdQ (2 / 3) 1) < (4 * √(2 / 3)) / √(2 / 3) ∧
      (4 * √(2 / 3)) / √(2 / 3) < spectralThreshold (igahdQ (2 / 3) 1) ∧
      ((((4 * √(2 / 3)) / √(2 / 3) : ℝ) : EReal) < fixedQuadThreshold quadWitnessMat (2 / 3)) ∧
      (∀ (xStar : EuclideanSpace ℝ (Fin 2)) (fStar : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin 2)),
        let fQ := quadObj quadWitnessMat xStar fStar
        let x := igahdX fQ 3 (2 / 3) (4 * √(2 / 3)) x₀ x₁
        let y := igahdY fQ 3 (2 / 3) (4 * √(2 / 3)) x₀ x₁
        (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ k₀ ≥ 1, ∀ k ≥ k₀,
          (0 ≤ fQ (x k) - fStar ∧ fQ (x k) - fStar ≤ C * ρ ^ (2 * k)) ∧
            ‖gradient fQ (x k)‖ + ‖gradient fQ (y k)‖ ≤ C * ρ ^ k) ∧
          (∃ xBar ∈ argminSet fQ, Tendsto x atTop (𝓝 xBar))) := by
  have hpsd : quadWitnessMat.PosSemidef := by
    rw [quadWitnessMat_def, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hnorm : ‖quadWitnessMat‖ = 1 := by
    rw [quadWitnessMat_def, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) 0)
  have hspec1 : (1 : ℝ) ∈ spectrum ℝ quadWitnessMat := by
    rw [quadWitnessMat_def, spectrum_diagonal]; exact ⟨0, by simp⟩
  have hspec0 : (0 : ℝ) ∈ spectrum ℝ quadWitnessMat := by
    rw [quadWitnessMat_def, spectrum_diagonal]; exact ⟨1, by simp⟩
  have hsqrt_ne : √(2 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hratio : (4 * √(2 / 3 : ℝ)) / √(2 / 3 : ℝ) = 4 := mul_div_cancel_right₀ 4 hsqrt_ne
  have hq_eq : igahdQ (2 / 3) 1 = 2 / 3 := by rw [igahdQ_def]; ring
  have hpsi_lt : igahdPsi (igahdQ (2 / 3) 1) < (4 * √(2 / 3)) / √(2 / 3) := by
    rw [hq_eq, hratio, igahdPsi_two_thirds]
    have h11 : √(11 : ℝ) < 5 := by
      rw [show (5 : ℝ) = √(5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlt_thresh : (4 * √(2 / 3)) / √(2 / 3) < spectralThreshold (igahdQ (2 / 3) 1) := by
    rw [hq_eq, hratio, spectralThreshold_of_ge le_rfl]; norm_num
  have hlt_fixed :
      ((((4 * √(2 / 3)) / √(2 / 3) : ℝ) : EReal) < fixedQuadThreshold quadWitnessMat (2 / 3)) := by
    have hstab := (uniform_quadratic_schurStable_iff (by decide : 1 ≤ 2) one_pos (by norm_num)
      (by norm_num) (by positivity)).mpr hlt_thresh quadWitnessMat hpsd hnorm.le
    exact (fixed_quadratic_schurStable_iff hpsd one_pos hnorm.le (by norm_num) (by norm_num)
      (by positivity)).mp hstab
  refine ⟨hpsd, hnorm, ⟨hspec1, hspec0⟩, hpsi_lt, hlt_thresh, hlt_fixed, ?_⟩
  intro xStar fStar x₀ x₁
  have hconv := uniform_quadratic_convergence one_pos le_rfl (by norm_num) (by norm_num)
    (by positivity) hlt_thresh hpsd hnorm.le xStar fStar x₀ x₁
  exact ⟨hconv.1, hconv.2.2.2.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2608_28088
