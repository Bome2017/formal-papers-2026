module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.KernelOperator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Top Eigenvalue and Strictly Positive Top Eigenfunction of `𝕂`

Strict positivity and simplicity of the top eigenfunction `φ_*` (`lem: StrictPos`, Jentzsch's
theorem via positive even iterates) for Avrachenkov, Sibemberg, and Van Werde,
*Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`),
Sections 4.1 and 5.1.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2608_11321

namespace LatentSpaceModel

variable {d : ℕ} (M : LatentSpaceModel d)

lemma kernelOp_ne_zero : M.kernelOp ≠ 0 := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  intro hzero
  let oneLp : Lp ℝ 2 M.μ := Lp.const 2 M.μ (1 : ℝ)
  have hinner0 : ⟪oneLp, M.kernelOp oneLp⟫_ℝ = 0 := by simp [hzero]
  have hintK : Integrable (Function.uncurry M.K) (M.μ.prod M.μ) :=
    Integrable.of_bound M.hK_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ M.norm_K_le_one p.1 p.2)
  have hinner_eq : ⟪oneLp, M.kernelOp oneLp⟫_ℝ = ∫ x, ∫ y, M.K x y ∂M.μ ∂M.μ := by
    calc ⟪oneLp, M.kernelOp oneLp⟫_ℝ
        = ∫ p, starRingEnd ℝ (oneLp p.1) * M.kernelLp p * oneLp p.2 ∂(M.μ.prod M.μ) := by
          rw [M.kernelOp_def, inner_hilbertSchmidtIntegralCLM_right]
      _ = ∫ p, Function.uncurry M.K p ∂(M.μ.prod M.μ) := by
          refine integral_congr_ae ?_
          dsimp only [oneLp]
          filter_upwards [
            Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_const 2 M.μ (1 : ℝ)),
            Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_const 2 M.μ (1 : ℝ)),
            M.coeFn_kernelLp] with p h1 h2 hK
          simp only [Function.comp_apply] at h1 h2
          rw [h1, h2, hK]
          simp [Function.uncurry]
      _ = ∫ x, ∫ y, M.K x y ∂M.μ ∂M.μ := integral_prod _ hintK
  have hpos : 0 < ∫ x, ∫ y, M.K x y ∂M.μ ∂M.μ := by
    have hsupp : Function.support (fun x : M.X ↦ ∫ y : M.X, M.K x y ∂M.μ) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ ne_of_gt (M.hK_pos x)
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (M.hK_pos x).le) hintK.integral_prod_left,
      hsupp, measure_univ]
    exact zero_lt_one
  linarith

/-- The greatest eigenvalue `κ_* = ‖𝕂‖ > 0` of `M.kernelOp`. -/
noncomputable def topEigenvalue : ℝ := ‖M.kernelOp‖

lemma topEigenvalue_pos : 0 < M.topEigenvalue :=
  norm_pos_iff.mpr M.kernelOp_ne_zero

private lemma abs_Lp_eigen_of_abs_eigen {κ : ℝ} {φ : Lp ℝ 2 M.μ}
    (hκ : |κ| = M.topEigenvalue) (hφ : M.kernelOp φ = κ • φ) :
    let φ_abs : Lp ℝ 2 M.μ := (Lp.memLp φ).norm.toLp (fun x ↦ ‖(φ : M.X → ℝ) x‖)
    ‖φ_abs‖ = ‖φ‖ ∧ M.kernelOp φ_abs = M.topEigenvalue • φ_abs := by
  have : IsProbabilityMeasure M.μ := M.hμ_prob
  intro φ_abs
  have hcoe : (φ_abs : M.X → ℝ) =ᵐ[M.μ] fun x ↦ |(φ : M.X → ℝ) x| :=
    ((Lp.memLp φ).norm.coeFn_toLp).mono fun x hx ↦ by
      dsimp only [φ_abs] at *; rw [hx, Real.norm_eq_abs]
  have hnorm : ‖φ_abs‖ = ‖φ‖ := by
    have hsq : ‖φ_abs‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      exact integral_congr_ae (by filter_upwards [hcoe] with x hx; simp [hx, sq_abs])
    nlinarith [norm_nonneg φ_abs, norm_nonneg φ]
  have hinner_ge : M.topEigenvalue * ‖φ‖ ^ 2 ≤ ⟪φ_abs, M.kernelOp φ_abs⟫_ℝ := by
    have h1 : ⟪φ, M.kernelOp φ⟫_ℝ = ∫ p, φ p.1 * M.K p.1 p.2 * φ p.2 ∂(M.μ.prod M.μ) := by
      rw [M.kernelOp_def, inner_hilbertSchmidtIntegralCLM_right]
      exact integral_congr_ae (by
        filter_upwards [M.coeFn_kernelLp] with p hp; simp [hp, Function.uncurry])
    have h2 : ⟪φ_abs, M.kernelOp φ_abs⟫_ℝ =
        ∫ p, |φ p.1| * M.K p.1 p.2 * |φ p.2| ∂(M.μ.prod M.μ) := by
      rw [M.kernelOp_def, inner_hilbertSchmidtIntegralCLM_right]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hcoe,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hcoe, M.coeFn_kernelLp] with p h1' h2' hK
      simp only [Function.comp_apply] at h1' h2'
      simp [h1', h2', hK, Function.uncurry]
    calc M.topEigenvalue * ‖φ‖ ^ 2
        = |κ * ‖φ‖ ^ 2| := by rw [abs_mul, hκ, abs_of_nonneg (sq_nonneg _)]
      _ = |⟪φ, M.kernelOp φ⟫_ℝ| := by
          rw [hφ, real_inner_smul_right, real_inner_self_eq_norm_sq]
      _ ≤ ∫ p, |φ p.1 * M.K p.1 p.2 * φ p.2| ∂(M.μ.prod M.μ) := by
          rw [h1]; exact abs_integral_le_integral_abs
      _ = ⟪φ_abs, M.kernelOp φ_abs⟫_ℝ := by
          rw [h2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [abs_mul, abs_mul, abs_of_nonneg (M.K_nonneg p.1 p.2)]
  have hdiff : ‖M.kernelOp φ_abs - M.topEigenvalue • φ_abs‖ ^ 2 ≤ 0 := by
    have hle : ‖M.kernelOp φ_abs‖ ≤ M.topEigenvalue * ‖φ_abs‖ := M.kernelOp.le_opNorm φ_abs
    have hle_sq : ‖M.kernelOp φ_abs‖ ^ 2 ≤ M.topEigenvalue ^ 2 * ‖φ‖ ^ 2 := by
      have hle' : ‖M.kernelOp φ_abs‖ ≤ M.topEigenvalue * ‖φ‖ := hnorm ▸ hle
      nlinarith [norm_nonneg (M.kernelOp φ_abs), mul_nonneg M.topEigenvalue_pos.le (norm_nonneg φ)]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg M.topEigenvalue_pos.le,
      real_inner_smul_right, real_inner_comm, hnorm]
    have hinner2 : 2 * (M.topEigenvalue * M.topEigenvalue * ‖φ‖ ^ 2) ≤
        2 * (M.topEigenvalue * ⟪φ_abs, M.kernelOp φ_abs⟫_ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hinner_ge M.topEigenvalue_pos.le
      linarith
    have hrhs : (M.topEigenvalue * ‖φ‖) ^ 2 = M.topEigenvalue ^ 2 * ‖φ‖ ^ 2 := mul_pow _ _ _
    linarith
  exact ⟨hnorm, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hdiff (sq_nonneg _))))⟩

private lemma contRep_abs_pos_of_topEigen {φ : Lp ℝ 2 M.μ}
    (hφ : M.kernelOp φ = M.topEigenvalue • φ) (hne : φ ≠ 0) (x : M.X) :
    0 < |M.contRep M.topEigenvalue φ x| := by
  have : M.μ.IsOpenPosMeasure := M.hμ_openPos
  have hpos := M.topEigenvalue_pos
  obtain ⟨-, heig_abs⟩ := M.abs_Lp_eigen_of_abs_eigen (abs_of_pos hpos) hφ
  let φ_abs : Lp ℝ 2 M.μ := (Lp.memLp φ).norm.toLp (fun y ↦ ‖(φ : M.X → ℝ) y‖)
  have hg_ae := M.contRep_ae_eq hpos.ne' hφ
  have habs_ae : M.contRep M.topEigenvalue φ_abs =ᵐ[M.μ]
      fun y ↦ |M.contRep M.topEigenvalue φ y| := by
    have hcoe : (φ_abs : M.X → ℝ) =ᵐ[M.μ] fun y ↦ |(φ : M.X → ℝ) y| :=
      ((Lp.memLp φ).norm.coeFn_toLp).mono fun y hy ↦ by
        dsimp only [φ_abs] at *; rw [hy, Real.norm_eq_abs]
    filter_upwards [M.contRep_ae_eq hpos.ne' heig_abs, hcoe, hg_ae] with y h1 h2 h3
    rw [h1, h2, h3]
  have habs_eq : ∀ y : M.X, M.contRep M.topEigenvalue φ_abs y = |M.contRep M.topEigenvalue φ y| :=
    fun y ↦ congrFun (Measure.eq_of_ae_eq habs_ae (M.continuous_contRep _ _)
      (M.continuous_contRep _ _).abs) y
  have hex : ∃ y₀ : M.X, 0 < |M.contRep M.topEigenvalue φ y₀| := by
    by_contra hall
    push Not at hall
    have h0 : (φ : M.X → ℝ) =ᵐ[M.μ] 0 := by
      filter_upwards [hg_ae] with y hy
      exact hy.symm.trans (abs_eq_zero.mp (le_antisymm (hall y) (abs_nonneg _)))
    exact hne (Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 M.μ).symm))
  rcases hex with ⟨y₀, hy₀⟩
  rcases M.exists_iteratedSqKernel_pos with ⟨m, hm_pos⟩
  have heq := M.pow_two_mul_contRep_eq_integral hpos.ne' heig_abs m x
  rw [habs_eq x] at heq
  have hprod : 0 < ∫ y, M.iteratedSqKernel m x y * |M.contRep M.topEigenvalue φ y| ∂M.μ :=
    M.integral_pos_of_continuous_nonneg
      (((M.continuous_iteratedSqKernel m).comp (continuous_const.prodMk continuous_id)).mul
        (M.continuous_contRep _ _).abs)
      (fun y ↦ mul_nonneg (hm_pos x y).le (abs_nonneg _))
      (mul_pos (hm_pos x y₀) hy₀)
  have hint_eq : ∫ y, M.iteratedSqKernel m x y * M.contRep M.topEigenvalue φ_abs y ∂M.μ =
      ∫ y, M.iteratedSqKernel m x y * |M.contRep M.topEigenvalue φ y| ∂M.μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [habs_eq y])
  rw [← hint_eq, ← heq] at hprod
  exact pos_of_mul_pos_right hprod (pow_nonneg hpos.le _)

private lemma exists_topEigenfun :
    ∃ φ : Lp ℝ 2 M.μ, ‖φ‖ = 1 ∧ M.kernelOp φ = M.topEigenvalue • φ ∧
      ∀ x : M.X, 0 < M.contRep M.topEigenvalue φ x := by
  have hpos := M.topEigenvalue_pos
  have hS_fin :
      Set.Finite {i : M.kernelEigenIdx | M.topEigenvalue / 2 < |M.kernelEigenvalues i|} := by
    refine (M.summable_sq_kernelEigenvalues.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (sq_pos_of_pos (half_pos hpos)))).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq] at hi ⊢
    intro hlt
    have hsq : (M.topEigenvalue / 2) ^ 2 < |M.kernelEigenvalues i| ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (M.kernelEigenvalues i)]) hi
    rw [sq_abs] at hsq
    have hlt' : M.kernelEigenvalues i ^ 2 < (M.topEigenvalue / 2) ^ 2 := hlt
    linarith
  have hle_of_bound : ∀ c : ℝ, 0 ≤ c → (∀ i, |M.kernelEigenvalues i| ≤ c) → M.topEigenvalue ≤ c :=
    fun c hc hb ↦ by
      rw [topEigenvalue]
      refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
      have hKv : ∀ i : M.kernelEigenIdx,
          ⟪M.kernelOp v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, M.kernelOp v⟫_ℝ =
            M.kernelEigenvalues i ^ 2 *
              (⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ) := fun i ↦ by
        have hsym1 : ⟪M.kernelEigenbasis i, M.kernelOp v⟫_ℝ =
            M.kernelEigenvalues i * ⟪M.kernelEigenbasis i, v⟫_ℝ := by
          rw [show ⟪M.kernelEigenbasis i, M.kernelOp v⟫_ℝ =
              ⟪M.kernelOp (M.kernelEigenbasis i), v⟫_ℝ from (M.isSymmetric_kernelOp _ _).symm,
            M.kernelOp_kernelEigenbasis i, real_inner_smul_left]
        have hsym2 : ⟪M.kernelOp v, M.kernelEigenbasis i⟫_ℝ =
            M.kernelEigenvalues i * ⟪v, M.kernelEigenbasis i⟫_ℝ := by
          calc ⟪M.kernelOp v, M.kernelEigenbasis i⟫_ℝ
              = ⟪M.kernelEigenbasis i, M.kernelOp v⟫_ℝ := real_inner_comm _ _
            _ = M.kernelEigenvalues i * ⟪M.kernelEigenbasis i, v⟫_ℝ := hsym1
            _ = M.kernelEigenvalues i * ⟪v, M.kernelEigenbasis i⟫_ℝ := by
                rw [show ⟪M.kernelEigenbasis i, v⟫_ℝ = ⟪v, M.kernelEigenbasis i⟫_ℝ from
                  real_inner_comm _ _]
        rw [hsym1, hsym2]
        ring
      have hle_i : ∀ i : M.kernelEigenIdx,
          M.kernelEigenvalues i ^ 2 *
            (⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ) ≤
            c ^ 2 * (⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ) := fun i ↦ by
        have hsq : M.kernelEigenvalues i ^ 2 ≤ c ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg (M.kernelEigenvalues i)]) (hb i)
          simpa [sq_abs] using this
        have hnn : 0 ≤ ⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ := by
          rw [real_inner_comm v, ← sq]
          exact sq_nonneg _
        exact mul_le_mul_of_nonneg_right hsq hnn
      have htsum_Kv : Summable (fun i : M.kernelEigenIdx ↦ M.kernelEigenvalues i ^ 2 *
          (⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ)) :=
        (M.kernelEigenbasis.summable_inner_mul_inner (M.kernelOp v) (M.kernelOp v)).congr hKv
      have htsum_v : Summable (fun i : M.kernelEigenIdx ↦
          c ^ 2 * (⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ)) :=
        (M.kernelEigenbasis.summable_inner_mul_inner v v).mul_left (c ^ 2)
      have hsq_le : ‖M.kernelOp v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 :=
        calc ‖M.kernelOp v‖ ^ 2
            = ⟪M.kernelOp v, M.kernelOp v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ∑' i, ⟪M.kernelOp v, M.kernelEigenbasis i⟫_ℝ *
                ⟪M.kernelEigenbasis i, M.kernelOp v⟫_ℝ :=
              (M.kernelEigenbasis.tsum_inner_mul_inner _ _).symm
          _ = ∑' i, M.kernelEigenvalues i ^ 2 *
                (⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ) := tsum_congr hKv
          _ ≤ ∑' i, c ^ 2 * (⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ) :=
              Summable.tsum_le_tsum hle_i htsum_Kv htsum_v
          _ = c ^ 2 * ∑' i, ⟪v, M.kernelEigenbasis i⟫_ℝ * ⟪M.kernelEigenbasis i, v⟫_ℝ :=
              tsum_mul_left
          _ = c ^ 2 * ‖v‖ ^ 2 := by
              rw [M.kernelEigenbasis.tsum_inner_mul_inner, real_inner_self_eq_norm_sq]
          _ = (c * ‖v‖) ^ 2 := (mul_pow _ _ _).symm
      nlinarith [norm_nonneg (M.kernelOp v), mul_nonneg hc (norm_nonneg v)]
  have hS_ne : hS_fin.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i, |M.kernelEigenvalues i| ≤ M.topEigenvalue / 2 := fun i ↦ by
      by_contra hgt; have := hS_fin.mem_toFinset.mpr (not_le.mp hgt); simp [hemp] at this
    linarith [hle_of_bound (M.topEigenvalue / 2) (by linarith) hall]
  obtain ⟨i₀, hi₀S, hi₀max⟩ :=
    hS_fin.toFinset.exists_max_image (fun i ↦ |M.kernelEigenvalues i|) hS_ne
  have hi₀_eq : |M.kernelEigenvalues i₀| = M.topEigenvalue := le_antisymm
    (by
      have hle := M.kernelOp.le_opNorm (M.kernelEigenbasis i₀)
      rw [M.kernelOp_kernelEigenbasis i₀, norm_smul, M.kernelEigenbasis.orthonormal.1 i₀,
        mul_one, Real.norm_eq_abs] at hle
      simpa [topEigenvalue] using hle)
    (hle_of_bound |M.kernelEigenvalues i₀| (abs_nonneg _) fun i ↦ by
      by_cases hi : i ∈ hS_fin.toFinset
      · exact hi₀max i hi
      · have hle : |M.kernelEigenvalues i| ≤ M.topEigenvalue / 2 :=
          not_lt.mp (by simpa [hS_fin.mem_toFinset] using hi)
        have hgt : M.topEigenvalue / 2 < |M.kernelEigenvalues i₀| := hS_fin.mem_toFinset.mp hi₀S
        linarith)
  obtain ⟨hnorm_abs, heig_abs⟩ :=
    M.abs_Lp_eigen_of_abs_eigen hi₀_eq (M.kernelOp_kernelEigenbasis i₀)
  let φ_abs : Lp ℝ 2 M.μ := (Lp.memLp (M.kernelEigenbasis i₀)).norm.toLp
    (fun x ↦ ‖(M.kernelEigenbasis i₀ : M.X → ℝ) x‖)
  have hnorm1 : ‖φ_abs‖ = 1 := hnorm_abs.trans (M.kernelEigenbasis.orthonormal.1 i₀)
  have hne : φ_abs ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
  have hnonneg : ∀ x : M.X, 0 ≤ M.contRep M.topEigenvalue φ_abs x := by
    have : M.μ.IsOpenPosMeasure := M.hμ_openPos
    have hae : ∀ᵐ x ∂M.μ, 0 ≤ M.contRep M.topEigenvalue φ_abs x := by
      have hcoe : (φ_abs : M.X → ℝ) =ᵐ[M.μ] fun x ↦ |(M.kernelEigenbasis i₀ : M.X → ℝ) x| :=
        ((Lp.memLp (M.kernelEigenbasis i₀)).norm.coeFn_toLp).mono fun x hx ↦ by
          dsimp only [φ_abs] at *; rw [hx, Real.norm_eq_abs]
      filter_upwards [M.contRep_ae_eq hpos.ne' heig_abs, hcoe] with x h1 h2
      rw [h1, h2]; exact abs_nonneg _
    intro x; by_contra hneg
    have hpm := (isOpen_lt (M.continuous_contRep _ _) continuous_const).measure_pos M.μ
      ⟨x, not_le.mp hneg⟩
    exact ne_of_gt hpm (measure_mono_null (fun _ hy ↦ not_le.mpr hy) (ae_iff.mp hae))
  refine ⟨φ_abs, hnorm1, heig_abs, fun x ↦ ?_⟩
  have h := M.contRep_abs_pos_of_topEigen heig_abs hne x
  rwa [abs_of_nonneg (hnonneg x)] at h

/-- Canonical unit eigenfunction `φ_* ∈ L²(X, μ)` for the greatest eigenvalue `κ_*`. -/
noncomputable def topEigenfun : Lp ℝ 2 M.μ := M.exists_topEigenfun.choose

lemma norm_topEigenfun : ‖M.topEigenfun‖ = 1 := M.exists_topEigenfun.choose_spec.1

lemma kernelOp_topEigenfun : M.kernelOp M.topEigenfun = M.topEigenvalue • M.topEigenfun :=
  M.exists_topEigenfun.choose_spec.2.1

/-- Continuous strictly positive representative of `φ_*`. -/
noncomputable def topEigenfunCont : C(M.X, ℝ) :=
  ⟨M.contRep M.topEigenvalue M.topEigenfun, M.continuous_contRep M.topEigenvalue M.topEigenfun⟩

@[simp]
lemma topEigenfunCont_apply (x : M.X) :
    M.topEigenfunCont x = M.contRep M.topEigenvalue M.topEigenfun x := by rfl

lemma topEigenfunCont_ae_eq : (M.topEigenfunCont : M.X → ℝ) =ᵐ[M.μ] M.topEigenfun :=
  M.contRep_ae_eq M.topEigenvalue_pos.ne' M.kernelOp_topEigenfun

/-- Lemma `lem: StrictPos`: the top eigenfunction `φ_*` is strictly positive everywhere on `X`. -/
theorem lem_strictPos (x : M.X) : 0 < M.topEigenfunCont x :=
  M.exists_topEigenfun.choose_spec.2.2 x

theorem exists_pos_lt_topEigenfunCont :
    ∃ c : ℝ, 0 < c ∧ ∀ x : M.X, c < M.topEigenfunCont x := by
  have : CompactSpace M.X := M.compactSpace
  have : Nonempty M.X := M.nonempty
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    M.topEigenfunCont.continuous.continuousOn
  refine ⟨M.topEigenfunCont x₀ / 2, half_pos (M.lem_strictPos x₀), fun x ↦ ?_⟩
  have hle : M.topEigenfunCont x₀ ≤ M.topEigenfunCont x := hx₀ (Set.mem_univ x)
  linarith [M.lem_strictPos x₀]

theorem abs_eigenvalue_le_topEigenvalue {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (M.kernelOp : Module.End ℝ (Lp ℝ 2 M.μ)) μ) :
    |μ| ≤ M.topEigenvalue := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : M.kernelOp v = μ • v := hv.apply_eq_smul
  have hle := M.kernelOp.le_opNorm v
  rw [hv_eq, norm_smul, Real.norm_eq_abs] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv.2)

theorem eigenvalue_le_topEigenvalue {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (M.kernelOp : Module.End ℝ (Lp ℝ 2 M.μ)) μ) :
    μ ≤ M.topEigenvalue :=
  (le_abs_self μ).trans (M.abs_eigenvalue_le_topEigenvalue hμ)

/-- Simplicity of the greatest eigenvalue `κ_*` of `M.kernelOp`. -/
theorem topEigenvalue_simple {ψ : Lp ℝ 2 M.μ} (hψ : M.kernelOp ψ = M.topEigenvalue • ψ) :
    ∃ t : ℝ, ψ = t • M.topEigenfun := by
  have : ConnectedSpace M.X := M.connectedSpace
  let t : ℝ := ⟪M.topEigenfun, ψ⟫_ℝ
  let r : Lp ℝ 2 M.μ := ψ - t • M.topEigenfun
  have hr_eig : M.kernelOp r = M.topEigenvalue • r := by
    dsimp only [r]
    rw [map_sub, map_smul, hψ, M.kernelOp_topEigenfun, smul_sub, smul_comm]
  have hr_orth : ⟪M.topEigenfun, r⟫_ℝ = 0 := by
    dsimp only [r]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      M.norm_topEigenfun, one_pow, mul_one]
    exact sub_self t
  suffices hr0 : r = 0 by exact ⟨t, sub_eq_zero.mp hr0⟩
  by_contra hr_ne
  let g := M.contRep M.topEigenvalue r
  have hg_cont : Continuous g := M.continuous_contRep _ _
  have hg_ne0 : ∀ x : M.X, g x ≠ 0 :=
    fun x ↦ abs_pos.mp (M.contRep_abs_pos_of_topEigen hr_eig hr_ne x)
  have hsign : (∀ x : M.X, 0 < g x) ∨ (∀ x : M.X, g x < 0) := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    rcases isPreconnected_univ {x | g x < 0} {x | 0 < g x}
      (isOpen_lt hg_cont continuous_const) (isOpen_lt continuous_const hg_cont)
      (fun x _ ↦ lt_or_gt_of_ne (hg_ne0 x))
      ⟨x₁, Set.mem_univ _, lt_of_le_of_ne hx₁ (hg_ne0 x₁)⟩
      ⟨x₂, Set.mem_univ _, lt_of_le_of_ne hx₂ (hg_ne0 x₂).symm⟩ with ⟨x, _, hlt, hgt⟩
    exact lt_asymm (show g x < 0 from hlt) (show 0 < g x from hgt)
  have hinner_eq : ⟪M.topEigenfun, r⟫_ℝ = ∫ x, M.topEigenfunCont x * g x ∂M.μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [M.topEigenfunCont_ae_eq, M.contRep_ae_eq M.topEigenvalue_pos.ne' hr_eig]
      with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← h1, ← h2, mul_comm]
  obtain ⟨x₀⟩ := M.nonempty
  rcases hsign with hpos_g | hneg_g
  · have hpos_int := M.integral_pos_of_continuous_nonneg (M.topEigenfunCont.continuous.mul hg_cont)
      (fun x ↦ mul_nonneg (M.lem_strictPos x).le (hpos_g x).le)
      (mul_pos (M.lem_strictPos x₀) (hpos_g x₀))
    simp only [Pi.mul_apply] at hpos_int
    linarith [hr_orth, hinner_eq, hpos_int]
  · have hneg := M.integral_pos_of_continuous_nonneg (M.topEigenfunCont.continuous.mul hg_cont.neg)
      (fun x ↦ mul_nonneg (M.lem_strictPos x).le (neg_pos.mpr (hneg_g x)).le)
      (mul_pos (M.lem_strictPos x₀) (neg_pos.mpr (hneg_g x₀)))
    simp only [Pi.mul_apply, Pi.neg_apply, mul_neg, integral_neg] at hneg
    linarith [hr_orth, hinner_eq, hneg]

theorem existsUnique_kernelEigenIdx_topEigenvalue :
    ∃! i : M.kernelEigenIdx, M.kernelEigenvalues i = M.topEigenvalue := by
  have hne : M.topEigenfun ≠ 0 := fun h0 ↦ by
    have := M.norm_topEigenfun; rw [h0, norm_zero] at this; norm_num at this
  have hex : ∃ i : M.kernelEigenIdx, M.kernelEigenvalues i = M.topEigenvalue := by
    have hcoeff : ∃ i, M.kernelEigenbasis.repr M.topEigenfun i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (M.kernelEigenbasis.repr.injective (by ext i; simpa using hall i))
    rcases hcoeff with ⟨i, hi⟩
    refine ⟨i, (mul_right_cancel₀ (by simpa [HilbertBasis.repr_apply_apply] using hi) ?_).symm⟩
    calc M.topEigenvalue * ⟪M.kernelEigenbasis i, M.topEigenfun⟫_ℝ
        = ⟪M.kernelEigenbasis i, M.kernelOp M.topEigenfun⟫_ℝ := by
          rw [M.kernelOp_topEigenfun, real_inner_smul_right]
      _ = ⟪M.kernelOp (M.kernelEigenbasis i), M.topEigenfun⟫_ℝ := (M.isSymmetric_kernelOp _ _).symm
      _ = M.kernelEigenvalues i * ⟪M.kernelEigenbasis i, M.topEigenfun⟫_ℝ := by
          rw [M.kernelOp_kernelEigenbasis i, real_inner_smul_left]
  rcases hex with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
  by_contra hne_ij
  obtain ⟨t₁, ht₁⟩ := M.topEigenvalue_simple (hi₀ ▸ M.kernelOp_kernelEigenbasis i₀)
  obtain ⟨t₂, ht₂⟩ := M.topEigenvalue_simple (hj ▸ M.kernelOp_kernelEigenbasis j)
  have ht1 : t₁ ≠ 0 := fun h0 ↦ by
    have := M.kernelEigenbasis.orthonormal.1 i₀; simp [ht₁, h0] at this
  have ht2 : t₂ ≠ 0 := fun h0 ↦ by
    have := M.kernelEigenbasis.orthonormal.1 j; simp [ht₂, h0] at this
  have horth : ⟪M.kernelEigenbasis j, M.kernelEigenbasis i₀⟫_ℝ = 0 :=
    M.kernelEigenbasis.orthonormal.2 hne_ij
  rw [ht₂, ht₁, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    M.norm_topEigenfun, one_pow, mul_one] at horth
  exact (mul_ne_zero ht2 ht1) horth

end LatentSpaceModel

end Papers.arxiv_2608_11321
