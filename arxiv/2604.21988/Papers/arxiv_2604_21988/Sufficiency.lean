module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Liu, Kaushik Bhattacharya, "Local
   growth laws determine global shape of molluscan shells", arXiv:2604.21988 (v1),
   https://arxiv.org/abs/2604.21988. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21988.Necessity
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Sufficiency of Local Geometric Growth Laws for Conformal Lie Group Shells

This module formalizes the sufficiency direction of Theorem 1 (`\ref{theorem1}`, `\ref{app:thm}`,
eqs. 30–54) and Remark 1 (`\ref{remark1}`) of Huan Liu and Kaushik Bhattacharya, *Local growth
laws determine global shape of molluscan shells* (`arXiv:2604.21988v1`).

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter InnerProductGeometry Matrix MeasureTheory ParametricSurface Set Topology WithLp
open scoped ContDiff EuclideanSpace Interval Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_21988

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Helpers for `crossLinear`, `mulMat`, derivatives, and planar span -/

private lemma crossLinear_inj {u v : ℝ³} (h : ∀ z : ℝ³, crossLinear u z = crossLinear v z) :
    u = v := by
  have h0 := congrArg ofLp (h (EuclideanSpace.single 0 1))
  have h1 := congrArg ofLp (h (EuclideanSpace.single 1 1))
  have h2 := congrArg ofLp (h (EuclideanSpace.single 2 1))
  ext i; fin_cases i
  · simpa [crossLinear_apply, crossProduct] using congrFun h1 2
  · simpa [crossLinear_apply, crossProduct] using congrFun h2 0
  · simpa [crossLinear_apply, crossProduct] using congrFun h0 1

private lemma crossLinear_anticomm (u v : ℝ³) : crossLinear u v = -crossLinear v u := by
  rw [crossLinear_eq_cross3, crossLinear_eq_cross3, cross3_anticomm]

private lemma norm_crossLinear_le (u v : ℝ³) : ‖crossLinear u v‖ ≤ ‖u‖ * ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by rw [crossLinear_eq_cross3, norm_cross3_sq, mul_pow]; nlinarith [sq_nonneg ⟪u, v⟫])

private def mulMat (M : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ³) : ℝ³ := toLp 2 (M *ᵥ ofLp z)

private lemma inner_mulMat_symm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (u v : ℝ³) :
    ⟪u, mulMat M v⟫ = ⟪mulMat M u, v⟫ := by
  simp only [mulMat, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma norm_mulMat_le (M : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ³) :
    ‖mulMat M z‖ ≤ (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) * ‖z‖ := by
  have hrow : ∀ i : Fin 3, |ofLp (mulMat M z) i| ≤ (∑ j : Fin 3, |M i j|) * ‖z‖ := fun i ↦ by
    simp only [mulMat, ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j) (abs_nonneg _)
  have hsq : ‖mulMat M z‖ ^ 2 ≤ (∑ i : Fin 3, |ofLp (mulMat M z) i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, Fin.sum_univ_three]
    nlinarith [abs_nonneg (ofLp (mulMat M z) 0), abs_nonneg (ofLp (mulMat M z) 1),
      abs_nonneg (ofLp (mulMat M z) 2)]
  have hns : ‖mulMat M z‖ ≤ ∑ i : Fin 3, |ofLp (mulMat M z) i| := by
    nlinarith [norm_nonneg (mulMat M z),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (ofLp (mulMat M z) i)]
  rw [Finset.sum_mul]; exact hns.trans (Finset.sum_le_sum fun i _ ↦ hrow i)

private lemma abs_inner_mulMat_le (u v : ℝ³) {M : Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ}
    (hM : (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) ≤ K) : |⟪u, mulMat M v⟫| ≤ K * (‖u‖ * ‖v‖) := by
  have hmv := (norm_mulMat_le M v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  calc |⟪u, mulMat M v⟫| ≤ ‖u‖ * ‖mulMat M v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (K * ‖v‖) := mul_le_mul_of_nonneg_left hmv (norm_nonneg _)
    _ = K * (‖u‖ * ‖v‖) := by ring

private lemma two_mul_inner_mulMat_le (u v : ℝ³) {M : Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ}
    (hM : (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) ≤ K) :
    2 * ⟪u, mulMat M v⟫ ≤ K * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hK : 0 ≤ K :=
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans hM
  have ha := (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le).trans
    (mul_le_mul_of_nonneg_left (abs_inner_mulMat_le u v hM) two_pos.le)
  have ham : 2 * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  nlinarith [mul_le_mul_of_nonneg_left ham hK]

private lemma continuous_mulMat {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, Continuous (fun x ↦ M x i j)) {z : ℝ → ℝ³} (hz : Continuous z) :
    Continuous (fun x ↦ mulMat (M x) (z x)) := by
  have hz' := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.continuous.comp hz
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((hM i 0).mul ((continuous_apply 0).comp hz')).add
    ((hM i 1).mul ((continuous_apply 1).comp hz'))).add
    ((hM i 2).mul ((continuous_apply 2).comp hz'))

private lemma cont_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ 1 f) (t : ℝ) : Continuous (fun y ↦ f (t, y)) :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

private lemma diff_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ 1 f) (x : ℝ) : Differentiable ℝ (fun s ↦ f (s, x)) :=
  (hf.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const x))

private lemma diff_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ 1 f) (t : ℝ) : Differentiable ℝ (fun y ↦ f (t, y)) :=
  (hf.differentiable one_ne_zero).comp ((differentiable_const t).prodMk differentiable_id)

private lemma continuous_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ 1 f) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ f (s, q.2)) q.1) := by
  have heq : ∀ q : ℝ × ℝ, deriv (fun s ↦ f (s, q.2)) q.1 = fderiv ℝ f q (1, 0) := fun q ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    simpa [Function.comp_def] using
      ((hf.differentiable one_ne_zero q).hasFDerivAt.comp_hasDerivAt q.1 hp).deriv
  simp_rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ 1 f) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2) := by
  have heq : ∀ q : ℝ × ℝ, deriv (fun y ↦ f (q.1, y)) q.2 = fderiv ℝ f q (0, 1) := fun q ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    simpa [Function.comp_def] using
      ((hf.differentiable one_ne_zero q).hasFDerivAt.comp_hasDerivAt q.2 hp).deriv
  simp_rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_mulMat_entries {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M' : Matrix (Fin 3) (Fin 3) ℝ} {z : ℝ → ℝ³} {z' : ℝ³} {x : ℝ}
    (hM : ∀ i j, HasDerivAt (fun y ↦ M y i j) (M' i j) x) (hz : HasDerivAt z z' x) :
    HasDerivAt (fun y ↦ mulMat (M y) (z y)) (mulMat M' (z x) + mulMat (M x) z') x := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hmv := hasDerivAt_matrix_mulVec (hasDerivAt_matrix_iff_entrywise.mpr hM)
    (e.hasFDerivAt.comp_hasDerivAt x hz)
  exact (e.symm.hasFDerivAt.comp_hasDerivAt x hmv).congr_deriv (by simp [mulMat, e, toLp_add])

private lemma hasDerivAt_isom_apply {F : ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)} {axis : ℝ³} {g : ℝ → ℝ³} {g' : ℝ³}
    {x : ℝ} (hF : ∀ z : ℝ³, HasDerivAt (fun r ↦ F r z) (F x (crossLinear axis z)) x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun r ↦ F r (g r)) (F x (crossLinear axis (g x) + g')) x := by
  have hsum : ∀ v : ℝ³, v = ∑ i : Fin 3, (ofLp v i) • (EuclideanSpace.single i 1 : ℝ³) :=
    fun v ↦ by ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  have hexp : (fun r ↦ F r (g r)) =
      fun r ↦ ∑ i : Fin 3, (ofLp (g r) i) • F r (EuclideanSpace.single i 1) := by
    funext r; conv_lhs => rw [hsum (g r)]; simp [map_sum, map_smul]
  rw [hexp]
  let proj : Fin 3 → ℝ³ →L[ℝ] ℝ := fun i ↦ (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hterm : ∀ i : Fin 3, HasDerivAt (fun r ↦ (ofLp (g r) i) • F r (EuclideanSpace.single i 1))
      ((ofLp g' i) • F x (EuclideanSpace.single i 1) +
        (ofLp (g x) i) • F x (crossLinear axis (EuclideanSpace.single i 1))) x := fun i ↦
    (((proj i).hasFDerivAt.comp_hasDerivAt x hg).smul
      (hF (EuclideanSpace.single i 1))).congr_deriv (by simp [proj, add_comm])
  have hsum_d := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_fn : (∑ i : Fin 3, fun r ↦ (ofLp (g r) i) • F r (EuclideanSpace.single i 1)) =
      fun r ↦ ∑ i : Fin 3, (ofLp (g r) i) • F r (EuclideanSpace.single i 1) :=
    funext fun r ↦ by simp [Finset.sum_apply]
  rw [hsum_fn] at hsum_d
  refine hsum_d.congr_deriv ?_
  rw [Finset.sum_add_distrib]; conv_rhs => rw [hsum (g x), hsum g']
  simp [map_sum, map_add, map_smul, add_comm]

private lemma rotAct_crossLinear_comm (w : ℝ³) (t : ℝ) (z : ℝ³) :
    rotAct w t (crossLinear w z) = crossLinear w (rotAct w t z) := by
  ext i; rw [ofLp_rotAct, ← crossMatrix_mulVec_ofLp, ← crossMatrix_mulVec_ofLp, ofLp_rotAct,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (rotMatrix_commute_crossMatrix w t).eq]

private lemma hasDerivAt_slice0 (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (toLp 2 ![s, x] : ℝ²)) (EuclideanSpace.single (0 : Fin 2) 1) t := by
  have hfn : (fun s : ℝ ↦ (toLp 2 ![s, x] : ℝ²)) = fun s ↦
      s • EuclideanSpace.single (0 : Fin 2) 1 + x • EuclideanSpace.single (1 : Fin 2) 1 := by
    funext s; ext i; fin_cases i <;> simp
  rw [hfn]; simpa using ((hasDerivAt_id t).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_slice1 (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (toLp 2 ![t, y] : ℝ²)) (EuclideanSpace.single (1 : Fin 2) 1) x := by
  have hfn : (fun y : ℝ ↦ (toLp 2 ![t, y] : ℝ²)) = fun y ↦
      t • EuclideanSpace.single (0 : Fin 2) 1 + y • EuclideanSpace.single (1 : Fin 2) 1 := by
    funext y; ext i; fin_cases i <;> simp
  rw [hfn]; simpa using (((hasDerivAt_id x).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

private lemma hasFDerivAt_paramTangent {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ) (p : ℝ²) (i : Fin 2) :
    HasFDerivAt (fun q ↦ paramTangent σ q i)
      ((fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1)) p := by
  simpa only [paramTangent_def] using
    hσ.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)

private lemma hasDerivAt_paramTangent_fst {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ)
    (t x : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ paramTangent σ (toLp 2 ![s, x]) i)
      (paramSecondDeriv σ (toLp 2 ![t, x]) 0 i) t := by
  refine ((hasFDerivAt_paramTangent hσ (toLp 2 ![t, x]) i).comp_hasDerivAt t
    (hasDerivAt_slice0 t x)).congr_deriv ?_
  rw [paramSecondDeriv_eq_fderiv_fderiv hσ.contDiffAt]; rfl

private lemma hasDerivAt_paramTangent_snd {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ)
    (t x : ℝ) (i : Fin 2) :
    HasDerivAt (fun y ↦ paramTangent σ (toLp 2 ![t, y]) i)
      (paramSecondDeriv σ (toLp 2 ![t, x]) 1 i) x := by
  refine ((hasFDerivAt_paramTangent hσ (toLp 2 ![t, x]) i).comp_hasDerivAt x
    (hasDerivAt_slice1 t x)).congr_deriv ?_
  rw [paramSecondDeriv_eq_fderiv_fderiv hσ.contDiffAt]; rfl

private lemma differentiableAt_darboux_speeds_angle_fst {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ)
    {t x : ℝ} (hnc : normalCross σ (toLp 2 ![t, x]) ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ growthSpeed σ (toLp 2 ![s, x])) t ∧
      DifferentiableAt ℝ (fun s ↦ lateralSpeed σ (toLp 2 ![s, x])) t ∧
      DifferentiableAt ℝ (fun s ↦ coordAngle σ (toLp 2 ![s, x])) t := by
  have hpt : ∀ i : Fin 2, Differentiable ℝ (fun s ↦ paramTangent σ (toLp 2 ![s, x]) i) :=
    fun i s ↦ (hasDerivAt_paramTangent_fst hσ s x i).differentiableAt
  have hgv : DifferentiableAt ℝ (fun s ↦ growthSpeed σ (toLp 2 ![s, x])) t :=
    (show (fun s ↦ growthSpeed σ (toLp 2 ![s, x])) =
      fun s ↦ √⟪paramTangent σ (toLp 2 ![s, x]) 0, paramTangent σ (toLp 2 ![s, x]) 0⟫ from
      funext fun s ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
        growthSpeed_def]) ▸ ((hpt 0 t).inner ℝ (hpt 0 t)).sqrt (by
      rw [real_inner_self_eq_norm_sq, ← growthSpeed_def]
      exact pow_ne_zero 2 (growthSpeed_pos hnc).ne')
  have hgu : DifferentiableAt ℝ (fun s ↦ lateralSpeed σ (toLp 2 ![s, x])) t :=
    (show (fun s ↦ lateralSpeed σ (toLp 2 ![s, x])) =
      fun s ↦ √⟪paramTangent σ (toLp 2 ![s, x]) 1, paramTangent σ (toLp 2 ![s, x]) 1⟫ from
      funext fun s ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
        lateralSpeed_def]) ▸ ((hpt 1 t).inner ℝ (hpt 1 t)).sqrt (by
      rw [real_inner_self_eq_norm_sq, ← lateralSpeed_def]
      exact pow_ne_zero 2 (lateralSpeed_pos hnc).ne')
  have he1 : DifferentiableAt ℝ (fun s ↦ unitE1 σ (toLp 2 ![s, x])) t :=
    (show (fun s ↦ unitE1 σ (toLp 2 ![s, x])) =
      fun s ↦ (growthSpeed σ (toLp 2 ![s, x]))⁻¹ • paramTangent σ (toLp 2 ![s, x]) 0 from
      funext fun s ↦ unitE1_def σ _) ▸ (hgv.inv (growthSpeed_pos hnc).ne').smul (hpt 0 t)
  have he2 : DifferentiableAt ℝ (fun s ↦ unitE2 σ (toLp 2 ![s, x])) t :=
    (show (fun s ↦ unitE2 σ (toLp 2 ![s, x])) =
      fun s ↦ (lateralSpeed σ (toLp 2 ![s, x]))⁻¹ • paramTangent σ (toLp 2 ![s, x]) 1 from
      funext fun s ↦ unitE2_def σ _) ▸ (hgu.inv (lateralSpeed_pos hnc).ne').smul (hpt 1 t)
  have hcos_sq : Real.cos (coordAngle σ (toLp 2 ![t, x])) ^ 2 < 1 := by
    linarith [Real.cos_sq_add_sin_sq (coordAngle σ (toLp 2 ![t, x])),
      sq_pos_of_pos (sin_coordAngle_pos hnc)]
  have habs : |⟪unitE1 σ (toLp 2 ![t, x]), unitE2 σ (toLp 2 ![t, x])⟫| < 1 := by
    rw [← cos_coordAngle]; nlinarith [sq_abs (Real.cos (coordAngle σ (toLp 2 ![t, x]))),
      abs_nonneg (Real.cos (coordAngle σ (toLp 2 ![t, x])))]
  have hlt := abs_lt.mp habs
  have harc := ((Real.hasDerivAt_arccos hlt.1.ne' hlt.2.ne).comp t
    (he1.inner ℝ he2).hasDerivAt).differentiableAt
  exact ⟨hgv, hgu, (show (fun s ↦ coordAngle σ (toLp 2 ![s, x])) =
    fun s ↦ Real.arccos ⟪unitE1 σ (toLp 2 ![s, x]), unitE2 σ (toLp 2 ![s, x])⟫ from
    funext fun s ↦ coordAngle_def σ _) ▸ harc⟩

private lemma exists_smul_add_smul_of_inner_crossLinear_eq_zero {v₀ u₀ z : ℝ³}
    (hne : crossLinear v₀ u₀ ≠ 0) (hz : ⟪z, crossLinear v₀ u₀⟫ = 0) :
    ∃ a b : ℝ, z = a • v₀ + b • u₀ := by
  let n : ℝ³ := crossLinear v₀ u₀
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ hne (by rw [h0, crossLinear_eq_cross3, cross3_zero_left])
  let e₁ : ℝ³ := ‖v₀‖⁻¹ • v₀; let nUnit : ℝ³ := ‖n‖⁻¹ • n; let e₁p : ℝ³ := cross3 nUnit e₁
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hnUnit : ‖nUnit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have he₁n : ⟪e₁, nUnit⟫ = 0 := by
    simp only [e₁, nUnit, n, real_inner_smul_left, real_inner_smul_right, crossLinear_eq_cross3,
      inner_self_cross3, mul_zero]
  have hf : IsRightHandedFrame3 e₁ e₁p nUnit := by
    have hbt : ⟪nUnit, e₁⟫ = 0 := by rw [real_inner_comm, he₁n]
    rw [isRightHandedFrame3_iff]
    refine ⟨he₁, ?_, ?_, ?_⟩
    · rw [norm_cross3_of_inner_eq_zero hbt, hnUnit, he₁, mul_one]
    · rw [real_inner_comm, inner_cross3_right_self]
    · rw [cross3_cross3_right, real_inner_self_eq_norm_sq, he₁, he₁n, one_pow, one_smul, zero_smul,
        sub_zero]
  have hu₀_eq : u₀ = ⟪e₁, u₀⟫ • e₁ + ⟪e₁p, u₀⟫ • e₁p := by
    have hnu₀ : ⟪nUnit, u₀⟫ = 0 := by
      simp only [nUnit, n, real_inner_smul_left, inner_crossLinear_left, mul_zero]
    have h := hf.eq_inner_smul_add u₀; rwa [hnu₀, zero_smul, add_zero] at h
  have hz_eq : z = ⟪e₁, z⟫ • e₁ + ⟪e₁p, z⟫ • e₁p := by
    have hnz : ⟪nUnit, z⟫ = 0 := by
      rw [real_inner_comm, real_inner_smul_right, show n = crossLinear v₀ u₀ from rfl, hz, mul_zero]
    have h := hf.eq_inner_smul_add z; rwa [hnz, zero_smul, add_zero] at h
  have hperp_ne : ⟪e₁p, u₀⟫ ≠ 0 := fun h0 ↦ hne (by
    have hu1 := hu₀_eq; rw [h0, zero_smul, add_zero, smul_smul] at hu1
    rw [hu1, crossLinear_eq_cross3, cross3_smul_right, cross3_self, smul_zero])
  let b := ⟪e₁p, z⟫ / ⟪e₁p, u₀⟫; let a := (⟪e₁, z⟫ - b * ⟪e₁, u₀⟫) * ‖v₀‖⁻¹
  have ha : a • v₀ = (⟪e₁, z⟫ - b * ⟪e₁, u₀⟫) • e₁ := by dsimp [a, e₁]; rw [smul_smul]
  have hterm : b • (⟪e₁, u₀⟫ • e₁ + ⟪e₁p, u₀⟫ • e₁p) = (b * ⟪e₁, u₀⟫) • e₁ + ⟪e₁p, z⟫ • e₁p := by
    rw [smul_add, smul_smul b ⟪e₁p, u₀⟫, div_mul_cancel₀ _ hperp_ne, ← mul_smul b ⟪e₁, u₀⟫]
  rw [← hu₀_eq] at hterm; refine ⟨a, b, ?_⟩; rw [ha]; nth_rw 1 [hz_eq]; rw [hterm, sub_smul]; abel

/-! ### 1. Exponential speed law from local accretion (`\ref{speeds}`, eq. 30) -/

section SpeedLaw

/-- **Exponential speed scaling (`\ref{speeds}`, eq. 30)**: if `u(t,x) = v(t,x)` and
`v (κ_{g2} - κ_{g1} cos θ) = log λ sin θ + θ_x` holds on `[0, T]` with constant angle `θ(x)`,
then `v(t,x) = λ^t v(0,x)` and `u(t,x) = λ^t u(0,x)`. -/
theorem speeds_of_local_growth_law {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ)
    {lam T x θ' : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) {θ : ℝ → ℝ} (hθ_deriv : HasDerivAt θ θ' x)
    (hreg : ∀ t ∈ Icc 0 T, normalCross σ (toLp 2 ![t, x]) ≠ 0)
    (hangle : ∀ t ∈ Icc 0 T, ∀ᶠ y in 𝓝 x, coordAngle σ (toLp 2 ![t, y]) = θ y)
    (huv : ∀ t ∈ Icc 0 T, lateralSpeed σ (toLp 2 ![t, x]) = growthSpeed σ (toLp 2 ![t, x]))
    (hspeed : ∀ t ∈ Icc 0 T, growthSpeed σ (toLp 2 ![t, x]) *
      (geodesicCurv2 σ (toLp 2 ![t, x]) - geodesicCurv1 σ (toLp 2 ![t, x]) * Real.cos (θ x)) =
      Real.log lam * Real.sin (θ x) + θ') :
    ∀ t ∈ Icc 0 T,
      growthSpeed σ (toLp 2 ![t, x]) = lam ^ t * growthSpeed σ (toLp 2 ![0, x]) ∧
      lateralSpeed σ (toLp 2 ![t, x]) = lam ^ t * lateralSpeed σ (toLp 2 ![0, x]) := by
  let gv : ℝ → ℝ := fun s ↦ growthSpeed σ (toLp 2 ![s, x])
  let gu : ℝ → ℝ := fun s ↦ lateralSpeed σ (toLp 2 ![s, x])
  have hdiff := fun t ht ↦ differentiableAt_darboux_speeds_angle_fst hσ (hreg t ht)
  have hode : ∀ t ∈ Ico 0 T, deriv gv t = Real.log lam * gv t := by
    intro t ht; have hti := Ico_subset_Icc_self ht; let p : ℝ² := toLp 2 ![t, x]
    have hp0 : p 0 = t := by simp [p]
    have hp1 : p 1 = x := by simp [p]
    have hθ_at : coordAngle σ p = θ x := (hangle t hti).self_of_nhds
    have hθx : deriv (fun y ↦ coordAngle σ (toLp 2 ![t, y])) x = θ' :=
      (hθ_deriv.congr_of_eventuallyEq (hangle t hti)).deriv
    have hnhds := Ico_mem_nhdsGE ht.2
    have hsub : Ico t T ⊆ Icc 0 T := fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
    have hθ_d0 : deriv (fun s ↦ coordAngle σ (toLp 2 ![s, x])) t = 0 :=
      ContinuousLinearMap.toSpanSingleton_inj.mp ((uniqueDiffWithinAt_Ici t).eq
        (hdiff t hti).2.2.hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const t (Ici t) (θ x)).congr_of_eventuallyEq
          (mem_of_superset hnhds fun s hs ↦ (hangle s (hsub hs)).self_of_nhds) hθ_at))
    have hθt : HasDerivAt (fun s ↦ coordAngle σ (toLp 2 ![s, p 1])) 0 (p 0) := by
      rw [hp0, hp1, ← hθ_d0]; exact (hdiff t hti).2.2.hasDerivAt
    have hgu_eq : deriv gu t = deriv gv t :=
      ContinuousLinearMap.toSpanSingleton_inj.mp ((uniqueDiffWithinAt_Ici t).eq
        (hdiff t hti).2.1.hasDerivAt.hasDerivWithinAt
        ((hdiff t hti).1.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
          (mem_of_superset hnhds fun s hs ↦ huv s (hsub hs)) (huv t hti)))
    have hc := compatibility_speed_geodesicCurv hσ.contDiffAt (hreg t hti) hθt
    rw [hp0, hp1] at hc
    change deriv gu t * Real.sin (coordAngle σ p) = gu t * gv t * (geodesicCurv2 σ p -
      geodesicCurv1 σ p * Real.cos (coordAngle σ p)) -
      gv t * deriv (fun y ↦ coordAngle σ (toLp 2 ![t, y])) x at hc
    have hgut : gu t = gv t := huv t hti
    rw [hgu_eq, hθ_at, hθx, hgut] at hc
    have hsin : Real.sin (θ x) ≠ 0 := by
      rw [← hθ_at]; exact (sin_coordAngle_pos (hreg t hti)).ne'
    exact mul_right_cancel₀ hsin (by
      calc deriv gv t * Real.sin (θ x) = gv t * (gv t * (geodesicCurv2 σ p -
            geodesicCurv1 σ p * Real.cos (θ x))) - gv t * θ' := by linarith
        _ = gv t * (Real.log lam * Real.sin (θ x) + θ') - gv t * θ' := by rw [hspeed t hti]
        _ = (Real.log lam * gv t) * Real.sin (θ x) := by ring)
  let φ : ℝ → ℝ := fun t ↦ lam ^ (-t) * gv t - gv 0
  have hφ_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
    (fun t ht ↦ ((((Real.hasStrictDerivAt_const_rpow hlam (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).differentiableAt.mul (hdiff t ht).1).sub
      (differentiableAt_const _)).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      have hr : HasDerivAt (fun s : ℝ ↦ lam ^ (-s)) (-(lam ^ (-t) * Real.log lam)) t := by
        simpa [Function.comp_def] using
          ((Real.hasStrictDerivAt_const_rpow hlam (-t)).hasDerivAt.comp t (hasDerivAt_neg t))
      have hd := (hr.mul (hdiff t (Ico_subset_Icc_self ht)).1.hasDerivAt).sub
        (hasDerivAt_const t (gv 0))
      rw [show -(lam ^ (-t) * Real.log lam) * gv t + lam ^ (-t) * deriv gv t - 0 = 0 by
        rw [hode t ht]; ring] at hd
      exact hd.hasDerivWithinAt)
    (by dsimp [φ]; rw [neg_zero, Real.rpow_zero, one_mul]; exact sub_self (gv 0))
    (fun t _ ↦ by simp)
  intro t ht
  have hvt : lam ^ (-t) * gv t = gv 0 := sub_eq_zero.mp (hφ_eq t ht)
  have hgv_eq : gv t = lam ^ t * gv 0 := calc
    gv t = (lam ^ t * lam ^ (-t)) * gv t := by
          rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = lam ^ t * (lam ^ (-t) * gv t) := by ring
      _ = lam ^ t * gv 0 := by rw [hvt]
  have hgut' : gu t = gv t := huv t ht
  have hgu0 : gu 0 = gv 0 := huv 0 ⟨le_rfl, hT⟩
  refine ⟨hgv_eq, ?_⟩
  change gu t = lam ^ t * gu 0
  rw [hgut', hgu0, hgv_eq]

end SpeedLaw

/-! ### 2. Moving Darboux frame rotation `R(t,x) ∈ SO(3)` (`\ref{frame1}`, eqs. 31–32) -/

section MovingFrame

/-- Proper orthogonal frame rotation $\mathbf{R}(t, x) \in \mathrm{SO}(3)$ aligning the initial
Darboux triad at $(0, x)$ with that at $(t, x)$ (`\ref{frame1}`, eq. 31). -/
def movingFrameRot (σ : ℝ² → ℝ³) (t x : ℝ) (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0)
    (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  (isRightHandedFrame3_darboux1 hnc0).equiv (isRightHandedFrame3_darboux1 hnct)

@[simp]
theorem movingFrameRot_zero (σ : ℝ² → ℝ³) (x : ℝ) (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0) :
    movingFrameRot σ 0 x hnc0 hnc0 = LinearIsometryEquiv.refl ℝ ℝ³ := by
  ext z; rw [(isRightHandedFrame3_darboux1 hnc0).eq_inner_smul_add z]; simp [movingFrameRot]

@[simp]
theorem det_movingFrameRot (σ : ℝ² → ℝ³) (t x : ℝ) (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0)
    (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0) :
    (movingFrameRot σ t x hnc0 hnct).toLinearMap.det = 1 :=
  IsRightHandedFrame3.det_equiv_eq_one _ _

@[simp]
theorem movingFrameRot_apply_unitE1 (σ : ℝ² → ℝ³) (t x : ℝ)
    (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0) (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0) :
    movingFrameRot σ t x hnc0 hnct (unitE1 σ (toLp 2 ![0, x])) = unitE1 σ (toLp 2 ![t, x]) :=
  (isRightHandedFrame3_darboux1 hnc0).equiv_apply_t (isRightHandedFrame3_darboux1 hnct)

@[simp]
theorem movingFrameRot_apply_unitNormal (σ : ℝ² → ℝ³) (t x : ℝ)
    (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0) (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0) :
    movingFrameRot σ t x hnc0 hnct (unitNormal σ (toLp 2 ![0, x])) =
      unitNormal σ (toLp 2 ![t, x]) :=
  (isRightHandedFrame3_darboux1 hnc0).equiv_apply_b (isRightHandedFrame3_darboux1 hnct)

theorem movingFrameRot_apply_unitE2 (σ : ℝ² → ℝ³) (t x : ℝ)
    (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0) (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0)
    (hθ : coordAngle σ (toLp 2 ![t, x]) = coordAngle σ (toLp 2 ![0, x])) :
    movingFrameRot σ t x hnc0 hnct (unitE2 σ (toLp 2 ![0, x])) = unitE2 σ (toLp 2 ![t, x]) := by
  rw [unitE2_eq_cos_sin hnc0, unitE2_eq_cos_sin hnct, map_add, map_smul, map_smul,
    movingFrameRot_apply_unitE1, hθ]
  congr 2
  exact (isRightHandedFrame3_darboux1 hnc0).equiv_apply_n (isRightHandedFrame3_darboux1 hnct)

/-- Conformal tangent representation (`\ref{velo_v}`, eq. 32). -/
theorem paramTangent_eq_conformal_movingFrameRot {σ : ℝ² → ℝ³} {lam t x : ℝ}
    {w : ℝ³} {y0 y0' : ℝ → ℝ³} (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0)
    (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0)
    (hθ : coordAngle σ (toLp 2 ![t, x]) = coordAngle σ (toLp 2 ![0, x]))
    (hv0 : paramTangent σ (toLp 2 ![0, x]) 0 = growthAct lam w (y0 x))
    (hu0 : paramTangent σ (toLp 2 ![0, x]) 1 = y0' x)
    (hvt : growthSpeed σ (toLp 2 ![t, x]) = lam ^ t * growthSpeed σ (toLp 2 ![0, x]))
    (hut : lateralSpeed σ (toLp 2 ![t, x]) = lam ^ t * lateralSpeed σ (toLp 2 ![0, x])) :
    paramTangent σ (toLp 2 ![t, x]) 0 =
        (lam ^ t) • movingFrameRot σ t x hnc0 hnct (growthAct lam w (y0 x)) ∧
      paramTangent σ (toLp 2 ![t, x]) 1 =
        (lam ^ t) • movingFrameRot σ t x hnc0 hnct (y0' x) := by
  refine ⟨?_, ?_⟩
  · rw [paramTangent_zero_eq_smul hnct, hvt, ← movingFrameRot_apply_unitE1 σ t x hnc0 hnct,
      mul_smul, ← map_smul, ← paramTangent_zero_eq_smul hnc0, hv0]
  · rw [paramTangent_one_eq_smul hnct, hut, ← movingFrameRot_apply_unitE2 σ t x hnc0 hnct hθ,
      mul_smul, ← map_smul, ← paramTangent_one_eq_smul hnc0, hu0]

end MovingFrame

/-! ### 3. Cartan compatibility equations (`\ref{eq2}`–`\ref{initial_ws}`, eqs. 33–37) -/

section CartanCompatibility

/-- **First Cartan compatibility equation (`\ref{eq1}`, eq. 34 / 40)**. -/
theorem cartan_compatibility_vel {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ) {lam t x : ℝ}
    (hlam : 0 < lam) (w : ℝ³) {y0 u0 : ℝ → ℝ³} (hy0 : HasDerivAt y0 (u0 x) x)
    {R : ℝ → ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)} {w₁ w₂ : ℝ → ℝ → ℝ³}
    (hRt : ∀ z : ℝ³, HasDerivAt (fun s ↦ R s x z) (R t x (crossLinear (w₁ t x) z)) t)
    (hRx : ∀ z : ℝ³, HasDerivAt (fun y ↦ R t y z) (R t x (crossLinear (w₂ t x) z)) x)
    (hv_x : ∀ y : ℝ, paramTangent σ (toLp 2 ![t, y]) 0 = (lam ^ t) • R t y (growthAct lam w (y0 y)))
    (hu_t : ∀ᶠ s in 𝓝 t, paramTangent σ (toLp 2 ![s, x]) 1 = (lam ^ s) • R s x (u0 x)) :
    crossLinear (w₂ t x) (growthAct lam w (y0 x)) = crossLinear (w₁ t x - w) (u0 x) := by
  have hd_u : HasDerivAt (fun s ↦ paramTangent σ (toLp 2 ![s, x]) 1)
      ((lam ^ t) • R t x (Real.log lam • u0 x + crossLinear (w₁ t x) (u0 x))) t := by
    have hsm := (((Real.hasStrictDerivAt_const_rpow hlam t).hasDerivAt.smul
      (hRt (u0 x))).congr_deriv (add_comm _ _)).congr_of_eventuallyEq (hu_t.mono fun _ hs ↦ hs)
    exact hsm.congr_deriv (by
      simp only [map_add, map_smul, smul_add, smul_smul, mul_comm (lam ^ t) (Real.log lam)])
  have hAy0 : HasDerivAt (fun y ↦ growthAct lam w (y0 y)) (growthAct lam w (u0 x)) x := by
    simpa only [Function.comp_def, growthActCLM_apply] using
      (growthActCLM lam w).hasFDerivAt.comp_hasDerivAt x hy0
  have hd_v : HasDerivAt (fun y ↦ paramTangent σ (toLp 2 ![t, y]) 0)
      ((lam ^ t) • R t x (crossLinear (w₂ t x) (growthAct lam w (y0 x)) +
        growthAct lam w (u0 x))) x :=
    ((hasDerivAt_isom_apply hRx hAy0).const_smul (lam ^ t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hv_x)
  have hcomm := paramSecondDeriv_comm (p := (toLp 2 ![t, x] : ℝ²)) hσ.contDiffAt 0 1
  rw [(hasDerivAt_paramTangent_fst hσ t x 1).unique hd_u,
    (hasDerivAt_paramTangent_snd hσ t x 0).unique hd_v] at hcomm
  have hinj := (R t x).injective (smul_right_injective ℝ³ (Real.rpow_pos_of_pos hlam t).ne' hcomm)
  rw [growthAct_def] at hinj
  have heq_sub : crossLinear (w₁ t x) (u0 x) - crossLinear w (u0 x) =
      crossLinear (w₂ t x) (growthAct lam w (y0 x)) := sub_eq_of_eq_add (by
    calc crossLinear (w₁ t x) (u0 x)
        = (Real.log lam • u0 x + crossLinear (w₁ t x) (u0 x)) - Real.log lam • u0 x := by abel
      _ = (crossLinear (w₂ t x) (Real.log lam • y0 x + crossLinear w (y0 x)) +
            growthAct lam w (u0 x)) - Real.log lam • u0 x := by rw [hinj]
      _ = crossLinear (w₂ t x) (growthAct lam w (y0 x)) + crossLinear w (u0 x) := by
          rw [growthAct_def, growthAct_def]; abel)
  rw [crossLinear_eq_cross3 (w₁ t x - w), cross3_sub_left, ← crossLinear_eq_cross3,
    ← crossLinear_eq_cross3]; exact heq_sub.symm

/-- **Second Cartan compatibility equation (Maurer–Cartan, `\ref{w1w2}`, eq. 35 / 41)**. -/
theorem cartan_compatibility_maurer {R : ℝ → ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)}
    {w₁ w₂ : ℝ → ℝ → ℝ³} {t x : ℝ}
    (hR_c2 : ∀ z : ℝ³, ContDiff ℝ 2 (fun q : ℝ² ↦ R (q 0) (q 1) z))
    (hRt : ∀ (s y : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R r y z) (R s y (crossLinear (w₁ s y) z)) s)
    (hRx : ∀ (s y : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R s r z) (R s y (crossLinear (w₂ s y) z)) y)
    (hw₁_x : DifferentiableAt ℝ (fun y ↦ w₁ t y) x)
    (hw₂_t : DifferentiableAt ℝ (fun s ↦ w₂ s x) t) :
    crossLinear (w₁ t x) (w₂ t x) = deriv (fun y ↦ w₁ t y) x - deriv (fun s ↦ w₂ s x) t := by
  refine crossLinear_inj fun z ↦ ?_
  let f : ℝ² → ℝ³ := fun q ↦ R (q 0) (q 1) z
  have hf_diff : ∀ q : ℝ², HasFDerivAt f (fderiv ℝ f q) q := fun q ↦
    ((hR_c2 z).differentiable (by decide) q).hasFDerivAt
  have hf_pt0 : ∀ q : ℝ², paramTangent f q 0 = R (q 0) (q 1) (crossLinear (w₁ (q 0) (q 1)) z) :=
    fun q ↦ by
      have hq : q = (toLp 2 ![q 0, q 1] : ℝ²) := by ext i; fin_cases i <;> simp
      have hc := (hf_diff q).comp_hasDerivAt_of_eq (q 0) (hasDerivAt_slice0 (q 0) (q 1)) hq
      have hcomp : (f ∘ fun s : ℝ ↦ (toLp 2 ![s, q 1] : ℝ²)) = fun s ↦ R s (q 1) z :=
        funext fun s ↦ by simp [f]
      rw [hcomp] at hc; rw [paramTangent_def, hc.unique (hRt (q 0) (q 1) z)]
  have hf_pt1 : ∀ q : ℝ², paramTangent f q 1 = R (q 0) (q 1) (crossLinear (w₂ (q 0) (q 1)) z) :=
    fun q ↦ by
      have hq : q = (toLp 2 ![q 0, q 1] : ℝ²) := by ext i; fin_cases i <;> simp
      have hc := (hf_diff q).comp_hasDerivAt_of_eq (q 1) (hasDerivAt_slice1 (q 0) (q 1)) hq
      have hcomp : (f ∘ fun y : ℝ ↦ (toLp 2 ![q 0, y] : ℝ²)) = fun y ↦ R (q 0) y z :=
        funext fun y ↦ by simp [f]
      rw [hcomp] at hc; rw [paramTangent_def, hc.unique (hRx (q 0) (q 1) z)]
  let hcl_z : ℝ³ →L[ℝ] ℝ³ := -(crossLinear z).toContinuousLinearMap
  have hcl_apply : ∀ v : ℝ³, hcl_z v = crossLinear v z := fun v ↦ by
    change -(crossLinear z v) = crossLinear v z; rw [crossLinear_anticomm z v, neg_neg]
  have hd_xt := hasDerivAt_paramTangent_snd (hR_c2 z) t x 0
  have hd_xt_w1 : HasDerivAt (fun y ↦ crossLinear (w₁ t y) z)
      (crossLinear (deriv (fun y ↦ w₁ t y) x) z) x := by
    simpa [Function.comp_def, hcl_apply] using hcl_z.hasFDerivAt.comp_hasDerivAt x hw₁_x.hasDerivAt
  have hd_xt_rhs := hasDerivAt_isom_apply (hRx t x) hd_xt_w1
  rw [show (fun y ↦ paramTangent f (toLp 2 ![t, y]) 0) = fun y ↦ R t y (crossLinear (w₁ t y) z) from
    funext fun y ↦ by rw [hf_pt0]; simp] at hd_xt
  have hd_tx := hasDerivAt_paramTangent_fst (hR_c2 z) t x 1
  have hd_tx_w2 : HasDerivAt (fun s ↦ crossLinear (w₂ s x) z)
      (crossLinear (deriv (fun s ↦ w₂ s x) t) z) t := by
    simpa [Function.comp_def, hcl_apply] using hcl_z.hasFDerivAt.comp_hasDerivAt t hw₂_t.hasDerivAt
  have hd_tx_rhs := hasDerivAt_isom_apply (hRt t x) hd_tx_w2
  rw [show (fun s ↦ paramTangent f (toLp 2 ![s, x]) 1) = fun s ↦ R s x (crossLinear (w₂ s x) z) from
    funext fun s ↦ by rw [hf_pt1]; simp] at hd_tx
  have hcomm := paramSecondDeriv_comm (p := (toLp 2 ![t, x] : ℝ²)) (hR_c2 z).contDiffAt 1 0
  rw [hd_xt.unique hd_xt_rhs, hd_tx.unique hd_tx_rhs] at hcomm
  have hinj := (R t x).injective hcomm
  rw [crossLinear_eq_cross3 (deriv (fun y ↦ w₁ t y) x - _), cross3_sub_left,
    ← crossLinear_eq_cross3, ← crossLinear_eq_cross3, ← crossLinear_lie_bracket]
  refine (sub_eq_of_eq_add ?_).symm
  calc crossLinear (deriv (fun y ↦ w₁ t y) x) z
      = (crossLinear (w₂ t x) (crossLinear (w₁ t x) z) +
          crossLinear (deriv (fun y ↦ w₁ t y) x) z) -
          crossLinear (w₂ t x) (crossLinear (w₁ t x) z) := by abel
    _ = (crossLinear (w₁ t x) (crossLinear (w₂ t x) z) +
          crossLinear (deriv (fun s ↦ w₂ s x) t) z) -
          crossLinear (w₂ t x) (crossLinear (w₁ t x) z) := by rw [hinj]
    _ = (crossLinear (w₁ t x) (crossLinear (w₂ t x) z) -
          crossLinear (w₂ t x) (crossLinear (w₁ t x) z)) +
          crossLinear (deriv (fun s ↦ w₂ s x) t) z := by abel

/-- **Planar decomposition of angular-velocity axes (`\ref{axis1}`–`\ref{axis2}`, eqs. 36–37)**. -/
theorem cartan_plane_decomposition {v₀ u₀ d₁ d₂ : ℝ³}
    (hne : crossLinear v₀ u₀ ≠ 0) (hrel : crossLinear d₂ v₀ = crossLinear d₁ u₀) :
    ∃ a b c : ℝ, d₂ = a • v₀ + b • u₀ ∧ d₁ = -b • v₀ + c • u₀ := by
  have hd₂_orth : ⟪d₂, crossLinear v₀ u₀⟫ = 0 := by
    rw [crossLinear_eq_cross3, ← tripleProduct3_def, tripleProduct3_eq_inner_cross3_left,
      ← crossLinear_eq_cross3, hrel, crossLinear_eq_cross3, inner_cross3_right_self]
  have hd₁_orth : ⟪d₁, crossLinear v₀ u₀⟫ = 0 := by
    rw [crossLinear_eq_cross3, ← tripleProduct3_def, tripleProduct3_swap_right,
      tripleProduct3_eq_inner_cross3_left, ← crossLinear_eq_cross3, ← hrel,
      crossLinear_eq_cross3, inner_cross3_right_self, neg_zero]
  obtain ⟨a, b, hd₂⟩ := exists_smul_add_smul_of_inner_crossLinear_eq_zero hne hd₂_orth
  obtain ⟨c', c, hd₁⟩ := exists_smul_add_smul_of_inner_crossLinear_eq_zero hne hd₁_orth
  have h1 : crossLinear d₂ v₀ = (-b) • crossLinear v₀ u₀ := by
    rw [hd₂, crossLinear_eq_cross3, cross3_add_left, cross3_smul_left, cross3_smul_left,
      cross3_self, smul_zero, zero_add, cross3_anticomm, smul_neg, ← neg_smul,
      ← crossLinear_eq_cross3]
  have h2 : crossLinear d₁ u₀ = c' • crossLinear v₀ u₀ := by
    rw [hd₁, crossLinear_eq_cross3, cross3_add_left, cross3_smul_left, cross3_smul_left,
      cross3_self, smul_zero, add_zero, ← crossLinear_eq_cross3]
  rw [h1, h2] at hrel; exact ⟨a, b, c, hd₂, smul_left_injective ℝ hne hrel.symm ▸ hd₁⟩

/-- **Initial conditions for Cartan angular velocities (`\ref{initial_ws}`, eq. 37)**. -/
theorem cartan_initial_conditions {w : ℝ³} {R : ℝ → ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)}
    {w₁ w₂ : ℝ → ℝ → ℝ³} {v0 u0 u0' n0 : ℝ → ℝ³} {x : ℝ}
    (hR0 : ∀ y : ℝ, R 0 y = LinearIsometryEquiv.refl ℝ ℝ³)
    (hRx0 : ∀ (y : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R 0 r z) (R 0 y (crossLinear (w₂ 0 y) z)) y)
    (hu0_deriv : HasDerivAt u0 (u0' x) x) (hw₁_diff : DifferentiableAt ℝ (fun y ↦ w₁ 0 y) x)
    (hw₂_diff : DifferentiableAt ℝ (fun s ↦ w₂ s x) 0)
    (hne : ∀ y : ℝ, crossLinear (v0 y) (u0 y) ≠ 0)
    (hvel0 : ∀ y : ℝ, crossLinear (w₂ 0 y) (v0 y) = crossLinear (w₁ 0 y - w) (u0 y))
    (hmaurer0 : crossLinear (w₁ 0 x) (w₂ 0 x) =
      deriv (fun y ↦ w₁ 0 y) x - deriv (fun s ↦ w₂ s x) 0)
    (hplane_t : ∀ s : ℝ, 0 ≤ s → ∃ a b : ℝ, w₂ s x = a • v0 x + b • u0 x)
    (hvn : ⟪v0 x, n0 x⟫ = 0) (hun : ⟪u0 x, n0 x⟫ = 0) (hu'n : ⟪u0' x, n0 x⟫ ≠ 0) :
    w₂ 0 x = 0 ∧ w₁ 0 x = w := by
  have hw₂_zero_all : ∀ y : ℝ, w₂ 0 y = 0 := fun y ↦ crossLinear_inj fun z ↦ by
    have hconst : (fun _ : ℝ ↦ z) = fun r ↦ R 0 r z := funext fun r ↦ by simp [hR0 r]
    have hd := (hRx0 y z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ congrFun hconst r)
    rw [hR0 y] at hd; have h0 := (hd.unique (hasDerivAt_const y z)).symm; dsimp at h0
    have hz0 : crossLinear (0 : ℝ³) z = 0 := by rw [crossLinear_eq_cross3, cross3_zero_left]
    exact h0.symm.trans hz0.symm
  refine ⟨hw₂_zero_all x, ?_⟩
  have hw₁_col : ∀ y : ℝ, ∃ c : ℝ, w₁ 0 y - w = c • u0 y := fun y ↦ by
    obtain ⟨a, b, c, hd₂, hd₁⟩ := cartan_plane_decomposition (hne y) (hvel0 y)
    rw [hw₂_zero_all y] at hd₂
    have hb : b = 0 := by
      have hc := congrArg (fun z ↦ crossLinear z (v0 y)) hd₂.symm
      rw [crossLinear_eq_cross3, crossLinear_eq_cross3, cross3_zero_left, cross3_add_left,
        cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, zero_add, cross3_anticomm,
        smul_neg, ← neg_smul, ← crossLinear_eq_cross3,
        ← zero_smul ℝ (crossLinear (v0 y) (u0 y))] at hc
      exact neg_eq_zero.mp (smul_left_injective ℝ (hne y) hc)
    exact ⟨c, by rw [hd₁, hb, neg_zero, zero_smul, zero_add]⟩
  have hu0_ne : ∀ y : ℝ, u0 y ≠ 0 := fun y h0 ↦
    hne y (by rw [h0, crossLinear_eq_cross3, cross3_zero_right])
  let cfn : ℝ → ℝ := fun y ↦ ⟪w₁ 0 y - w, u0 y⟫ / ⟪u0 y, u0 y⟫
  have hw₁_eq : ∀ y : ℝ, w₁ 0 y = w + cfn y • u0 y := fun y ↦ by
    obtain ⟨c, hc⟩ := hw₁_col y
    have hcfn : cfn y = c := by
      simp only [cfn, hc, real_inner_smul_left]
      exact mul_div_cancel_right₀ c (inner_self_ne_zero.mpr (hu0_ne y))
    rw [hcfn, ← hc, add_sub_cancel]
  have hcfn_diff : DifferentiableAt ℝ cfn x :=
    ((hw₁_diff.sub (differentiableAt_const w)).inner ℝ hu0_deriv.differentiableAt).div
      (hu0_deriv.differentiableAt.inner ℝ hu0_deriv.differentiableAt)
      (inner_self_ne_zero.mpr (hu0_ne x))
  have hw₁_deriv : deriv (fun y ↦ w₁ 0 y) x = deriv cfn x • u0 x + cfn x • u0' x := by
    have hd := (hasDerivAt_const x w).add (hcfn_diff.hasDerivAt.smul hu0_deriv)
    rw [show (fun y ↦ w₁ 0 y) = (fun _ ↦ w) + cfn • u0 from funext hw₁_eq, hd.deriv]; abel
  have hw₂_deriv_orth : ⟪deriv (fun s ↦ w₂ s x) 0, n0 x⟫ = 0 := by
    have h0_ev : (fun s ↦ ⟪w₂ s x, n0 x⟫) =ᶠ[𝓝[≥] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      obtain ⟨a, b, hab⟩ := hplane_t s hs
      rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, hun, mul_zero,
        mul_zero, add_zero]
    simpa using ContinuousLinearMap.toSpanSingleton_inj.mp ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq
      (hw₂_diff.hasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (n0 x))).hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq h0_ev
        (by simp [hw₂_zero_all x])))
  rw [hw₂_zero_all x, map_zero] at hmaurer0
  have hinner : ⟪deriv (fun y ↦ w₁ 0 y) x, n0 x⟫ = 0 := by
    rw [sub_eq_zero.mp hmaurer0.symm, hw₂_deriv_orth]
  rw [hw₁_deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left, hun, mul_zero,
    zero_add] at hinner
  simpa [(mul_eq_zero.mp hinner).resolve_right hu'n] using hw₁_eq x

end CartanCompatibility

/-! ### 4. Exact solution & Remark 1 (`\ref{remark1}`, line 848 & 928–930) -/

section Remark1

private lemma shell_eq_lieShellSurface_of_w1_const {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ)
    {lam T x : ℝ} (hlam : 0 < lam) (w : ℝ³) (y0 : ℝ → ℝ³)
    {R : ℝ → ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)} {w₁ : ℝ → ℝ → ℝ³}
    (hR0 : R 0 x = LinearIsometryEquiv.refl ℝ ℝ³)
    (hRt : ∀ (s : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R r x z) (R s x (crossLinear (w₁ s x) z)) s)
    (hw₁_eq : ∀ s ∈ Icc 0 T, w₁ s x = w) (hσ0 : σ (toLp 2 ![0, x]) = y0 x)
    (hσ_vel : ∀ s ∈ Icc 0 T,
      paramTangent σ (toLp 2 ![s, x]) 0 = (lam ^ s) • R s x (growthAct lam w (y0 x))) :
    ∀ t ∈ Icc 0 T,
      (∀ z : ℝ³, R t x z = rotAct w t z) ∧
      σ (toLp 2 ![t, x]) = lieShellSurface lam w y0 (toLp 2 ![t, x]) := by
  have hR_eq : ∀ t ∈ Icc 0 T, ∀ z : ℝ³, R t x z = rotAct w t z := fun t ht z ↦ by
    let ζ₀ : ℝ³ := rotAct w t z
    have hg_d : ∀ s ∈ Icc 0 T, HasDerivAt (fun r ↦ R r x (rotAct w (-r) ζ₀) - ζ₀) 0 s :=
      fun s hs ↦ by
        have hrot : HasDerivAt (fun r ↦ rotAct w (-r) ζ₀)
            (-crossLinear w (rotAct w (-s) ζ₀)) s := by
          simpa [Function.comp_def] using (hasDerivAt_rotAct w ζ₀ (-s)).scomp s (hasDerivAt_neg s)
        have hd := (hasDerivAt_isom_apply (fun ζ ↦ hw₁_eq s hs ▸ hRt s ζ) hrot).sub
          (hasDerivAt_const s ζ₀)
        rwa [add_neg_cancel, map_zero, sub_zero] at hd
    have hgt := sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
      (fun s hs ↦ (hg_d s hs).differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [hR0])
      (fun s _ ↦ by simp) t ht)
    have hcancel : rotAct w (-t) ζ₀ = z := by
      simp only [ζ₀, ← rotAct_add, neg_add_cancel, rotAct_zero]
    rwa [hcancel] at hgt
  let ψ : ℝ → ℝ³ := fun s ↦ σ (toLp 2 ![s, x]) - lieShellSurface lam w y0 (toLp 2 ![s, x])
  have hψ_d : ∀ s ∈ Icc 0 T, HasDerivAt ψ 0 s := fun s hs ↦ by
    have hσ_s : HasDerivAt (fun r ↦ σ (toLp 2 ![r, x])) (paramTangent σ (toLp 2 ![s, x]) 0) s := by
      simpa only [Function.comp_def, paramTangent_def] using
        ((hσ.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_slice0 s x))
    refine (hσ_s.sub (hasDerivAt_lieShellSurface_fst hlam w y0 s x)).congr_deriv ?_
    rw [hσ_vel s hs, hR_eq s hs, lieShellSurface_apply, conformalGrowthAct_def, growthAct_def,
      growthAct_def]
    simp only [map_add, map_smul, rotAct_crossLinear_comm, smul_add, smul_smul,
      mul_comm (lam ^ s) (Real.log lam)]
    abel
  have hψ_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
    (fun s hs ↦ (hψ_d s hs).differentiableAt.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ_d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [ψ, hσ0])
    (fun s _ ↦ by simp)
  exact fun t ht ↦ ⟨hR_eq t ht, sub_eq_zero.mp (hψ_zero t ht)⟩

/-- **Remark 1 (`\ref{remark1}`)**: `(w₁, w₂) = (w, 0)` solves the Cartan system. -/
theorem remark1_compatibility_satisfied (w : ℝ³) (v0 u0 : ℝ → ℝ³) :
    (∀ t x : ℝ, crossLinear ((fun _ _ ↦ (0 : ℝ³)) t x) (v0 x) =
      crossLinear ((fun _ _ ↦ w) t x - w) (u0 x)) ∧
    (∀ t x : ℝ, crossLinear ((fun _ _ ↦ w) t x) ((fun _ _ ↦ (0 : ℝ³)) t x) =
      deriv (fun y ↦ (fun _ _ ↦ w) t y) x - deriv (fun s ↦ (fun _ _ ↦ (0 : ℝ³)) s x) t) ∧
    (∀ x : ℝ, (fun _ _ ↦ w) 0 x = w ∧ (fun _ _ ↦ (0 : ℝ³)) 0 x = 0) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- **Integration to conformal Lie group shell (`\ref{remark1}`, eqs. 52–54)**. -/
theorem shell_eq_lieShellSurface_of_w2_eq_zero {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ)
    {lam T x : ℝ} (hlam : 0 < lam) (w : ℝ³) (y0 : ℝ → ℝ³)
    {R : ℝ → ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)} {w₁ w₂ : ℝ → ℝ → ℝ³}
    (hR0 : R 0 x = LinearIsometryEquiv.refl ℝ ℝ³)
    (hRt : ∀ (s : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R r x z) (R s x (crossLinear (w₁ s x) z)) s)
    (hw₁_eq : ∀ s ∈ Icc 0 T, w₁ s x = w) (hw₂_zero : ∀ s ∈ Icc 0 T, w₂ s x = 0)
    (hσ0 : σ (toLp 2 ![0, x]) = y0 x)
    (hσ_vel : ∀ s ∈ Icc 0 T,
      paramTangent σ (toLp 2 ![s, x]) 0 = (lam ^ s) • R s x (growthAct lam w (y0 x))) :
    ∀ t ∈ Icc 0 T, w₁ t x = w ∧ w₂ t x = 0 ∧ (∀ z : ℝ³, R t x z = rotAct w t z) ∧
      σ (toLp 2 ![t, x]) = lieShellSurface lam w y0 (toLp 2 ![t, x]) :=
  fun t ht ↦
    let hr := shell_eq_lieShellSurface_of_w1_const hσ hlam w y0 hR0 hRt hw₁_eq hσ0 hσ_vel t ht
    ⟨hw₁_eq t ht, hw₂_zero t ht, hr.1, hr.2⟩

end Remark1

/-! ### 5. Gronwall energy uniqueness (`\ref{energy}`–`\ref{energy_derivative}`) & Theorem 1 -/

section EnergyGronwall

/-- Cartan perturbation energy functional (`\ref{energy}`, eq. 39). -/
def cartanEnergy (dw₁ w₂ : ℝ → ℝ → ℝ³) (L₁ L₂ t : ℝ) : ℝ :=
  ∫ x in L₁..L₂, (‖dw₁ t x‖ ^ 2 + ‖w₂ t x‖ ^ 2)

theorem cartanEnergy_def (dw₁ w₂ : ℝ → ℝ → ℝ³) (L₁ L₂ t : ℝ) :
    cartanEnergy dw₁ w₂ L₁ L₂ t = ∫ x in L₁..L₂, (‖dw₁ t x‖ ^ 2 + ‖w₂ t x‖ ^ 2) := by rfl

private lemma hasDerivAt_cartanEnergy {dw₁ w₂ : ℝ → ℝ → ℝ³}
    (hdw₁_c1 : ContDiff ℝ 1 (Function.uncurry dw₁))
    (hw₂_c1 : ContDiff ℝ 1 (Function.uncurry w₂)) (L₁ L₂ t : ℝ) :
    HasDerivAt (cartanEnergy dw₁ w₂ L₁ L₂) (∫ x in L₁..L₂,
      (2 * ⟪dw₁ t x, deriv (fun s ↦ dw₁ s x) t⟫ + 2 * ⟪w₂ t x, deriv (fun s ↦ w₂ s x) t⟫)) t := by
  let F : ℝ → ℝ → ℝ := fun s x ↦ ‖dw₁ s x‖ ^ 2 + ‖w₂ s x‖ ^ 2
  have hF_c1 : ContDiff ℝ 1 (Function.uncurry F) :=
    (show Function.uncurry F =
      fun q : ℝ × ℝ ↦ ⟪dw₁ q.1 q.2, dw₁ q.1 q.2⟫ + ⟪w₂ q.1 q.2, w₂ q.1 q.2⟫ from
      funext fun q ↦ by
        change ‖dw₁ q.1 q.2‖ ^ 2 + ‖w₂ q.1 q.2‖ ^ 2 = _
        simp only [real_inner_self_eq_norm_sq]) ▸
      (hdw₁_c1.inner ℝ hdw₁_c1).add (hw₂_c1.inner ℝ hw₂_c1)
  refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := t)
    (u := univ) (a := L₁) (b := L₂) univ_mem hF_c1.contDiffOn).hasDerivAt.congr_deriv ?_
  have hcont_fd : Continuous (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) := by
    have heq : ∀ x : ℝ, fderiv ℝ (fun s ↦ F s x) t =
        (fderiv ℝ (Function.uncurry F) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := fun x ↦ by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ Function.uncurry F q)
          (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
        (hF_c1.differentiable one_ne_zero (t, x)).hasFDerivAt
      have h2 : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
      exact (h1.comp t h2).fderiv
    simp_rw [heq]; exact ((hF_c1.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont_fd.intervalIntegrable L₁ L₂) 1]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  change deriv (fun s ↦ F s x) t = _
  have hd1_s : HasDerivAt (fun s ↦ dw₁ s x) (deriv (fun s ↦ dw₁ s x) t) t :=
    (diff_slice_fst hdw₁_c1 x t).hasDerivAt
  have hd2_s : HasDerivAt (fun s ↦ w₂ s x) (deriv (fun s ↦ w₂ s x) t) t :=
    (diff_slice_fst hw₂_c1 x t).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ ‖dw₁ s x‖ ^ 2)
      (2 * ⟪dw₁ t x, deriv (fun s ↦ dw₁ s x) t⟫) t := by
    simpa [real_inner_self_eq_norm_sq, real_inner_comm, two_mul] using hd1_s.inner ℝ hd1_s
  have h2 : HasDerivAt (fun s ↦ ‖w₂ s x‖ ^ 2)
      (2 * ⟪w₂ t x, deriv (fun s ↦ w₂ s x) t⟫) t := by
    simpa [real_inner_self_eq_norm_sq, real_inner_comm, two_mul] using hd2_s.inner ℝ hd2_s
  exact (h1.add h2).deriv

private lemma boundary_integral_zero {L₁ L₂ t : ℝ} (hL : L₁ < L₂) {z : ℝ → ℝ → ℝ³}
    (hz_c1 : ContDiff ℝ 1 (Function.uncurry z)) {M : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM_c1 : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M q.1 q.2 i j))
    (hM_symm : ∀ x ∈ Icc L₁ L₂, (M t x).IsSymm) (hz_per : z t L₁ = z t L₂)
    (hM_per : M t L₁ = M t L₂) :
    ∫ x in L₁..L₂, (2 * ⟪z t x, mulMat (M t x) (deriv (fun y ↦ z t y) x)⟫ +
      ⟪z t x, mulMat (Matrix.of fun i j ↦ deriv (fun y ↦ M t y i j) x) (z t x)⟫) = 0 := by
  let Mx : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ Matrix.of fun i j ↦ deriv (fun y ↦ M t y i j) x
  let dG : ℝ → ℝ := fun x ↦
    2 * ⟪z t x, mulMat (M t x) (deriv (fun y ↦ z t y) x)⟫ + ⟪z t x, mulMat (Mx x) (z t x)⟫
  let G : ℝ → ℝ := fun x ↦ ⟪z t x, mulMat (M t x) (z t x)⟫
  have hzc : Continuous (fun x ↦ z t x) := cont_slice_snd hz_c1 t
  have hzx : Continuous (fun x ↦ deriv (fun y ↦ z t y) x) :=
    (continuous_deriv_snd hz_c1).comp (continuous_const.prodMk continuous_id)
  have hdG : Continuous dG :=
    (continuous_const.mul (hzc.inner (continuous_mulMat
      (fun i j ↦ cont_slice_snd (hM_c1 i j) t) hzx))).add (hzc.inner (continuous_mulMat
      (fun i j ↦ (continuous_deriv_snd (hM_c1 i j)).comp (continuous_const.prodMk continuous_id))
      hzc))
  have hG_d : ∀ x ∈ [[L₁, L₂]], HasDerivAt G (dG x) x := fun x hx ↦ by
    have hzd : HasDerivAt (fun y ↦ z t y) (deriv (fun y ↦ z t y) x) x :=
      (diff_slice_snd hz_c1 t x).hasDerivAt
    have hMd : ∀ i j, HasDerivAt (fun y ↦ M t y i j) (Mx x i j) x := fun i j ↦
      (diff_slice_snd (hM_c1 i j) t x).hasDerivAt
    refine (hzd.inner ℝ (hasDerivAt_mulMat_entries hMd hzd)).congr_deriv ?_
    dsimp [dG]; rw [inner_add_right, inner_mulMat_symm (hM_symm x (uIcc_of_le hL.le ▸ hx))
      (deriv (fun y ↦ z t y) x) (z t x), real_inner_comm (mulMat (M t x) _) (z t x)]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d (hdG.intervalIntegrable L₁ L₂)]
  simp [G, hz_per, hM_per]

private lemma two_mul_neg_inner_cross_le (u b v : ℝ³) {M : Matrix (Fin 3) (Fin 3) ℝ} {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hb : ‖b‖ ≤ C)
    (hM : (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) ≤ K) :
    -2 * ⟪u, mulMat M (crossLinear b v)⟫ ≤ K * C * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have ha : |⟪u, mulMat M (crossLinear b v)⟫| ≤ K * C * (‖u‖ * ‖v‖) := by
    calc |⟪u, mulMat M (crossLinear b v)⟫| ≤ K * (‖u‖ * ‖crossLinear b v‖) :=
          abs_inner_mulMat_le _ _ hM
      _ ≤ K * (‖u‖ * (C * ‖v‖)) := by gcongr; exact (norm_crossLinear_le _ _).trans (by gcongr)
      _ = K * C * (‖u‖ * ‖v‖) := by ring
  have ham : 2 * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  linarith [neg_le_abs ⟪u, mulMat M (crossLinear b v)⟫,
    mul_le_mul_of_nonneg_left ham (mul_nonneg hK hC)]

private lemma pointwise_energy_bound {w dw₁ w₂ dw₁_t dw₁_x dw₂_x : ℝ³} {hw₂_t_inner : ℝ}
    {M₁ M₁x M₂ M₂x M₃ M₄ : Matrix (Fin 3) (Fin 3) ℝ} {C1 KM1 KM1x KM2x KM3 KM4 : ℝ}
    (hC1 : 0 ≤ C1) (hKM1 : 0 ≤ KM1) (hb_dw1 : ‖dw₁‖ ≤ C1)
    (hb_M1 : (∑ i : Fin 3, ∑ j : Fin 3, |M₁ i j|) ≤ KM1)
    (hb_M1x : (∑ i : Fin 3, ∑ j : Fin 3, |M₁x i j|) ≤ KM1x)
    (hb_M2x : (∑ i : Fin 3, ∑ j : Fin 3, |M₂x i j|) ≤ KM2x)
    (hb_M3 : (∑ i : Fin 3, ∑ j : Fin 3, |M₃ i j|) ≤ KM3)
    (hb_M4 : (∑ i : Fin 3, ∑ j : Fin 3, |M₄ i j|) ≤ KM4)
    (hdw₁_t_eq : dw₁_t = mulMat M₁ dw₁_x - mulMat M₁ (crossLinear dw₁ w₂) -
      mulMat M₁ (crossLinear w w₂))
    (hw₂_t_eq : hw₂_t_inner = ⟪w₂, dw₁_x⟫)
    (hdw₁_x_eq : dw₁_x = mulMat M₂ dw₂_x + mulMat M₃ w₂ + mulMat M₄ dw₁) :
    (2 * ⟪dw₁, dw₁_t⟫ + 2 * hw₂_t_inner) -
        ((2 * ⟪dw₁, mulMat M₁ dw₁_x⟫ + ⟪dw₁, mulMat M₁x dw₁⟫) +
          (2 * ⟪w₂, mulMat M₂ dw₂_x⟫ + ⟪w₂, mulMat M₂x w₂⟫)) ≤
      (KM1x + KM1 * C1 + KM1 * ‖w‖ + KM2x + 2 * KM3 + KM4) * (‖dw₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
  have hid : (2 * ⟪dw₁, dw₁_t⟫ + 2 * hw₂_t_inner) -
      ((2 * ⟪dw₁, mulMat M₁ dw₁_x⟫ + ⟪dw₁, mulMat M₁x dw₁⟫) +
        (2 * ⟪w₂, mulMat M₂ dw₂_x⟫ + ⟪w₂, mulMat M₂x w₂⟫)) =
      -⟪dw₁, mulMat M₁x dw₁⟫ - 2 * ⟪dw₁, mulMat M₁ (crossLinear dw₁ w₂)⟫ -
        2 * ⟪dw₁, mulMat M₁ (crossLinear w w₂)⟫ -
        ⟪w₂, mulMat M₂x w₂⟫ + 2 * ⟪w₂, mulMat M₃ w₂⟫ + 2 * ⟪w₂, mulMat M₄ dw₁⟫ := by
    rw [hdw₁_t_eq, hw₂_t_eq, hdw₁_x_eq, inner_sub_right, inner_sub_right, inner_add_right,
      inner_add_right]; ring
  rw [hid]
  have h1 : -⟪dw₁, mulMat M₁x dw₁⟫ ≤ KM1x * (‖dw₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
    have hnn : 0 ≤ KM1x :=
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans hb_M1x
    exact ((neg_le_abs _).trans (abs_inner_mulMat_le dw₁ dw₁ hb_M1x)).trans
      (by rw [← sq]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hnn)
  have h4 : -⟪w₂, mulMat M₂x w₂⟫ ≤ KM2x * (‖dw₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
    have hnn : 0 ≤ KM2x :=
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans hb_M2x
    exact ((neg_le_abs _).trans (abs_inner_mulMat_le w₂ w₂ hb_M2x)).trans
      (by rw [← sq]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hnn)
  have h2 := two_mul_neg_inner_cross_le dw₁ dw₁ w₂ hKM1 hC1 hb_dw1 hb_M1
  have h3 := two_mul_neg_inner_cross_le dw₁ w w₂ hKM1 (norm_nonneg w) le_rfl hb_M1
  have h5 := two_mul_inner_mulMat_le w₂ w₂ hb_M3
  have h6 := two_mul_inner_mulMat_le w₂ dw₁ hb_M4
  have hKM3 : 0 ≤ KM3 :=
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans hb_M3
  nlinarith [sq_nonneg ‖dw₁‖, sq_nonneg ‖w₂‖, mul_nonneg hKM3 (sq_nonneg ‖dw₁‖)]

/-- **Gronwall uniqueness for the Cartan PDE system (`\ref{energy}`–`\ref{energy_derivative}`,
eqs. 39–54)**: on a closed aperture curve $x \in [L_1, L_2]$ with periodic boundary conditions and
zero initial data at $t = 0$, $E(t) = 0$ and $\Delta\mathbf{w}_1 = \mathbf{w}_2 = \mathbf{0}$. -/
theorem energy_gronwall_uniqueness {L₁ L₂ T : ℝ} (hL : L₁ < L₂) (_hT : 0 ≤ T) (w : ℝ³)
    {dw₁ w₂ : ℝ → ℝ → ℝ³} {M₁ M₂ M₃ M₄ : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hdw₁_c1 : ContDiff ℝ 1 (Function.uncurry dw₁)) (hw₂_c1 : ContDiff ℝ 1 (Function.uncurry w₂))
    (hM₁_c1 : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M₁ q.1 q.2 i j))
    (hM₂_c1 : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M₂ q.1 q.2 i j))
    (hM₃_cont : ∀ i j, Continuous (fun q : ℝ × ℝ ↦ M₃ q.1 q.2 i j))
    (hM₄_cont : ∀ i j, Continuous (fun q : ℝ × ℝ ↦ M₄ q.1 q.2 i j))
    (hM₁_symm : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, (M₁ t x).IsSymm)
    (hM₂_symm : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, (M₂ t x).IsSymm)
    (hdw₁_per : ∀ t ∈ Icc 0 T, dw₁ t L₁ = dw₁ t L₂) (hw₂_per : ∀ t ∈ Icc 0 T, w₂ t L₁ = w₂ t L₂)
    (hM₁_per : ∀ t ∈ Icc 0 T, M₁ t L₁ = M₁ t L₂) (hM₂_per : ∀ t ∈ Icc 0 T, M₂ t L₁ = M₂ t L₂)
    (hdw₁_zero : ∀ x ∈ Icc L₁ L₂, dw₁ 0 x = 0) (hw₂_zero : ∀ x ∈ Icc L₁ L₂, w₂ 0 x = 0)
    (hw₂_evol : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂,
      deriv (fun s ↦ w₂ s x) t = deriv (fun y ↦ dw₁ t y) x - crossLinear (dw₁ t x + w) (w₂ t x))
    (hdw₁_evol : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, ofLp (deriv (fun s ↦ dw₁ s x) t) =
      M₁ t x *ᵥ ofLp (deriv (fun y ↦ dw₁ t y) x - crossLinear (dw₁ t x + w) (w₂ t x)))
    (hdw₁_x : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, ofLp (deriv (fun y ↦ dw₁ t y) x) =
      M₂ t x *ᵥ ofLp (deriv (fun y ↦ w₂ t y) x) + M₃ t x *ᵥ ofLp (w₂ t x) +
        M₄ t x *ᵥ ofLp (dw₁ t x)) :
    ∀ t ∈ Icc 0 T, cartanEnergy dw₁ w₂ L₁ L₂ t = 0 ∧ ∀ x ∈ Icc L₁ L₂, dw₁ t x = 0 ∧ w₂ t x = 0 := by
  let Krect : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc L₁ L₂
  have hK : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  let M₁x : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t x ↦ Matrix.of fun i j ↦ deriv (fun y ↦ M₁ t y i j) x
  let M₂x : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t x ↦ Matrix.of fun i j ↦ deriv (fun y ↦ M₂ t y i j) x
  let matSum : (ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) → ℝ × ℝ → ℝ :=
    fun M q ↦ ∑ i : Fin 3, ∑ j : Fin 3, |M q i j|
  have hmatSum : ∀ M : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, Continuous (fun q ↦ M q i j)) → Continuous (matSum M) := fun M hM ↦ by
    have hfn : matSum M = fun q ↦ |M q 0 0| + |M q 0 1| + |M q 0 2| +
        (|M q 1 0| + |M q 1 1| + |M q 1 2| + (|M q 2 0| + |M q 2 1| + |M q 2 2|)) := by
      ext q; simp only [matSum, Fin.sum_univ_three]; ring
    exact hfn ▸ (((hM 0 0).abs.add (hM 0 1).abs).add (hM 0 2).abs).add
      ((((hM 1 0).abs.add (hM 1 1).abs).add (hM 1 2).abs).add
        (((hM 2 0).abs.add (hM 2 1).abs).add (hM 2 2).abs))
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hdw₁_c1.continuous).continuousOn
  obtain ⟨BM₁, hBM₁⟩ := hK.exists_bound_of_continuousOn
    (hmatSum (fun q ↦ M₁ q.1 q.2) fun i j ↦ (hM₁_c1 i j).continuous).continuousOn
  obtain ⟨BM₁x, hBM₁x⟩ := hK.exists_bound_of_continuousOn
    (hmatSum (fun q ↦ M₁x q.1 q.2) fun i j ↦ continuous_deriv_snd (hM₁_c1 i j)).continuousOn
  obtain ⟨BM₂x, hBM₂x⟩ := hK.exists_bound_of_continuousOn
    (hmatSum (fun q ↦ M₂x q.1 q.2) fun i j ↦ continuous_deriv_snd (hM₂_c1 i j)).continuousOn
  obtain ⟨BM₃, hBM₃⟩ := hK.exists_bound_of_continuousOn
    (hmatSum (fun q ↦ M₃ q.1 q.2) hM₃_cont).continuousOn
  obtain ⟨BM₄, hBM₄⟩ := hK.exists_bound_of_continuousOn
    (hmatSum (fun q ↦ M₄ q.1 q.2) hM₄_cont).continuousOn
  let C1 := max B₁ 0; let KM1 := max BM₁ 0; let KM1x := max BM₁x 0
  let KM2x := max BM₂x 0; let KM3 := max BM₃ 0; let KM4 := max BM₄ 0
  let C := KM1x + KM1 * C1 + KM1 * ‖w‖ + KM2x + 2 * KM3 + KM4
  have hE_deriv := hasDerivAt_cartanEnergy hdw₁_c1 hw₂_c1 L₁ L₂
  have hF_cont : ∀ t : ℝ, Continuous (fun x ↦ ‖dw₁ t x‖ ^ 2 + ‖w₂ t x‖ ^ 2) := fun t ↦
    ((cont_slice_snd hdw₁_c1 t).norm.pow 2).add ((cont_slice_snd hw₂_c1 t).norm.pow 2)
  have hgronwall_ineq : ∀ t ∈ Icc 0 T,
      deriv (cartanEnergy dw₁ w₂ L₁ L₂) t ≤ C * cartanEnergy dw₁ w₂ L₁ L₂ t := by
    intro t ht; rw [(hE_deriv t).deriv]
    let dG₁ : ℝ → ℝ := fun x ↦ 2 * ⟪dw₁ t x, mulMat (M₁ t x) (deriv (fun y ↦ dw₁ t y) x)⟫ +
      ⟪dw₁ t x, mulMat (M₁x t x) (dw₁ t x)⟫
    let dG₂ : ℝ → ℝ := fun x ↦ 2 * ⟪w₂ t x, mulMat (M₂ t x) (deriv (fun y ↦ w₂ t y) x)⟫ +
      ⟪w₂ t x, mulMat (M₂x t x) (w₂ t x)⟫
    have hdw_c := cont_slice_snd hdw₁_c1 t; have hw_c := cont_slice_snd hw₂_c1 t
    have hdG₁_c : Continuous dG₁ := (continuous_const.mul (hdw_c.inner (continuous_mulMat
      (fun i j ↦ cont_slice_snd (hM₁_c1 i j) t)
      ((continuous_deriv_snd hdw₁_c1).comp (continuous_const.prodMk continuous_id))))).add
      (hdw_c.inner (continuous_mulMat (fun i j ↦ (continuous_deriv_snd (hM₁_c1 i j)).comp
        (continuous_const.prodMk continuous_id)) hdw_c))
    have hdG₂_c : Continuous dG₂ := (continuous_const.mul (hw_c.inner (continuous_mulMat
      (fun i j ↦ cont_slice_snd (hM₂_c1 i j) t)
      ((continuous_deriv_snd hw₂_c1).comp (continuous_const.prodMk continuous_id))))).add
      (hw_c.inner (continuous_mulMat (fun i j ↦ (continuous_deriv_snd (hM₂_c1 i j)).comp
        (continuous_const.prodMk continuous_id)) hw_c))
    let I : ℝ → ℝ := fun x ↦
      2 * ⟪dw₁ t x, deriv (fun s ↦ dw₁ s x) t⟫ + 2 * ⟪w₂ t x, deriv (fun s ↦ w₂ s x) t⟫
    have hI_c : Continuous I := (continuous_const.mul (hdw_c.inner
      ((continuous_deriv_fst hdw₁_c1).comp (continuous_const.prodMk continuous_id)))).add
      (continuous_const.mul (hw_c.inner
        ((continuous_deriv_fst hw₂_c1).comp (continuous_const.prodMk continuous_id))))
    have hptwise : ∀ x ∈ Icc L₁ L₂,
        I x - (dG₁ x + dG₂ x) ≤ C * (‖dw₁ t x‖ ^ 2 + ‖w₂ t x‖ ^ 2) := fun x hx ↦ by
      have hdw₁_t_eq : deriv (fun s ↦ dw₁ s x) t = mulMat (M₁ t x) (deriv (fun y ↦ dw₁ t y) x) -
          mulMat (M₁ t x) (crossLinear (dw₁ t x) (w₂ t x)) -
          mulMat (M₁ t x) (crossLinear w (w₂ t x)) := by
        have hcl : crossLinear (dw₁ t x + w) (w₂ t x) =
            crossLinear (dw₁ t x) (w₂ t x) + crossLinear w (w₂ t x) := by
          rw [crossLinear_eq_cross3, crossLinear_eq_cross3, crossLinear_eq_cross3, cross3_add_left]
        ext i; have hi := congrFun (hdw₁_evol t ht x hx) i
        rw [hcl, ofLp_sub, ofLp_add, Matrix.mulVec_sub, Matrix.mulVec_add] at hi
        simpa [mulMat, sub_sub] using hi
      have hw₂_t_inner : ⟪w₂ t x, deriv (fun s ↦ w₂ s x) t⟫ =
          ⟪w₂ t x, deriv (fun y ↦ dw₁ t y) x⟫ := by
        rw [hw₂_evol t ht x hx, inner_sub_right,
          show ⟪w₂ t x, crossLinear (dw₁ t x + w) (w₂ t x)⟫ = 0 by
            rw [real_inner_comm]; exact inner_crossLinear_left _ _, sub_zero]
      have hdw₁_x_eq : deriv (fun y ↦ dw₁ t y) x = mulMat (M₂ t x) (deriv (fun y ↦ w₂ t y) x) +
          mulMat (M₃ t x) (w₂ t x) + mulMat (M₄ t x) (dw₁ t x) := by
        ext i; simpa [mulMat] using congrFun (hdw₁_x t ht x hx) i
      exact pointwise_energy_bound (le_max_right _ _) (le_max_right _ _)
        ((le_abs_self _).trans ((hB₁ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)))
        ((le_abs_self _).trans ((hBM₁ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)))
        ((le_abs_self _).trans ((hBM₁x (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)))
        ((le_abs_self _).trans ((hBM₂x (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)))
        ((le_abs_self _).trans ((hBM₃ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)))
        ((le_abs_self _).trans ((hBM₄ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)))
        hdw₁_t_eq hw₂_t_inner hdw₁_x_eq
    have hint_diff : ∫ x in L₁..L₂, (I x - (dG₁ x + dG₂ x)) = ∫ x in L₁..L₂, I x := by
      have hid : (fun x ↦ I x - (dG₁ x + dG₂ x)) = I - (dG₁ + dG₂) := rfl
      rw [hid, Pi.sub_def, intervalIntegral.integral_sub (hI_c.intervalIntegrable L₁ L₂)
        ((hdG₁_c.add hdG₂_c).intervalIntegrable L₁ L₂), Pi.add_def,
        intervalIntegral.integral_add (hdG₁_c.intervalIntegrable L₁ L₂)
          (hdG₂_c.intervalIntegrable L₁ L₂),
        boundary_integral_zero hL hdw₁_c1 hM₁_c1 (hM₁_symm t ht) (hdw₁_per t ht) (hM₁_per t ht),
        boundary_integral_zero hL hw₂_c1 hM₂_c1 (hM₂_symm t ht) (hw₂_per t ht) (hM₂_per t ht),
        add_zero, sub_zero]
    calc ∫ x in L₁..L₂, I x = ∫ x in L₁..L₂, (I x - (dG₁ x + dG₂ x)) := hint_diff.symm
      _ ≤ ∫ x in L₁..L₂, C * (‖dw₁ t x‖ ^ 2 + ‖w₂ t x‖ ^ 2) :=
          intervalIntegral.integral_mono_on hL.le
            ((hI_c.sub (hdG₁_c.add hdG₂_c)).intervalIntegrable L₁ L₂)
            ((continuous_const.mul (hF_cont t)).intervalIntegrable L₁ L₂) hptwise
      _ = C * cartanEnergy dw₁ w₂ L₁ L₂ t := by
          rw [intervalIntegral.integral_const_mul, cartanEnergy_def]
  have hE0 : cartanEnergy dw₁ w₂ L₁ L₂ 0 = 0 := by
    rw [cartanEnergy_def]
    exact intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hL.le] at hx
      simp [hdw₁_zero x (Ioc_subset_Icc_self hx), hw₂_zero x (Ioc_subset_Icc_self hx)])
  have hE_le : ∀ t ∈ Icc 0 T, cartanEnergy dw₁ w₂ L₁ L₂ t ≤ 0 := fun t ht ↦ by
    simpa [gronwallBound_ε0_δ0] using le_gronwallBound_of_liminf_deriv_right_le
      (f := cartanEnergy dw₁ w₂ L₁ L₂) (f' := deriv (cartanEnergy dw₁ w₂ L₁ L₂))
      (δ := 0) (K := C) (ε := 0) (a := 0) (b := T)
      (fun t _ ↦ (hE_deriv t).differentiableAt.continuousAt.continuousWithinAt)
      (fun t _ r hr ↦ by
        have hfl := (hE_deriv t).hasDerivWithinAt.liminf_right_slope_le
          (by rwa [← (hE_deriv t).deriv])
        simp only [slope_def_field, div_eq_inv_mul] at hfl; exact hfl)
      (le_of_eq hE0) (fun t ht ↦ by simpa using hgronwall_ineq t (Ico_subset_Icc_self ht)) t ht
  intro t ht
  have hEt : cartanEnergy dw₁ w₂ L₁ L₂ t = 0 :=
    le_antisymm (hE_le t ht) (intervalIntegral.integral_nonneg hL.le fun x _ ↦ by positivity)
  refine ⟨hEt, fun x hx ↦ ?_⟩
  have hzero : ‖dw₁ t x‖ ^ 2 + ‖w₂ t x‖ ^ 2 = 0 := by
    by_contra hne
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
      continuousOn_const (hF_cont t).continuousOn (fun _ _ ↦ by positivity)
      ⟨x, hx, lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩
    simp only [intervalIntegral.integral_const, smul_zero, ← cartanEnergy_def] at hlt; linarith
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w₂ t x‖])),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖dw₁ t x‖]))⟩

/-- **Theorem 1 (Sufficiency, `\ref{theorem1}`, `\ref{app:thm}`, eqs. 25–26 & 30–54)**. -/
theorem theorem1_sufficiency {σ : ℝ² → ℝ³} (hσ : ContDiff ℝ 2 σ) {lam L₁ L₂ T : ℝ}
    (hlam : 0 < lam) (hL : L₁ < L₂) (hT : 0 ≤ T) (w : ℝ³) {y0 y0' y0'' : ℝ → ℝ³} {θ θ' : ℝ → ℝ}
    {R : ℝ → ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)} {w₁ w₂ : ℝ → ℝ → ℝ³}
    {M₁ M₂ M₃ M₄ : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hy0_deriv : ∀ x : ℝ, HasDerivAt y0 (y0' x) x) (hy0'_deriv : ∀ x : ℝ, HasDerivAt y0' (y0'' x) x)
    (hθ_deriv : ∀ x : ℝ, HasDerivAt θ (θ' x) x) (hσ0 : ∀ x : ℝ, σ (toLp 2 ![0, x]) = y0 x)
    (hreg : ∀ t x : ℝ, normalCross σ (toLp 2 ![t, x]) ≠ 0)
    (hnonumbilic : ∀ x ∈ Icc L₁ L₂, ⟪y0'' x, unitNormal σ (toLp 2 ![0, x])⟫ ≠ 0)
    (hv0 : ∀ x : ℝ, paramTangent σ (toLp 2 ![0, x]) 0 = growthAct lam w (y0 x))
    (hu0 : ∀ x : ℝ, paramTangent σ (toLp 2 ![0, x]) 1 = y0' x)
    (hangle : ∀ t x : ℝ, coordAngle σ (toLp 2 ![t, x]) = θ x)
    (huv : ∀ t x : ℝ, lateralSpeed σ (toLp 2 ![t, x]) = growthSpeed σ (toLp 2 ![t, x]))
    (hspeed : ∀ t x : ℝ, growthSpeed σ (toLp 2 ![t, x]) *
      (geodesicCurv2 σ (toLp 2 ![t, x]) - geodesicCurv1 σ (toLp 2 ![t, x]) * Real.cos (θ x)) =
      Real.log lam * Real.sin (θ x) + θ' x)
    (hR0 : ∀ x : ℝ, R 0 x = LinearIsometryEquiv.refl ℝ ℝ³)
    (hR_frame : ∀ (t x : ℝ) (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0)
      (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0), R t x = movingFrameRot σ t x hnc0 hnct)
    (hR_c2 : ∀ z : ℝ³, ContDiff ℝ 2 (fun q : ℝ² ↦ R (q 0) (q 1) z))
    (hRt : ∀ (s y : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R r y z) (R s y (crossLinear (w₁ s y) z)) s)
    (hRx : ∀ (s y : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R s r z) (R s y (crossLinear (w₂ s y) z)) y)
    (hw₁_c1 : ContDiff ℝ 1 (Function.uncurry w₁)) (hw₂_c1 : ContDiff ℝ 1 (Function.uncurry w₂))
    (hM₁_c1 : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M₁ q.1 q.2 i j))
    (hM₂_c1 : ∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M₂ q.1 q.2 i j))
    (hM₃_cont : ∀ i j, Continuous (fun q : ℝ × ℝ ↦ M₃ q.1 q.2 i j))
    (hM₄_cont : ∀ i j, Continuous (fun q : ℝ × ℝ ↦ M₄ q.1 q.2 i j))
    (hM₁_symm : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, (M₁ t x).IsSymm)
    (hM₂_symm : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, (M₂ t x).IsSymm)
    (hw₁_per : ∀ t ∈ Icc 0 T, w₁ t L₁ = w₁ t L₂) (hw₂_per : ∀ t ∈ Icc 0 T, w₂ t L₁ = w₂ t L₂)
    (hM₁_per : ∀ t ∈ Icc 0 T, M₁ t L₁ = M₁ t L₂) (hM₂_per : ∀ t ∈ Icc 0 T, M₂ t L₁ = M₂ t L₂)
    (hdw₁_evol : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, ofLp (deriv (fun s ↦ w₁ s x - w) t) =
      M₁ t x *ᵥ ofLp (deriv (fun y ↦ w₁ t y - w) x - crossLinear (w₁ t x) (w₂ t x)))
    (hdw₁_x : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, ofLp (deriv (fun y ↦ w₁ t y - w) x) =
      M₂ t x *ᵥ ofLp (deriv (fun y ↦ w₂ t y) x) + M₃ t x *ᵥ ofLp (w₂ t x) +
        M₄ t x *ᵥ ofLp (w₁ t x - w)) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂,
      w₁ t x = w ∧ w₂ t x = 0 ∧ σ (toLp 2 ![t, x]) = lieShellSurface lam w y0 (toLp 2 ![t, x]) := by
  have hspeeds : ∀ s ≥ 0, ∀ x : ℝ,
      growthSpeed σ (toLp 2 ![s, x]) = lam ^ s * growthSpeed σ (toLp 2 ![0, x]) ∧
      lateralSpeed σ (toLp 2 ![s, x]) = lam ^ s * lateralSpeed σ (toLp 2 ![0, x]) :=
    fun s hs x ↦ speeds_of_local_growth_law hσ hlam hs (hθ_deriv x) (fun r _ ↦ hreg r x)
      (fun r _ ↦ Filter.Eventually.of_forall fun y ↦ hangle r y) (fun r _ ↦ huv r x)
      (fun r _ ↦ hspeed r x) s ⟨hs, le_rfl⟩
  have hvel_repr : ∀ s ≥ 0, ∀ x : ℝ,
      paramTangent σ (toLp 2 ![s, x]) 0 = (lam ^ s) • R s x (growthAct lam w (y0 x)) ∧
      paramTangent σ (toLp 2 ![s, x]) 1 = (lam ^ s) • R s x (y0' x) := fun s hs x ↦ by
    rw [hR_frame s x (hreg 0 x) (hreg s x)]
    exact paramTangent_eq_conformal_movingFrameRot (hreg 0 x) (hreg s x)
      (by rw [hangle s x, hangle 0 x]) (hv0 x) (hu0 x) (hspeeds s hs x).1 (hspeeds s hs x).2
  have hcartan_vel_pos : ∀ {s : ℝ}, 0 < s → ∀ x : ℝ,
      crossLinear (w₂ s x) (growthAct lam w (y0 x)) = crossLinear (w₁ s x - w) (y0' x) :=
    fun {s} hs x ↦ cartan_compatibility_vel hσ hlam w (hy0_deriv x) (hRt s x) (hRx s x)
      (fun y ↦ (hvel_repr s hs.le y).1)
      (mem_nhds_iff.mpr ⟨Ioi 0, fun r (hr : 0 < r) ↦ (hvel_repr r hr.le x).2, isOpen_Ioi, hs⟩)
  have hcartan_vel : ∀ s ≥ 0, ∀ x : ℝ,
      crossLinear (w₂ s x) (growthAct lam w (y0 x)) = crossLinear (w₁ s x - w) (y0' x) :=
    fun s hs x ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · let L_v := (crossLinear (growthAct lam w (y0 x))).toContinuousLinearMap
        let L_u := (crossLinear (y0' x)).toContinuousLinearMap
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L_v (w₂ ε x) = L_u (w₁ ε x - w) := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          have hpos := hcartan_vel_pos hε x
          rw [crossLinear_anticomm (w₂ ε x), crossLinear_anticomm (w₁ ε x - w)] at hpos
          exact neg_inj.mp hpos
        have hlim := tendsto_nhds_unique_of_eventuallyEq
          ((L_v.continuous.comp (diff_slice_fst hw₂_c1 x).continuous).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds)
          ((L_u.continuous.comp ((diff_slice_fst hw₁_c1 x).continuous.sub
            continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
        rw [crossLinear_anticomm (w₂ 0 x), crossLinear_anticomm (w₁ 0 x - w)]
        exact congrArg Neg.neg hlim
      · exact hcartan_vel_pos hs_pos x
  have hmaurer : ∀ t x : ℝ,
      crossLinear (w₁ t x) (w₂ t x) = deriv (fun y ↦ w₁ t y) x - deriv (fun s ↦ w₂ s x) t :=
    fun t x ↦ cartan_compatibility_maurer hR_c2 hRt hRx
      (diff_slice_snd hw₁_c1 t x) (diff_slice_fst hw₂_c1 x t)
  have hne0 : ∀ x : ℝ, crossLinear (growthAct lam w (y0 x)) (y0' x) ≠ 0 := fun x h0 ↦ by
    apply hreg 0 x; rw [normalCross_def, hv0 x, hu0 x, ← crossLinear_apply, h0]
  have hinit : ∀ x ∈ Icc L₁ L₂, w₂ 0 x = 0 ∧ w₁ 0 x = w := fun x hx ↦
    cartan_initial_conditions (n0 := fun y ↦ unitNormal σ (toLp 2 ![0, y])) hR0 (hRx 0)
      (hy0'_deriv x) (diff_slice_snd hw₁_c1 0 x) (diff_slice_fst hw₂_c1 x 0)
      hne0 (hcartan_vel 0 le_rfl) (hmaurer 0 x)
      (fun s hs ↦ by
        obtain ⟨a, b, _, hab, _⟩ := cartan_plane_decomposition (hne0 x) (hcartan_vel s hs x)
        exact ⟨a, b, hab⟩)
      (by rw [← hv0 x]; exact inner_paramTangent_unitNormal σ _ 0)
      (by rw [← hu0 x]; exact inner_paramTangent_unitNormal σ _ 1) (hnonumbilic x hx)
  let dw₁ : ℝ → ℝ → ℝ³ := fun t x ↦ w₁ t x - w
  have huniq := energy_gronwall_uniqueness hL hT w (dw₁ := dw₁) (w₂ := w₂)
    (show ContDiff ℝ 1 (Function.uncurry dw₁) from hw₁_c1.sub contDiff_const) hw₂_c1 hM₁_c1
    hM₂_c1 hM₃_cont hM₄_cont hM₁_symm hM₂_symm (fun t ht ↦ by simp [dw₁, hw₁_per t ht]) hw₂_per
    hM₁_per hM₂_per (fun x hx ↦ sub_eq_zero.mpr (hinit x hx).2) (fun x hx ↦ (hinit x hx).1)
    (fun t ht x _ ↦ by
      rw [deriv_sub_const (f := fun y ↦ w₁ t y) w,
        show dw₁ t x + w = w₁ t x from sub_add_cancel _ _]
      exact (sub_eq_of_eq_add (by rw [hmaurer t x]; abel)).symm)
    (fun t ht x hx ↦ by simpa only [dw₁, sub_add_cancel] using hdw₁_evol t ht x hx) hdw₁_x
  intro t ht x hx
  have hw₁_eq_all : ∀ s ∈ Icc 0 T, w₁ s x = w := fun s hs ↦
    sub_eq_zero.mp ((huniq s hs).2 x hx).1
  exact ⟨hw₁_eq_all t ht, ((huniq t ht).2 x hx).2,
    (shell_eq_lieShellSurface_of_w1_const hσ hlam w y0 (hR0 x) (hRt · x)
      hw₁_eq_all (hσ0 x) (fun s hs ↦ (hvel_repr s hs.1 x).1) t ht).2⟩

/-- **Theorem 1 (Full Bidirectional Equivalence, `\ref{theorem1}`, eqs. 24–26 & 30–54)**. -/
theorem theorem1_equivalence {lam L₁ L₂ T : ℝ} (hlam : 0 < lam) (hL : L₁ < L₂) (hT : 0 ≤ T)
    (w : ℝ³) {y0 y0' y0'' : ℝ → ℝ³} (hy0 : ContDiff ℝ 2 y0)
    (hy0_deriv : ∀ x : ℝ, HasDerivAt y0 (y0' x) x) (hy0'_deriv : ∀ x : ℝ, HasDerivAt y0' (y0'' x) x)
    (hreg_lie : ∀ t x : ℝ, normalCross (lieShellSurface lam w y0) (toLp 2 ![t, x]) ≠ 0)
    (hspeed0_lie : ∀ x : ℝ, lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x]) =
      growthSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x]))
    (hdenom_lie : ∀ t x : ℝ, geodesicCurv2 (lieShellSurface lam w y0) (toLp 2 ![t, x]) -
      geodesicCurv1 (lieShellSurface lam w y0) (toLp 2 ![t, x]) *
        Real.cos (coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x])) ≠ 0) :
    (∀ t x : ℝ, lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
        growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) ∧
      growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
        (Real.log lam * Real.sin (coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x])) +
          deriv (fun x' ↦ coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x'])) x) /
        (geodesicCurv2 (lieShellSurface lam w y0) (toLp 2 ![t, x]) -
          geodesicCurv1 (lieShellSurface lam w y0) (toLp 2 ![t, x]) *
            Real.cos (coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x])))) ∧
    (∀ (σ : ℝ² → ℝ³), ContDiff ℝ 2 σ → ∀ (θ θ' : ℝ → ℝ) (R : ℝ → ℝ → (ℝ³ ≃ₗᵢ[ℝ] ℝ³))
      (w₁ w₂ : ℝ → ℝ → ℝ³) (M₁ M₂ M₃ M₄ : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ x : ℝ, HasDerivAt θ (θ' x) x) → (∀ x : ℝ, σ (toLp 2 ![0, x]) = y0 x) →
      (∀ t x : ℝ, normalCross σ (toLp 2 ![t, x]) ≠ 0) →
      (∀ x ∈ Icc L₁ L₂, ⟪y0'' x, unitNormal σ (toLp 2 ![0, x])⟫ ≠ 0) →
      (∀ x : ℝ, paramTangent σ (toLp 2 ![0, x]) 0 = growthAct lam w (y0 x)) →
      (∀ x : ℝ, paramTangent σ (toLp 2 ![0, x]) 1 = y0' x) →
      (∀ t x : ℝ, coordAngle σ (toLp 2 ![t, x]) = θ x) →
      (∀ t x : ℝ, lateralSpeed σ (toLp 2 ![t, x]) = growthSpeed σ (toLp 2 ![t, x])) →
      (∀ t x : ℝ, growthSpeed σ (toLp 2 ![t, x]) *
        (geodesicCurv2 σ (toLp 2 ![t, x]) - geodesicCurv1 σ (toLp 2 ![t, x]) * Real.cos (θ x)) =
        Real.log lam * Real.sin (θ x) + θ' x) →
      (∀ x : ℝ, R 0 x = LinearIsometryEquiv.refl ℝ ℝ³) →
      (∀ (t x : ℝ) (hnc0 : normalCross σ (toLp 2 ![0, x]) ≠ 0)
        (hnct : normalCross σ (toLp 2 ![t, x]) ≠ 0), R t x = movingFrameRot σ t x hnc0 hnct) →
      (∀ z : ℝ³, ContDiff ℝ 2 (fun q : ℝ² ↦ R (q 0) (q 1) z)) →
      (∀ (s y : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R r y z) (R s y (crossLinear (w₁ s y) z)) s) →
      (∀ (s y : ℝ) (z : ℝ³), HasDerivAt (fun r ↦ R s r z) (R s y (crossLinear (w₂ s y) z)) y) →
      ContDiff ℝ 1 (Function.uncurry w₁) → ContDiff ℝ 1 (Function.uncurry w₂) →
      (∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M₁ q.1 q.2 i j)) →
      (∀ i j, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ M₂ q.1 q.2 i j)) →
      (∀ i j, Continuous (fun q : ℝ × ℝ ↦ M₃ q.1 q.2 i j)) →
      (∀ i j, Continuous (fun q : ℝ × ℝ ↦ M₄ q.1 q.2 i j)) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, (M₁ t x).IsSymm) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, (M₂ t x).IsSymm) →
      (∀ t ∈ Icc 0 T, w₁ t L₁ = w₁ t L₂) → (∀ t ∈ Icc 0 T, w₂ t L₁ = w₂ t L₂) →
      (∀ t ∈ Icc 0 T, M₁ t L₁ = M₁ t L₂) → (∀ t ∈ Icc 0 T, M₂ t L₁ = M₂ t L₂) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, ofLp (deriv (fun s ↦ w₁ s x - w) t) =
        M₁ t x *ᵥ ofLp (deriv (fun y ↦ w₁ t y - w) x - crossLinear (w₁ t x) (w₂ t x))) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂, ofLp (deriv (fun y ↦ w₁ t y - w) x) =
        M₂ t x *ᵥ ofLp (deriv (fun y ↦ w₂ t y) x) + M₃ t x *ᵥ ofLp (w₂ t x) +
          M₄ t x *ᵥ ofLp (w₁ t x - w)) →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc L₁ L₂,
        w₁ t x = w ∧ w₂ t x = 0 ∧ σ (toLp 2 ![t, x]) = lieShellSurface lam w y0 (toLp 2 ![t, x])) :=
  ⟨fun t x ↦ theorem1_necessity hlam w hy0 (hreg_lie 0 x) (hspeed0_lie x) (hdenom_lie t x),
   fun _ hσ _ _ _ _ _ _ _ _ _ hθ_d hσ0 hreg hnu hv0 hu0 hangle huv hspeed hR0 hR_f hR_c2 hRt hRx
      hw₁_c1 hw₂_c1 hM₁ hM₂ hM₃ hM₄ hM₁s hM₂s hw₁p hw₂p hM₁p hM₂p hev hx ↦
    theorem1_sufficiency hσ hlam hL hT w hy0_deriv hy0'_deriv hθ_d hσ0 hreg hnu hv0 hu0
      hangle huv hspeed hR0 hR_f hR_c2 hRt hRx hw₁_c1 hw₂_c1 hM₁ hM₂ hM₃ hM₄ hM₁s hM₂s
      hw₁p hw₂p hM₁p hM₂p hev hx⟩

end EnergyGronwall

end

end Papers.arxiv_2604_21988
