/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.Step3PullbackDefs

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Regularity, Asymptotics, and Ellipticity of Pulled-Back Data (`Section 6, Step 3`)

Formalizes uniform regularity, Lipschitz/modulus continuity, `O(|y|)` boundary asymptotics, and
preservation of global ellipticity `IsGlobalEllipticWith` for the pulled-back coefficients and
oblique boundary data of `arXiv:2604.05578v1` (Section 6, Step 3: `\eqref{hat-positive}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Norm and Calculus Helpers -/

section PullbackRegularity

private lemma rowVecToThin_fst {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).fst = r := by rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_snd {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).snd = s := by rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_fst_snd {N : ℕ} (z : ThinVec N) : rowVecToThin z.fst z.snd = z := by
  rw [rowVecToThin_apply]; exact WithLp.ofLp_injective 2 rfl
private lemma thinVec_ext {N : ℕ} {z w : ThinVec N} (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) :
    z = w := WithLp.ofLp_injective 2 (Prod.ext h1 h2)
private lemma norm_fst_le_thinVec {N : ℕ} (z : ThinVec N) : ‖z.fst‖ ≤ ‖z‖ := by
  have h := norm_sq_rowVecToThin z.fst z.snd; rw [rowVecToThin_fst_snd] at h
  nlinarith [norm_nonneg z.fst, norm_nonneg z, sq_nonneg z.snd]
private lemma abs_snd_le_thinVec {N : ℕ} (z : ThinVec N) : |z.snd| ≤ ‖z‖ := by
  have h := norm_sq_rowVecToThin z.fst z.snd; rw [rowVecToThin_fst_snd, ← sq_abs z.snd] at h
  nlinarith [abs_nonneg z.snd, norm_nonneg z, sq_nonneg ‖z.fst‖]
private lemma norm_rowVecToThin_le {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    ‖rowVecToThin r s‖ ≤ ‖r‖ + |s| := by
  have h := norm_sq_rowVecToThin r s; rw [← sq_abs s] at h
  nlinarith [norm_nonneg (rowVecToThin r s), norm_nonneg r, abs_nonneg s]
private lemma continuous_of_lip {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {g : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x x', ‖g x - g x'‖ ≤ C * ‖x - x'‖) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun x y ↦
    by rw [dist_eq_norm, dist_eq_norm]; exact hlip x y).continuous
private lemma norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  have hA : ∑ i : Fin m, ∑ j : Fin n, |A i j| ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp
  have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hA, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans (by
      simpa only [abs_mul, Real.norm_eq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |A i j|) (fun j ↦ |v.ofLp j|))
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A v), mul_nonneg (norm_nonneg A) (norm_nonneg v)]
private lemma toEuclideanLin_t_mul {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Matrix.toEuclideanLin (Sᵀ * S)ᵀ v =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
private lemma norm_transpose_mul_self_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ ≤ ‖S‖ * ‖Matrix.toEuclideanLin S v‖ :=
  (toEuclideanLin_t_mul S v).symm ▸
    (norm_toEuclideanLin_le Sᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])
private lemma sq_norm_toEuclideanLin_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ * ‖v‖ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [toEuclideanLin_t_mul, ← real_inner_self_eq_norm_sq, hadj, ← LinearMap.adjoint_inner_left,
    ← hadj]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
private lemma isBellmanIsaacsRegular_univ_of {N k : ℕ} {L M : Type*}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ} {C : ℝ} (hC : 0 < C)
    {ω : ℝ → ℝ} (hω : IsUniformModulus ω)
    (hc : ∀ l m, Continuous (σ l m) ∧ Continuous (b l m) ∧ Continuous (c l m) ∧
      Continuous (f l m))
    (hb : ∀ z l m, ‖σ l m z‖ ≤ C ∧ ‖b l m z‖ ≤ C ∧ |c l m z| ≤ C ∧ |f l m z| ≤ C ∧ 0 ≤ c l m z)
    (hl : ∀ z z' l m, ‖σ l m z - σ l m z'‖ ≤ C * ‖z - z'‖ ∧ ‖b l m z - b l m z'‖ ≤ C *
      ‖z - z'‖ ∧ |c l m z - c l m z'| ≤ ω ‖z - z'‖ ∧ |f l m z - f l m z'| ≤ ω ‖z - z'‖)
    (Ω' : Set (SpatialVec N)) : IsBellmanIsaacsRegular Ω' σ b c f C ω ∧ IsCoeffNonneg Ω' c :=
  ⟨isBellmanIsaacsRegular_iff.mpr ⟨hC, hω, fun l m ↦ ⟨(hc l m).1.continuousOn,
    (hc l m).2.1.continuousOn, (hc l m).2.2.1.continuousOn, (hc l m).2.2.2.continuousOn⟩,
    fun z _ l m ↦ ⟨(hb z l m).1, (hb z l m).2.1, (hb z l m).2.2.1, (hb z l m).2.2.2.1⟩,
    fun z _ z' _ l m ↦ hl z z' l m⟩, isCoeffNonneg_iff.mpr fun z _ l m ↦ (hb z l m).2.2.2.2⟩

private lemma norm_clm_apply_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T₁ T₂ : E →L[ℝ] F) (x₁ x₂ : E) :
    ‖T₁ x₁ - T₂ x₂‖ ≤ ‖T₁ - T₂‖ * ‖x₁‖ + ‖T₂‖ * ‖x₁ - x₂‖ := by
  rw [show T₁ x₁ - T₂ x₂ = (T₁ - T₂) x₁ + T₂ (x₁ - x₂) by simp [sub_apply, map_sub]]
  exact (norm_add_le _ _).trans (add_le_add ((T₁ - T₂).le_opNorm x₁) (T₂.le_opNorm (x₁ - x₂)))
private lemma norm_bilin_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] F} {C : ℝ}
    (hB : ‖B‖ ≤ C) (u v : E) : ‖B u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ((B u).le_of_opNorm_le (B.le_of_opNorm_le hB u) v).trans_eq (by ring)
private lemma norm_bilin_apply_sub_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B₁ B₂ : E →L[ℝ] E →L[ℝ] F} {u₁ u₂ v₁ v₂ : E}
    {dB CB U dU V dV : ℝ} (hCB : 0 ≤ CB) (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hdB : ‖B₁ - B₂‖ ≤ dB) (hB₂ : ‖B₂‖ ≤ CB) (hu₁ : ‖u₁‖ ≤ U) (hu₂ : ‖u₂‖ ≤ U)
    (hdu : ‖u₁ - u₂‖ ≤ dU) (hv₁ : ‖v₁‖ ≤ V) (hdv : ‖v₁ - v₂‖ ≤ dV) :
    ‖B₁ u₁ v₁ - B₂ u₂ v₂‖ ≤ (dB * U + CB * dU) * V + CB * U * dV := by
  have h1 : ‖B₁ u₁ v₁ - B₂ u₂ v₂‖ ≤ ‖B₁ u₁ - B₂ u₂‖ * ‖v₁‖ + ‖B₂ u₂‖ * ‖v₁ - v₂‖ :=
    norm_clm_apply_sub_le (B₁ u₁) (B₂ u₂) v₁ v₂
  have h2 : ‖B₁ u₁ - B₂ u₂‖ ≤ dB * U + CB * dU := (norm_clm_apply_sub_le B₁ B₂ u₁ u₂).trans
    (add_le_add (mul_le_mul hdB hu₁ (norm_nonneg _) ((norm_nonneg _).trans hdB))
      (mul_le_mul hB₂ hdu (norm_nonneg _) hCB))
  have h3 : ‖B₂ u₂‖ ≤ CB * U :=
    (B₂.le_of_opNorm_le hB₂ u₂).trans (mul_le_mul_of_nonneg_left hu₂ hCB)
  exact h1.trans (add_le_add (mul_le_mul h2 hv₁ (norm_nonneg _) (add_nonneg
    (mul_nonneg ((norm_nonneg _).trans hdB) hU) (mul_nonneg hCB ((norm_nonneg _).trans hdu))))
    (mul_le_mul h3 hdv (norm_nonneg _) (mul_nonneg hCB hU)))
private lemma norm_clm_bilin_comp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T₁ T₂ : E →L[ℝ] E} {B₁ B₂ : E →L[ℝ] E →L[ℝ] E} {CT dT CB dB : ℝ}
    (hCT : 0 ≤ CT) (hCB : 0 ≤ CB) (hdT : ‖T₁ - T₂‖ ≤ dT) (hT₁ : ‖T₁‖ ≤ CT) (hT₂ : ‖T₂‖ ≤ CT)
    (hdB : ‖B₁ - B₂‖ ≤ dB) (hB₁ : ‖B₁‖ ≤ CB) (hB₂ : ‖B₂‖ ≤ CB) (u v : E) :
    ‖T₁ (B₁ (T₁ u) (T₁ v)) - T₂ (B₂ (T₂ u) (T₂ v))‖ ≤
      (dT * CB * CT ^ 2 + CT * ((dB * CT + CB * dT) * CT + CB * CT * dT)) * ‖u‖ * ‖v‖ := by
  have h1 : ‖B₁ (T₁ u) (T₁ v)‖ ≤ CB * (CT * ‖u‖) * (CT * ‖v‖) :=
    (norm_bilin_le hB₁ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (T₁.le_of_opNorm_le hT₁ u)
      hCB) (T₁.le_of_opNorm_le hT₁ v) (norm_nonneg _) (by positivity))
  have h12 := norm_bilin_apply_sub_bound hCB (mul_nonneg hCT (norm_nonneg u))
    (mul_nonneg hCT (norm_nonneg v)) hdB hB₂ (T₁.le_of_opNorm_le hT₁ u) (T₂.le_of_opNorm_le hT₂ u)
    (by simpa [sub_apply] using (T₁ - T₂).le_of_opNorm_le hdT u) (T₁.le_of_opNorm_le hT₁ v)
    (by simpa [sub_apply] using (T₁ - T₂).le_of_opNorm_le hdT v)
  exact ((norm_clm_apply_sub_le T₁ T₂ _ _).trans (add_le_add (mul_le_mul hdT h1 (norm_nonneg _)
    ((norm_nonneg _).trans hdT)) (mul_le_mul hT₂ h12 (norm_nonneg _) hCT))).trans_eq (by ring)
private lemma isUniformModulus_scale {ω : ℝ → ℝ} (hω : IsUniformModulus ω) {L : ℝ} (hL : 0 ≤ L) :
    IsUniformModulus (fun t ↦ ω (L * t)) :=
  let ⟨h0, hnn, hmono, htend⟩ := isUniformModulus_iff.mp hω
  isUniformModulus_iff.mpr ⟨by simp [h0], fun t ht ↦ hnn _ (mul_nonneg hL ht),
    fun a ha b _ hab ↦ hmono (mem_Ici.mpr (mul_nonneg hL ha))
      (mem_Ici.mpr (mul_nonneg hL (ha.trans hab))) (mul_le_mul_of_nonneg_left hab hL),
    htend.comp (tendsto_nhdsWithin_iff.mpr ⟨(mul_zero L ▸ (tendsto_const_nhds (x := L)).mul
      tendsto_id).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_nonneg hL ht⟩)⟩

private lemma clampTwist_strip_facts {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ r₀ r : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ) (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ)
    (hr : 0 < r) (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) :
    let P_c : ThinVec N → ThinVec N := fun z ↦ coordTwistMap γ (clampThin r hr.le z)
    let Q := coordUntwistMap γ r₀
    (∀ z, P_c z ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) ∧
    (∀ z, P_c z ∈ thinProd (closure (univ : Set (SpatialVec N))) (Icc (-1 : ℝ) 1)) ∧
    Continuous P_c ∧ Continuous (fun z ↦ fderiv ℝ Q (P_c z)) ∧
    Continuous (fun z ↦ fderiv ℝ (fderiv ℝ Q) (P_c z)) ∧
    ∃ L_P > 0, ∃ C_Q ≥ 0, (∀ z z', ‖P_c z - P_c z'‖ ≤ L_P * ‖z - z'‖) ∧
      (∀ w ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
        ‖fderiv ℝ Q w‖ ≤ C_Q ∧ ‖fderiv ℝ (fderiv ℝ Q) w‖ ≤ C_Q) ∧
      (∀ w₁ ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
        ∀ w₂ ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
          ‖fderiv ℝ Q w₁ - fderiv ℝ Q w₂‖ ≤ C_Q * ‖w₁ - w₂‖) := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0); have hdγ := hγ.differentiable (by norm_num)
  obtain ⟨-, hQ_cd, -, C_Q, hCQ, hDQ_b⟩ := coordTwistMap_diffeo hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  have h1 (z) : coordTwistMap γ (clampThin r hr.le z) ∈ thinProd univ (Icc (-r) r) := by
    rw [mem_thinProd_iff, coordTwistMap_snd]
    exact ⟨trivial, (mem_thinProd_iff.mp (clampThin_mem_strip hr.le z)).2⟩
  have h2 (z) := mem_thinStrip_Ioo hrr₀ (h1 z)
  have hc : Continuous fun z ↦ coordTwistMap γ (clampThin r hr.le z) :=
    (contDiff_coordTwistMap hγ).continuous.comp (continuous_of_lip zero_le_one fun x x' ↦
      (norm_clampThin_sub_le hr.le x x').trans_eq (one_mul _).symm)
  refine ⟨h1, fun z ↦ mem_thinProd_iff.mpr ⟨subset_closure (mem_univ _), Icc_subset_Icc
      (neg_le_neg (hrr₀.le.trans hr₀1)) (hrr₀.le.trans hr₀1) (mem_thinProd_iff.mp (h1 z)).2⟩,
    hc, (hQ_cd.continuousOn_fderiv_of_isOpen (isOpen_thinStrip r₀) (by norm_num)).comp_continuous
      hc h2, ((hQ_cd.fderiv_of_isOpen (isOpen_thinStrip r₀)
        (by norm_num)).continuousOn_fderiv_of_isOpen (isOpen_thinStrip r₀) le_rfl).comp_continuous
      hc h2, 2 + 2 * M_γ, by positivity, C_Q, hCQ,
    fun z z' ↦ ((convex_thinStrip r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hasFDerivAt_coordTwistMap (hdγ w.fst)).differentiableAt) (fun w hw ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          have hw1 := (abs_le.mpr (mem_thinProd_iff.mp hw).2).trans (hrr₀.le.trans hr₀1)
          have ha : ‖w.snd • fderiv ℝ γ w.fst v.fst‖ ≤ M_γ * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul hw1 ((fderiv ℝ γ w.fst).le_of_opNorm_le (hM₁ w.fst) v.fst)
              (norm_nonneg _) zero_le_one).trans (by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left (norm_fst_le_thinVec v) hM0)
          have hb : ‖v.snd • γ w.fst‖ ≤ M_γ * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul (abs_snd_le_thinVec v) (hM₀ w.fst) (norm_nonneg _)
              (norm_nonneg _)).trans_eq (mul_comm _ _)
          rw [fderiv_coordTwistMap (hdγ w.fst), coordTwistDeriv_apply, add_mul]
          exact (norm_rowVecToThin_le _ _).trans (by
            linarith [norm_fst_le_thinVec v, abs_snd_le_thinVec v,
              norm_add_le (v.fst + w.snd • fderiv ℝ γ w.fst v.fst) (v.snd • γ w.fst),
              norm_add_le v.fst (w.snd • fderiv ℝ γ w.fst v.fst)]))
      (clampThin_mem_strip hr.le z') (clampThin_mem_strip hr.le z)).trans
      (mul_le_mul_of_nonneg_left (norm_clampThin_sub_le hr.le z z') (by positivity)),
    hDQ_b, fun w₁ hw₁ w₂ hw₂ ↦ (convex_thinStrip r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hQ_cd.contDiffAt ((isOpen_thinStrip r₀).mem_nhds
        (mem_thinStrip_Ioo hrr₀ hw))).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero) (fun w hw ↦ (hDQ_b w hw).2) hw₂ hw₁⟩

/-! ### Section 2: Regularity, Asymptotics, and Global Ellipticity of Pulled-Back Data -/

/-- Regularity, uniform boundedness, `hatSigma`-Lipschitz continuity, uniform modulus for
`hatC, hatF`, and nonnegativity of `hatC` under `ContDiff ℝ 2 γ`. -/
theorem hatCoeffs_regular_bounds {N k : ℕ} {L M : Type*}
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ}
    (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular univ σ b c f C_F ω_F)
    (hc : IsCoeffNonneg univ c) :
    ∃ C_hat > 0, ∃ ω_hat : ℝ → ℝ, IsUniformModulus ω_hat ∧
      (∀ (lam : L) (mu : M), Continuous (hatSigma γ r₀ r hr.le σ lam mu) ∧
        Continuous (hatB γ r₀ r hr.le σ b lam mu) ∧
        Continuous (hatC γ r hr.le c lam mu) ∧ Continuous (hatF γ r hr.le f lam mu)) ∧
      (∀ z (lam : L) (mu : M), ‖hatSigma γ r₀ r hr.le σ lam mu z‖ ≤ C_hat ∧
        ‖hatB γ r₀ r hr.le σ b lam mu z‖ ≤ C_hat ∧ |hatC γ r hr.le c lam mu z| ≤ C_hat ∧
        |hatF γ r hr.le f lam mu z| ≤ C_hat ∧ 0 ≤ hatC γ r hr.le c lam mu z) ∧
      (∀ z z' (lam : L) (mu : M),
        ‖hatSigma γ r₀ r hr.le σ lam mu z - hatSigma γ r₀ r hr.le σ lam mu z'‖ ≤
          C_hat * ‖z - z'‖ ∧
        |hatC γ r hr.le c lam mu z - hatC γ r hr.le c lam mu z'| ≤ ω_hat ‖z - z'‖ ∧
        |hatF γ r hr.le f lam mu z - hatF γ r hr.le f lam mu z'| ≤ ω_hat ‖z - z'‖) ∧
      ∀ Ω' : Set (SpatialVec N),
        IsBellmanIsaacsRegular Ω' (hatSigma γ r₀ r hr.le σ) (fun _ _ _ ↦ 0)
          (hatC γ r hr.le c) (hatF γ r hr.le f) C_hat ω_hat ∧
        IsCoeffNonneg Ω' (hatC γ r hr.le c) := by
  obtain ⟨hCF, hωF, hcont_c, hbdd_c, hlip_c⟩ := isBellmanIsaacsRegular_iff.mp hreg
  have hcnn := isCoeffNonneg_iff.mp hc
  obtain ⟨hPc_s, hPc_K, hPc_c, hDQ_c, hD2Q_c, L_P, hLP, C_Q, hCQ, hPc_lip, hDQ_b, hDQ_lip⟩ :=
    clampTwist_strip_facts hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  let Q := coordUntwistMap γ r₀
  let P_c : ThinVec N → ThinVec N := fun z ↦ coordTwistMap γ (clampThin r hr.le z)
  let C_hat := max (C_Q * C_F + C_Q * C_F ^ 2 + C_F) (C_Q * L_P * C_F + C_Q * C_F * L_P) + 1
  have hChat : 0 < C_hat := by positivity
  let ω_hat : ℝ → ℝ := fun t ↦ ω_F (L_P * t); have hωhat := isUniformModulus_scale hωF hLP.le
  have hmax1 : C_Q * C_F + C_Q * C_F ^ 2 + C_F ≤ C_hat := (le_max_left _ _).trans (by linarith)
  have hmax2 : C_Q * L_P * C_F + C_Q * C_F * L_P ≤ C_hat := (le_max_right _ _).trans (by linarith)
  have hCF_le : C_F ≤ C_hat := by
    linarith [hmax1, mul_nonneg hCQ hCF.le, mul_nonneg hCQ (sq_nonneg C_F)]
  have hσ_b (z lam mu) : ‖hatSigma γ r₀ r hr.le σ lam mu z‖ ≤ C_hat :=
    (hatSigma_apply .. ▸ norm_rowsToThinMatrix_comp_le _ _).trans (by
      linarith [hmax1, mul_le_mul (hDQ_b _ (hPc_s z)).1 (hbdd_c _ (hPc_K z) lam mu).1
        (norm_nonneg _) hCQ, mul_nonneg hCQ (sq_nonneg C_F)])
  have hb_b (z lam mu) : ‖hatB γ r₀ r hr.le σ b lam mu z‖ ≤ C_hat := by
    rw [hatB_apply]; refine (norm_add_le _ _).trans ?_
    have h1 := ((fderiv ℝ Q (P_c z)).le_of_opNorm_le (hDQ_b _ (hPc_s z)).1 _).trans
      (mul_le_mul_of_nonneg_left (hbdd_c _ (hPc_K z) lam mu).2.1 hCQ)
    have h2 : ‖∑ i : Fin k, fderiv ℝ (fderiv ℝ Q) (P_c z)
        (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i)))
        (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i)))‖ ≤ C_Q * C_F ^ 2 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
        norm_bilin_le (hDQ_b _ (hPc_s z)).2 _ _).trans ?_)
      simp_rw [mul_assoc, ← Finset.mul_sum, ← sq, sum_norm_sq_row_eq_frobenius]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hbdd_c _ (hPc_K z) lam mu).1 2) hCQ
    linarith [hmax1, hCF]
  have hcf_b (z lam mu) : |hatC γ r hr.le c lam mu z| ≤ C_hat ∧ 0 ≤ hatC γ r hr.le c lam mu z ∧
      |hatF γ r hr.le f lam mu z| ≤ C_hat := by
    simp only [hatC_apply, hatF_apply]
    exact ⟨(hbdd_c _ (hPc_K z) lam mu).2.2.1.trans hCF_le,
      hcnn _ (hPc_K z) lam mu, (hbdd_c _ (hPc_K z) lam mu).2.2.2.trans hCF_le⟩
  have hσ_lip (z z' lam mu) :
      ‖hatSigma γ r₀ r hr.le σ lam mu z - hatSigma γ r₀ r hr.le σ lam mu z'‖ ≤
        C_hat * ‖z - z'‖ := by
    let row w i := thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c w) i))
    rw [hatSigma_apply, hatSigma_apply, rowsToThinMatrix_sub, show (fun i ↦
        fderiv ℝ Q (P_c z) (row z i) - fderiv ℝ Q (P_c z') (row z' i)) =
        (fun i ↦ (fderiv ℝ Q (P_c z) - fderiv ℝ Q (P_c z')) (row z i) + fderiv ℝ Q (P_c z')
          (thinSplitEquiv N (WithLp.toLp 2 ((σ lam mu (P_c z) - σ lam mu (P_c z')) i)))) from
        funext fun i ↦ by rw [← thinRow_sub, sub_apply, map_sub]; abel, ← rowsToThinMatrix_add]
    have ht1 := (norm_rowsToThinMatrix_comp_le (fderiv ℝ Q (P_c z) - fderiv ℝ Q (P_c z')) _).trans
      (mul_le_mul ((hDQ_lip _ (hPc_s z) _ (hPc_s z')).trans (mul_le_mul_of_nonneg_left
        (hPc_lip z z') hCQ)) (hbdd_c _ (hPc_K z) lam mu).1 (norm_nonneg _) (by positivity))
    have ht2 := (norm_rowsToThinMatrix_comp_le (fderiv ℝ Q (P_c z')) _).trans (mul_le_mul
      (hDQ_b _ (hPc_s z')).1 ((hlip_c _ (hPc_K z) _ (hPc_K z') lam mu).1.trans
        (mul_le_mul_of_nonneg_left (hPc_lip z z') hCF.le)) (norm_nonneg _) hCQ)
    exact (norm_add_le _ _).trans (((add_le_add ht1 ht2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hmax2 (norm_nonneg _)))
  have hcf_m (z z' lam mu) : |hatC γ r hr.le c lam mu z - hatC γ r hr.le c lam mu z'| ≤
      ω_hat ‖z - z'‖ ∧ |hatF γ r hr.le f lam mu z - hatF γ r hr.le f lam mu z'| ≤
      ω_hat ‖z - z'‖ := by
    simp only [hatC_apply, hatF_apply]
    let hm := (isUniformModulus_iff.mp hωF).2.2.1 (mem_Ici.mpr (norm_nonneg _))
      (mem_Ici.mpr (mul_nonneg hLP.le (norm_nonneg _))) (hPc_lip z z')
    exact ⟨(hlip_c _ (hPc_K z) _ (hPc_K z') lam mu).2.2.1.trans hm,
      (hlip_c _ (hPc_K z) _ (hPc_K z') lam mu).2.2.2.trans hm⟩
  have hcont (lam mu) : Continuous (hatSigma γ r₀ r hr.le σ lam mu) ∧
      Continuous (hatB γ r₀ r hr.le σ b lam mu) ∧
      Continuous (hatC γ r hr.le c lam mu) ∧ Continuous (hatF γ r hr.le f lam mu) := by
    let hrw i := (thinSplitEquiv N).continuous.comp ((PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).comp
      (continuous_pi fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp
        ((hcont_c lam mu).1.comp_continuous hPc_c hPc_K))))
    have hBeq : hatB γ r₀ r hr.le σ b lam mu = fun z ↦
        fderiv ℝ Q (P_c z) (b lam mu (P_c z)) +
          ∑ i : Fin k, fderiv ℝ (fderiv ℝ Q) (P_c z)
            (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i)))
            (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i))) :=
      funext fun z ↦ hatB_apply γ r₀ r hr.le σ b lam mu z
    have hCeq : hatC γ r hr.le c lam mu = fun z ↦ c lam mu (P_c z) :=
      funext fun z ↦ hatC_apply γ r hr.le c lam mu z
    have hFeq : hatF γ r hr.le f lam mu = fun z ↦ f lam mu (P_c z) :=
      funext fun z ↦ hatF_apply γ r hr.le f lam mu z
    refine ⟨continuous_of_lip hChat.le (fun z z' ↦ hσ_lip z z' lam mu), ?_, ?_, ?_⟩
    · rw [hBeq]
      exact (hDQ_c.clm_apply ((hcont_c lam mu).2.1.comp_continuous hPc_c hPc_K)).add
        (continuous_finsetSum Finset.univ fun i _ ↦ (hD2Q_c.clm_apply (hrw i)).clm_apply (hrw i))
    · rw [hCeq]; exact (hcont_c lam mu).2.2.1.comp_continuous hPc_c hPc_K
    · rw [hFeq]; exact (hcont_c lam mu).2.2.2.comp_continuous hPc_c hPc_K
  exact ⟨C_hat, hChat, ω_hat, hωhat, hcont, fun z lam mu ↦ ⟨hσ_b z lam mu, hb_b z lam mu,
      (hcf_b z lam mu).1, (hcf_b z lam mu).2.2, (hcf_b z lam mu).2.1⟩,
    fun z z' lam mu ↦ ⟨hσ_lip z z' lam mu, (hcf_m z z' lam mu).1, (hcf_m z z' lam mu).2⟩,
    isBellmanIsaacsRegular_univ_of hChat hωhat
      (fun l m ↦ ⟨(hcont l m).1, continuous_const, (hcont l m).2.2.1, (hcont l m).2.2.2⟩)
      (fun z l m ↦ ⟨hσ_b z l m, by simp [hChat.le], (hcf_b z l m).1, (hcf_b z l m).2.2,
        (hcf_b z l m).2.1⟩) (fun z z' l m ↦ ⟨hσ_lip z z' l m,
      by rw [sub_self, norm_zero]; positivity, (hcf_m z z' l m).1, (hcf_m z z' l m).2⟩)⟩

private lemma norm_sub_le_of_fderiv_le {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : SpatialVec N → F} (hg : Differentiable ℝ g) {C : ℝ}
    (hC : ∀ u, ‖fderiv ℝ g u‖ ≤ C) (x y : SpatialVec N) : ‖g x - g y‖ ≤ C * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hg u) (fun u _ ↦ hC u)
    (mem_univ y) (mem_univ x)

private lemma fderiv_fderiv_coordTwistMap_apply {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) (z h v : ThinVec N) :
    fderiv ℝ (fderiv ℝ (coordTwistMap γ)) z h v =
      rowVecToThin (z.snd • fderiv ℝ (fderiv ℝ γ) z.fst h.fst v.fst +
        h.snd • fderiv ℝ γ z.fst v.fst + v.snd • fderiv ℝ γ z.fst h.fst) 0 := by
  let Lfst := WithLp.fstL 2 ℝ (SpatialVec N) ℝ; let Lsnd := WithLp.sndL 2 ℝ (SpatialVec N) ℝ
  let R := (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).symm.toContinuousLinearMap
  have hdγ := hγ.differentiable (by norm_num)
  have hd2 := (((contDiff_coordTwistMap hγ).contDiffAt (x := z)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have htot := R.hasFDerivAt.comp z ((((hasFDerivAt_const v.fst z).add (Lsnd.hasFDerivAt.smul
    ((ContinuousLinearMap.apply ℝ (SpatialVec N) v.fst).hasFDerivAt.comp z (((hγ.fderiv_right
      (m := 1) (by norm_num)).differentiable (by norm_num) z.fst).hasFDerivAt.comp z
      Lfst.hasFDerivAt)))).add (((hdγ z.fst).hasFDerivAt.comp z Lfst.hasFDerivAt).const_smul
      v.snd)).prodMk (hasFDerivAt_const v.snd z))
  have htot_fun : (⇑R ∘ fun x : ThinVec N ↦
      (v.fst + x.snd • fderiv ℝ γ x.fst v.fst + v.snd • γ x.fst, v.snd)) =
      fun w ↦ fderiv ℝ (coordTwistMap γ) w v := by
    ext w; simp [R, rowVecToThin_apply, fderiv_coordTwistMap (hdγ w.fst), coordTwistDeriv_apply]
  have heq := congrArg (fun L : ThinVec N →L[ℝ] ThinVec N ↦ L h) (((ContinuousLinearMap.apply ℝ
    (ThinVec N) v).hasFDerivAt.comp z hd2.hasFDerivAt).unique (htot_fun ▸ htot))
  simp only [R, Lfst, Lsnd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, add_apply, smul_apply, zero_apply, zero_add, Function.comp_apply] at heq
  rw [heq, rowVecToThin_apply]; congr 1

private lemma norm_bilin_fst_le {N : ℕ} {B : SpatialVec N →L[ℝ] SpatialVec N →L[ℝ] SpatialVec N}
    {C : ℝ} (hC : 0 ≤ C) (hB : ‖B‖ ≤ C) (u v : ThinVec N) : ‖B u.fst v.fst‖ ≤ C * ‖u‖ * ‖v‖ :=
  (norm_bilin_le hB u.fst v.fst).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (norm_fst_le_thinVec u) hC) (norm_fst_le_thinVec v) (norm_nonneg _) (by positivity))
private lemma norm_twistD2_terms_le {N : ℕ} {a b c : ℝ}
    {B : SpatialVec N →L[ℝ] SpatialVec N →L[ℝ] SpatialVec N}
    {T₁ T₂ : SpatialVec N →L[ℝ] SpatialVec N} (ha : |a| ≤ 1) (hb : 0 ≤ b) (hB : ‖B‖ ≤ b)
    (hc : 0 ≤ c) (hT₁ : ‖T₁‖ ≤ c) (hT₂ : ‖T₂‖ ≤ c) (h v : ThinVec N) :
    ‖a • B h.fst v.fst + h.snd • T₁ v.fst + v.snd • T₂ h.fst‖ ≤ (b + 2 * c) * ‖h‖ * ‖v‖ := by
  have hsm (s : ℝ) (T : SpatialVec N →L[ℝ] SpatialVec N) (hT : ‖T‖ ≤ c) (u : ThinVec N) :
      ‖s • T u.fst‖ ≤ |s| * c * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]; exact mul_le_mul_of_nonneg_left
      ((T.le_of_opNorm_le hT u.fst).trans (mul_le_mul_of_nonneg_left (norm_fst_le_thinVec u) hc))
      (abs_nonneg s)
  have h1 : ‖a • B h.fst v.fst‖ ≤ b * ‖h‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul ha (norm_bilin_fst_le hb hB h v)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1
    ((hsm h.snd T₁ hT₁ v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (abs_snd_le_thinVec h) hc) (norm_nonneg v))))) ((hsm v.snd T₂ hT₂ h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_snd_le_thinVec v) hc)
      (norm_nonneg h))))).trans_eq (by ring)

private lemma d2_coordTwistMap_bound {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ r : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) (hr1 : r ≤ 1) {z : ThinVec N}
    (hz : z ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) :
    ‖fderiv ℝ (fderiv ℝ (coordTwistMap γ)) z‖ ≤ 3 * M_γ := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_fderiv_coordTwistMap_apply hγ]
  refine (norm_rowVecToThin_le _ 0).trans (by rw [abs_zero, add_zero]; exact
    (norm_twistD2_terms_le ((abs_le.mpr (mem_thinProd_iff.mp hz).2).trans hr1) hM0
      (hM₂ z.fst) hM0 (hM₁ z.fst) (hM₁ z.fst) h v).trans_eq (by ring))

private lemma d2_coordTwistMap_lip {N : ℕ} {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ)
    {M_γ r : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ)
    (hγ_lip2 : ∀ x x', ‖fderiv ℝ (fderiv ℝ γ) x - fderiv ℝ (fderiv ℝ γ) x'‖ ≤ M_γ * ‖x - x'‖)
    (hr1 : r ≤ 1) {z₁ z₂ : ThinVec N}
    (hz₁ : z₁ ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) :
    ‖fderiv ℝ (fderiv ℝ (coordTwistMap γ)) z₁ - fderiv ℝ (fderiv ℝ (coordTwistMap γ)) z₂‖ ≤
      4 * M_γ * ‖z₁ - z₂‖ := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  let d1 := fderiv ℝ γ z₁.fst - fderiv ℝ γ z₂.fst
  let d2 := fderiv ℝ (fderiv ℝ γ) z₁.fst - fderiv ℝ (fderiv ℝ γ) z₂.fst
  have hDγ : ‖d1‖ ≤ M_γ * ‖z₁ - z₂‖ := (norm_sub_le_of_fderiv_le ((hγ.fderiv_right (m := 1)
    (by norm_num)).differentiable one_ne_zero) hM₂ z₁.fst z₂.fst).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le_thinVec (z₁ - z₂)) hM0)
  have hD2γ : ‖d2‖ ≤ M_γ * ‖z₁ - z₂‖ := (hγ_lip2 z₁.fst z₂.fst).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le_thinVec (z₁ - z₂)) hM0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, sub_apply, fderiv_fderiv_coordTwistMap_apply hγ,
    fderiv_fderiv_coordTwistMap_apply hγ, show ∀ a b : SpatialVec N,
      rowVecToThin a 0 - rowVecToThin b 0 = rowVecToThin (a - b) 0
      from fun a b ↦ thinVec_ext (by simp) (by simp)]
  refine (norm_rowVecToThin_le _ 0).trans ?_; rw [abs_zero, add_zero]
  rw [show (z₁.snd • fderiv ℝ (fderiv ℝ γ) z₁.fst h.fst v.fst + h.snd • fderiv ℝ γ z₁.fst v.fst +
      v.snd • fderiv ℝ γ z₁.fst h.fst) - (z₂.snd • fderiv ℝ (fderiv ℝ γ) z₂.fst h.fst v.fst +
      h.snd • fderiv ℝ γ z₂.fst v.fst + v.snd • fderiv ℝ γ z₂.fst h.fst) =
      (z₁.snd • d2 h.fst v.fst + h.snd • d1 v.fst + v.snd • d1 h.fst) +
      (z₁.snd - z₂.snd) • fderiv ℝ (fderiv ℝ γ) z₂.fst h.fst v.fst
      from by dsimp only [d1, d2]; simp only [sub_apply, smul_sub, sub_smul]; abel]
  have hrem : ‖(z₁.snd - z₂.snd) • fderiv ℝ (fderiv ℝ γ) z₂.fst h.fst v.fst‖ ≤
      ‖z₁ - z₂‖ * (M_γ * ‖h‖ * ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (abs_snd_le_thinVec (z₁ - z₂))
      (norm_bilin_fst_le hM0 (hM₂ z₂.fst) h v) (norm_nonneg _) (norm_nonneg _)
  exact ((norm_add_le _ _).trans (add_le_add (norm_twistD2_terms_le ((abs_le.mpr
    (mem_thinProd_iff.mp hz₁).2).trans hr1) (by positivity) hD2γ (by positivity) hDγ hDγ h v)
    hrem)).trans_eq (by ring)

private lemma d2_coordUntwistMap_eq {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ r₀ r : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ)
    (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ) (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ)
    (hr : 0 < r) (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) {w : ThinVec N}
    (hw : w ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) (u v : ThinVec N) :
    let P := coordTwistMap γ; let Q := coordUntwistMap γ r₀
    fderiv ℝ (fderiv ℝ Q) w u v =
      -(fderiv ℝ Q w (fderiv ℝ (fderiv ℝ P) (Q w) (fderiv ℝ Q w u) (fderiv ℝ Q w v))) := by
  intro P Q; obtain ⟨-, hQ_cd, hinv, -⟩ := coordTwistMap_diffeo hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  have hwU := mem_thinStrip_Ioo hrr₀ hw
  have hQwU : Q w ∈ thinProd (univ : Set (SpatialVec N)) (Ioo (-r₀) r₀) := by
    rw [mem_thinProd_iff] at hwU ⊢; simpa [Q, coordUntwistMap_snd] using hwU.2
  have hP_at : ContDiffAt ℝ 2 P (Q w) := (contDiff_coordTwistMap hγ).contDiffAt
  have hQ_at : ContDiffAt ℝ 2 Q w := hQ_cd.contDiffAt ((isOpen_thinStrip r₀).mem_nhds hwU)
  have h0 : fderiv ℝ (fderiv ℝ (P ∘ Q)) w u v = 0 := by
    have hevq : fderiv ℝ (P ∘ Q) =ᶠ[𝓝 w] fderiv ℝ id := Filter.EventuallyEq.fderiv (𝕜 := ℝ)
      (Filter.eventually_of_mem ((isOpen_thinStrip r₀).mem_nhds hwU) fun y hy ↦ (hinv y hy).1)
    rw [hevq.fderiv_eq, show fderiv ℝ id = fun _ ↦ ContinuousLinearMap.id ℝ (ThinVec N)
      from funext fun _ ↦ fderiv_id, fderiv_const_apply]; rfl
  have hchain := TauCeti.fderiv_fderiv_comp_apply hP_at hQ_at u v; rw [h0] at hchain
  have hinv_lin (y : ThinVec N) : fderiv ℝ Q w (fderiv ℝ P (Q w) y) = y := by
    have hev2 : (Q ∘ P) =ᶠ[𝓝 (Q w)] id :=
      Filter.eventually_of_mem ((isOpen_thinStrip r₀).mem_nhds hQwU) fun z hz ↦ (hinv z hz).2
    have hc := fderiv_comp (Q w) ((hinv w hwU).1.symm ▸ hQ_at.differentiableAt (by norm_num))
      (hP_at.differentiableAt (by norm_num))
    change fderiv ℝ (Q ∘ P) (Q w) = (fderiv ℝ Q (P (Q w))).comp (fderiv ℝ P (Q w)) at hc
    dsimp only [P, Q] at hc; rw [(hinv w hwU).1, hev2.fderiv_eq, fderiv_id] at hc
    exact congrArg (fun L : ThinVec N →L[ℝ] ThinVec N ↦ L y) hc.symm
  have happ := congrArg (fderiv ℝ Q w) hchain; rw [map_zero, map_add, hinv_lin] at happ
  exact eq_neg_of_add_eq_zero_right happ.symm

private lemma d2_coordUntwistMap_lip {N : ℕ} {γ : SpatialVec N → SpatialVec N}
    (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ)
    (hγ_lip2 : ∀ x x', ‖fderiv ℝ (fderiv ℝ γ) x - fderiv ℝ (fderiv ℝ γ) x'‖ ≤ M_γ * ‖x - x'‖)
    {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2) :
    ∃ L_Q2 ≥ 0, ∀ w₁ ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
      ∀ w₂ ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
        ‖fderiv ℝ (fderiv ℝ (coordUntwistMap γ r₀)) w₁ -
          fderiv ℝ (fderiv ℝ (coordUntwistMap γ r₀)) w₂‖ ≤ L_Q2 * ‖w₁ - w₂‖ := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0); have hr1 : r ≤ 1 := hrr₀.le.trans hr₀1
  obtain ⟨-, hQ_cd, -, -⟩ := coordTwistMap_diffeo hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  obtain ⟨-, -, -, -, -, -, -, C_Q, hCQ, -, hDQ_b, hDQ_lip⟩ :=
    clampTwist_strip_facts hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  let Q := coordUntwistMap γ r₀; let P := coordTwistMap γ
  let L_Q2 := C_Q ^ 3 * (3 * M_γ) + C_Q * ((4 * M_γ * C_Q ^ 2 + 3 * M_γ * C_Q) * C_Q +
    3 * M_γ * C_Q ^ 2)
  refine ⟨L_Q2, by positivity, fun w₁ hw₁ w₂ hw₂ ↦ ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  simp only [sub_apply]; rw [d2_coordUntwistMap_eq hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀ hw₁ u v,
    d2_coordUntwistMap_eq hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀ hw₂ u v, neg_sub_neg, norm_sub_rev]
  have hQw w (hw : w ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r)) :
      Q w ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r) := by
    rw [mem_thinProd_iff] at hw ⊢; simpa [Q, coordUntwistMap_snd] using hw.2
  have hQ_lip : ‖Q w₁ - Q w₂‖ ≤ C_Q * ‖w₁ - w₂‖ :=
    (convex_thinStrip r).norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ (hQ_cd.contDiffAt
      ((isOpen_thinStrip r₀).mem_nhds (mem_thinStrip_Ioo hrr₀ hw))).differentiableAt
      (by norm_num)) (fun w hw ↦ (hDQ_b w hw).1) hw₂ hw₁
  have hb1 : ‖fderiv ℝ (fderiv ℝ P) (Q w₁) - fderiv ℝ (fderiv ℝ P) (Q w₂)‖ ≤
      4 * M_γ * C_Q * ‖w₁ - w₂‖ := (d2_coordTwistMap_lip hγ hM₀ hM₂ hγ_lip2 hr1
    (hQw w₁ hw₁)).trans ((mul_le_mul_of_nonneg_left hQ_lip (by positivity)).trans_eq (by ring))
  exact (norm_clm_bilin_comp_sub_le hCQ (by positivity) (hDQ_lip w₁ hw₁ w₂ hw₂) (hDQ_b w₁ hw₁).1
    (hDQ_b w₂ hw₂).1 hb1 (d2_coordTwistMap_bound hγ hM₀ hM₁ hM₂ hr1 (hQw w₁ hw₁))
    (d2_coordTwistMap_bound hγ hM₀ hM₁ hM₂ hr1 (hQw w₂ hw₂)) u v).trans_eq (by dsimp [L_Q2]; ring)

/-- Full `IsBellmanIsaacsRegular` (including `b`-Lipschitz continuity) for
`(hatSigma, hatB, hatC, hatF)` when `D²γ` is globally Lipschitz. -/
theorem isBellmanIsaacsRegular_hat {N k : ℕ} {L M : Type*}
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ}
    (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ)
    (hγ_lip2 : ∀ x x', ‖fderiv ℝ (fderiv ℝ γ) x - fderiv ℝ (fderiv ℝ γ) x'‖ ≤ M_γ * ‖x - x'‖)
    {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular univ σ b c f C_F ω_F)
    (hc : IsCoeffNonneg univ c) :
    ∃ C_hat > 0, ∃ ω_hat : ℝ → ℝ, IsUniformModulus ω_hat ∧
      ∀ Ω' : Set (SpatialVec N),
        IsBellmanIsaacsRegular Ω' (hatSigma γ r₀ r hr.le σ) (hatB γ r₀ r hr.le σ b)
          (hatC γ r hr.le c) (hatF γ r hr.le f) C_hat ω_hat ∧
        IsCoeffNonneg Ω' (hatC γ r hr.le c) := by
  obtain ⟨C₀, hC₀, ω_hat, hω_hat, hcont, hbdd, hlip_scf, -⟩ :=
    hatCoeffs_regular_bounds hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀ hreg hc
  obtain ⟨hCF, -, -, hbdd_c, hlip_c⟩ := isBellmanIsaacsRegular_iff.mp hreg
  obtain ⟨hPc_s, hPc_K, -, -, -, L_P, hLP, C_Q, hCQ, hPc_lip, hDQ_b, hDQ_lip⟩ :=
    clampTwist_strip_facts hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  obtain ⟨L_Q2, hLQ2, hD2Q_lip⟩ := d2_coordUntwistMap_lip hγ hM₀ hM₁ hM₂ hγ_lip2 hr hrr₀ hr₀1 hr₀
  let Q := coordUntwistMap γ r₀; let P_c z := coordTwistMap γ (clampThin r hr.le z)
  let C_b := C_Q * L_P * C_F + C_Q * C_F * L_P +
    (k : ℝ) * (L_Q2 * L_P * C_F ^ 2 + 2 * C_Q * C_F ^ 2 * L_P)
  let C_hat : ℝ := max C₀ C_b; have hChat : 0 < C_hat := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hb_lip (z z') (lam : L) (mu : M) :
      ‖hatB γ r₀ r hr.le σ b lam mu z - hatB γ r₀ r hr.le σ b lam mu z'‖ ≤ C_hat * ‖z - z'‖ := by
    rw [hatB_apply, hatB_apply, add_sub_add_comm]
    let v₁ (i : Fin k) := thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z) i))
    let v₂ (i : Fin k) := thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (P_c z') i))
    have h1 := (norm_clm_apply_sub_le (fderiv ℝ Q (P_c z)) (fderiv ℝ Q (P_c z')) _ _).trans
      (add_le_add (mul_le_mul ((hDQ_lip _ (hPc_s z) _ (hPc_s z')).trans
        (mul_le_mul_of_nonneg_left (hPc_lip z z') hCQ)) (hbdd_c _ (hPc_K z) lam mu).2.1
        (norm_nonneg _) (by positivity)) (mul_le_mul (hDQ_b _ (hPc_s z')).1
        ((hlip_c _ (hPc_K z) _ (hPc_K z') lam mu).2.1.trans (mul_le_mul_of_nonneg_left
          (hPc_lip z z') hCF.le)) (norm_nonneg _) hCQ))
    have h2 : ‖∑ i : Fin k, fderiv ℝ (fderiv ℝ Q) (P_c z) (v₁ i) (v₁ i) -
        ∑ i : Fin k, fderiv ℝ (fderiv ℝ Q) (P_c z') (v₂ i) (v₂ i)‖ ≤
        (k : ℝ) * (L_Q2 * L_P * C_F ^ 2 + 2 * C_Q * C_F ^ 2 * L_P) * ‖z - z'‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
        (L_Q2 * L_P * C_F ^ 2 + 2 * C_Q * C_F ^ 2 * L_P) * ‖z - z'‖) fun i _ ↦ ?_).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
      have hv1 := (norm_row_le_frobenius _ i).trans (hbdd_c _ (hPc_K z) lam mu).1
      have hv2 := (norm_row_le_frobenius _ i).trans (hbdd_c _ (hPc_K z') lam mu).1
      have hvd : ‖v₁ i - v₂ i‖ ≤ C_F * L_P * ‖z - z'‖ := (thinRow_sub _ _ i).symm ▸
        (norm_row_le_frobenius _ i).trans (((hlip_c _ (hPc_K z) _ (hPc_K z') lam mu).1.trans
          (mul_le_mul_of_nonneg_left (hPc_lip z z') hCF.le)).trans_eq (by ring))
      have hd2 := (hD2Q_lip _ (hPc_s z) _ (hPc_s z')).trans
        (mul_le_mul_of_nonneg_left (hPc_lip z z') hLQ2)
      exact (norm_bilin_apply_sub_bound hCQ hCF.le hCF.le hd2 (hDQ_b _ (hPc_s z')).2
        hv1 hv2 hvd hv1 hvd).trans_eq (by ring)
    exact (norm_add_le _ _).trans (((add_le_add h1 h2).trans_eq (by dsimp [C_b]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  exact ⟨C_hat, hChat, ω_hat, hω_hat, isBellmanIsaacsRegular_univ_of hChat hω_hat hcont
    (fun z l m ↦ ⟨(hbdd z l m).1.trans (le_max_left _ _),
      (hbdd z l m).2.1.trans (le_max_left _ _), (hbdd z l m).2.2.1.trans (le_max_left _ _),
      (hbdd z l m).2.2.2.1.trans (le_max_left _ _), (hbdd z l m).2.2.2.2⟩)
    (fun z z' l m ↦ ⟨(hlip_scf z z' l m).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)), hb_lip z z' l m, (hlip_scf z z' l m).2.1, (hlip_scf z z' l m).2.2⟩)⟩

private lemma clampTwist_rowVec {N : ℕ} {γ : SpatialVec N → SpatialVec N} {r : ℝ} (hr : 0 ≤ r)
    (x : SpatialVec N) (y : ℝ) :
    let z' := clampThin r hr (rowVecToThin x y); let y' := z'.snd
    z'.fst = x ∧ coordTwistMap γ z' = rowVecToThin (x + y' • γ x) y' ∧
      y' ∈ Icc (-r) r ∧ |y'| ≤ |y| :=
  have h1 : (clampThin r hr (rowVecToThin x y)).fst = x := by simp [clampThin_apply]
  ⟨h1, by rw [coordTwistMap_apply, h1], (mem_thinProd_iff.mp (clampThin_mem_strip hr _)).2,
    by simpa [rowVecToThin_snd] using abs_clampThin_snd_le hr (rowVecToThin x y)⟩

/-- Global continuity, `±1` vertical component, and `O(|y|)` asymptotic bounds for
`hatGamma` and `hatBeta`. -/
theorem hatGamma_beta_asymp {N : ℕ} {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ)
    {M_γ : ℝ} (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {β₀ : SpatialVec N → ℝ} {M_β0 C_γ C_β : ℝ} (hCγ : 0 ≤ C_γ) (hCβ : 0 ≤ C_β)
    (hγ_c : ContinuousOn γPlus (thinProd univ (Icc (-r) r)) ∧
      ContinuousOn γMinus (thinProd univ (Icc (-r) r)))
    (hβ_c : ContinuousOn βPlus (thinProd univ (Icc (-r) r)) ∧
      ContinuousOn βMinus (thinProd univ (Icc (-r) r)))
    (hβ₀_lip : ∀ x x', |β₀ x - β₀ x'| ≤ M_β0 * ‖x - x'‖)
    (hγ_snd : ∀ z ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r),
      (γPlus z).snd = 1 ∧ (γMinus z).snd = -1)
    (hasymp : ∀ x : SpatialVec N, ∀ y ∈ Icc (-r) r,
      ‖(γPlus (rowVecToThin x y)).fst - γ x‖ ≤ C_γ * |y| ∧
      ‖(γMinus (rowVecToThin x y)).fst + γ x‖ ≤ C_γ * |y| ∧
      |βPlus (rowVecToThin x y) - β₀ x| ≤ C_β * |y| ∧
      |βMinus (rowVecToThin x y) + β₀ x| ≤ C_β * |y|) :
    Continuous (hatGamma γ r₀ r hr.le γPlus 1) ∧
    Continuous (hatGamma γ r₀ r hr.le γMinus (-1)) ∧
    Continuous (hatBeta γ r hr.le βPlus) ∧ Continuous (hatBeta γ r hr.le βMinus) ∧
    (∀ z, (hatGamma γ r₀ r hr.le γPlus 1 z).snd = 1 ∧
      (hatGamma γ r₀ r hr.le γMinus (-1) z).snd = -1) ∧
    ∃ C_γ' C_β' : ℝ, 0 ≤ C_γ' ∧ 0 ≤ C_β' ∧ ∀ x : SpatialVec N, ∀ y : ℝ,
      ‖(hatGamma γ r₀ r hr.le γPlus 1 (rowVecToThin x y)).fst‖ ≤ C_γ' * |y| ∧
      ‖(hatGamma γ r₀ r hr.le γMinus (-1) (rowVecToThin x y)).fst‖ ≤ C_γ' * |y| ∧
      |hatBeta γ r hr.le βPlus (rowVecToThin x y) - β₀ x| ≤ C_β' * |y| ∧
      |hatBeta γ r hr.le βMinus (rowVecToThin x y) + β₀ x| ≤ C_β' * |y| := by
  have hM0 : 0 ≤ M_γ := (norm_nonneg _).trans (hM₀ 0)
  let Mβ0' := max M_β0 0; have hMβ0' : 0 ≤ Mβ0' := le_max_right _ _
  obtain ⟨hPc_strip, -, hPc_cont, hDQ_c, -, -, -, -, -, -, -, -⟩ :=
    clampTwist_strip_facts hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
  have hγ_one (γb : ThinVec N → ThinVec N) (sgn : ℝ) (hsgn1 : |sgn| ≤ 1)
      (hgc : ContinuousOn γb (thinProd univ (Icc (-r) r)))
      (hgsnd : ∀ z ∈ thinProd (univ : Set (SpatialVec N)) (Icc (-r) r), (γb z).snd = sgn)
      (hga : ∀ x : SpatialVec N, ∀ y ∈ Icc (-r) r,
        ‖(γb (rowVecToThin x y)).fst - sgn • γ x‖ ≤ C_γ * |y|) :
      Continuous (hatGamma γ r₀ r hr.le γb sgn) ∧ ∀ x y,
        ‖(hatGamma γ r₀ r hr.le γb sgn (rowVecToThin x y)).fst‖ ≤ 2 * (C_γ + M_γ ^ 2) * |y| :=
    ⟨by
      have hGeq : hatGamma γ r₀ r hr.le γb sgn = fun z ↦
          rowVecToThin (fderiv ℝ (coordUntwistMap γ r₀)
            (coordTwistMap γ (clampThin r hr.le z))
            (γb (coordTwistMap γ (clampThin r hr.le z)))).fst sgn :=
        funext fun z ↦ hatGamma_apply γ r₀ r hr.le γb sgn z
      rw [hGeq]
      exact continuous_rowVecToThin.comp (((WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.comp
        (hDQ_c.clm_apply (hgc.comp_continuous hPc_cont hPc_strip))).prodMk continuous_const),
    fun x y ↦ by
      obtain ⟨hz'_fst, hPz'_eq, hy'_mem, hy'_le⟩ := clampTwist_rowVec hr.le x y (γ := γ)
      let y' := (clampThin r hr.le (rowVecToThin x y)).snd
      let Pz' := coordTwistMap γ (clampThin r hr.le (rowVecToThin x y))
      let w := fderiv ℝ (coordUntwistMap γ r₀) Pz' (γb Pz')
      have hcomp := fderiv_coordTwistMap_comp_untwist hγ hM₀ hM₁ hM₂ hr hrr₀ hr₀1 hr₀
        (mem_thinProd_iff.mpr ⟨trivial, Icc_subset_Ioo (neg_lt_neg hrr₀) hrr₀ hy'_mem⟩) (γb Pz')
      have hwsnd : w.snd = sgn := by
        have h := congrArg (fun p : ThinVec N ↦ p.snd) hcomp
        rwa [coordTwistDeriv_apply, rowVecToThin_snd, hgsnd Pz' (mem_thinProd_iff.mpr
          ⟨trivial, by dsimp [Pz']; rw [coordTwistMap_snd]; exact hy'_mem⟩)] at h
      have hwfst : w.fst + y' • fderiv ℝ γ x w.fst + sgn • γ x = (γb Pz').fst := by
        have h := congrArg (fun p : ThinVec N ↦ p.fst) hcomp
        rwa [coordTwistDeriv_apply, rowVecToThin_fst, hz'_fst, hwsnd] at h
      have hγ_diff : ‖γ (x + y' • γ x) - γ x‖ ≤ M_γ ^ 2 * |y'| := by
        refine (norm_sub_le_of_fderiv_le (hγ.differentiable (by norm_num)) hM₁ _ x).trans ?_
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm |y'|, sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)) hM0
      have hgap : ‖(γb Pz').fst - sgn • γ x‖ ≤ (C_γ + M_γ ^ 2) * |y'| := by
        rw [show (γb Pz').fst - sgn • γ x = ((γb (rowVecToThin (x + y' • γ x) y')).fst -
          sgn • γ (x + y' • γ x)) + sgn • (γ (x + y' • γ x) - γ x) by
          dsimp only [Pz', y']; rw [hPz'_eq, smul_sub]; abel]
        have hsm : ‖sgn • (γ (x + y' • γ x) - γ x)‖ ≤ M_γ ^ 2 * |y'| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul hsgn1 hγ_diff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (norm_add_le _ _).trans (by linarith [hga (x + y' • γ x) y' hy'_mem])
      have hlin : ‖y' • fderiv ℝ γ x w.fst‖ ≤ (1 / 2) * ‖w.fst‖ := by
        rw [norm_smul, Real.norm_eq_abs]; have hy'_r0 := (abs_le.mpr hy'_mem).trans hrr₀.le
        have h1 : |y'| * ‖fderiv ℝ γ x w.fst‖ ≤ |y'| * (M_γ * ‖w.fst‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ γ x).le_of_opNorm_le (hM₁ x) w.fst) (abs_nonneg _)
        have h2 : |y'| * (M_γ * ‖w.fst‖) ≤ (1 / 2) * ‖w.fst‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hy'_r0 hM0).trans hr₀)
            (norm_nonneg _)
        exact h1.trans h2
      have h1 := norm_sub_le ((γb Pz').fst - sgn • γ x) (y' • fderiv ℝ γ x w.fst)
      rw [show ((γb Pz').fst - sgn • γ x) - y' • fderiv ℝ γ x w.fst = w.fst by
        rw [← hwfst]; abel] at h1
      rw [hatGamma_apply, rowVecToThin_fst]
      exact (by linarith : ‖w.fst‖ ≤ 2 * (C_γ + M_γ ^ 2) * |y'|).trans
        (mul_le_mul_of_nonneg_left hy'_le (by positivity))⟩
  have hβ_one (βb : ThinVec N → ℝ) (sgn : ℝ) (hsgn1 : |sgn| ≤ 1) (hba : ∀ x : SpatialVec N,
      ∀ y ∈ Icc (-r) r, |βb (rowVecToThin x y) - sgn * β₀ x| ≤ C_β * |y|) (x y) :
      |hatBeta γ r hr.le βb (rowVecToThin x y) - sgn * β₀ x| ≤ (C_β + Mβ0' * M_γ) * |y| := by
    obtain ⟨-, hPz'_eq, hy'_mem, hy'_le⟩ := clampTwist_rowVec hr.le x y (γ := γ)
    let y' := (clampThin r hr.le (rowVecToThin x y)).snd
    have hβ₀_diff : |β₀ (x + y' • γ x) - β₀ x| ≤ Mβ0' * M_γ * |y'| := by
      refine ((hβ₀_lip _ x).trans (mul_le_mul_of_nonneg_right (le_max_left M_β0 0)
        (norm_nonneg _))).trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm |y'|, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM₀ x) hMβ0') (abs_nonneg _)
    rw [show hatBeta γ r hr.le βb (rowVecToThin x y) - sgn * β₀ x =
        (βb (rowVecToThin (x + y' • γ x) y') - sgn * β₀ (x + y' • γ x)) +
          sgn * (β₀ (x + y' • γ x) - β₀ x) by dsimp only [y']; rw [hatBeta_apply, hPz'_eq]; ring]
    have hsgn_d : |sgn * (β₀ (x + y' • γ x) - β₀ x)| ≤ Mβ0' * M_γ * |y'| := by
      rw [abs_mul]
      exact (mul_le_mul hsgn1 hβ₀_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact ((abs_add_le _ _).trans (by linarith [hba (x + y' • γ x) y' hy'_mem])).trans
      (mul_le_mul_of_nonneg_left hy'_le (by positivity))
  obtain ⟨hGP_c, hGP_a⟩ := hγ_one γPlus 1 (by norm_num) hγ_c.1 (fun z hz ↦ (hγ_snd z hz).1)
    (fun x y hy ↦ by simpa only [one_smul] using (hasymp x y hy).1)
  obtain ⟨hGM_c, hGM_a⟩ := hγ_one γMinus (-1) (by norm_num) hγ_c.2 (fun z hz ↦ (hγ_snd z hz).2)
    (fun x y hy ↦ by simpa only [neg_one_smul, sub_neg_eq_add] using (hasymp x y hy).2.1)
  have hBeqP : hatBeta γ r hr.le βPlus =
      fun z ↦ βPlus (coordTwistMap γ (clampThin r hr.le z)) :=
    funext fun z ↦ hatBeta_apply γ r hr.le βPlus z
  have hBeqM : hatBeta γ r hr.le βMinus =
      fun z ↦ βMinus (coordTwistMap γ (clampThin r hr.le z)) :=
    funext fun z ↦ hatBeta_apply γ r hr.le βMinus z
  have hBP : ∀ x y, |hatBeta γ r hr.le βPlus (rowVecToThin x y) - β₀ x| ≤
      (C_β + Mβ0' * M_γ) * |y| := fun x y ↦ by
    simpa only [one_mul] using hβ_one βPlus 1 (by norm_num)
      (fun x' y' hy' ↦ by simpa only [one_mul] using (hasymp x' y' hy').2.2.1) x y
  have hBM : ∀ x y, |hatBeta γ r hr.le βMinus (rowVecToThin x y) + β₀ x| ≤
      (C_β + Mβ0' * M_γ) * |y| := fun x y ↦ by
    simpa only [neg_one_mul, sub_neg_eq_add] using hβ_one βMinus (-1) (by norm_num)
      (fun x' y' hy' ↦ by simpa only [neg_one_mul, sub_neg_eq_add] using
        (hasymp x' y' hy').2.2.2) x y
  refine ⟨hGP_c, hGM_c, hBeqP ▸ hβ_c.1.comp_continuous hPc_cont hPc_strip,
    hBeqM ▸ hβ_c.2.comp_continuous hPc_cont hPc_strip,
    fun z ↦ ⟨by rw [hatGamma_apply, rowVecToThin_snd], by rw [hatGamma_apply, rowVecToThin_snd]⟩,
    2 * (C_γ + M_γ ^ 2), C_β + Mβ0' * M_γ, by positivity, by positivity, fun x y ↦
      ⟨hGP_a x y, hGM_a x y, hBP x y, hBM x y⟩⟩

/-- Preserves global ellipticity `IsGlobalEllipticWith` under coordinate pullback from `γ` to
`0`. -/
theorem isGlobalEllipticWith_hatSigma {N k : ℕ} {L M : Type*}
    {γ : SpatialVec N → SpatialVec N} (hγ : ContDiff ℝ 2 γ) {M_γ : ℝ}
    (hM₀ : ∀ x, ‖γ x‖ ≤ M_γ) (hM₁ : ∀ x, ‖fderiv ℝ γ x‖ ≤ M_γ)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ γ) x‖ ≤ M_γ) {r₀ r : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) (hr₀1 : r₀ ≤ 1) (hr₀ : r₀ * M_γ ≤ 1 / 2)
    {Ωhat : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {C_F : ℝ} (hCF : 0 < C_F)
    (hσ_bdd : ∀ x ∈ closure Ωhat, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    {s : SpatialVec N → ℝ} (hglob : IsGlobalEllipticWith Ωhat σ γ s) :
    IsGlobalEllipticWith Ωhat (hatSigma γ r₀ r hr.le σ) 0 s := by
  obtain ⟨hs_cd, hglob_pt⟩ := isGlobalEllipticWith_iff.mp hglob
  refine isGlobalEllipticWith_iff.mpr ⟨hs_cd, fun x hx ↦ ?_⟩
  obtain ⟨c_x, hcx_pos, hcx⟩ := hglob_pt x hx
  let z₀ := rowVecToThin x 0
  let v_hat := (thinSplitEquiv N).symm
    (rowVecToThin (∇ s x) (-⟪∇ s x, (0 : SpatialVec N → SpatialVec N) x⟫_ℝ))
  let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ x⟫_ℝ))
  have hvec_eq (lam : L) (mu : M) :
      Matrix.toEuclideanLin (hatSigma γ r₀ r hr.le σ lam mu z₀) v_hat =
        Matrix.toEuclideanLin (σ lam mu z₀) v := by
    apply WithLp.ofLp_injective 2; ext i
    have hrow (A : Matrix (Fin k) (Fin (N + 1)) ℝ) (w) : (Matrix.toEuclideanLin A w).ofLp i =
        ⟪thinSplitEquiv N (WithLp.toLp 2 (A i)), thinSplitEquiv N w⟫_ℝ := by
      rw [thinSplitEquiv_inner]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hrow, hrow, hatSigma_apply, clampThin_eq_self hr.le (by simpa [z₀, rowVecToThin_snd] using
      hr.le)]; dsimp only [z₀, v_hat, v]
    rw [coordTwistMap_zero_snd, thinSplitEquiv_rowsToThinMatrix_row]
    simp only [LinearIsometryEquiv.apply_symm_apply, Pi.zero_apply, inner_zero_right, neg_zero]
    let u := thinSplitEquiv N (WithLp.toLp 2 (σ lam mu (rowVecToThin x 0) i))
    let u' := fderiv ℝ (coordUntwistMap γ r₀) (rowVecToThin x 0) u
    have hc : coordTwistDeriv γ (rowVecToThin x 0) u' = u := by
      simpa only [coordTwistMap_zero_snd] using fderiv_coordTwistMap_comp_untwist hγ hM₀ hM₁ hM₂
        hr hrr₀ hr₀1 hr₀ (z := rowVecToThin x 0) (mem_thinProd_iff.mpr ⟨trivial, mem_Ioo.mpr
          ⟨by rw [rowVecToThin_snd]; linarith, by rw [rowVecToThin_snd]; linarith⟩⟩) u
    have hsnd : u'.snd = u.snd := by
      have h := congrArg (fun p : ThinVec N ↦ p.snd) hc
      rwa [coordTwistDeriv_apply, rowVecToThin_snd] at h
    have hfst : u'.fst = u.fst - u.snd • γ x := eq_sub_of_add_eq (by
      have h := congrArg (fun p : ThinVec N ↦ p.fst) hc; rwa [coordTwistDeriv_apply,
        rowVecToThin_fst, rowVecToThin_snd, rowVecToThin_fst, zero_smul, add_zero, hsnd] at h)
    change ⟪u', rowVecToThin (∇ s x) 0⟫_ℝ = ⟪u, rowVecToThin (∇ s x) (-⟪∇ s x, γ x⟫_ℝ)⟫_ℝ
    rw [← rowVecToThin_fst_snd u', ← rowVecToThin_fst_snd u, inner_rowVecToThin,
      inner_rowVecToThin, hfst, hsnd, inner_sub_left, real_inner_smul_left, real_inner_comm (γ x)]
    ring
  refine ⟨(c_x / C_F) ^ 2 / (‖v_hat‖ + 1), div_pos (sq_pos_of_pos (div_pos hcx_pos hCF))
    (by positivity), fun lam mu ↦ ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < ‖v_hat‖ + 1)]
  have hfac : c_x / C_F ≤ ‖Matrix.toEuclideanLin (hatSigma γ r₀ r hr.le σ lam mu z₀) v_hat‖ := by
    rw [hvec_eq, div_le_iff₀ hCF]; exact (hcx lam mu).trans ((norm_transpose_mul_self_le
      (σ lam mu z₀) v).trans ((mul_le_mul_of_nonneg_right (hσ_bdd x hx lam mu)
      (norm_nonneg _)).trans_eq (mul_comm _ _)))
  exact (pow_le_pow_left₀ (div_pos hcx_pos hCF).le hfac 2).trans
    ((sq_norm_toEuclideanLin_le (hatSigma γ r₀ r hr.le σ lam mu z₀) v_hat).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))

end PullbackRegularity

end Papers.arxiv_2604_05578
