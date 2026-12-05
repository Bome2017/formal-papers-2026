module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.LogMap

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# GLERP: Grassmann Linear Interpolation on $\mathrm{Gr}(r, m)$

This module formalizes Section 3 (`\label{sec:glerp}`) of Shingyu Leung, *"Geodesic
Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants"*
(`arXiv:2606.16463v1`):

1. **Definition (`glerp`)**: $\mathrm{GLERP}(\mathcal{Y}_0, \mathcal{Y}_1; \tau) =
   \mathrm{Exp}_{\mathcal{Y}_0}(\tau\,\mathrm{Log}_{\mathcal{Y}_0}(\mathcal{Y}_1))$ for
   arbitrary $\tau \in \mathbb{R}$, together with endpoint identities (`glerp_zero`, `glerp_one`,
   `glerp_self`), constant-speed minimizing geodesic identities (`isGeodesicCurve_glerp`,
   `dist_glerp_eq`), and general extrapolation bounds (`dist_glerp_left_le`).
2. **Algorithm 1 and right $O(r)$-invariance** (`glerpMatRep`, `glerpSVDMat`,
   `glerpMatRep_eq_compactSVD`, `glerp_ofOrthonormalCols`, `glerpMatRep_right_orth`):
   computable SVD matrix formula $Z(\tau) = (Y_0 V \cos(\tau \Theta) + U \sin(\tau \Theta)) V^T$
   and basis invariance under $(Y_0 R_0, Y_1 R_1)$ for $R_0, R_1 \in O(r)$.
3. **Local smoothness of GLERP** (`exists_local_normalChart_data`, `contMDiffOn_glerp_nhds`):
   variable-basepoint normal-bundle trivialization and $C^\infty$ dependence of `glerp` near the
   diagonal (used in `GlerpAccuracy` for Proposition 3.2 and Remarks 3.3–3.4).

## Main declarations

* `Papers.«arxiv-2606.16463».glerp`: intrinsic Grassmann linear interpolation
  $\mathrm{Exp}_{\mathcal{X}}(\tau\,\mathrm{Log}_{\mathcal{X}}(\mathcal{Y}))$.
* `Papers.«arxiv-2606.16463».glerpMatRep`, `Papers.«arxiv-2606.16463».glerpSVDMat`,
  `Papers.«arxiv-2606.16463».glerpMatRep_eq_compactSVD`,
  `Papers.«arxiv-2606.16463».glerp_ofOrthonormalCols`: Algorithm 1 matrix representative and
  right $O(r)$-invariance.
* `Papers.«arxiv-2606.16463».exists_local_normalChart_data`,
  `Papers.«arxiv-2606.16463».contMDiffOn_glerp_nhds`: variable-basepoint normal chart data and
  local $C^\infty$ smoothness of `glerp` in all three arguments near the diagonal.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 3 (`\label{sec:glerp}`), Definition 3.1 (`\label{def:glerp}`), Algorithm 1, and
    the local normal-coordinate setup for Proposition 3.2 (`\label{prop:glerp_second_order}`).

## Formalization notes

None.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_16463

section FunctionalCalculusBridge

private lemma isHermitian_transpose_mul_self {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

private lemma eq_of_mul_orth_eq {m r : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (hmul : ∀ k : Fin r, M₁ *ᵥ (fun j ↦ V j k) = M₂ *ᵥ (fun j ↦ V j k)) : M₁ = M₂ := by
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hmat : M₁ * V = M₂ * V := by
    ext i k
    have hk := congrFun (hmul k) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk
  calc M₁ = M₁ * (V * Vᵀ) := by rw [hVV, Matrix.mul_one]
    _ = (M₁ * V) * Vᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (M₂ * V) * Vᵀ := by rw [hmat]
    _ = M₂ * (V * Vᵀ) := Matrix.mul_assoc _ _ _
    _ = M₂ := by rw [hVV, Matrix.mul_one]

private lemma cfc_orth_conj_diagonal {r : ℕ} {V : Matrix (Fin r) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (d : Fin r → ℝ) (f : ℝ → ℝ) :
    cfc f (V * Matrix.diagonal d * Vᵀ) = V * Matrix.diagonal (fun i ↦ f (d i)) * Vᵀ := by
  have hH : (V * Matrix.diagonal d * Vᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  refine eq_of_mul_orth_eq hV fun k ↦ ?_
  let vk : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j ↦ V j k)
  have hVdot : Vᵀ *ᵥ (fun j ↦ V j k) = Pi.single k 1 := by
    ext l
    have h := congrFun (congrFun hV l) k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
      dotProduct, Pi.single_apply, eq_comm] using h
  have hdiag : Matrix.diagonal d *ᵥ Pi.single k (1 : ℝ) = d k • Pi.single k (1 : ℝ) := by
    ext l
    rw [Matrix.mulVec_diagonal]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [Pi.single_eq_of_ne hlk]
  have heig : (V * Matrix.diagonal d * Vᵀ).toEuclideanLin vk = (d k : ℝ) • vk := by
    ext i
    have hmul : (V * Matrix.diagonal d * Vᵀ) *ᵥ (fun j ↦ V j k) =
        d k • (fun j ↦ V j k) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVdot, hdiag,
        Matrix.mulVec_smul, Matrix.mulVec_single]
      ext j
      simp
    have hi := congrFun hmul i
    simpa only [vk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hcfc_vk := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  have hcfc_mulVec : cfc f (V * Matrix.diagonal d * Vᵀ) *ᵥ (fun j ↦ V j k) =
      f (d k) • (fun j ↦ V j k) := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hcfc_vk) i
    simpa only [vk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] using hi
  have hdiag_f : Matrix.diagonal (fun i ↦ f (d i)) *ᵥ Pi.single k (1 : ℝ) =
      f (d k) • Pi.single k (1 : ℝ) := by
    ext l
    rw [Matrix.mulVec_diagonal]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [Pi.single_eq_of_ne hlk]
  have hrhs : (V * Matrix.diagonal (fun i ↦ f (d i)) * Vᵀ) *ᵥ (fun j ↦ V j k) =
      f (d k) • (fun j ↦ V j k) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVdot, hdiag_f,
      Matrix.mulVec_smul, Matrix.mulVec_single]
    ext j
    simp
  rw [hcfc_mulVec, hrhs]

private lemma compactSVD_transpose_mul_self {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℝ}
    {D : Matrix.CompactSVD m r r} (hD : D.IsCompactSVD A) :
    Aᵀ * A = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  calc Aᵀ * A
      = (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) := by
          conv_lhs => rw [hD.2.2.2]
          rfl
    _ = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
            Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [sq]

private lemma compactSVD_cfc_right_eq {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℝ}
    {D : Matrix.CompactSVD m r r} (hD : D.IsCompactSVD A) (f g : ℝ → ℝ)
    (hfg : ∀ x : ℝ, 0 ≤ x → g (x ^ 2) = f x) :
    D.V * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ = cfc g (Aᵀ * A) := by
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  rw [compactSVD_transpose_mul_self hD, cfc_orth_conj_diagonal hV]
  congr 2; congr 1; funext i
  exact (hfg (D.s i) (hD.2.2.1 i)).symm

private lemma compactSVD_cfc_left_right_eq {m r : ℕ} {A : Matrix (Fin m) (Fin r) ℝ}
    {D : Matrix.CompactSVD m r r} (hD : D.IsCompactSVD A) (f g : ℝ → ℝ)
    (hfg : ∀ x : ℝ, 0 ≤ x → g (x ^ 2) * x = f x) :
    D.U * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ = A * cfc g (Aᵀ * A) := by
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  rw [← compactSVD_cfc_right_eq hD (fun x ↦ g (x ^ 2)) g (fun _ _ ↦ rfl)]
  conv_rhs => rw [hD.2.2.2]
  change D.U * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ =
    D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * Matrix.diagonal (fun i ↦ g (D.s i ^ 2)) * D.Vᵀ)
  calc D.U * Matrix.diagonal (fun i ↦ f (D.s i)) * D.Vᵀ
      = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ g (D.s i ^ 2))) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext i
          rw [mul_comm, hfg (D.s i) (hD.2.2.1 i)]
    _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) *
          Matrix.diagonal (fun i ↦ g (D.s i ^ 2)) * D.Vᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal D.s * D.Vᵀ *
          (D.V * Matrix.diagonal (fun i ↦ g (D.s i ^ 2)) * D.Vᵀ) := by
          simp only [Matrix.mul_assoc]

private def cosSqrtKernel (t : ℝ) : ℝ :=
  Real.cos (Real.sqrt t)

private def sincSqrtKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin (Real.sqrt t) / Real.sqrt t

private lemma cosSqrtKernel_sq (x : ℝ) : cosSqrtKernel (x ^ 2) = Real.cos x := by
  rw [cosSqrtKernel, Real.sqrt_sq_eq_abs, Real.cos_abs]

private lemma sincSqrtKernel_sq_mul (x : ℝ) : sincSqrtKernel (x ^ 2) * x = Real.sin x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [sincSqrtKernel]
  · have hsq : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    simp only [sincSqrtKernel, hsq, ↓reduceIte, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 x with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg]
      field_simp [hx0]
    · rw [abs_of_neg hneg, Real.sin_neg]
      field_simp [hx0]

private lemma grassmannExpMat_eq_cfc {m r : ℕ} (hrm : r ≤ m) (Y Δ : Matrix (Fin m) (Fin r) ℝ) :
    grassmannExpMat Y Δ =
      Y * cfc cosSqrtKernel (Δᵀ * Δ) + Δ * cfc sincSqrtKernel (Δᵀ * Δ) := by
  set D := (Matrix.canonicalThinSVD Δ).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD Δ :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD Δ).1.castRank (Nat.min_eq_right hrm)
  rw [grassmannExpMat_eq_of_le hrm]
  change (Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
      D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ = _
  rw [Matrix.add_mul, Matrix.mul_assoc Y D.V, Matrix.mul_assoc Y,
    compactSVD_cfc_right_eq hD Real.cos cosSqrtKernel (fun x _ ↦ cosSqrtKernel_sq x),
    compactSVD_cfc_left_right_eq hD Real.sin sincSqrtKernel (fun x _ ↦ sincSqrtKernel_sq_mul x)]

private lemma grassmannExpMat_eq_signed_svd {m r : ℕ} (hrm : r ≤ m)
    (Y U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (V : Matrix (Fin r) (Fin r) ℝ) (hV : Vᵀ * V = 1) (σ : Fin r → ℝ) :
    grassmannExpMat Y (U * Matrix.diagonal σ * Vᵀ) =
      (Y * V * Matrix.diagonal (fun i ↦ Real.cos (σ i)) +
        U * Matrix.diagonal (fun i ↦ Real.sin (σ i))) * Vᵀ := by
  let Δ := U * Matrix.diagonal σ * Vᵀ
  rw [grassmannExpMat_eq_cfc hrm]
  have hgram : Δᵀ * Δ = V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
    calc Δᵀ * Δ
        = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by
          simp only [Δ, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
            Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [sq]
  rw [hgram, cfc_orth_conj_diagonal hV _ cosSqrtKernel,
    cfc_orth_conj_diagonal hV _ sincSqrtKernel]
  have hc : Matrix.diagonal (fun i ↦ cosSqrtKernel (σ i ^ 2)) =
      Matrix.diagonal (fun i ↦ Real.cos (σ i)) := by
    congr 1; funext i; exact cosSqrtKernel_sq (σ i)
  have hs : Δ * (V * Matrix.diagonal (fun i ↦ sincSqrtKernel (σ i ^ 2)) * Vᵀ) =
      U * Matrix.diagonal (fun i ↦ Real.sin (σ i)) * Vᵀ := by
    calc Δ * (V * Matrix.diagonal (fun i ↦ sincSqrtKernel (σ i ^ 2)) * Vᵀ)
        = U * Matrix.diagonal σ * (Vᵀ * V) *
            Matrix.diagonal (fun i ↦ sincSqrtKernel (σ i ^ 2)) * Vᵀ := by
          simp only [Δ, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal σ * Matrix.diagonal (fun i ↦ sincSqrtKernel (σ i ^ 2))) * Vᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ Real.sin (σ i)) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hsin : Matrix.diagonal (fun i ↦ σ i * sincSqrtKernel (σ i ^ 2)) =
              Matrix.diagonal (fun i ↦ Real.sin (σ i)) := by
            congr 1; funext i; rw [mul_comm]; exact sincSqrtKernel_sq_mul (σ i)
          rw [hsin]
  rw [hc, hs, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

private lemma grassmannExpMat_right_orth_mat {m r : ℕ} (hrm : r ≤ m)
    (Y Δ : Matrix (Fin m) (Fin r) ℝ) (P : Matrix.unitaryGroup (Fin r) ℝ) :
    grassmannExpMat (Y * (P : Matrix (Fin r) (Fin r) ℝ))
        (Δ * (P : Matrix (Fin r) (Fin r) ℝ)) =
      grassmannExpMat Y Δ * (P : Matrix (Fin r) (Fin r) ℝ) := by
  let Pp : Matrix (Fin r) (Fin r) ℝ := (P : Matrix (Fin r) (Fin r) ℝ)
  have hPP : Pp * Ppᵀ = 1 := by
    simpa only [Pp, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.mem_unitaryGroup_iff.1 P.2
  rw [grassmannExpMat_eq_cfc hrm, grassmannExpMat_eq_cfc hrm, Matrix.add_mul]
  have hinter : (Δᵀ * Δ) * Pp = Pp * ((Δ * Pp)ᵀ * (Δ * Pp)) := by
    calc (Δᵀ * Δ) * Pp = (Pp * Ppᵀ) * (Δᵀ * Δ) * Pp := by rw [hPP, Matrix.one_mul]
      _ = Pp * ((Δ * Pp)ᵀ * (Δ * Pp)) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have h1 := (isHermitian_transpose_mul_self Δ).cfc_mul_eq_mul_cfc
    (isHermitian_transpose_mul_self (Δ * Pp)) hinter cosSqrtKernel
  have h2 := (isHermitian_transpose_mul_self Δ).cfc_mul_eq_mul_cfc
    (isHermitian_transpose_mul_self (Δ * Pp)) hinter sincSqrtKernel
  congr 1
  · calc (Y * Pp) * cfc cosSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))
        = Y * (Pp * cfc cosSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))) := Matrix.mul_assoc _ _ _
      _ = Y * (cfc cosSqrtKernel (Δᵀ * Δ) * Pp) := by rw [← h1]
      _ = Y * cfc cosSqrtKernel (Δᵀ * Δ) * Pp := (Matrix.mul_assoc _ _ _).symm
  · calc (Δ * Pp) * cfc sincSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))
        = Δ * (Pp * cfc sincSqrtKernel ((Δ * Pp)ᵀ * (Δ * Pp))) := Matrix.mul_assoc _ _ _
      _ = Δ * (cfc sincSqrtKernel (Δᵀ * Δ) * Pp) := by rw [← h2]
      _ = Δ * cfc sincSqrtKernel (Δᵀ * Δ) * Pp := (Matrix.mul_assoc _ _ _).symm

end FunctionalCalculusBridge

open scoped Matrix.Norms.Frobenius

/-! ### 1. Definition of GLERP, Geodesic Properties, and Distance Bounds (Section 3) -/

/-- **Grassmann linear interpolation (`GLERP`)** (for arbitrary parameter $\tau \in \mathbb{R}$):
$\mathrm{GLERP}(\mathcal{Y}_0, \mathcal{Y}_1; \tau) =
\mathrm{Exp}_{\mathcal{Y}_0}(\tau\,\mathrm{Log}_{\mathcal{Y}_0}(\mathcal{Y}_1))$. -/
@[expose] def glerp {r m : ℕ} (x y : Grassmannian r m) (τ : ℝ) : Grassmannian r m :=
  grassmannExp x (τ • grassmannLog x y)

/-- Definitional expansion of `glerp`. -/
theorem glerp_def {r m : ℕ} (x y : Grassmannian r m) (τ : ℝ) :
    glerp x y τ = grassmannExp x (τ • grassmannLog x y) :=
  rfl

/-- Left endpoint interpolation: $\mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; 0) = \mathcal{X}$. -/
@[simp]
theorem glerp_zero {r m : ℕ} (x y : Grassmannian r m) : glerp x y 0 = x := by
  rw [glerp, zero_smul, grassmannExp_zero]

/-- Self-interpolation identity: $\mathrm{GLERP}(\mathcal{X}, \mathcal{X}; \tau) = \mathcal{X}$
for every $\tau \in \mathbb{R}$. -/
@[simp]
theorem glerp_self {r m : ℕ} (x : Grassmannian r m) (τ : ℝ) : glerp x x τ = x := by
  rw [glerp, grassmannLog_self, smul_zero, grassmannExp_zero]

/-- Right endpoint interpolation: $\mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; 1) = \mathcal{Y}$
whenever all principal angles between $\mathcal{X}$ and $\mathcal{Y}$ are strictly smaller than
$\pi / 2$. -/
theorem glerp_one {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2) : glerp x y 1 = y := by
  rw [glerp, one_smul, grassmannExp_grassmannLog_eq hacute]

/-- Right endpoint interpolation under the distance condition $d_{\mathrm{Gr}}(\mathcal{X},
\mathcal{Y}) < \pi / 2$. -/
theorem glerp_one_of_dist_lt {r m : ℕ} {x y : Grassmannian r m}
    (hdist : dist x y < Real.pi / 2) : glerp x y 1 = y :=
  glerp_one (forall_principalAnglesVec_lt_pi_div_two_of_dist_lt hdist)

/-- The curve $\tau \mapsto \mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; \tau)$ is a Riemannian
geodesic on $\mathrm{Gr}(r, m)$ starting at $\mathcal{X}$ with initial velocity
$\mathrm{Log}_{\mathcal{X}}(\mathcal{Y})$. -/
theorem isGeodesicCurveOnFrom_glerp {r m : ℕ} (x y : Grassmannian r m) :
    TauCeti.Manifold.IsGeodesicCurveOnFrom (GrassmannModel r m) (fun τ : ℝ ↦ glerp x y τ)
      Set.univ x (grassmannLog x y) := by
  have heq : (fun τ : ℝ ↦ glerp x y τ) =
      TauCeti.Manifold.maximalGeodesic (GrassmannModel r m) (Grassmannian r m) x
        (grassmannLog x y) := by
    funext τ
    rw [glerp, grassmannExp_eq_riemannianExp, TauCeti.Manifold.riemannianExp_smul]
  have hgeo : TauCeti.Manifold.geodesicInterval (GrassmannModel r m) (Grassmannian r m) x
      (grassmannLog x y) = Set.univ := by
    ext t
    rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain,
      expDomain_grassmannian_eq_univ x]
    simp
  rw [heq, ← hgeo]
  exact TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic x (grassmannLog x y)

/-- The curve $\tau \mapsto \mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; \tau)$ is a global
Riemannian geodesic on $\mathrm{Gr}(r, m)$. -/
theorem isGeodesicCurve_glerp {r m : ℕ} (x y : Grassmannian r m) :
    TauCeti.Manifold.IsGeodesicCurve (GrassmannModel r m) (fun τ : ℝ ↦ glerp x y τ) :=
  (TauCeti.Manifold.isGeodesicCurveOn_univ).1 (isGeodesicCurveOnFrom_glerp x y).isGeodesicCurveOn

/-- Constant-speed minimizing geodesic distance along `glerp` for $s, t \in [0, 1]$ and acute
principal angles: $d_{\mathrm{Gr}}(\mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; s),
\mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; t)) = |s - t|\, d_{\mathrm{Gr}}(\mathcal{X},
\mathcal{Y})$. -/
theorem dist_glerp_eq {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (glerp x y s) (glerp x y t) = |s - t| * dist x y :=
  dist_grassmannExp_smul_grassmannLog_eq hacute hs ht

/-- General distance bound for geodesic extrapolation along `glerp`: for any $\tau \in \mathbb{R}$
and acute principal angles,
$d_{\mathrm{Gr}}(\mathcal{X}, \mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; \tau)) \le
|\tau|\, d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem dist_glerp_left_le {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2) (τ : ℝ) :
    dist x (glerp x y τ) ≤ |τ| * dist x y :=
  dist_grassmannExp_smul_grassmannLog_le hacute τ

/-- Distance from `glerp x y τ` to the right endpoint for $\tau \in [0, 1]$ and acute principal
angles: $d_{\mathrm{Gr}}(\mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; \tau), \mathcal{Y}) =
(1 - \tau)\, d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y})$. -/
theorem dist_glerp_right_eq {r m : ℕ} {x y : Grassmannian r m}
    (hacute : ∀ j : Fin r, principalAnglesVec x y j < Real.pi / 2)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    dist (glerp x y τ) y = (1 - τ) * dist x y := by
  have h := dist_glerp_eq hacute hτ ⟨zero_le_one, le_rfl⟩
  rw [glerp_one hacute] at h
  have habs : |τ - 1| = 1 - τ := (abs_of_nonpos (sub_nonpos.2 hτ.2)).trans (by ring)
  rwa [habs] at h

/-! ### 2. Computable SVD Formula (Algorithm 1) and Right $O(r)$-Invariance -/

/-- Matrix representative of `GLERP` computed via `grassmannExpMat` and `grassmannLogMat`. -/
@[expose] def glerpMatRep {m r : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (τ : ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  grassmannExpMat Y₀ (τ • grassmannLogMat Y₀ Y₁)

theorem glerpMatRep_def {m r : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (τ : ℝ) :
    glerpMatRep Y₀ Y₁ τ = grassmannExpMat Y₀ (τ • grassmannLogMat Y₀ Y₁) :=
  rfl

/-- Explicit thin-SVD representative
$Z(\tau) = (Y_0 V \cos(\tau \Theta) + U \sin(\tau \Theta)) V^T$, where $\Theta = \arctan(\Sigma)$
for a compact SVD $D = U \Sigma V^T$ of $Y_1 (Y_0^T Y_1)^{-1} - Y_0$. -/
@[expose] def glerpSVDMat {m r : ℕ} (Y₀ : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix.CompactSVD m r r) (τ : ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  (Y₀ * D.V * Matrix.diagonal (fun i ↦ Real.cos (τ * Real.arctan (D.s i))) +
    D.U * Matrix.diagonal (fun i ↦ Real.sin (τ * Real.arctan (D.s i)))) * D.Vᵀ

theorem glerpSVDMat_def {m r : ℕ} (Y₀ : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix.CompactSVD m r r) (τ : ℝ) :
    glerpSVDMat Y₀ D τ =
      (Y₀ * D.V * Matrix.diagonal (fun i ↦ Real.cos (τ * Real.arctan (D.s i))) +
        D.U * Matrix.diagonal (fun i ↦ Real.sin (τ * Real.arctan (D.s i)))) * D.Vᵀ :=
  rfl

/-- Whenever $Y_0^T Y_0 = I_r$ and $Y_0^T Y_1$ is invertible, `glerpMatRep Y₀ Y₁ τ` has
orthonormal columns for every $\tau \in \mathbb{R}$. -/
theorem glerpMatRep_orthonormal {m r : ℕ} {Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ}
    (hY₀ : Y₀ᵀ * Y₀ = 1) (hunit : IsUnit (Y₀ᵀ * Y₁)) (τ : ℝ) :
    (glerpMatRep Y₀ Y₁ τ)ᵀ * glerpMatRep Y₀ Y₁ τ = 1 := by
  have horth : Y₀ᵀ * (τ • grassmannLogMat Y₀ Y₁) = 0 := by
    rw [Matrix.mul_smul, grassmannLogMat_orth hY₀ hunit, smul_zero]
  exact grassmannExpMat_orthonormal hY₀ horth

/-- **Thin-SVD equality for `GLERP`**: for any orthonormal $Y_0, Y_1$ with $Y_0^T Y_1$ invertible
and any compact SVD $D = U \Sigma V^T$ of $A = Y_1 (Y_0^T Y_1)^{-1} - Y_0$, `glerpMatRep Y₀ Y₁ τ`
equals $(Y_0 V \cos(\tau \arctan \Sigma) + U \sin(\tau \arctan \Sigma)) V^T$ for every
$\tau \in \mathbb{R}$. -/
theorem glerpMatRep_eq_compactSVD {m r : ℕ} (hrm : r ≤ m)
    (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ) (D : Matrix.CompactSVD m r r)
    (hD : D.IsCompactSVD (grassmannLogDisplacement Y₀ Y₁)) (τ : ℝ) :
    glerpMatRep Y₀ Y₁ τ = glerpSVDMat Y₀ D τ := by
  have hlog : grassmannLogMat Y₀ Y₁ =
      D.U * Matrix.diagonal (fun i ↦ Real.arctan (D.s i)) * D.Vᵀ :=
    grassmannLogMat_eq_compactSVD hrm Y₀ Y₁ D hD
  have hsmul : τ • grassmannLogMat Y₀ Y₁ =
      D.U * Matrix.diagonal (fun i ↦ τ * Real.arctan (D.s i)) * D.Vᵀ := by
    rw [hlog]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  rw [glerpMatRep, hsmul, glerpSVDMat]
  exact grassmannExpMat_eq_signed_svd hrm Y₀ D.U hU D.V hV _

/-- Matrix representative evaluation of intrinsic `glerp`: whenever $Y_0^T Y_1$ is invertible,
$\mathrm{GLERP}(\mathrm{span}(Y_0), \mathrm{span}(Y_1); \tau) =
\mathrm{span}(\mathrm{glerpMatRep}\ Y_0\ Y_1\ \tau)$. -/
theorem glerp_ofOrthonormalCols {r m : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ)
    (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1) (hunit : IsUnit (Y₀ᵀ * Y₁)) (τ : ℝ) :
    glerp (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) τ =
      TauCeti.finiteGrassmannian.ofOrthonormalCols (glerpMatRep Y₀ Y₁ τ)
        (glerpMatRep_orthonormal hY₀ hunit τ) := by
  set x₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀
  set y₀ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
  let v : TangentSpace (GrassmannModel r m) x₀ := τ • grassmannLog x₀ y₀
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY₀
  let D := (Matrix.canonicalThinSVD (tangentSpaceEquiv Y₀ hY₀ v).val).castRank
    (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD (tangentSpaceEquiv Y₀ hY₀ v).val :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (Nat.min_eq_right hrm)
  have hv_val : (tangentSpaceEquiv Y₀ hY₀ v).val = τ • grassmannLogMat Y₀ Y₁ := by
    change (tangentSpaceEquiv Y₀ hY₀ (τ • grassmannLog x₀ y₀)).val = τ • grassmannLogMat Y₀ Y₁
    rw [map_smul, HorizontalTangent.val_smul, grassmannLog_ofOrthonormalCols Y₀ Y₁ hY₀ hY₁ hunit]
  rw [glerp, (grassmannExp_ofOrthonormalCols Y₀ hY₀ v D hD).1]
  congr 1
  rw [glerpMatRep, hv_val]

/-- Thin-SVD evaluation in terms of an explicit compact SVD of $Y_1 (Y_0^T Y_1)^{-1} - Y_0$:
$\mathrm{GLERP}(\mathrm{span}(Y_0), \mathrm{span}(Y_1); \tau) = \mathrm{span}(Z(\tau))$. -/
theorem glerp_ofOrthonormalCols_svd {r m : ℕ} (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ)
    (hY₀ : Y₀ᵀ * Y₀ = 1) (hY₁ : Y₁ᵀ * Y₁ = 1) (hunit : IsUnit (Y₀ᵀ * Y₁))
    (D : Matrix.CompactSVD m r r) (hD : D.IsCompactSVD (grassmannLogDisplacement Y₀ Y₁))
    (τ : ℝ) :
    glerp (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₀ hY₀)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁) τ =
      TauCeti.finiteGrassmannian.ofOrthonormalCols (glerpSVDMat Y₀ D τ) (by
        rw [← glerpMatRep_eq_compactSVD (rank_le_of_orthonormalCols hY₀) Y₀ Y₁ D hD τ]
        exact glerpMatRep_orthonormal hY₀ hunit τ) := by
  rw [glerp_ofOrthonormalCols Y₀ Y₁ hY₀ hY₁ hunit τ]
  congr 1
  exact glerpMatRep_eq_compactSVD (rank_le_of_orthonormalCols hY₀) Y₀ Y₁ D hD τ

/-- Right $O(r)$-invariance of the `GLERP` matrix representation: replacing $(Y_0, Y_1)$ by
$(Y_0 R_0, Y_1 R_1)$ multiplies `glerpMatRep` on the right by $R_0$ and hence spans the same
subspace in $\mathrm{Gr}(r, m)$. -/
theorem glerpMatRep_right_orth {m r : ℕ} (hrm : r ≤ m) (Y₀ Y₁ : Matrix (Fin m) (Fin r) ℝ)
    (hunit : IsUnit (Y₀ᵀ * Y₁)) (R₀ R₁ : Matrix.unitaryGroup (Fin r) ℝ) (τ : ℝ) :
    glerpMatRep (Y₀ * (R₀ : Matrix (Fin r) (Fin r) ℝ))
        (Y₁ * (R₁ : Matrix (Fin r) (Fin r) ℝ)) τ =
      glerpMatRep Y₀ Y₁ τ * (R₀ : Matrix (Fin r) (Fin r) ℝ) := by
  rw [glerpMatRep, glerpMatRep, grassmannLogMat_right_orth hrm Y₀ Y₁ hunit R₀ R₁,
    ← Matrix.smul_mul]
  exact grassmannExpMat_right_orth_mat hrm Y₀ (τ • grassmannLogMat Y₀ Y₁) R₀

/-! ### 3. Local Smoothness of GLERP in Normal Coordinates -/

private lemma totalSpace_snd_cast_eq {r m : ℕ} {p : Grassmannian r m}
    (z : TangentBundle (GrassmannModel r m) (Grassmannian r m)) (hp : z.proj = p) :
    ∃ v : TangentSpace (GrassmannModel r m) p,
      z = TotalSpace.mk' (GrassmannModelSpace r m) p v ∧ ‖v‖ = ‖z.2‖ := by
  obtain ⟨q, w⟩ := z
  cases hp
  exact ⟨w, rfl, rfl⟩

/-- Local $C^\infty$ bundle representation around any $p_0 \in \mathrm{Gr}(r, m)$: there exist an
open chart ball $U_E \subset \mathbb{R}^{r(m-r)}$ containing a compact convex ball
$B_0 = \overline{B}(u_0, \rho_0)$ whose chart inverse image covers a neighborhood $V_0$ of $p_0$,
a $C^\infty$ coordinate logarithm `logChart : E × E → E`, and a $C^\infty$ base-dependent
exponential `expChart : E × E → Gr(r, m)` representing `grassmannLog` and `glerp`. -/
theorem exists_local_normalChart_data {r m : ℕ} (p₀ : Grassmannian r m) :
    let c := chartAt (GrassmannModelSpace r m) p₀
    ∃ (r₁ ρ₀ : ℝ) (V₀ : Set (Grassmannian r m))
      (logChart : GrassmannModelSpace r m × GrassmannModelSpace r m → GrassmannModelSpace r m)
      (expChart : GrassmannModelSpace r m × GrassmannModelSpace r m → Grassmannian r m),
      0 < r₁ ∧ r₁ ≤ Real.pi / 2 ∧ 0 < ρ₀ ∧ IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      V₀ ⊆ c.source ∧
      c '' V₀ = Metric.ball (c p₀) ρ₀ ∧
      Metric.closedBall (c p₀) ρ₀ ⊆ Metric.ball (c p₀) (2 * ρ₀) ∧
      Metric.ball (c p₀) (2 * ρ₀) ⊆ c.target ∧
      (∀ u ∈ Metric.ball (c p₀) (2 * ρ₀),
        TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m)
          (c.symm u) (Metric.ball 0 r₁)) ∧
      ContDiffOn ℝ ∞ logChart
        (Metric.ball (c p₀) (2 * ρ₀) ×ˢ Metric.ball (c p₀) (2 * ρ₀)) ∧
      ContMDiffOn (𝓘(ℝ, GrassmannModelSpace r m).prod 𝓘(ℝ, GrassmannModelSpace r m))
        (GrassmannModel r m) ∞ expChart
        (Metric.ball (c p₀) (2 * ρ₀) ×ˢ Set.univ) ∧
      (∀ u ∈ Metric.ball (c p₀) (2 * ρ₀), ∀ v ∈ Metric.ball (c p₀) (2 * ρ₀),
        dist (c.symm u) (c.symm v) < r₁) ∧
      (∀ u ∈ Metric.ball (c p₀) (2 * ρ₀), logChart (u, u) = 0) ∧
      (∀ u ∈ Metric.ball (c p₀) (2 * ρ₀), ∀ v ∈ Metric.ball (c p₀) (2 * ρ₀),
        expChart (u, logChart (u, v)) = c.symm v ∧
        ∀ τ : ℝ, expChart (u, τ • logChart (u, v)) = glerp (c.symm u) (c.symm v) τ) := by
  classical
  let M := Grassmannian r m
  let I := GrassmannModel r m
  let E := GrassmannModelSpace r m
  let c := chartAt E p₀
  let triv := trivializationAt E (TangentSpace I) p₀
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let e := triv.toPartialDiffeomorph I ∞
  obtain ⟨r₀, hr₀, W₀, hW₀, hnorm_W₀⟩ :=
    TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) p₀
  let r₁ := min r₀ (Real.pi / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁_pi : r₁ ≤ Real.pi / 2 := min_le_right _ _
  have hloc :=
    TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) (M := M) p₀
  let Φ := hloc.localInverse
  let z₀ : TangentBundle I M := zeroSection E (TangentSpace I) p₀
  have hExp : (z₀.proj, TauCeti.Manifold.riemannianExp I M z₀.proj z₀.2) = (p₀, p₀) := by
    simp [z₀, zeroSection, TauCeti.Manifold.riemannianExp_zero]
  have hpp_src : (p₀, p₀) ∈ Φ.source := by
    rw [← hExp]; exact hloc.localInverse_mem_source
  have hΦ_pp : Φ (p₀, p₀) = z₀ := by
    rw [← hExp]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hΦ_contAt : ContinuousAt Φ (p₀, p₀) :=
    hloc.contMDiffOn_localInverse.continuousOn.continuousAt
      (hloc.localInverse_open_source.mem_nhds hpp_src)
  have hnorm_cont : Continuous fun z : TangentBundle I M ↦ ‖z.2‖ :=
    TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)
  have hev_norm : ∀ᶠ p : M × M in 𝓝 (p₀, p₀), ‖(Φ p).2‖ < r₁ := by
    have hcont : ContinuousAt (fun p : M × M ↦ ‖(Φ p).2‖) (p₀, p₀) :=
      hnorm_cont.continuousAt.comp hΦ_contAt
    have h0 : ‖(Φ (p₀, p₀)).2‖ < r₁ := by
      rw [hΦ_pp]
      change ‖(0 : TangentSpace I p₀)‖ < r₁
      simpa only [norm_zero] using hr₁
    exact hcont (isOpen_Iio.mem_nhds h0)
  have hev_src : ∀ᶠ p : M × M in 𝓝 (p₀, p₀), p ∈ Φ.source :=
    hloc.localInverse_open_source.mem_nhds hpp_src
  have hev_all : {p : M × M | p ∈ Φ.source ∧ ‖(Φ p).2‖ < r₁} ∈ 𝓝 (p₀, p₀) :=
    hev_src.and hev_norm
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hev_all
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev_all
  have hmem_nhds : (P ∩ Q ∩ W₀ ∩ c.source) ∈ 𝓝 p₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hP hQ) hW₀)
      (c.open_source.mem_nhds (mem_chart_source E p₀))
  obtain ⟨V_big, hV_sub, hV_open, hp₀_V⟩ := mem_nhds_iff.1 hmem_nhds
  have hcV_open : IsOpen (c '' V_big) := by
    have hV_src : V_big ⊆ c.source := fun x hx ↦ (hV_sub hx).2
    exact c.isOpen_image_of_subset_source hV_open hV_src
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.1 hcV_open (c p₀) ⟨p₀, hp₀_V, rfl⟩
  let ρ₀ := δ / 2
  have hρ₀ : 0 < ρ₀ := half_pos hδ
  let U_E := Metric.ball (c p₀) (2 * ρ₀)
  have hUE_sub : U_E ⊆ c '' V_big := by
    intro u hu
    apply hδ_ball
    simpa [U_E, ρ₀, two_mul, add_halves] using hu
  have hUE_target : U_E ⊆ c.target := fun u hu ↦ by
    obtain ⟨x, hxV, hxu⟩ := hUE_sub hu
    rw [← hxu]
    exact c.map_source (hV_sub hxV).2
  have hUE_symm : ∀ u ∈ U_E, c.symm u ∈ V_big := fun u hu ↦ by
    obtain ⟨x, hxV, hxu⟩ := hUE_sub hu
    rw [← hxu, c.left_inv (hV_sub hxV).2]
    exact hxV
  let V₀ := c.source ∩ c ⁻¹' Metric.ball (c p₀) ρ₀
  have hV₀_open : IsOpen V₀ :=
    c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hp₀_V₀ : p₀ ∈ V₀ := ⟨mem_chart_source E p₀, Metric.mem_ball_self hρ₀⟩
  have hV₀_sub : V₀ ⊆ c.source := fun _ h ↦ h.1
  have hcV₀ : c '' V₀ = Metric.ball (c p₀) ρ₀ := by
    ext u
    simp only [V₀, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hu
      have hu' : u ∈ U_E := Metric.ball_subset_ball (by linarith) hu
      refine ⟨c.symm u, ⟨c.map_target (hUE_target hu'), ?_⟩, c.right_inv (hUE_target hu')⟩
      rwa [c.right_inv (hUE_target hu')]
  let logChart : E × E → E := fun p ↦ (triv (Φ (c.symm p.1, c.symm p.2))).2
  let expChart : E × E → M := fun p ↦
    let z := e.symm (c.symm p.1, p.2)
    TauCeti.Manifold.riemannianExp I M z.proj z.2
  have hnorm_dom : ∀ u ∈ U_E,
      TauCeti.Manifold.IsNormalDomain I M (c.symm u) (Metric.ball 0 r₁) := fun u hu ↦
    (hnorm_W₀ (c.symm u) (hV_sub (hUE_symm u hu)).1.2).1.ball
      (Metric.ball_subset_ball (min_le_left _ _)) hr₁
  have hPhi_props : ∀ u ∈ U_E, ∀ v ∈ U_E,
      Φ (c.symm u, c.symm v) = TotalSpace.mk' E (c.symm u) (grassmannLog (c.symm u) (c.symm v)) ∧
      ‖grassmannLog (c.symm u) (c.symm v)‖ < r₁ := fun u hu v hv ↦ by
    have hxu := hV_sub (hUE_symm u hu)
    have hxv := hV_sub (hUE_symm v hv)
    have hmem : (c.symm u, c.symm v) ∈ Φ.source ∧ ‖(Φ (c.symm u, c.symm v)).2‖ < r₁ :=
      hPQ (Set.mk_mem_prod hxu.1.1.1 hxv.1.1.2)
    have hright := hloc.localInverse_right_inv hmem.1
    have hproj : (Φ (c.symm u, c.symm v)).proj = c.symm u := congrArg Prod.fst hright
    have hexp_eq : TauCeti.Manifold.riemannianExp I M (Φ (c.symm u, c.symm v)).proj
        (Φ (c.symm u, c.symm v)).2 = c.symm v := congrArg Prod.snd hright
    obtain ⟨w, hΦ_eq, hw_norm⟩ := totalSpace_snd_cast_eq (Φ (c.symm u, c.symm v)) hproj
    have hexp_w : TauCeti.Manifold.riemannianExp I M (c.symm u) w = c.symm v :=
      (congrArg (fun z : TangentBundle I M ↦
        TauCeti.Manifold.riemannianExp I M z.proj z.2) hΦ_eq).symm.trans hexp_eq
    have hw_lt : ‖w‖ < r₁ := hw_norm.symm ▸ hmem.2
    have hw_ball : w ∈ Metric.ball (0 : TangentSpace I (c.symm u)) r₁ :=
      mem_ball_zero_iff.2 hw_lt
    have hw_rlog :
        TauCeti.Manifold.riemannianLog I M (c.symm u) (Metric.ball 0 r₁) (c.symm v) = w := by
      rw [← hexp_w]
      exact (hnorm_dom u hu).riemannianLog_riemannianExp hw_ball
    have hy_mem : c.symm v ∈ TauCeti.Manifold.riemannianExp I M (c.symm u) '' Metric.ball 0 r₁ :=
      ⟨w, hw_ball, hexp_w⟩
    have hw_glog : grassmannLog (c.symm u) (c.symm v) = w := by
      rw [grassmannLog_eq_riemannianLog_of_norm_lt hy_mem (hw_rlog ▸ hw_lt.trans_le hr₁_pi),
        hw_rlog]
    exact ⟨by rw [hΦ_eq, hw_glog], hw_glog ▸ hw_lt⟩
  have hlogChart_smooth : ContDiffOn ℝ ∞ logChart (U_E ×ˢ U_E) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hc_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm U_E :=
      (contMDiffOn_chart_symm (I := I) (x := p₀)).mono hUE_target
    have hfst : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (Prod.fst : E × E → E) (U_E ×ˢ U_E) :=
      (ContinuousLinearMap.fst ℝ E E).contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (Prod.snd : E × E → E) (U_E ×ˢ U_E) :=
      (ContinuousLinearMap.snd ℝ E E).contMDiffOn
    have hprod_map : ContMDiffOn 𝓘(ℝ, E × E) (I.prod I) ∞
        (fun p : E × E ↦ (c.symm p.1, c.symm p.2)) (U_E ×ˢ U_E) :=
      (hc_symm.comp hfst (fun _ h ↦ h.1)).prodMk (hc_symm.comp hsnd (fun _ h ↦ h.2))
    have hmaps_Phi : Set.MapsTo (fun p : E × E ↦ (c.symm p.1, c.symm p.2))
        (U_E ×ˢ U_E) Φ.source := fun p hp ↦
      (hPQ (Set.mk_mem_prod (hV_sub (hUE_symm p.1 hp.1)).1.1.1
        (hV_sub (hUE_symm p.2 hp.2)).1.1.2)).1
    have hPhi_comp : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞
        (fun p : E × E ↦ Φ (c.symm p.1, c.symm p.2)) (U_E ×ˢ U_E) :=
      hloc.contMDiffOn_localInverse.comp hprod_map hmaps_Phi
    have hmaps_triv : Set.MapsTo (fun p : E × E ↦ Φ (c.symm p.1, c.symm p.2))
        (U_E ×ˢ U_E) e.source := fun p hp ↦ by
      rw [Bundle.Trivialization.toPartialDiffeomorph_source, triv.source_eq, Set.mem_preimage]
      dsimp only
      rw [(hPhi_props p.1 hp.1 p.2 hp.2).1, TangentBundle.trivializationAt_baseSet]
      exact c.map_target (hUE_target hp.1)
    have htriv_snd : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun z : TangentBundle I M ↦ (triv z).2)
        e.source := by
      have he : ContMDiffOn I.tangent (I.prod 𝓘(ℝ, E)) ∞ e e.source := e.contMDiffOn
      have h2 : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun z ↦ (e z).2) e.source :=
        contMDiff_snd.comp_contMDiffOn he
      refine h2.congr fun z _ ↦ ?_
      rw [Bundle.Trivialization.coe_toPartialDiffeomorph]
    exact htriv_snd.comp hPhi_comp hmaps_triv
  have hexpChart_smooth : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I ∞ expChart (U_E ×ˢ Set.univ) := by
    have hc_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm U_E :=
      (contMDiffOn_chart_symm (I := I) (x := p₀)).mono hUE_target
    have hfst : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (Prod.fst : E × E → E) (U_E ×ˢ Set.univ) :=
      contMDiffOn_fst
    have hpair : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : E × E ↦ (c.symm p.1, p.2)) (U_E ×ˢ Set.univ) :=
      (hc_symm.comp hfst (fun _ h ↦ h.1)).prodMk contMDiffOn_snd
    have hmaps_tgt : Set.MapsTo (fun p : E × E ↦ (c.symm p.1, p.2))
        (U_E ×ˢ Set.univ) e.target := fun p hp ↦ by
      rw [Bundle.Trivialization.toPartialDiffeomorph_target, triv.target_eq,
        TangentBundle.trivializationAt_baseSet]
      exact ⟨c.map_target (hUE_target hp.1), Set.mem_univ _⟩
    have he_symm : ContMDiffOn (I.prod 𝓘(ℝ, E)) I.tangent ∞ e.symm e.target :=
      e.symm.contMDiffOn
    have htb : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I.tangent ∞
        (fun p : E × E ↦ e.symm (c.symm p.1, p.2)) (U_E ×ˢ Set.univ) :=
      he_symm.comp hpair hmaps_tgt
    have hexp_tb : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ TauCeti.Manifold.riemannianExp I M z.proj z.2) := by
      have h := TauCeti.Manifold.contMDiffOn_prodMk_proj_riemannianExp (I := I) (M := M)
      have huniv : {z : TangentBundle I M | z.2 ∈ TauCeti.Manifold.expDomain I M z.proj} =
          Set.univ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [expDomain_grassmannian_eq_univ]
        trivial
      rw [huniv, contMDiffOn_univ] at h
      exact contMDiff_snd.comp h
    exact hexp_tb.comp_contMDiffOn htb
  have hdist_lt : ∀ u ∈ U_E, ∀ v ∈ U_E, dist (c.symm u) (c.symm v) < r₁ := fun u hu v hv ↦ by
    have hz := (hPhi_props u hu v hv).1
    have hexp_v : TauCeti.Manifold.riemannianExp I M (c.symm u)
        (grassmannLog (c.symm u) (c.symm v)) = c.symm v := by
      have hright := hloc.localInverse_right_inv
        (hPQ (Set.mk_mem_prod (hV_sub (hUE_symm u hu)).1.1.1
          (hV_sub (hUE_symm v hv)).1.1.2)).1
      have h1' : TauCeti.Manifold.riemannianExp I M (Φ (c.symm u, c.symm v)).proj
          (Φ (c.symm u, c.symm v)).2 = c.symm v := congrArg Prod.snd hright
      exact (congrArg (fun z : TangentBundle I M ↦
        TauCeti.Manifold.riemannianExp I M z.proj z.2) hz).symm.trans h1'
    rw [← hexp_v, (hnorm_dom u hu).dist_riemannianExp_eq_of_mem_ball
      (Metric.ball_subset_ball le_rfl) (mem_ball_zero_iff.2 (hPhi_props u hu v hv).2)]
    exact (hPhi_props u hu v hv).2
  have hlog_exp_eq : ∀ u ∈ U_E, ∀ v ∈ U_E,
      expChart (u, logChart (u, v)) = c.symm v ∧
      ∀ τ : ℝ, expChart (u, τ • logChart (u, v)) = glerp (c.symm u) (c.symm v) τ := by
    intro u hu v hv
    have hx_mem : c.symm u ∈ triv.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact c.map_target (hUE_target hu)
    have hz := (hPhi_props u hu v hv).1
    have htriv_snd_lin : ∀ (w : TangentSpace I (c.symm u)) (τ : ℝ),
        e.symm (c.symm u, τ • (triv (TotalSpace.mk' E (c.symm u) w)).2) =
          TotalSpace.mk' E (c.symm u) (τ • w) := fun w τ ↦ by
      have hsymm : e.symm (c.symm u, τ • (triv (TotalSpace.mk' E (c.symm u) w)).2) =
          triv.toOpenPartialHomeomorph.symm
            ⟨c.symm u, τ • (triv (TotalSpace.mk' E (c.symm u) w)).2⟩ :=
        Bundle.Trivialization.toPartialDiffeomorph_symm_apply (IB := I) (n := ∞) triv _
      rw [hsymm, Bundle.Trivialization.symm_apply_eq_mk_continuousLinearEquivAt_symm
        (R := ℝ) (e := triv) _ hx_mem]
      congr 1
      have hlin : (triv (TotalSpace.mk' E (c.symm u) w)).2 =
          triv.continuousLinearEquivAt ℝ (c.symm u) hx_mem w := rfl
      rw [hlin, ← (triv.continuousLinearEquivAt ℝ (c.symm u) hx_mem).map_smul,
        ContinuousLinearEquiv.symm_apply_apply]
    have hτ : ∀ τ : ℝ, expChart (u, τ • logChart (u, v)) = glerp (c.symm u) (c.symm v) τ := by
      intro τ
      have hlog_eq : logChart (u, v) =
          (triv (TotalSpace.mk' E (c.symm u) (grassmannLog (c.symm u) (c.symm v)))).2 := by
        dsimp only [logChart]; rw [hz]
      dsimp only [expChart]
      rw [hlog_eq, htriv_snd_lin (grassmannLog (c.symm u) (c.symm v)) τ, glerp,
        grassmannExp_eq_riemannianExp]
    have h1 := hτ 1
    rw [one_smul, glerp_one_of_dist_lt ((hdist_lt u hu v hv).trans_le hr₁_pi)] at h1
    exact ⟨h1, hτ⟩
  have hlog_self : ∀ u ∈ U_E, logChart (u, u) = 0 := fun u hu ↦ by
    have hx_mem : c.symm u ∈ triv.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact c.map_target (hUE_target hu)
    dsimp only [logChart]
    rw [(hPhi_props u hu u hu).1, grassmannLog_self]
    exact (triv.continuousLinearEquivAt ℝ (c.symm u) hx_mem).map_zero
  refine ⟨r₁, ρ₀, V₀, logChart, expChart, hr₁, hr₁_pi, hρ₀, hV₀_open, hp₀_V₀, hV₀_sub, hcV₀,
    Metric.closedBall_subset_ball (by linarith), hUE_target, hnorm_dom, hlogChart_smooth,
    hexpChart_smooth, hdist_lt, hlog_self, hlog_exp_eq⟩

/-- **Local $C^\infty$ smoothness of `glerp`**: around every point $p_0 \in \mathrm{Gr}(r, m)$
there is an open neighborhood $V_0 \ni p_0$ such that all pairs in $V_0$ lie within normal-ball
distance $< \pi / 2$ (with a uniform normal-ball radius $r_1 \le \pi / 2$) and the map
$(\mathcal{X}, \mathcal{Y}, \tau) \mapsto \mathrm{GLERP}(\mathcal{X}, \mathcal{Y}; \tau)$ is
$C^\infty$ on $(V_0 \times V_0) \times \mathbb{R}$. -/
theorem contMDiffOn_glerp_nhds {r m : ℕ} (p₀ : Grassmannian r m) :
    ∃ (r₁ : ℝ) (V₀ : Set (Grassmannian r m)),
      0 < r₁ ∧ r₁ ≤ Real.pi / 2 ∧ IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      (∀ x ∈ V₀, TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m)
        x (Metric.ball 0 r₁)) ∧
      (∀ x ∈ V₀, ∀ y ∈ V₀, dist x y < r₁) ∧
      ContMDiffOn ((GrassmannModel r m).prod (GrassmannModel r m) |>.prod 𝓘(ℝ))
        (GrassmannModel r m) ∞
        (fun z : (Grassmannian r m × Grassmannian r m) × ℝ ↦ glerp z.1.1 z.1.2 z.2)
        ((V₀ ×ˢ V₀) ×ˢ Set.univ) := by
  let M := Grassmannian r m
  let I := GrassmannModel r m
  let E := GrassmannModelSpace r m
  let c := chartAt E p₀
  obtain ⟨r₁, ρ₀, V₀, logChart, expChart, hr₁, hr₁_pi, _, hV₀_open, hp₀_V₀, hV₀_sub, hcV₀,
    hB_sub, _, hnorm_dom, hlog_smooth, hexp_smooth, hdist_lt, _, hlog_exp⟩ :=
    exists_local_normalChart_data p₀
  have hV₀_ball : ∀ x ∈ V₀, c x ∈ Metric.ball (c p₀) (2 * ρ₀) := fun x hx ↦ by
    have hmem : c x ∈ Metric.ball (c p₀) ρ₀ := hcV₀ ▸ ⟨x, hx, rfl⟩
    exact hB_sub (Metric.ball_subset_closedBall hmem)
  refine ⟨r₁, V₀, hr₁, hr₁_pi, hV₀_open, hp₀_V₀, ?_, ?_, ?_⟩
  · intro x hx
    have hsymm : c.symm (c x) = x := c.left_inv (hV₀_sub hx)
    have hnd := hnorm_dom (c x) (hV₀_ball x hx)
    change TauCeti.Manifold.IsNormalDomain I M (c.symm (c x)) (Metric.ball 0 r₁) at hnd
    rwa [hsymm] at hnd
  · intro x hx y hy
    have hsx : c.symm (c x) = x := c.left_inv (hV₀_sub hx)
    have hsy : c.symm (c y) = y := c.left_inv (hV₀_sub hy)
    have hd := hdist_lt (c x) (hV₀_ball x hx) (c y) (hV₀_ball y hy)
    change dist (c.symm (c x)) (c.symm (c y)) < r₁ at hd
    rwa [hsx, hsy] at hd
  · have hc_md : ContMDiffOn I 𝓘(ℝ, E) ∞ c V₀ :=
      (contMDiffOn_chart (I := I) (x := p₀)).mono hV₀_sub
    have hcx : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞
        (fun z : (M × M) × ℝ ↦ c z.1.1) ((V₀ ×ˢ V₀) ×ˢ Set.univ) :=
      hc_md.comp (contMDiff_fst.comp contMDiff_fst).contMDiffOn (fun _ h ↦ h.1.1)
    have hcy : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞
        (fun z : (M × M) × ℝ ↦ c z.1.2) ((V₀ ×ˢ V₀) ×ˢ Set.univ) :=
      hc_md.comp (contMDiff_snd.comp contMDiff_fst).contMDiffOn (fun _ h ↦ h.1.2)
    have hid : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞ (fun p : E × E ↦ p) := by
      have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞
          (fun p : E × E ↦ (p.1, (0 : E))) :=
        (ContinuousLinearMap.inl ℝ E E).contMDiff.comp contMDiff_fst
      have h2 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞
          (fun p : E × E ↦ ((0 : E), p.2)) :=
        (ContinuousLinearMap.inr ℝ E E).contMDiff.comp contMDiff_snd
      convert h1.add h2 using 1
      funext p
      ext <;> simp
    have hlog_md : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ logChart
        (Metric.ball (c p₀) (2 * ρ₀) ×ˢ Metric.ball (c p₀) (2 * ρ₀)) :=
      (contMDiffOn_iff_contDiffOn.2 hlog_smooth).comp hid.contMDiffOn fun _ h ↦ h
    have hlog_comp : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞
        (fun z : (M × M) × ℝ ↦ logChart (c z.1.1, c z.1.2)) ((V₀ ×ˢ V₀) ×ˢ Set.univ) :=
      hlog_md.comp (hcx.prodMk hcy) fun z hz ↦
        ⟨hV₀_ball z.1.1 hz.1.1, hV₀_ball z.1.2 hz.1.2⟩
    have hsmul : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞
        (fun z : (M × M) × ℝ ↦ z.2 • logChart (c z.1.1, c z.1.2)) ((V₀ ×ˢ V₀) ×ˢ Set.univ) :=
      contMDiffOn_snd.smul hlog_comp
    have hexp_comp : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) I ∞
        (fun z : (M × M) × ℝ ↦ expChart (c z.1.1, z.2 • logChart (c z.1.1, c z.1.2)))
        ((V₀ ×ˢ V₀) ×ˢ Set.univ) :=
      hexp_smooth.comp (hcx.prodMk hsmul) fun z hz ↦ ⟨hV₀_ball z.1.1 hz.1.1, Set.mem_univ _⟩
    refine hexp_comp.congr fun z hz ↦ ?_
    have hsx : c.symm (c z.1.1) = z.1.1 := c.left_inv (hV₀_sub hz.1.1)
    have hsy : c.symm (c z.1.2) = z.1.2 := c.left_inv (hV₀_sub hz.1.2)
    have heq := (hlog_exp (c z.1.1) (hV₀_ball z.1.1 hz.1.1)
      (c z.1.2) (hV₀_ball z.1.2 hz.1.2)).2 z.2
    change expChart (c z.1.1, z.2 • logChart (c z.1.1, c z.1.2)) =
        glerp (c.symm (c z.1.1)) (c.symm (c z.1.2)) z.2 at heq
    rw [hsx, hsy] at heq
    exact heq.symm

end Papers.arxiv_2606_16463
