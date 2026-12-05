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

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2606_16463.Geodesic
public import Papers.arxiv_2606_16463.PrincipalAngles

import PaperLib.Geometry.Riemannian.WeightedStiefelExp
import PaperLib.Topology.Grassmannian.ChordalMetric
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Grassmann Exponential Map and Geodesic Completeness on $\mathrm{Gr}(r, m)$

This module formalizes the Grassmann exponential map from Section 2.2 of Leung
(`arXiv:2606.16463v1`) on the finite Grassmann manifold $\mathrm{Gr}(r, m)$:

1. **Compactness and geodesic completeness**: `compactSpace_grassmannian`,
   `completeSpace_grassmannian`, and `expDomain_grassmannian_eq_univ`.
2. **Grassmann exponential map** (`grassmannExpMat`, `grassmannExp`):
   $\mathrm{Exp}_{\mathcal{Y}}(\Delta) = \mathrm{span}(Y V \cos \Theta + U \sin \Theta) =
   \mathrm{span}((Y V \cos \Theta + U \sin \Theta) V^T)$ for a compact SVD $\Delta =
   U \Theta V^T$, proving SVD-choice independence, right $O(r)$-invariance, and exact
   equality `grassmannExp_eq_riemannianExp` with `TauCeti.Manifold.riemannianExp`.

## Main declarations

* `Papers.«arxiv-2606.16463».compactSpace_grassmannian`,
  `Papers.«arxiv-2606.16463».completeSpace_grassmannian`,
  `Papers.«arxiv-2606.16463».expDomain_grassmannian_eq_univ`: completeness of $\mathrm{Gr}(r, m)$.
* `Papers.«arxiv-2606.16463».grassmannExpMat`, `Papers.«arxiv-2606.16463».grassmannExp`,
  `Papers.«arxiv-2606.16463».grassmannExp_ofOrthonormalCols`,
  `Papers.«arxiv-2606.16463».grassmannExp_eq_riemannianExp`,
  `Papers.«arxiv-2606.16463».grassmannExpMat_right_orth`: thin-SVD Grassmann exponential map.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 2.2: $\mathrm{Exp}_{\mathcal{Y}}(\Delta) = \mathrm{span}(Y V \cos\Theta +
    U \sin\Theta)$ and $Z = (Y V \cos\Theta + U \sin\Theta) V^T$ for $\Delta = U \Theta V^T$.

## Formalization notes

None.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Compactness, Geodesic Completeness, and Representative Helpers -/

/-- The Grassmannian $\mathrm{Gr}(r, m)$ is compact in its manifold topology. -/
theorem compactSpace_grassmannian (r m : ℕ) : CompactSpace (Grassmannian r m) :=
  inferInstance

/-- The Grassmannian $\mathrm{Gr}(r, m)$ is a complete metric space under its Riemannian
geodesic distance. -/
scoped instance completeSpace_grassmannian (r m : ℕ) : CompleteSpace (Grassmannian r m) :=
  completeSpace_iff_isComplete_univ.2 isCompact_univ.isComplete

/-- The Riemannian exponential map is globally defined (`expDomain = univ`) at every point of
$\mathrm{Gr}(r, m)$. -/
theorem expDomain_grassmannian_eq_univ {r m : ℕ} (x : Grassmannian r m) :
    TauCeti.Manifold.expDomain (GrassmannModel r m) (Grassmannian r m) x = Set.univ :=
  TauCeti.Manifold.expDomain_eq_univ_of_compactSpace (I := GrassmannModel r m)
    (M := Grassmannian r m) x

/-- Any $m \times r$ matrix with orthonormal columns satisfies $r \le m$. -/
theorem rank_le_of_orthonormalCols {m r : ℕ} {Y : Matrix (Fin m) (Fin r) ℝ}
    (hY : Yᵀ * Y = 1) : r ≤ m := by
  have hinj : Function.Injective Y.toEuclideanLin := by
    intro u v huv
    have h1 : Yᵀ *ᵥ (Y *ᵥ (u - v).ofLp) = 0 := by
      have : Y *ᵥ (u - v).ofLp = 0 := by
        simpa [Matrix.mulVec_sub] using congrArg WithLp.ofLp (sub_eq_zero.2 huv)
      rw [this, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hY, Matrix.one_mulVec] at h1
    exact sub_eq_zero.1 (WithLp.ofLp_injective 2 h1)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Every point of $\mathrm{Gr}(r, m)$ admits an orthonormal-column matrix representative. -/
theorem exists_orthonormal_rep {r m : ℕ} (x : Grassmannian r m) :
    ∃ Y : Matrix (Fin m) (Fin r) ℝ, ∃ hY : Yᵀ * Y = 1,
      x = TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY := by
  obtain ⟨f, hf⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective x
  let Y : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ f.1 j i
  have hY : Yᵀ * Y = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.1 f.2 i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hij
    simpa [Y, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm] using hij
  exact ⟨Y, hY, by rw [← hf]; rfl⟩

/-- Two orthonormal-column matrices represent the same Grassmannian point if and only if they
differ by right multiplication by an orthogonal matrix $Q \in O(r)$. -/
theorem ofOrthonormalCols_eq_ofOrthonormalCols_iff {r m : ℕ}
    {Y₁ Y₂ : Matrix (Fin m) (Fin r) ℝ} (hY₁ : Y₁ᵀ * Y₁ = 1) (hY₂ : Y₂ᵀ * Y₂ = 1) :
    TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁ =
        TauCeti.finiteGrassmannian.ofOrthonormalCols Y₂ hY₂ ↔
      ∃ Q : Matrix.unitaryGroup (Fin r) ℝ, Y₂ = Y₁ * (Q : Matrix (Fin r) (Fin r) ℝ) := by
  constructor
  · intro heq
    set x₁ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁
    set x₂ := TauCeti.finiteGrassmannian.ofOrthonormalCols Y₂ hY₂
    have hsub : x₁.toEuclidean = x₂.toEuclidean := congrArg (·.toEuclidean) heq
    have hc₁ := TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols Y₁ (by simpa using hY₁)
    have hc₂ := TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols Y₂ (by simpa using hY₂)
    have hmem : ∀ j : Fin r, (WithLp.toLp 2 (Y₂.col j) : EuclideanSpace ℝ (Fin m)) ∈
        Submodule.span ℝ (Set.range fun k : Fin r ↦
          (WithLp.toLp 2 (Y₁.col k) : EuclideanSpace ℝ (Fin m))) := fun j ↦ by
      rw [← hc₁, hsub, hc₂]
      exact Submodule.subset_span ⟨j, rfl⟩
    let Q : Matrix (Fin r) (Fin r) ℝ := Y₁ᵀ * Y₂
    have hP_proj : (Y₁ * Y₁ᵀ) * Y₂ = Y₂ := by
      ext i j
      have hu₁ : Orthonormal ℝ fun k : Fin r ↦
          (WithLp.toLp 2 (Y₁.col k) : EuclideanSpace ℝ (Fin m)) :=
        TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (by simpa using hY₁)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hmem j)
      have hc' : Y₂.col j = ∑ k : Fin r, c k • Y₁.col k := by
        simpa [WithLp.ofLp_smul, WithLp.ofLp_sum] using congrArg WithLp.ofLp hc.symm
      have hcoord : ∀ a : Fin r, (Y₁ᵀ * Y₂) a j = c a := fun a ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        have hdot : (∑ x : Fin m, Y₁ x a * Y₂ x j) =
            ⟪(WithLp.toLp 2 (Y₁.col a) : EuclideanSpace ℝ (Fin m)),
              WithLp.toLp 2 (Y₂.col j)⟫ := by
          simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.col_apply, mul_comm]
        rw [hdot, ← hc, inner_sum]
        simp_rw [real_inner_smul_right, orthonormal_iff_ite.1 hu₁]
        simp
      have hsum_col : ((Y₁ * Y₁ᵀ) * Y₂) i j = ∑ a : Fin r, Y₁ i a * c a := by
        calc ((Y₁ * Y₁ᵀ) * Y₂) i j = (Y₁ * (Y₁ᵀ * Y₂)) i j := by rw [Matrix.mul_assoc]
          _ = ∑ a : Fin r, Y₁ i a * (Y₁ᵀ * Y₂) a j := Matrix.mul_apply
          _ = ∑ a : Fin r, Y₁ i a * c a := Finset.sum_congr rfl fun a _ ↦ by rw [hcoord a]
      rw [hsum_col]
      have hj' := congrFun hc' i
      simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj'
      rw [hj']
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hY₂_eq : Y₂ = Y₁ * Q := by
      dsimp only [Q]
      rw [← Matrix.mul_assoc, hP_proj]
    have hQ : Qᵀ * Q = 1 := by
      calc Qᵀ * Q = (Y₁ * Q)ᵀ * (Y₁ * Q) := by
            simp only [Matrix.transpose_mul]
            rw [Matrix.mul_assoc Qᵀ Y₁ᵀ, ← Matrix.mul_assoc Y₁ᵀ Y₁, hY₁, Matrix.one_mul]
        _ = Y₂ᵀ * Y₂ := by rw [← hY₂_eq]
        _ = 1 := hY₂
    have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    refine ⟨⟨Q, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ'⟩, hY₂_eq⟩
  · rintro ⟨Q, rfl⟩
    exact (TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hY₁) Q).symm

/-- Right $O(r)$-equivariance of horizontal tangent matrices under `tangentSpaceEquiv`. -/
theorem tangentSpaceEquiv_mul_orth {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (R : Matrix.unitaryGroup (Fin r) ℝ)
    (hYR : (Y * (R : Matrix (Fin r) (Fin r) ℝ))ᵀ * (Y * (R : Matrix (Fin r) (Fin r) ℝ)) = 1)
    (Δ : Matrix (Fin m) (Fin r) ℝ) (hΔ : Yᵀ * Δ = 0)
    (hΔR : (Y * (R : Matrix (Fin r) (Fin r) ℝ))ᵀ *
      (Δ * (R : Matrix (Fin r) (Fin r) ℝ)) = 0) :
    HEq ((tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR).symm
        ⟨Δ * (R : Matrix (Fin r) (Fin r) ℝ), hΔR⟩)
      ((tangentSpaceEquiv Y hY).symm ⟨Δ, hΔ⟩) := by
  have hx : TauCeti.finiteGrassmannian.ofOrthonormalCols
      (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR =
      TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY :=
    TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hY) R
  let x := TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY
  let xR := TauCeti.finiteGrassmannian.ofOrthonormalCols
    (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR
  let v : TangentSpace (GrassmannModel r m) x := (tangentSpaceEquiv Y hY).symm ⟨Δ, hΔ⟩
  let vR : TangentSpace (GrassmannModel r m) xR :=
    cast (congrArg (TangentSpace (GrassmannModel r m)) hx.symm) v
  have hcast_heq : HEq vR v := cast_heq _ _
  have hval_eq : (tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR vR).val =
      Δ * (R : Matrix (Fin r) (Fin r) ℝ) := by
    have hv_val : (tangentSpaceEquiv Y hY v).val = Δ := by simp [v]
    have hsubst : ∀ (z : Grassmannian r m) (hz : x = z)
        (w : TangentSpace (GrassmannModel r m) z),
        HEq w v → mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) z w =
          mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v := by
      rintro z rfl w hw
      rw [eq_of_heq hw]
    rw [tangentSpaceEquiv_val, hsubst xR hx.symm vR hcast_heq, ← Matrix.mul_assoc,
      ← tangentSpaceEquiv_val Y hY v, hv_val]
  have hvR_eq : vR = (tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR).symm
      ⟨Δ * (R : Matrix (Fin r) (Fin r) ℝ), hΔR⟩ := by
    apply (tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR).injective
    exact HorizontalTangent.ext (by simpa using hval_eq)
  rw [← hvR_eq]
  exact hcast_heq

private lemma unitaryGroup_of_transpose_mul_self {r : ℕ} {V : Matrix (Fin r) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) : V ∈ Matrix.unitaryGroup (Fin r) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact mul_eq_one_comm.mp hV

/-! ### 2. Grassmann Exponential Map via Thin SVD (Section 2.2) -/

/-- Thin-SVD matrix formula for the Grassmann exponential map: given $Y, \Delta \in
\mathbb{R}^{m \times r}$ with compact SVD $\Delta = U \Theta V^T$, returns
$(Y V \cos \Theta + U \sin \Theta) V^T$. -/
def grassmannExpMat {m r : ℕ} (Y Δ : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  if h : r ≤ m then
    let D := (Matrix.canonicalThinSVD Δ).castRank (Nat.min_eq_right h)
    (Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
      D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ
  else Y

/-- Definitional formula for `grassmannExpMat` when $r \le m$. -/
theorem grassmannExpMat_eq_of_le {m r : ℕ} (h : r ≤ m) (Y Δ : Matrix (Fin m) (Fin r) ℝ) :
    let D := (Matrix.canonicalThinSVD Δ).castRank (Nat.min_eq_right h)
    grassmannExpMat Y Δ =
      (Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
        D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ := by
  simp [grassmannExpMat, h]

/-- If $Y^T Y = I_r$ and $Y^T \Delta = 0$, then `grassmannExpMat Y Δ` has orthonormal columns. -/
theorem grassmannExpMat_orthonormal {m r : ℕ} {Y Δ : Matrix (Fin m) (Fin r) ℝ}
    (hY : Yᵀ * Y = 1) (hΔ : Yᵀ * Δ = 0) :
    (grassmannExpMat Y Δ)ᵀ * grassmannExpMat Y Δ = 1 := by
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY
  rw [grassmannExpMat_eq_of_le hrm]
  let D := (Matrix.canonicalThinSVD Δ).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD Δ :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD Δ).1.castRank (Nat.min_eq_right hrm)
  obtain ⟨hU, hV, _, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D Δ).1 hD
  let Vu : Matrix.unitaryGroup (Fin r) ℝ := ⟨D.V, unitaryGroup_of_transpose_mul_self hV⟩
  have hΔ' : Yᵀ * (D.U * Matrix.diagonal D.s * (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0 := by
    change Yᵀ * D.eval = 0
    rwa [← heval]
  have hunit := isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY D.U hU Vu D.s hΔ' 1
  simpa only [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
    Matrix.transpose_transpose, one_mul, Vu] using hunit

private lemma heq_of_tangentSpaceEquiv_val_eq {r m : ℕ}
    {Y₁ Y₂ : Matrix (Fin m) (Fin r) ℝ} (hY₁ : Y₁ᵀ * Y₁ = 1) (hY₂ : Y₂ᵀ * Y₂ = 1)
    (hY : Y₁ = Y₂)
    (v₁ : TangentSpace (GrassmannModel r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₁ hY₁))
    (v₂ : TangentSpace (GrassmannModel r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y₂ hY₂))
    (hval : (tangentSpaceEquiv Y₁ hY₁ v₁).val = (tangentSpaceEquiv Y₂ hY₂ v₂).val) :
    HEq v₁ v₂ := by
  subst hY
  exact heq_of_eq ((tangentSpaceEquiv Y₁ hY₁).injective (HorizontalTangent.ext hval))

private lemma ofOrthonormalCols_weightedGrassmannExpCurve_eq_riemannianExp {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (V : Matrix.unitaryGroup (Fin r) ℝ) (σ : Fin r → ℝ)
    (hΔ : Yᵀ * (U * Matrix.diagonal σ * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0)
    (t : ℝ) :
    TauCeti.finiteGrassmannian.ofOrthonormalCols
        (WeightedStiefel.weightedGrassmannExpCurve Y 1 U
          (V : Matrix (Fin r) (Fin r) ℝ)ᵀ σ t)
        (isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY U hU V σ hΔ t) =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY)
        (t • ((tangentSpaceEquiv Y hY).symm
          ⟨U * Matrix.diagonal σ * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ, hΔ⟩)) := by
  let x := TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY
  let Δ : Matrix (Fin m) (Fin r) ℝ :=
    U * Matrix.diagonal σ * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ
  let v : TangentSpace (GrassmannModel r m) x := (tangentSpaceEquiv Y hY).symm ⟨Δ, hΔ⟩
  let Z : ℝ → Matrix (Fin m) (Fin r) ℝ :=
    fun s ↦ WeightedStiefel.weightedGrassmannExpCurve Y 1 U
      (V : Matrix (Fin r) (Fin r) ℝ)ᵀ σ s
  have hZ : ∀ s, (Z s)ᵀ * Z s = 1 :=
    isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY U hU V σ hΔ
  let γ : ℝ → Grassmannian r m :=
    fun s ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Z s) (hZ s)
  have hgeo : TauCeti.Manifold.IsGeodesicCurveOn (GrassmannModel r m) γ Set.univ :=
    isGeodesicCurveOn_weightedGrassmannExpCurve Y hY U hU V σ hΔ
  have hZ0 : Z 0 = Y := by
    refine WeightedStiefel.weightedGrassmannExpCurve_zero Y 1 U ?_ σ
    have hV := Matrix.mem_unitaryGroup_iff.1 V.2
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hV
    simpa only [Matrix.transpose_transpose] using hV
  have hγ0 : γ 0 = x := by
    dsimp only [γ, x]
    congr 1
  have hZ_smooth : ∀ i j, ContDiff ℝ ∞ fun s : ℝ ↦ Z s i j := fun i j ↦ by
    simp_rw [Z, WeightedStiefel.weightedGrassmannExpCurve_def]
    simp only [Matrix.one_mul, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    refine ContDiff.sum fun k _ ↦ ContDiff.mul ?_ contDiff_const
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)))
  have hderiv_Z0 : deriv Z 0 = Δ := by
    let Eij (i : Fin m) (j : Fin r) : Matrix (Fin m) (Fin r) ℝ :=
      Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0
    have hdecomp : ∀ M : Matrix (Fin m) (Fin r) ℝ,
        M = ∑ i : Fin m, ∑ j : Fin r, M i j • Eij i j := fun M ↦ by
      ext a b
      simp [Eij, Matrix.sum_apply, ite_and]
    have hZ_entry : ∀ i j, HasDerivAt (fun s : ℝ ↦ Z s i j) (Δ i j) 0 := fun i j ↦ by
      have hfun : (fun s : ℝ ↦ Z s i j) = fun s : ℝ ↦ ∑ k : Fin r,
          ((Y * (V : Matrix (Fin r) (Fin r) ℝ)) i k * Real.cos (s * σ k) +
            U i k * Real.sin (s * σ k)) * ((V : Matrix (Fin r) (Fin r) ℝ)ᵀ) k j := by
        ext s
        simp only [Z, WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
          Matrix.transpose_transpose, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hfun]
      have hd_term : ∀ k : Fin r, HasDerivAt
          (fun s : ℝ ↦ ((Y * (V : Matrix (Fin r) (Fin r) ℝ)) i k * Real.cos (s * σ k) +
            U i k * Real.sin (s * σ k)) * ((V : Matrix (Fin r) (Fin r) ℝ)ᵀ) k j)
          ((U i k * σ k) * ((V : Matrix (Fin r) (Fin r) ℝ)ᵀ) k j) 0 := fun k ↦ by
        have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * σ k)) 0 0 := by
          have h0 := ((hasDerivAt_id' (0 : ℝ)).mul_const (σ k)).cos
          simpa using h0
        have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * σ k)) (σ k) 0 := by
          have h0 := ((hasDerivAt_id' (0 : ℝ)).mul_const (σ k)).sin
          simpa using h0
        exact (((hcos.const_mul _).add (hsin.const_mul _)).mul_const _).congr_deriv (by ring)
      have hΔ_ij : Δ i j = ∑ k : Fin r, (U i k * σ k) * ((V : Matrix (Fin r) (Fin r) ℝ)ᵀ) k j := by
        simp only [Δ, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hΔ_ij]
      exact HasDerivAt.fun_sum fun k _ ↦ hd_term k
    have hZ_has : HasDerivAt Z Δ 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin m, ∑ j : Fin r, Z s i j • Eij i j)
          (∑ i : Fin m, ∑ j : Fin r, Δ i j • Eij i j) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
          (hZ_entry i j).smul_const (Eij i j)
      simpa only [← hdecomp] using h1
    exact hZ_has.deriv
  have hvel_val : (tangentSpaceEquiv (Z 0) (hZ 0)
      (TauCeti.Manifold.curveVelocityWithin (GrassmannModel r m) γ Set.univ 0)).val =
      (tangentSpaceEquiv Y hY v).val := by
    rw [TauCeti.Manifold.curveVelocityWithin_univ,
      tangentSpaceEquiv_curveVelocity Z hZ hZ_smooth 0, hZ0, hderiv_Z0,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hΔ, Matrix.mul_zero, sub_zero]
    simp [v]
  have hvel_heq :
      HEq (TauCeti.Manifold.curveVelocityWithin (GrassmannModel r m) γ Set.univ 0) v :=
    heq_of_tangentSpaceEquiv_val_eq (hZ 0) hY hZ0 _ v hvel_val
  have hfrom : TauCeti.Manifold.IsGeodesicCurveOnFrom (GrassmannModel r m) γ Set.univ x v :=
    { isGeodesicCurveOn := hgeo
      zero_mem := Set.mem_univ 0
      initial_eq := TotalSpace.ext hγ0 hvel_heq }
  have hsub : Set.univ ⊆
      TauCeti.Manifold.geodesicInterval (GrassmannModel r m) (Grassmannian r m) x v := by
    intro s _
    rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain,
      expDomain_grassmannian_eq_univ x]
    trivial
  have heqOn := TauCeti.Manifold.IsGeodesicCurveOnFrom.eqOn_maximalGeodesic_of_subset
    hfrom isPreconnected_univ hsub
  rw [TauCeti.Manifold.riemannianExp_smul]
  exact (heqOn (Set.mem_univ t)).symm

/-- For any orthonormal representative $Y$ and any compact SVD $D$ of $\Delta = U \Sigma V^T$
with $Y^T \Delta = 0$, the explicit thin-SVD subspace $\mathrm{span}((Y V \cos\Sigma +
U \sin\Sigma) V^T)$ coincides with the Riemannian exponential map at
$\mathrm{span}(Y)$ in direction $\Delta$. -/
theorem ofOrthonormalCols_compactSVD_exp_eq_riemannianExp {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (Δ : Matrix (Fin m) (Fin r) ℝ) (hΔ : Yᵀ * Δ = 0)
    (D : Matrix.CompactSVD m r r) (hD : D.IsCompactSVD Δ) :
    TauCeti.finiteGrassmannian.ofOrthonormalCols
        ((Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
          D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ)
        (by
          obtain ⟨hU, hV, _, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D Δ).1 hD
          let Vu : Matrix.unitaryGroup (Fin r) ℝ := ⟨D.V, unitaryGroup_of_transpose_mul_self hV⟩
          have hΔ' : Yᵀ * (D.U * Matrix.diagonal D.s * (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0 := by
            change Yᵀ * D.eval = 0
            rwa [← heval]
          simpa only [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
            Matrix.transpose_transpose, one_mul, Vu,
            Matrix.conjTranspose_eq_transpose_of_trivial] using
            isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY D.U hU Vu D.s hΔ' 1) =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY)
        ((tangentSpaceEquiv Y hY).symm ⟨Δ, hΔ⟩) := by
  obtain ⟨hU, hV, _, heval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D Δ).1 hD
  let Vu : Matrix.unitaryGroup (Fin r) ℝ := ⟨D.V, unitaryGroup_of_transpose_mul_self hV⟩
  have hΔ' : Yᵀ * (D.U * Matrix.diagonal D.s * (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0 := by
    change Yᵀ * D.eval = 0
    rwa [← heval]
  have h := ofOrthonormalCols_weightedGrassmannExpCurve_eq_riemannianExp
    Y hY D.U hU Vu D.s hΔ' 1
  have hΔ_eq : D.U * Matrix.diagonal D.s * (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ = Δ := heval.symm
  have htan : (tangentSpaceEquiv Y hY).symm
      ⟨D.U * Matrix.diagonal D.s * (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ, hΔ'⟩ =
      (tangentSpaceEquiv Y hY).symm ⟨Δ, hΔ⟩ := by
    congr 1
    exact HorizontalTangent.ext hΔ_eq
  rw [one_smul, htan] at h
  simpa only [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
    Matrix.transpose_transpose, one_mul, Vu] using h

/-- **Grassmann exponential map**: defined from the explicit thin-SVD formula
$\mathrm{span}((Y V \cos\Theta + U \sin\Theta) V^T)$ via an orthonormal representative $Y$
of $\mathcal{Y}$ and the horizontal tangent representative $\Delta$ of $v$. -/
def grassmannExp {r m : ℕ} (x : Grassmannian r m) (v : TangentSpace (GrassmannModel r m) x) :
    Grassmannian r m :=
  let rep := exists_orthonormal_rep x
  let Y := rep.choose
  let hY := rep.choose_spec.1
  let v₀ : TangentSpace (GrassmannModel r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) :=
    cast (congrArg (TangentSpace (GrassmannModel r m)) rep.choose_spec.2) v
  let Δ := tangentSpaceEquiv Y hY v₀
  TauCeti.finiteGrassmannian.ofOrthonormalCols
    (grassmannExpMat Y Δ.val) (grassmannExpMat_orthonormal hY Δ.orth)

/-- `grassmannExp` coincides globally with `TauCeti.Manifold.riemannianExp` on
$\mathrm{Gr}(r, m)$. -/
theorem grassmannExp_eq_riemannianExp {r m : ℕ} (x : Grassmannian r m)
    (v : TangentSpace (GrassmannModel r m) x) :
    grassmannExp x v =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x v := by
  dsimp only [grassmannExp]
  set Y := (exists_orthonormal_rep x).choose
  set hY := (exists_orthonormal_rep x).choose_spec.1
  set hx : x = TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY :=
    (exists_orthonormal_rep x).choose_spec.2
  set v₀ : TangentSpace (GrassmannModel r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) :=
    cast (congrArg (TangentSpace (GrassmannModel r m)) hx) v
  set Δ := tangentSpaceEquiv Y hY v₀
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY
  let D := (Matrix.canonicalThinSVD Δ.val).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD Δ.val :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD Δ.val).1.castRank (Nat.min_eq_right hrm)
  have hexp := ofOrthonormalCols_compactSVD_exp_eq_riemannianExp Y hY Δ.val Δ.orth D hD
  have hmat : grassmannExpMat Y Δ.val =
      (Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
        D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ :=
    grassmannExpMat_eq_of_le hrm Y Δ.val
  have hleft : TauCeti.finiteGrassmannian.ofOrthonormalCols (grassmannExpMat Y Δ.val)
      (grassmannExpMat_orthonormal hY Δ.orth) =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY)
        ((tangentSpaceEquiv Y hY).symm Δ) := by
    rw [← hexp]
    congr 1
  have hv₀_eq : (tangentSpaceEquiv Y hY).symm Δ = v₀ :=
    (tangentSpaceEquiv Y hY).symm_apply_apply v₀
  rw [hleft, hv₀_eq]
  clear hleft hv₀_eq hexp hmat D hD hrm Δ
  generalize_proofs at v₀
  have : ∀ (y : Grassmannian r m) (hy : x = y),
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) y
        (cast (congrArg (TangentSpace (GrassmannModel r m)) hy) v) =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) x v := by
    rintro y rfl; rfl
  exact this _ hx

/-- Evaluation of `grassmannExp` on any orthonormal basis $Y$ and any compact SVD $D$ of the
horizontal tangent representative $\Delta = U \Theta V^T$: yields both
$\mathrm{span}((Y V \cos \Theta + U \sin \Theta) V^T)$ and $\mathrm{span}(Y V \cos \Theta +
U \sin \Theta)$. -/
theorem grassmannExp_ofOrthonormalCols {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (v : TangentSpace (GrassmannModel r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY))
    (D : Matrix.CompactSVD m r r) (hD : D.IsCompactSVD (tangentSpaceEquiv Y hY v).val) :
    grassmannExp (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (grassmannExpMat Y (tangentSpaceEquiv Y hY v).val)
        (grassmannExpMat_orthonormal hY (tangentSpaceEquiv Y hY v).orth) ∧
    grassmannExp (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        ((Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
          D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ)
        (by
          obtain ⟨hU, hV, _, heval⟩ :=
            (Matrix.CompactSVD.isCompactSVD_iff D (tangentSpaceEquiv Y hY v).val).1 hD
          let Vu : Matrix.unitaryGroup (Fin r) ℝ := ⟨D.V, unitaryGroup_of_transpose_mul_self hV⟩
          have hΔ' : Yᵀ * (D.U * Matrix.diagonal D.s *
              (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0 := by
            change Yᵀ * D.eval = 0
            rw [← heval]
            exact (tangentSpaceEquiv Y hY v).orth
          simpa only [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
            Matrix.transpose_transpose, one_mul, Vu,
            Matrix.conjTranspose_eq_transpose_of_trivial] using
            isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY D.U hU Vu D.s hΔ' 1) ∧
    grassmannExp (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
          D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i)))
        (by
          obtain ⟨hU, hV, _, heval⟩ :=
            (Matrix.CompactSVD.isCompactSVD_iff D (tangentSpaceEquiv Y hY v).val).1 hD
          let Vu : Matrix.unitaryGroup (Fin r) ℝ := ⟨D.V, unitaryGroup_of_transpose_mul_self hV⟩
          have hΔ' : Yᵀ * (D.U * Matrix.diagonal D.s *
              (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0 := by
            change Yᵀ * D.eval = 0
            rw [← heval]
            exact (tangentSpaceEquiv Y hY v).orth
          have h1 := isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY D.U hU Vu D.s hΔ' 1
          simp only [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
            Matrix.transpose_transpose, one_mul, Vu] at h1
          set Z₀ := Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
            D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))
          have hZ₀_eq : (Z₀ * D.Vᵀ) * D.V = Z₀ := by
            rw [Matrix.mul_assoc, hV, Matrix.mul_one]
          calc Z₀ᵀ * Z₀ = ((Z₀ * D.Vᵀ) * D.V)ᵀ * ((Z₀ * D.Vᵀ) * D.V) := by rw [hZ₀_eq]
            _ = D.Vᵀ * ((Z₀ * D.Vᵀ)ᵀ * (Z₀ * D.Vᵀ)) * D.V := by
                  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = D.Vᵀ * 1 * D.V := by rw [h1]
            _ = 1 := by rw [Matrix.mul_one, hV]) := by
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY
  let D₀ := (Matrix.canonicalThinSVD (tangentSpaceEquiv Y hY v).val).castRank
    (Nat.min_eq_right hrm)
  have hD₀ : D₀.IsCompactSVD (tangentSpaceEquiv Y hY v).val :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (Nat.min_eq_right hrm)
  have hexp₀ := ofOrthonormalCols_compactSVD_exp_eq_riemannianExp
    Y hY (tangentSpaceEquiv Y hY v).val (tangentSpaceEquiv Y hY v).orth D₀ hD₀
  have hexp₁ := ofOrthonormalCols_compactSVD_exp_eq_riemannianExp
    Y hY (tangentSpaceEquiv Y hY v).val (tangentSpaceEquiv Y hY v).orth D hD
  rw [LinearIsometryEquiv.symm_apply_apply] at hexp₀ hexp₁
  rw [grassmannExp_eq_riemannianExp]
  have h1 : TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (grassmannExpMat Y (tangentSpaceEquiv Y hY v).val)
        (grassmannExpMat_orthonormal hY (tangentSpaceEquiv Y hY v).orth) := by
    rw [← hexp₀]
    congr 1
    exact (grassmannExpMat_eq_of_le hrm Y _).symm
  have h2 : TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        ((Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
          D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ) _ :=
    hexp₁.symm
  obtain ⟨hU, hV, _, heval⟩ :=
    (Matrix.CompactSVD.isCompactSVD_iff D (tangentSpaceEquiv Y hY v).val).1 hD
  let Vu : Matrix.unitaryGroup (Fin r) ℝ := ⟨D.V, unitaryGroup_of_transpose_mul_self hV⟩
  have hΔ' : Yᵀ * (D.U * Matrix.diagonal D.s *
      (Vu : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0 := by
    change Yᵀ * D.eval = 0
    rw [← heval]
    exact (tangentSpaceEquiv Y hY v).orth
  have h1_unit := isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY D.U hU Vu D.s hΔ' 1
  simp only [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul,
    Matrix.transpose_transpose, one_mul, Vu] at h1_unit
  set Z₀ := Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
    D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))
  have hZ₀_orth : Z₀ᴴ * Z₀ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hZ₀_eq : (Z₀ * D.Vᵀ) * D.V = Z₀ := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    calc Z₀ᵀ * Z₀ = ((Z₀ * D.Vᵀ) * D.V)ᵀ * ((Z₀ * D.Vᵀ) * D.V) := by rw [hZ₀_eq]
      _ = D.Vᵀ * ((Z₀ * D.Vᵀ)ᵀ * (Z₀ * D.Vᵀ)) * D.V := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.Vᵀ * 1 * D.V := by rw [h1_unit]
      _ = 1 := by rw [Matrix.mul_one, hV]
  have hVt : (D.Vᵀ)ᵀ * D.Vᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hV
  let Vtu : Matrix.unitaryGroup (Fin r) ℝ := ⟨D.Vᵀ, unitaryGroup_of_transpose_mul_self hVt⟩
  have h3 : TauCeti.finiteGrassmannian.ofOrthonormalCols
      ((Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
        D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) * D.Vᵀ) _ =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (Y * D.V * Matrix.diagonal (fun i ↦ Real.cos (D.s i)) +
          D.U * Matrix.diagonal (fun i ↦ Real.sin (D.s i))) _ :=
    TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary hZ₀_orth Vtu
  exact ⟨h1, h2, h2.trans h3⟩

/-- Zero-tangent identity for `grassmannExp`: $\mathrm{Exp}_{\mathcal{Y}}(0) = \mathcal{Y}$. -/
@[simp]
theorem grassmannExp_zero {r m : ℕ} (x : Grassmannian r m) : grassmannExp x 0 = x := by
  rw [grassmannExp_eq_riemannianExp, TauCeti.Manifold.riemannianExp_zero]

/-- Right $O(r)$-invariance of the matrix Grassmann exponential formula: replacing $(Y, \Delta)$
by $(Y R, \Delta R)$ for $R \in O(r)$ represents the same subspace in $\mathrm{Gr}(r, m)$. -/
theorem grassmannExpMat_right_orth {m r : ℕ}
    (Y Δ : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1) (hΔ : Yᵀ * Δ = 0)
    (R : Matrix.unitaryGroup (Fin r) ℝ)
    (hYR : (Y * (R : Matrix (Fin r) (Fin r) ℝ))ᵀ * (Y * (R : Matrix (Fin r) (Fin r) ℝ)) = 1)
    (hΔR : (Y * (R : Matrix (Fin r) (Fin r) ℝ))ᵀ *
      (Δ * (R : Matrix (Fin r) (Fin r) ℝ)) = 0) :
    TauCeti.finiteGrassmannian.ofOrthonormalCols
        (grassmannExpMat (Y * (R : Matrix (Fin r) (Fin r) ℝ))
          (Δ * (R : Matrix (Fin r) (Fin r) ℝ)))
        (grassmannExpMat_orthonormal hYR hΔR) =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (grassmannExpMat Y Δ) (grassmannExpMat_orthonormal hY hΔ) := by
  have hrm : r ≤ m := rank_le_of_orthonormalCols hY
  let D := (Matrix.canonicalThinSVD Δ).castRank (Nat.min_eq_right hrm)
  have hD : D.IsCompactSVD Δ :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD Δ).1.castRank (Nat.min_eq_right hrm)
  let D_R := (Matrix.canonicalThinSVD (Δ * (R : Matrix (Fin r) (Fin r) ℝ))).castRank
    (Nat.min_eq_right hrm)
  have hD_R : D_R.IsCompactSVD (Δ * (R : Matrix (Fin r) (Fin r) ℝ)) :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD _).1.castRank (Nat.min_eq_right hrm)
  let v := (tangentSpaceEquiv Y hY).symm ⟨Δ, hΔ⟩
  let vR := (tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR).symm
    ⟨Δ * (R : Matrix (Fin r) (Fin r) ℝ), hΔR⟩
  have hv_tan : tangentSpaceEquiv Y hY v = ⟨Δ, hΔ⟩ :=
    (tangentSpaceEquiv Y hY).apply_symm_apply ⟨Δ, hΔ⟩
  have hvR_tan : tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR vR =
      ⟨Δ * (R : Matrix (Fin r) (Fin r) ℝ), hΔR⟩ :=
    (tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR).apply_symm_apply _
  have hv_val : (tangentSpaceEquiv Y hY v).val = Δ := congrArg HorizontalTangent.val hv_tan
  have hvR_val : (tangentSpaceEquiv (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR vR).val =
      Δ * (R : Matrix (Fin r) (Fin r) ℝ) := congrArg HorizontalTangent.val hvR_tan
  have heq1 := (grassmannExp_ofOrthonormalCols Y hY v D (hv_val ▸ hD)).1
  have heq2 := (grassmannExp_ofOrthonormalCols (Y * (R : Matrix (Fin r) (Fin r) ℝ))
    hYR vR D_R (hvR_val ▸ hD_R)).1
  have heq1' : grassmannExp (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (grassmannExpMat Y Δ) (grassmannExpMat_orthonormal hY hΔ) := by
    refine heq1.trans ?_
    congr 1
    rw [hv_val]
  have heq2' : grassmannExp
      (TauCeti.finiteGrassmannian.ofOrthonormalCols
        (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR) vR =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (grassmannExpMat (Y * (R : Matrix (Fin r) (Fin r) ℝ))
          (Δ * (R : Matrix (Fin r) (Fin r) ℝ)))
        (grassmannExpMat_orthonormal hYR hΔR) := by
    refine heq2.trans ?_
    congr 1
    rw [hvR_val]
  rw [← heq1', ← heq2', grassmannExp_eq_riemannianExp, grassmannExp_eq_riemannianExp]
  have hx : TauCeti.finiteGrassmannian.ofOrthonormalCols
      (Y * (R : Matrix (Fin r) (Fin r) ℝ)) hYR =
      TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY :=
    TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary (by simpa using hY) R
  have hv_heq : HEq vR v := tangentSpaceEquiv_mul_orth Y hY R hYR Δ hΔ hΔR
  have hrec : ∀ (z : Grassmannian r m) (hz : z = TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY)
      (w : TangentSpace (GrassmannModel r m) z), HEq w v →
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) z w =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v := by
    rintro z rfl w hw
    rw [eq_of_heq hw]
  exact hrec _ hx vR hv_heq

end Papers.arxiv_2606_16463
