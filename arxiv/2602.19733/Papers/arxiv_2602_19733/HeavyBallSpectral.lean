module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheheryar Mehmood, Florian Knoll, Peter
   Ochs, "Understanding the Curse of Unrolling", arXiv:2602.19733 (v1),
   https://arxiv.org/abs/2602.19733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2602_19733.FixedPointIFT
public import Papers.arxiv_2602_19733.GradientAndBilevel

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Heavy-Ball State-Jacobian Spectral Radius Bounds

Formalization of the Heavy-ball state-Jacobian spectral-radius analysis for
`arXiv:2602.19733v1` (*Understanding the Curse of Unrolling*), under standard Lean axioms.

## Source correspondence

- `rem:FixMap:Contraction` (ii) (`itm:FixMap:GD:HB`, `main.tex:157-159`):
  `gelfandRadius_partialFDerivX_hbUpdateMapL2_eq`,
  `gelfandRadius_partialFDerivX_hbUpdateMap_le`, `heavyBall_spectralBound_lt_one`,
  `abs_lt_one_of_mem_spectrum_partialFDerivX_hbUpdateMap`, and
  `heavyBall_optimal_spectralBound_lt_one`.
-/

public section

open Filter Topology
open scoped ContDiff InnerProductSpace MatrixOrder

namespace Papers.arxiv_2602_19733

section HeavyBallSpectralRadius

private lemma hasFDerivAt_partialGradX_fst {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → U → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (x : X) (u : U) :
    HasFDerivAt (fun x' ↦ partialGradX f x' u) (partialFDerivX (partialGradX f) x u) x := by
  rw [partialFDerivX_def]
  exact ((hg.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt
    (by norm_num)).hasFDerivAt

private lemma partialFDerivX_hbUpdateMap {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → U → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (α β : ℝ)
    (z : X × X) (u : U) :
    partialFDerivX (hbUpdateMap f α β) z u =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ X X -
          α • ((partialFDerivX (partialGradX f) z.1 u).comp (ContinuousLinearMap.fst ℝ X X)) +
          β • (ContinuousLinearMap.fst ℝ X X - ContinuousLinearMap.snd ℝ X X))
        (ContinuousLinearMap.fst ℝ X X) := by
  rw [partialFDerivX_def]
  let π₁ := ContinuousLinearMap.fst ℝ X X
  let π₂ := ContinuousLinearMap.snd ℝ X X
  have hg1 := (hasFDerivAt_partialGradX_fst hg z.1 u).comp z π₁.hasFDerivAt
  have hfun : (fun z' : X × X ↦ hbUpdateMap f α β z' u) =
      fun z' : X × X ↦
        (π₁ z' - α • partialGradX f (π₁ z') u + β • (π₁ z' - π₂ z'), π₁ z') := by
    funext z'; exact Prod.ext (hbUpdateMap_fst f α β z' u) (hbUpdateMap_snd f α β z' u)
  rw [hfun]
  have hd : HasFDerivAt
      (fun z' : X × X ↦ (π₁ z' - α • partialGradX f (π₁ z') u + β • (π₁ z' - π₂ z'), π₁ z'))
      (ContinuousLinearMap.prod
        (π₁ - α • ((partialFDerivX (partialGradX f) z.1 u).comp π₁) + β • (π₁ - π₂)) π₁) z :=
    (((π₁.hasFDerivAt.sub (hg1.const_smul α)).add
      ((π₁.hasFDerivAt.sub π₂.hasFDerivAt).const_smul β))).prodMk π₁.hasFDerivAt
  exact hd.fderiv

private lemma clm_conj_pow {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : E₁ ≃L[ℝ] E₂) (T : E₂ →L[ℝ] E₂) (k : ℕ) :
    (e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)) ^ k =
      e.symm.toContinuousLinearMap.comp ((T ^ k).comp e.toContinuousLinearMap) := by
  induction k with
  | zero => ext v; simp
  | succ k ih =>
    ext v
    simp [pow_succ', ContinuousLinearMap.mul_def, ih]

/-- Operator-norm invariance of the Gelfand spectral radius between the product (`ℓ_∞`) and
Euclidean (`WithLp 2`) Heavy-ball state Jacobians. -/
theorem gelfandRadius_partialFDerivX_hbUpdateMapL2_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → U → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (α β : ℝ)
    (z : WithLp 2 (X × X)) (u : U) :
    gelfandRadius (partialFDerivX (hbUpdateMapL2 f α β) z u) =
      gelfandRadius (partialFDerivX (hbUpdateMap f α β) (WithLp.ofLp z) u) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ X X
  set T := partialFDerivX (hbUpdateMap f α β) (WithLp.ofLp z) u
  have hdiff : HasFDerivAt (fun p : X × X ↦ hbUpdateMap f α β p u) T (e z) := by
    rw [show T = fderiv ℝ (fun p : X × X ↦ hbUpdateMap f α β p u) (e z) from
      partialFDerivX_def _ _ _]
    exact (((contDiff_hbUpdateMap hf α β).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hL2 : partialFDerivX (hbUpdateMapL2 f α β) z u =
      e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap) := by
    rw [partialFDerivX_def]
    have hfun : (fun x' : WithLp 2 (X × X) ↦ hbUpdateMapL2 f α β x' u) =
        e.symm ∘ (fun p : X × X ↦ hbUpdateMap f α β p u) ∘ e := by
      funext x'; exact hbUpdateMapL2_def f α β x' u
    rw [hfun]
    exact (e.symm.hasFDerivAt.comp z (hdiff.comp z e.hasFDerivAt)).fderiv
  rw [hL2]
  set S := e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)
  have hpowS : ∀ k : ℕ, S ^ k =
      e.symm.toContinuousLinearMap.comp ((T ^ k).comp e.toContinuousLinearMap) :=
    clm_conj_pow e T
  have hpowT : ∀ k : ℕ, T ^ k =
      e.toContinuousLinearMap.comp ((S ^ k).comp e.symm.toContinuousLinearMap) := fun k ↦
    ContinuousLinearMap.ext fun w ↦ by simp [hpowS k]
  refine le_antisymm
    (gelfandRadius_le_of_norm_pow_le
      (‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖) fun k ↦ ?_)
    (gelfandRadius_le_of_norm_pow_le
      (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) fun k ↦ ?_)
  · rw [hpowS k]
    calc ‖e.symm.toContinuousLinearMap.comp ((T ^ k).comp e.toContinuousLinearMap)‖
        ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(T ^ k).comp e.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖T ^ k‖ * ‖e.toContinuousLinearMap‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖) * ‖T ^ k‖ := by ring
  · rw [hpowT k]
    calc ‖e.toContinuousLinearMap.comp ((S ^ k).comp e.symm.toContinuousLinearMap)‖
        ≤ ‖e.toContinuousLinearMap‖ * ‖(S ^ k).comp e.symm.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖e.toContinuousLinearMap‖ * (‖S ^ k‖ * ‖e.symm.toContinuousLinearMap‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * ‖S ^ k‖ := by ring

private lemma hessian_symm_and_rayleigh {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → U → ℝ} {m L : U → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hstrong : ∀ u : U, StrongConvexOn Set.univ (m u) (fun x ↦ f x u))
    (hsmooth : ∀ u : U,
      TauCeti.HasLipschitzGrad (L u) (fun x ↦ f x u) (fun x ↦ partialGradX f x u))
    (x : X) (u : U) :
    let H := partialFDerivX (partialGradX f) x u
    (∀ v w : X, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) ∧
      (∀ v : X, m u * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ ∧ ⟪H v, v⟫_ℝ ≤ L u * ‖v‖ ^ 2) := by
  intro H
  have hg := contDiff_partialGradX hf
  obtain ⟨_, hfd_u, hlip_u⟩ := TauCeti.hasLipschitzGrad_iff.mp (hsmooth u)
  have hϕ2 : ContDiff ℝ 2 (fun y ↦ f y u) := hf.comp (contDiff_id.prodMk contDiff_const)
  have hfderiv_eq : fderiv ℝ (fun y ↦ f y u) = fun y ↦ innerSL ℝ (partialGradX f y u) :=
    funext fun y ↦ (hfd_u y).fderiv
  have h2nd : fderiv ℝ (fderiv ℝ (fun y ↦ f y u)) x = (innerSL ℝ (E := X)).comp H := by
    rw [hfderiv_eq]
    exact ((innerSL ℝ (E := X)).hasFDerivAt.comp x (hasFDerivAt_partialGradX_fst hg x u)).fderiv
  have hsymm2 : IsSymmSndFDerivAt ℝ (fun y ↦ f y u) x :=
    hϕ2.contDiffAt.isSymmSndFDerivAt (by simp)
  refine ⟨fun v w ↦ ?_, fun v ↦ ?_⟩
  · have heq := hsymm2.eq v w
    rw [h2nd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, innerSL_apply_apply] at heq
    exact heq.trans (real_inner_comm v (H w))
  · have hline : Tendsto (fun t : ℝ ↦ t⁻¹ • (partialGradX f (x + t • v) u - partialGradX f x u))
        (𝓝[>] 0) (𝓝 (H v)) :=
      ((hasFDerivAt_partialGradX_fst hg x u).hasLineDerivAt v).tendsto_slope_zero_right
    have htend : Tendsto
        (fun t : ℝ ↦ ⟪t⁻¹ • (partialGradX f (x + t • v) u - partialGradX f x u), v⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪H v, v⟫_ℝ) :=
      Filter.Tendsto.inner hline tendsto_const_nhds
    refine ⟨ge_of_tendsto htend ?_, le_of_tendsto htend ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsc := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
        (hstrong u) hfd_u (x + t • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        real_inner_smul_right] at hsc
      rw [real_inner_smul_left]
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      have hmul := mul_le_mul_of_nonneg_left hsc (inv_nonneg.mpr ht2.le)
      have hlhs : (t ^ 2)⁻¹ * (m u * (t ^ 2 * ‖v‖ ^ 2)) = m u * ‖v‖ ^ 2 := by
        field_simp [ht.ne']
      have hrhs : (t ^ 2)⁻¹ * (t * ⟪partialGradX f (x + t • v) u - partialGradX f x u, v⟫_ℝ) =
          t⁻¹ * ⟪partialGradX f (x + t • v) u - partialGradX f x u, v⟫_ℝ := by
        field_simp [ht.ne']
      linarith
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hlip := hlip_u (x + t • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      have hnorm : ‖t⁻¹ • (partialGradX f (x + t • v) u - partialGradX f x u)‖ ≤ L u * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        calc t⁻¹ * ‖partialGradX f (x + t • v) u - partialGradX f x u‖
            ≤ t⁻¹ * (L u * (t * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht.le)
          _ = L u * ‖v‖ := by field_simp [ht.ne']
      exact (real_inner_le_norm _ v).trans
        (by simpa only [mul_assoc, ← sq] using
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))

/-- Pointwise Gelfand spectral-radius bound `ρ(D_z A_{α,β}(z, u)) ≤ heavyBallRate α β (m u) (L u)`
for the Heavy-ball state Jacobian on `m(u)`-strongly convex, `L(u)`-smooth `C^2` objectives. -/
theorem gelfandRadius_partialFDerivX_hbUpdateMap_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : EuclideanSpace ℝ ι → U → ℝ} {m L : U → ℝ} {α β : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hm : ∀ u : U, 0 < m u)
    (hstrong : ∀ u : U, StrongConvexOn Set.univ (m u) (fun x ↦ f x u))
    (hsmooth : ∀ u : U,
      TauCeti.HasLipschitzGrad (L u) (fun x ↦ f x u) (fun x ↦ partialGradX f x u))
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hαL : ∀ u : U, α < 2 * (1 + β) / L u)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (u : U) :
    gelfandRadius (partialFDerivX (hbUpdateMap f α β) z u) ≤
      Optimization.heavyBallRate α β (m u) (L u) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) := ⟨0, EuclideanSpace.single i₀ (1 : ℝ),
    fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_arg (fun v ↦ v i₀) h)⟩
  have hmLu : m u ≤ L u := (hstrong u).le_of_hasLipschitzGrad (hsmooth u)
  obtain ⟨hsymm, hray⟩ := hessian_symm_and_rayleigh hf hstrong hsmooth z.1 u
  let H := partialFDerivX (partialGradX f) z.1 u
  let A_mat : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm H.toLinearMap
  have hA_lin : ∀ q : EuclideanSpace ℝ ι, A_mat.toEuclideanLin q = H q := fun q ↦ by
    simp [A_mat]
  have hA_herm : A_mat.IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp fun v w ↦ by
      rw [hA_lin, hA_lin]; exact hsymm v w
  have hμA : m u • (1 : Matrix ι ι ℝ) ≤ A_mat := by
    let D : Matrix ι ι ℝ := A_mat - m u • (1 : Matrix ι ι ℝ)
    rw [Matrix.le_iff, show A_mat - m u • (1 : Matrix ι ι ℝ) = D from rfl,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    have hD_symm : D.IsHermitian :=
      Matrix.isSymmetric_toEuclideanLin_iff.mp fun x y ↦ by
        simp only [D, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hA_lin,
          show (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id by simp [Matrix.toEuclideanLin],
          LinearMap.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right]
        exact congr_arg₂ (· - ·) (hsymm x y) rfl
    refine ⟨hD_symm, fun v ↦ ?_⟩
    let q : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) D q = D.toEuclideanLin q :=
      DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin D) q
    have hinner : star v ⬝ᵥ D.mulVec v = ⟪q, D.toEuclideanLin q⟫_ℝ := by
      rw [← hclm, Matrix.inner_toEuclideanCLM]; simp [q]
    rw [hinner]
    simp only [D, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hA_lin,
      show (1 : Matrix ι ι ℝ).toEuclideanLin q = q by simp [Matrix.toEuclideanLin],
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (H q) q]; linarith [(hray q).1]
  have hAL : A_mat ≤ L u • (1 : Matrix ι ι ℝ) := by
    let D : Matrix ι ι ℝ := L u • (1 : Matrix ι ι ℝ) - A_mat
    rw [Matrix.le_iff, show L u • (1 : Matrix ι ι ℝ) - A_mat = D from rfl,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    have hD_symm : D.IsHermitian :=
      Matrix.isSymmetric_toEuclideanLin_iff.mp fun x y ↦ by
        simp only [D, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hA_lin,
          show (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id by simp [Matrix.toEuclideanLin],
          LinearMap.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right]
        exact congr_arg₂ (· - ·) rfl (hsymm x y)
    refine ⟨hD_symm, fun v ↦ ?_⟩
    let q : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) D q = D.toEuclideanLin q :=
      DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin D) q
    have hinner : star v ⬝ᵥ D.mulVec v = ⟪q, D.toEuclideanLin q⟫_ℝ := by
      rw [← hclm, Matrix.inner_toEuclideanCLM]; simp [q]
    rw [hinner]
    simp only [D, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hA_lin,
      show (1 : Matrix ι ι ℝ).toEuclideanLin q = q by simp [Matrix.toEuclideanLin],
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (H q) q]; linarith [(hray q).2]
  set J := partialFDerivX (hbUpdateMap f α β) z u
  let g₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun q ↦ A_mat.toEuclideanLin q - 0
  have hJ_step : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      J p = Optimization.heavyBallStep g₀ α β p := fun p ↦ by
    rw [show J = partialFDerivX (hbUpdateMap f α β) z u from rfl,
      partialFDerivX_hbUpdateMap (contDiff_partialGradX hf) α β z u]
    ext <;> simp [Optimization.heavyBallStep_def, g₀, hA_lin, H]
  have hJ_pow : ∀ (k : ℕ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      (J ^ k) p = Optimization.heavyBallPair g₀ α β p.1 p.2 k := by
    intro k p
    induction k with
    | zero => simp [Optimization.heavyBallPair_zero]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, hJ_step,
        Optimization.heavyBallPair_succ]
  set r := Optimization.heavyBallRate α β (m u) (L u)
  have hr_mem := Optimization.heavyBallRate_mem_Ico hβ hα0 (hm u) hmLu (hαL u)
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  obtain ⟨c, _, herr, _⟩ := Optimization.heavyBallIter_linearSystem_sub_le_rate
    (hm u) hmLu hμA hAL 0 hβ hα0 (hαL u) γ hγ
  have hrγ_pos : 0 < r + γ := add_pos_of_nonneg_of_pos hr_mem.1 hγ
  let C : ℝ := max 1 (max c (c / (r + γ)))
  have hC_nn : 0 ≤ C := le_max_of_le_left zero_le_one
  refine gelfandRadius_le_of_bound (C := C) hrγ_pos.le fun k ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_nn (pow_nonneg hrγ_pos.le k))
    fun p ↦ ?_
  rw [hJ_pow k p]
  cases k with
  | zero =>
    rw [Optimization.heavyBallPair_zero, pow_zero, mul_one]
    exact (le_mul_of_one_le_left (norm_nonneg p) (le_max_left 1 _))
  | succ n =>
    have hf1 : ‖(Optimization.heavyBallPair g₀ α β p.1 p.2 (n + 1)).1‖ ≤
        c * (r + γ) ^ (n + 1) * ‖p‖ := by
      simpa [Optimization.heavyBallPair_fst, Prod.norm_def, g₀, r] using herr p.1 p.2 (n + 1)
    have hf2 : ‖(Optimization.heavyBallPair g₀ α β p.1 p.2 (n + 1)).2‖ ≤
        (c / (r + γ)) * (r + γ) ^ (n + 1) * ‖p‖ := by
      have hn : ‖Optimization.heavyBallIter g₀ α β p.1 p.2 n‖ ≤ c * (r + γ) ^ n * ‖p‖ := by
        simpa [Prod.norm_def, g₀, r] using herr p.1 p.2 n
      rw [Optimization.heavyBallPair_snd]
      calc ‖Optimization.heavyBallIter g₀ α β p.1 p.2 n‖
          ≤ c * (r + γ) ^ n * ‖p‖ := hn
        _ = (c / (r + γ)) * (r + γ) ^ (n + 1) * ‖p‖ := by
            rw [pow_succ]; field_simp [hrγ_pos.ne']
    rw [Prod.norm_def]
    exact max_le
      (hf1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _))
          (pow_nonneg hrγ_pos.le _)) (norm_nonneg p)))
      (hf2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _))
          (pow_nonneg hrγ_pos.le _)) (norm_nonneg p)))

/-- Heavy-ball state-Jacobian spectral radius `< 1` vs. global norm non-contraction
(`rem:FixMap:Contraction` (ii), `main.tex:157-159`): on `m(u)`-strongly convex, `L(u)`-smooth
`C^2` objectives over Euclidean state spaces with `β ∈ [0, 1)` and `0 < α < 2(1 + β)/L(u)`,
the Gelfand spectral radius of `D_z A_{α,β}(z, u)` (in both product and `WithLp 2` Euclidean
norms) is bounded by `Optimization.heavyBallRate α β (m u) (L u) < 1` at every `(z, u)`,
whereas neither `hbUpdateMap` nor `hbUpdateMapL2` satisfies `IsC1ContractionMap`. -/
theorem heavyBall_spectralBound_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : EuclideanSpace ℝ ι → U → ℝ} {m L : U → ℝ} {α β : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hm : ∀ u : U, 0 < m u)
    (hstrong : ∀ u : U, StrongConvexOn Set.univ (m u) (fun x ↦ f x u))
    (hsmooth : ∀ u : U,
      TauCeti.HasLipschitzGrad (L u) (fun x ↦ f x u) (fun x ↦ partialGradX f x u))
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hαL : ∀ u : U, α < 2 * (1 + β) / L u) :
    (∀ (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (u : U),
      gelfandRadius (partialFDerivX (hbUpdateMap f α β) z u) ≤
        Optimization.heavyBallRate α β (m u) (L u) ∧
      gelfandRadius (partialFDerivX (hbUpdateMap f α β) z u) < 1) ∧
    (∀ (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) (u : U),
      gelfandRadius (partialFDerivX (hbUpdateMapL2 f α β) z u) ≤
        Optimization.heavyBallRate α β (m u) (L u) ∧
      gelfandRadius (partialFDerivX (hbUpdateMapL2 f α β) z u) < 1) ∧
    ¬ IsC1ContractionMap (hbUpdateMap f α β) ∧ ¬ IsC1ContractionMap (hbUpdateMapL2 f α β) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) := ⟨0, EuclideanSpace.single i₀ (1 : ℝ),
    fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_arg (fun v ↦ v i₀) h)⟩
  have hrate_lt : ∀ u : U, Optimization.heavyBallRate α β (m u) (L u) < 1 := fun u ↦
    (Optimization.heavyBallRate_mem_Ico hβ hα0 (hm u)
      ((hstrong u).le_of_hasLipschitzGrad (hsmooth u)) (hαL u)).2
  refine ⟨fun z u ↦ ?_, fun z u ↦ ?_,
    not_isC1ContractionMap_hbUpdateMap f α β, not_isC1ContractionMap_hbUpdateMapL2 f α β⟩
  · have hle := gelfandRadius_partialFDerivX_hbUpdateMap_le hf hm hstrong hsmooth hβ hα0 hαL z u
    exact ⟨hle, hle.trans_lt (hrate_lt u)⟩
  · rw [gelfandRadius_partialFDerivX_hbUpdateMapL2_eq hf α β z u]
    have hle := gelfandRadius_partialFDerivX_hbUpdateMap_le hf hm hstrong hsmooth hβ hα0 hαL
      (WithLp.ofLp z) u
    exact ⟨hle, hle.trans_lt (hrate_lt u)⟩

private lemma norm_le_gelfandRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {μ : ℝ} (hμ : μ ∈ spectrum ℝ T) :
    |μ| ≤ gelfandRadius T := by
  by_contra! hlt
  have hμ_pos : 0 < |μ| := (gelfandRadius_nonneg T).trans_lt hlt
  have hμ0 : μ ≠ 0 := abs_pos.mp hμ_pos
  set r : ℝ := (gelfandRadius T + |μ|) / 2
  have hr_gt : gelfandRadius T < r := by dsimp [r]; linarith
  have hr_lt : r < |μ| := by dsimp [r]; linarith
  have hr_nn : 0 ≤ r := (gelfandRadius_nonneg T).trans hr_gt.le
  obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hr_gt
  set S : E →L[ℝ] E := μ⁻¹ • T
  have hS_pow : ∀ n : ℕ, ‖S ^ n‖ ≤ C * (r / |μ|) ^ n := fun n ↦ by
    rw [smul_pow, norm_smul, norm_pow, Real.norm_eq_abs, abs_inv]
    calc |μ|⁻¹ ^ n * ‖T ^ n‖
        ≤ |μ|⁻¹ ^ n * (C * r ^ n) :=
          mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg (inv_nonneg.mpr hμ_pos.le) n)
      _ = C * (r / |μ|) ^ n := by
          rw [mul_left_comm, ← mul_pow, mul_comm |μ|⁻¹, ← div_eq_mul_inv]
  have htend : Tendsto (fun n : ℕ ↦ C * (r / |μ|) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hr_nn hμ_pos.le) ((div_lt_one hμ_pos).mpr hr_lt)).const_mul C
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 1 zero_lt_one).exists
  have hunit_pow : IsUnit (1 - S ^ n) := isUnit_one_sub_of_norm_lt_one ((hS_pow n).trans_lt hn)
  have hgeom : ∀ k : ℕ, (1 - S) * (∑ i ∈ Finset.range k, S ^ i) = 1 - S ^ k ∧
      (∑ i ∈ Finset.range k, S ^ i) * (1 - S) = 1 - S ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2]
      have h1 : (1 - S) * S ^ k = S ^ k - S ^ (k + 1) := by rw [sub_mul, one_mul, ← pow_succ']
      have h2 : S ^ k * (1 - S) = S ^ k - S ^ (k + 1) := by rw [mul_sub, mul_one, ← pow_succ]
      rw [h1, h2]; exact ⟨by abel, by abel⟩
  have hunit_sub : IsUnit (1 - S) := by
    rcases hunit_pow with ⟨u, hu⟩
    let rInv : E →L[ℝ] E := (∑ i ∈ Finset.range n, S ^ i) * ↑u⁻¹
    let lInv : E →L[ℝ] E := ↑u⁻¹ * (∑ i ∈ Finset.range n, S ^ i)
    have hr : (1 - S) * rInv = 1 := by rw [← mul_assoc, (hgeom n).1, ← hu, Units.mul_inv]
    have hl : lInv * (1 - S) = 1 := by rw [mul_assoc, (hgeom n).2, ← hu, Units.inv_mul]
    have hrl : lInv = rInv := by
      calc lInv = lInv * ((1 - S) * rInv) := by rw [hr, mul_one]
        _ = (lInv * (1 - S)) * rInv := (mul_assoc _ _ _).symm
        _ = rInv := by rw [hl, one_mul]
    exact ⟨⟨1 - S, rInv, hr, hrl ▸ hl⟩, rfl⟩
  have heq : algebraMap ℝ (E →L[ℝ] E) μ - T = μ • (1 - S) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  have hunit : IsUnit (algebraMap ℝ (E →L[ℝ] E) μ - T) := by
    rw [heq]; rcases hunit_sub with ⟨w, hw⟩
    refine ⟨⟨μ • (1 - S), μ⁻¹ • ↑w⁻¹, ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ0, one_smul, ← hw, Units.mul_inv]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ0, one_smul, ← hw, Units.inv_mul]
  exact hμ hunit

/-- Any real eigenvalue `μ` in the spectrum of the Heavy-ball state Jacobian satisfies
`|μ| ≤ Optimization.heavyBallRate α β (m u) (L u) < 1`. -/
theorem abs_lt_one_of_mem_spectrum_partialFDerivX_hbUpdateMap {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : EuclideanSpace ℝ ι → U → ℝ} {m L : U → ℝ} {α β : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hm : ∀ u : U, 0 < m u)
    (hstrong : ∀ u : U, StrongConvexOn Set.univ (m u) (fun x ↦ f x u))
    (hsmooth : ∀ u : U,
      TauCeti.HasLipschitzGrad (L u) (fun x ↦ f x u) (fun x ↦ partialGradX f x u))
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hαL : ∀ u : U, α < 2 * (1 + β) / L u)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (u : U) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (partialFDerivX (hbUpdateMap f α β) z u)) :
    |μ| ≤ Optimization.heavyBallRate α β (m u) (L u) ∧ |μ| < 1 := by
  have hle : |μ| ≤ gelfandRadius (partialFDerivX (hbUpdateMap f α β) z u) :=
    norm_le_gelfandRadius hμ
  have hspec := (heavyBall_spectralBound_lt_one hf hm hstrong hsmooth hβ hα0 hαL).1 z u
  exact ⟨hle.trans hspec.1, hle.trans_lt hspec.2⟩

/-- Optimal Polyak Heavy-ball parameters `α = 4 / (√L + √m)^2`, `β = ((√L - √m)/(√L + √m))^2`
for uniform strong convexity `m > 0` and smoothness `L ≥ m`, achieving spectral radius bound
`(√L - √m) / (√L + √m) < 1` in both product and `WithLp 2` norms while still failing
`IsC1ContractionMap`. -/
theorem heavyBall_optimal_spectralBound_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : EuclideanSpace ℝ ι → U → ℝ} {m L : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hm : 0 < m) (hmL : m ≤ L)
    (hstrong : ∀ u : U, StrongConvexOn Set.univ m (fun x ↦ f x u))
    (hsmooth : ∀ u : U,
      TauCeti.HasLipschitzGrad L (fun x ↦ f x u) (fun x ↦ partialGradX f x u)) :
    let lamOpt := (Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m)
    let α := 4 / (Real.sqrt L + Real.sqrt m) ^ 2
    let β := lamOpt ^ 2
    0 < α ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧ α < 2 * (1 + β) / L ∧ lamOpt < 1 ∧
      (∀ (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (u : U),
        gelfandRadius (partialFDerivX (hbUpdateMap f α β) z u) ≤ lamOpt ∧
        gelfandRadius (partialFDerivX (hbUpdateMap f α β) z u) < 1) ∧
      (∀ (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) (u : U),
        gelfandRadius (partialFDerivX (hbUpdateMapL2 f α β) z u) ≤ lamOpt ∧
        gelfandRadius (partialFDerivX (hbUpdateMapL2 f α β) z u) < 1) ∧
      ¬ IsC1ContractionMap (hbUpdateMap f α β) ∧ ¬ IsC1ContractionMap (hbUpdateMapL2 f α β) := by
  intro lamOpt α β
  have hL : 0 < L := hm.trans_le hmL
  have hsum_pos : 0 < Real.sqrt L + Real.sqrt m :=
    add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hm)
  have hsum_ne : Real.sqrt L + Real.sqrt m ≠ 0 := hsum_pos.ne'
  have hlam_nn : 0 ≤ lamOpt :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hmL)) hsum_pos.le
  have hlam_lt : lamOpt < 1 := (div_lt_one hsum_pos).mpr (by linarith [Real.sqrt_pos.mpr hm])
  have hα0 : 0 < α := div_pos (by norm_num) (sq_pos_of_pos hsum_pos)
  have hβ : β ∈ Set.Ico (0 : ℝ) 1 := ⟨sq_nonneg lamOpt, by nlinarith⟩
  have hαL : α < 2 * (1 + β) / L := by
    rw [lt_div_iff₀ hL]
    dsimp only [α, β, lamOpt]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hsum_pos)]
    have hnum : 2 * (1 + ((Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m)) ^ 2) *
        (Real.sqrt L + Real.sqrt m) ^ 2 = 4 * (L + m) := by
      field_simp [hsum_ne]
      nlinarith [Real.sq_sqrt hL.le, Real.sq_sqrt hm.le]
    rw [hnum]; linarith
  have hspec := heavyBall_spectralBound_lt_one hf (fun _ ↦ hm) hstrong hsmooth hβ hα0 (fun _ ↦ hαL)
  rw [Optimization.heavyBallRate_optimal hm hmL] at hspec
  exact ⟨hα0, hβ, hαL, hlam_lt, hspec.1, hspec.2.1, hspec.2.2⟩

end HeavyBallSpectralRadius

end Papers.arxiv_2602_19733
