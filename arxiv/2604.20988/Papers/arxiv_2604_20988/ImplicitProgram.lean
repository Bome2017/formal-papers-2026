module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Determinant
import Papers.arxiv_2604_20988.PiecewiseSmooth
import Papers.arxiv_2604_20988.PolyhedralProjection
import Papers.arxiv_2604_20988.NormalMapHomeo
import Papers.arxiv_2604_20988.PC1ImplicitFunction
import Papers.arxiv_2604_20988.ParametricProjection
import Papers.arxiv_2604_20988.NormalMapOrientation
import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Implicit Programming Theorem for Parametric Variational Inequalities

This module proves Theorem 1.10 of `ch4.tex` under standard Lean
axioms, establishing existence and local uniqueness of a `PC¹` implicit solution map (and the
basic implicit function property `BIF`) under MFCQ, CRCQ, and SCOC, together with shared
calculus, linear-algebra, and Schur-complement helpers used in sensitivity and differentiability
analyses.

## Main declarations

- `Papers.arxiv_2604_20988.exists_pc1_implicitNormalMap_data`: normal-map selection and `PC¹`
  implicit solution data under MFCQ, CRCQ, and SCOC.
- `Papers.arxiv_2604_20988.exists_pc1_implicitSolutionMap_of_mfcq_crcq_scoc`: Theorem 1.10
  (existence and local uniqueness of a `PC¹` implicit solution map under MFCQ, CRCQ, and SCOC,
  implying the basic implicit function property `BIF`).
- `Papers.arxiv_2604_20988.hasBasicImplicitFunctionProp_of_mfcq_crcq_scoc`: BIF corollary of
  Theorem 1.10.

## Source correspondence

- `ch4.tex`: Theorem 1.10.

## Formalization notes

None.
-/

public section

open Filter Set Metric Matrix
open GameTheory (IsVariationalInequalitySol hilbertProjection
  isVariationalInequalitySol_iff_hilbertProjection_eq)
open InnerProductSpace (toDual)
open Finset (mem_filter sum_congr sum_coe_sort sum_add_distrib
  sum_neg_distrib mem_univ mem_coe coe_subset)
open ContinuousLinearMap (coe_id')
open Submodule (span)
open FunLike (coe_add coe_sub)
open WithLp (ofLp_add ofLp_sum ofLp_smul)
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2604_20988

local notation "Euc(" k ")" => EuclideanSpace ℝ (Fin k)
local notation "idL" => ContinuousLinearMap.id ℝ
local notation "eUnit" => EuclideanSpace.single
local notation "gradX(" f ", " x ", " y ")" => ∇ (fun w ↦ f (w, y)) x
local notation "gradY(" f ", " x ", " y ")" => ∇ (fun z ↦ f (x, z)) y
local notation "hessY(" f ", " x ", " y ")" => fderiv ℝ (fun z ↦ ∇ (fun w ↦ f (x, w)) z) y
local notation "LCS(" g ", " x ")" => lowerConstraintSet g x
local notation "SCOC(" F ", " g ", " x ", " y ")" => scocIndexFamilies F g x y
local notation "LMS(" F ", " g ", " x ", " y ")" => lowerMultiplierSet F g x y
local notation "ACS(" g ", " x ", " y ")" => activeConstraintSet g x y
local notation "basisM(" m ")" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin m) ℝ)
local notation "VI" => IsVariationalInequalitySol
local notation "hProj" => hilbertProjection
local notation "kktOM" => kktOrientationMatrix

/-! ### 1. Calculus, Linear-Algebra, and Schur-Complement Helpers -/

section Helpers

/-- Block-matrix expansion of `kktOrientationMatrix`. -/
lemma kktOrientationMatrix_eq_fromBlocks {m : ℕ} {J : Type*} (H : Matrix (Fin m) (Fin m) ℝ)
    (G : Matrix (Fin m) J ℝ) : kktOrientationMatrix H G = fromBlocks H G (-Gᵀ) 0 := rfl

private noncomputable def mCLM {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix basisM(m) basisM(m) L.toLinearMap

private lemma mCLM_apply {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) (a b : Fin m) :
    mCLM L a b = (L (eUnit b 1)).ofLp a := by
  simp [mCLM, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private lemma mCLM_mulVec {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) (y : Euc(m)) :
    mCLM L *ᵥ y.ofLp = (L y).ofLp := by
  ext a
  have ha := congr_fun (LinearMap.toMatrix_mulVec_repr basisM(m) basisM(m) L.toLinearMap y) a
  rw [show ⇑(basisM(m).repr y) = y.ofLp from funext fun _ ↦ by
    simp [EuclideanSpace.basisFun_repr]] at ha
  simpa [mCLM, EuclideanSpace.basisFun_repr] using ha

/-- Along any ray `t ↦ x + t • d`, the point approaches `x` as `t → 0⁺`. -/
lemma tendsto_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x d : E) :
    Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] 0) (𝓝 x) := by
  have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (h0.smul (tendsto_const_nhds (x := d)))

/-- Total Fréchet derivative of a `C²` scalar function on `Euc(n) × Euc(m)` in terms of its
partial gradients. -/
lemma hasFDerivAt_prod_grad {n m : ℕ} {f : Euc(n) × Euc(m) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Euc(n)) (y : Euc(m)) :
    HasFDerivAt f ((toDual ℝ Euc(n) (gradX(f, x, y))).comp (ContinuousLinearMap.fst ℝ _ _) +
      (toDual ℝ Euc(m) (gradY(f, x, y))).comp (ContinuousLinearMap.snd ℝ _ _)) (x, y) := by
  have hfd := (hf.differentiable (by norm_num) (x, y)).hasFDerivAt
  have hfx : HasFDerivAt (fun w ↦ f (w, y)) (toDual ℝ Euc(n) (gradX(f, x, y))) x :=
    hasGradientAt_iff_hasFDerivAt.mp (((hf.differentiable (by norm_num) (x, y)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const y))).hasGradientAt)
  have h1 := (hfd.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).unique hfx
  have h2 := (hfd.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).unique
    (hasFDerivAt_snd_toDual_grad hf x y)
  have hL : (toDual ℝ Euc(n) (gradX(f, x, y))).comp (ContinuousLinearMap.fst ℝ _ _) +
      (toDual ℝ Euc(m) (gradY(f, x, y))).comp (ContinuousLinearMap.snd ℝ _ _) =
      fderiv ℝ f (x, y) := ContinuousLinearMap.ext fun p ↦ by
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    have hp1 := congrArg (fun L : StrongDual ℝ Euc(n) ↦ L p.1) h1
    have hp2 := congrArg (fun L : StrongDual ℝ Euc(m) ↦ L p.2) h2
    conv_rhs => rw [hp, map_add]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ← hp1, ← hp2]
    rfl
  rwa [hL]

/-- Partial Fréchet derivative with respect to `y` of the lower-level Lagrangian map. -/
lemma fderiv_lagY_eq {n m : ℕ} {ι : Type*} [Fintype ι]
    {F : Euc(n) × Euc(m) → Euc(m)} {g : ι → Euc(n) × Euc(m) → ℝ} {xBar : Euc(n)} {yBar : Euc(m)}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hF : ContDiff ℝ 1 F) (lam : ι → ℝ) :
    fderiv ℝ (fun y ↦ F (xBar, y) + ∑ i : ι, lam i • gradY(g i, xBar, y)) yBar =
      fderiv ℝ (fun z ↦ F (xBar, z)) yBar + ∑ i : ι, lam i • hessY(g i, xBar, yBar) :=
  ((differentiableAt_snd_of_differentiableAt
    (hF.differentiable one_ne_zero (xBar, yBar))).hasFDerivAt.fun_add
    (HasFDerivAt.fun_sum fun i _ ↦ (differentiableAt_snd_of_differentiableAt
      ((contDiff_grad_snd (hg i)).differentiable
        one_ne_zero (xBar, yBar))).hasFDerivAt.const_smul (lam i))).fderiv

/-- Chain rule for directional derivatives of `x ↦ f (x, v x)` with `f` Fréchet differentiable at
`(xBar, v xBar)` and `v` directionally differentiable at `xBar` along `dx`. -/
lemma hasDirDerivAt_comp_prod {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : E₁ × E₂ → E₃} {L : E₁ × E₂ →L[ℝ] E₃} {v : E₁ → E₂} {xBar dx : E₁} {dv : E₂}
    (hf : HasFDerivAt f L (xBar, v xBar)) (hv : HasDirDerivAt v dv xBar dx) :
    HasDirDerivAt (fun x ↦ f (x, v x)) (L (dx, dv)) xBar dx := by
  let γ : ℝ → E₁ × E₂ := fun t ↦ (xBar + t • dx, v (xBar + t • dx))
  have hq : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - (xBar, v xBar))) (𝓝[>] 0) (𝓝 (dx, dv)) := by
    refine ((tendsto_const_nhds (x := dx)).prodMk_nhds hv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext <;> simp [γ, inv_smul_smul₀ ht.ne']
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (xBar, v xBar)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    have hlim := (tendsto_const_nhds (x := (xBar, v xBar))).add (h0.smul hq)
    simp only [zero_smul, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  rw [hasDirDerivAt_def, Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := ‖(dx, dv)‖ + 1; have hM : 0 < M := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (L.continuous.continuousAt.tendsto.comp hq) (ε / 2)
      (half_pos hε), hq.norm.eventually (Iio_mem_nhds (lt_add_one _)),
      hγ.eventually (hf.isLittleO.def (div_pos (half_pos hε) hM)),
      self_mem_nhdsWithin] with t hLt hqt hlot (ht : 0 < t)
  rw [dist_eq_norm] at hLt ⊢
  have hsplit : t⁻¹ • (f (xBar + t • dx, v (xBar + t • dx)) - f (xBar, v xBar)) - L (dx, dv) =
      t⁻¹ • (f (γ t) - f (xBar, v xBar) - L (γ t - (xBar, v xBar))) +
      (L (t⁻¹ • (γ t - (xBar, v xBar))) - L (dx, dv)) := by
    dsimp only [γ]; rw [smul_sub, smul_sub, smul_sub, map_smul]; abel
  have hrem : ‖t⁻¹ • (f (γ t) - f (xBar, v xBar) - L (γ t - (xBar, v xBar)))‖ < ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have h1 := mul_le_mul_of_nonneg_left hlot (inv_nonneg.mpr ht.le)
    have h2 : t⁻¹ * ‖γ t - (xBar, v xBar)‖ < M := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hqt; exact hqt
    calc t⁻¹ * ‖f (γ t) - f (xBar, v xBar) - L (γ t - (xBar, v xBar))‖
      _ ≤ (ε / 2 / M) * (t⁻¹ * ‖γ t - (xBar, v xBar)‖) := by linarith
      _ < (ε / 2 / M) * M := mul_lt_mul_of_pos_left h2 (div_pos (half_pos hε) hM)
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM.ne'
  calc ‖t⁻¹ • (f (xBar + t • dx, v (xBar + t • dx)) - f (xBar, v xBar)) - L (dx, dv)‖
    _ ≤ ‖t⁻¹ • (f (γ t) - f (xBar, v xBar) - L (γ t - (xBar, v xBar)))‖ +
        ‖L (t⁻¹ • (γ t - (xBar, v xBar))) - L (dx, dv)‖ := hsplit ▸ norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hrem hLt
    _ = ε := add_halves ε

/-- Symmetric positive-definite square root of a symmetric positive-definite linear operator on
`EuclideanSpace ℝ (Fin m)`. -/
lemma symm_sqrt {m : ℕ} {Q : Euc(m) →L[ℝ] Euc(m)}
    (hQ_symm : Q.toLinearMap.IsSymmetric) (hQ_pos : ∀ y : Euc(m), y ≠ 0 → 0 < ⟪Q y, y⟫_ℝ) :
    ∃ S : Euc(m) ≃L[ℝ] Euc(m), (∀ u w, ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ) ∧ ∀ u, S (S u) = Q u := by
  have hfin : Module.finrank ℝ Euc(m) = m := finrank_euclideanSpace_fin
  let b := hQ_symm.eigenvectorBasis hfin; let ev := hQ_symm.eigenvalues hfin
  have hev_pos : ∀ k : Fin m, 0 < ev k := fun k ↦ by
    have hpos := hQ_pos (b k) (b.orthonormal.ne_zero k)
    rwa [show Q (b k) = ev k • b k from hQ_symm.apply_eigenvectorBasis hfin k,
      real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one] at hpos
  let S_lin : Euc(m) ≃ₗ[ℝ] Euc(m) :=
    ⟨⟨⟨fun y ↦ b.repr.symm (WithLp.toLp 2 fun k ↦ Real.sqrt (ev k) * (b.repr y).ofLp k),
      fun _ _ ↦ by apply b.repr.injective; ext k; simp [mul_add]⟩,
      fun _ _ ↦ by apply b.repr.injective; ext k; simp; ring⟩,
      fun y ↦ b.repr.symm (WithLp.toLp 2 fun k ↦ (Real.sqrt (ev k))⁻¹ * (b.repr y).ofLp k),
      fun _ ↦ by
        apply b.repr.injective; ext k
        simp [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hev_pos k)).ne'],
      fun _ ↦ by
        apply b.repr.injective; ext k
        simp [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hev_pos k)).ne']⟩
  refine ⟨S_lin.toContinuousLinearEquiv, fun u w ↦ ?_, fun u ↦ ?_⟩
  · change ⟪S_lin u, w⟫_ℝ = ⟪u, S_lin w⟫_ℝ
    rw [← b.repr.inner_map_map (S_lin u) w, ← b.repr.inner_map_map u (S_lin w)]
    simp only [S_lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]; exact sum_congr rfl fun k _ ↦ by ring
  · apply b.repr.injective; ext k
    change (b.repr (S_lin (S_lin u))).ofLp k = (b.repr (Q u)).ofLp k
    rw [show (b.repr (Q u)).ofLp k = ev k * (b.repr u).ofLp k by
      simpa [b, ev] using hQ_symm.eigenvectorBasis_apply_self_apply hfin u k]
    simp only [S_lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearIsometryEquiv.apply_symm_apply]; rw [← mul_assoc, Real.mul_self_sqrt (hev_pos k).le]

/-- Extend a linearly independent subset `J₀` of an indexed family `v` to a basis `B ⊆ J₀ ∪ I`
spanning `v '' (J₀ ∪ I)`. -/
lemma exists_finset_basis_extension {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (v : ι → V) {J₀ : Finset ι}
    (hli : LinearIndependent ℝ (fun j : J₀ ↦ v j.1)) (I : Finset ι) :
    ∃ B : Finset ι, J₀ ⊆ B ∧ B ⊆ J₀ ∪ I ∧
      LinearIndependent ℝ (fun j : B ↦ v j.1) ∧
      span ℝ (v '' (B : Set ι)) = span ℝ (v '' ((J₀ ∪ I : Finset ι) : Set ι)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨J₀, Subset.rfl, by simp, hli, by simp⟩
  | @insert a s _ ih =>
    rcases ih with ⟨B, hJ₀B, hBs, hBli, hBspan⟩
    have hBs' : B ⊆ J₀ ∪ insert a s :=
      hBs.trans (Finset.union_subset_union_right (Finset.subset_insert a s))
    by_cases hmem : v a ∈ span ℝ (v '' (B : Set ι))
    · refine ⟨B, hJ₀B, hBs', hBli,
        le_antisymm (Submodule.span_mono (image_mono (coe_subset.mpr hBs'))) ?_⟩
      rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      rcases Finset.mem_union.mp (mem_coe.mp hi) with hiJ | his
      · exact hBspan ▸ Submodule.subset_span ⟨i, mem_coe.mpr (Finset.mem_union_left _ hiJ), rfl⟩
      · rcases Finset.mem_insert.mp his with hia | his'
        · exact hia ▸ hmem
        · exact hBspan ▸ Submodule.subset_span ⟨i, mem_coe.mpr (Finset.mem_union_right _ his'), rfl⟩
    · have haB : a ∉ B := fun h ↦ hmem (Submodule.subset_span ⟨a, mem_coe.mpr h, rfl⟩)
      let B' : Finset ι := insert a B
      have hli' : LinearIndependent ℝ (fun j : B' ↦ v j.1) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hsplit : c ⟨a, Finset.mem_insert_self a B⟩ • v a +
            ∑ j : B, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • v j.1 = 0 := by
          have h1 : ∑ j : B', c j • v j.1 =
              ∑ i ∈ B', if hi : i ∈ B' then c ⟨i, hi⟩ • v i else 0 :=
            (sum_coe_sort B' (fun i ↦ if hi : i ∈ B' then c ⟨i, hi⟩ • v i else 0)).symm.trans
              (sum_congr rfl fun j _ ↦ by simp [j.2]) |>.symm
          rw [h1, Finset.sum_insert haB,
            dite_eq_left_of_eq_true (eq_true (Finset.mem_insert_self a B))] at hc
          rw [← hc]; congr 1; rw [← sum_coe_sort B]
          exact sum_congr rfl fun j _ ↦ by simp [B', Finset.mem_insert_of_mem j.2]
        have hca : c ⟨a, Finset.mem_insert_self a B⟩ = 0 := by
          by_contra hne; refine hmem ?_
          rw [show v a = (-(c ⟨a, Finset.mem_insert_self a B⟩)⁻¹) •
              ∑ j : B, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • v j.1 by
            have h0 := eq_neg_of_add_eq_zero_left hsplit
            calc v a = (c ⟨a, Finset.mem_insert_self a B⟩)⁻¹ •
                  (c ⟨a, Finset.mem_insert_self a B⟩ • v a) := by rw [inv_smul_smul₀ hne]
              _ = _ := by rw [h0, smul_neg, neg_smul]]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, mem_coe.mpr j.2, rfl⟩))
        rw [hca, zero_smul, zero_add] at hsplit
        have hcB := Fintype.linearIndependent_iff.mp hBli
          (fun j : B ↦ c ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hsplit
        intro j; rcases Finset.mem_insert.mp j.2 with hja | hjB
        · have : j = ⟨a, Finset.mem_insert_self a B⟩ := Subtype.ext hja; rwa [this]
        · exact hcB ⟨j.1, hjB⟩
      have hB'sub : B' ⊆ J₀ ∪ insert a s :=
        Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self a s)) hBs'
      refine ⟨B', hJ₀B.trans (Finset.subset_insert a B), hB'sub, hli',
        le_antisymm (Submodule.span_mono (image_mono (coe_subset.mpr hB'sub))) ?_⟩
      rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      rcases Finset.mem_union.mp (mem_coe.mp hi) with hiJ | his
      · exact Submodule.span_mono (image_mono (coe_subset.mpr (Finset.subset_insert a B)))
          (hBspan ▸ Submodule.subset_span ⟨i, mem_coe.mpr (Finset.mem_union_left _ hiJ), rfl⟩)
      · rcases Finset.mem_insert.mp his with hia | his'
        · exact hia ▸ Submodule.subset_span ⟨a, mem_coe.mpr (Finset.mem_insert_self a B), rfl⟩
        · exact Submodule.span_mono (image_mono (coe_subset.mpr (Finset.subset_insert a B)))
            (hBspan ▸ Submodule.subset_span ⟨i, mem_coe.mpr (Finset.mem_union_right _ his'), rfl⟩)

/-- The active gradients indexed by the support of an extreme lower-level multiplier are linearly
independent. -/
lemma linearIndependent_support_of_mem_extremePoints {n m : ℕ} {ι : Type*} [Fintype ι]
    {F : Euc(n) × Euc(m) → Euc(m)} {g : ι → Euc(n) × Euc(m) → ℝ}
    {xBar : Euc(n)} {yBar : Euc(m)} {lam : ι → ℝ}
    (hlam_ext : lam ∈ Set.extremePoints ℝ (LMS(F, g, xBar, yBar))) :
    LinearIndependent ℝ (fun j : (Finset.univ.filter fun i ↦ lam i ≠ 0) ↦
      gradY(g j.1, xBar, yBar)) := by
  classical
  let J₀ := Finset.univ.filter fun i : ι ↦ lam i ≠ 0
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne; push Not at hne
  rcases hne with ⟨j₀, hj₀⟩
  let c' : ι → ℝ := fun i ↦ if hi : i ∈ J₀ then c ⟨i, hi⟩ else 0
  have hcsum : ∑ i : ι, c' i • gradY(g i, xBar, yBar) = 0 := by
    rw [← sum_subtype_eq_univ_of_support J₀ c' _ fun i hi ↦ by
      by_contra hni; exact hi (by simp [c', hni])]
    simpa [c'] using hc
  let M : ℝ := (∑ j : J₀, |c j|) + 1; have hM_pos : 0 < M := by positivity
  rcases Finset.exists_min_image J₀ lam ⟨j₀.1, j₀.2⟩ with ⟨imin, himin, hmin⟩
  have hε_pos : 0 < lam imin / M := div_pos
    (lt_of_le_of_ne (hlam_ext.1.1 imin) (Ne.symm (mem_filter.mp himin).2)) hM_pos
  set ε : ℝ := lam imin / M
  have hmem_pm : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      (fun i ↦ lam i + sgn * ε * c' i) ∈ LMS(F, g, xBar, yBar) := fun sgn hsgn ↦ by
    refine ⟨fun i ↦ ?_, by simp only [add_smul, sum_add_distrib, mul_smul, ← Finset.smul_sum,
      hcsum, smul_zero, add_zero]; exact hlam_ext.1.2.1, fun i ↦ ?_⟩
    · by_cases hi : i ∈ J₀
      · have hle : ε * |c ⟨i, hi⟩| ≤ lam i :=
          (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (c k))
            (mem_univ ⟨i, hi⟩)).trans (le_of_lt (lt_add_one _))) hε_pos.le).trans
          ((div_mul_cancel₀ _ hM_pos.ne').le.trans (hmin i hi))
        have habs : |sgn * ε * c' i| = ε * |c ⟨i, hi⟩| := by
          simp only [c', hi, ↓reduceDIte, abs_mul, abs_of_pos hε_pos]
          rcases hsgn with rfl | rfl <;> simp
        linarith [habs ▸ neg_abs_le (sgn * ε * c' i)]
      · simp [c', hi, hlam_ext.1.1 i]
    · by_cases hi : i ∈ J₀
      · simp [(mul_eq_zero.mp (hlam_ext.1.2.2 i)).resolve_left (mem_filter.mp hi).2]
      · simp [c', hi, hlam_ext.1.2.2 i]
  have heq := hlam_ext.2 (hmem_pm 1 (Or.inl rfl)) (hmem_pm (-1) (Or.inr rfl))
    ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num,
      funext fun i ↦ by dsimp; ring⟩
  have h0 := congr_fun heq j₀.1
  have hc'j : c' j₀.1 = c j₀ := by simp [c']
  simp only [one_mul, hc'j, add_eq_left] at h0
  exact hj₀ ((mul_eq_zero.mp h0).resolve_left hε_pos.ne')

/-- Schur-complement determinant sign transfer from the KKT orientation matrix to the linearized
normal-map Jacobian `(DF_y ∘ Dy + I - Dy)`. -/
lemma det_kkt_schur_factor {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Euc(n) × Euc(m) → Euc(m)} {g : ι → Euc(n) × Euc(m) → ℝ}
    {xBar : Euc(n)} {yBar : Euc(m)}
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F) {J : Finset ι} (hJ : J ∈ SCOC(F, g, xBar, yBar))
    {lam : ι → ℝ} (hlam : lam ∈ LMS(F, g, xBar, yBar)) (hlam_supp : ∀ i, lam i ≠ 0 → i ∈ J)
    {Dy : Euc(m) →L[ℝ] Euc(m)} {U : Matrix J (Fin m) ℝ}
    (hstat : ∀ b : Fin m,
      (idL Euc(m) + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)) (Dy (eUnit b 1)) +
        ∑ j : J, U j b • gradY(g j.1, xBar, yBar) = eUnit b 1)
    (hact : ∀ (j : J) (b : Fin m), ⟪gradY(g j.1, xBar, yBar), Dy (eUnit b 1)⟫_ℝ = 0)
    {s : ℝ}
    (hs_det : 0 < s * (kktOM
      (fun a b ↦ (fderiv ℝ (fun y ↦ F (xBar, y) + ∑ i, lam i • gradY(g i, xBar, y)) yBar
        (eUnit b 1)).ofLp a)
      (fun a (j : J) ↦ (gradY(g j.1, xBar, yBar)).ofLp a)).det) :
    0 < s * LinearMap.det
      (((fderiv ℝ (fun z ↦ F (xBar, z)) yBar).comp Dy + idL Euc(m) - Dy).toLinearMap) := by
  let E_y := Euc(m); let DF_y := fderiv ℝ (fun z ↦ F (xBar, z)) yBar
  let Q_op : E_y →L[ℝ] E_y := idL E_y + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)
  let L_y : E_y → E_y := fun y ↦ F (xBar, y) + ∑ i, lam i • gradY(g i, xBar, y)
  let H_y : Matrix (Fin m) (Fin m) ℝ := fun a b ↦ (fderiv ℝ L_y yBar (eUnit b 1)).ofLp a
  let G_J : Matrix (Fin m) J ℝ := fun a j ↦ (gradY(g j.1, xBar, yBar)).ofLp a
  have hid_mat : mCLM (idL E_y) = 1 := by
    ext a b; change (eUnit b (1 : ℝ)).ofLp a = (1 : Matrix (Fin m) (Fin m) ℝ) a b
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Matrix.one_apply]
  have hHy_eq : H_y = mCLM DF_y - 1 + mCLM Q_op := by
    have hLy : fderiv ℝ L_y yBar = DF_y - idL E_y + Q_op := by
      rw [fderiv_lagY_eq hg hF lam]; apply ContinuousLinearMap.ext; intro v
      simp only [Q_op, sum_subtype_eq_univ_of_support J lam (fun i ↦ hessY(g i, xBar, yBar))
        hlam_supp, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply]; abel
    ext a b; rw [show H_y a b = (mCLM (fderiv ℝ L_y yBar)) a b by rw [mCLM_apply], hLy,
      show mCLM (DF_y - idL E_y + Q_op) = mCLM DF_y - mCLM (idL E_y) + mCLM Q_op by
        simp [mCLM, map_add, map_sub], hid_mat]
  let Q_J := mCLM Q_op; let M_J : Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ := kktOM Q_J G_J
  have hM_det_pos : 0 < M_J.det := by
    have hQ_mat : Q_J = fun a b ↦ (Q_op (eUnit b 1)).ofLp a := by
      ext a b; exact mCLM_apply Q_op a b
    dsimp only [M_J]; rw [hQ_mat]; exact det_kktOrientationMatrix_pos_of_scoc hg hconv hJ hlam.1
  have hM_unit := isUnit_iff_ne_zero.mpr hM_det_pos.ne'
  let Y := mCLM Dy
  have h_col1 : Q_J * Y + G_J * U = 1 := by
    ext a b; have ha := congrArg (fun v : E_y ↦ v.ofLp a) (hstat b)
    rw [Matrix.add_apply, show (Q_J * Y) a b = (Q_op (Dy (eUnit b 1))).ofLp a by
        rw [← congr_fun (mCLM_mulVec Q_op (Dy (eUnit b 1))) a]
        simp only [Q_J, Y, mulVec, dotProduct, mCLM_apply, Matrix.mul_apply],
      show (G_J * U) a b = (∑ j : J, U j b • gradY(g j.1, xBar, yBar)).ofLp a by
        rw [Matrix.mul_apply, ofLp_sum, Finset.sum_apply]
        exact sum_congr rfl fun j _ ↦ by simp [G_J, mul_comm], ← Pi.add_apply, ← ofLp_add, ha]
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Matrix.one_apply]
  have h_col2 : (-G_Jᵀ) * Y = 0 := by
    ext j b; have h0 := hact j b
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h0
    rw [Matrix.mul_apply, Matrix.zero_apply, show ∑ a : Fin m, (-G_Jᵀ) j a * Y a b =
        -(∑ a : Fin m, (Dy (eUnit b 1)).ofLp a * (gradY(g j.1, xBar, yBar)).ofLp a) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun a _ ↦ by
        change -(G_J a j) * (mCLM Dy) a b = _; simp only [G_J, mCLM_apply]; ring, h0, neg_zero]
  have hM11 : M_J⁻¹.toBlocks₁₁ = Y := (fromBlocks_inj.mp (calc
    fromBlocks Y (0 : Matrix (Fin m) J ℝ) U (0 : Matrix J J ℝ)
      = M_J⁻¹ * (M_J * fromBlocks Y 0 U 0) := by
          rw [← mul_assoc, nonsing_inv_mul M_J hM_unit, one_mul]
    _ = fromBlocks M_J⁻¹.toBlocks₁₁ M_J⁻¹.toBlocks₁₂ M_J⁻¹.toBlocks₂₁ M_J⁻¹.toBlocks₂₂ *
        fromBlocks 1 0 0 0 := by
          rw [fromBlocks_toBlocks, show M_J * fromBlocks Y 0 U 0 = fromBlocks 1 0 0 0 by
            dsimp only [M_J]
            rw [kktOrientationMatrix_eq_fromBlocks, fromBlocks_multiply]
            simp [h_col1, h_col2]]
    _ = fromBlocks M_J⁻¹.toBlocks₁₁ 0 M_J⁻¹.toBlocks₂₁ 0 := by
          rw [fromBlocks_multiply]; simp)).1.symm
  let A_J : Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ := kktOM H_y G_J
  have hAMinv : A_J * M_J⁻¹ = fromBlocks (1 + (mCLM DF_y - 1) * Y)
      ((mCLM DF_y - 1) * M_J⁻¹.toBlocks₁₂) 0 (1 : Matrix J J ℝ) := by
    rw [show A_J = M_J + fromBlocks (mCLM DF_y - 1) 0 0 0 by
        dsimp only [A_J, M_J]
        rw [kktOrientationMatrix_eq_fromBlocks, kktOrientationMatrix_eq_fromBlocks, fromBlocks_add,
          hHy_eq, add_zero, add_zero, add_zero, add_comm (mCLM Q_op)],
      add_mul, mul_nonsing_inv M_J hM_unit]
    conv_lhs => rw [← fromBlocks_toBlocks M_J⁻¹]
    rw [fromBlocks_multiply, hM11, ← fromBlocks_one, fromBlocks_add]
    simp only [Matrix.zero_mul, add_zero, zero_add]
  have hDH_mat : mCLM (DF_y.comp Dy + idL E_y - Dy) = 1 + (mCLM DF_y - 1) * Y := by
    rw [show mCLM (DF_y.comp Dy + idL E_y - Dy) = mCLM (DF_y.comp Dy) + mCLM (idL E_y) - Y by
        simp [mCLM, Y, map_add, map_sub], show mCLM (DF_y.comp Dy) = mCLM DF_y * Y from
        LinearMap.toMatrix_comp basisM(m) basisM(m) basisM(m) DF_y.toLinearMap Dy.toLinearMap,
      hid_mat, sub_mul, one_mul]; abel
  have hdet_eq : A_J.det = LinearMap.det ((DF_y.comp Dy + idL E_y - Dy).toLinearMap) * M_J.det := by
    rw [show A_J.det = (A_J * M_J⁻¹).det * M_J.det by
        rw [← det_mul, mul_assoc, nonsing_inv_mul M_J hM_unit, mul_one],
      hAMinv, det_fromBlocks_zero₂₁, det_one, mul_one, ← hDH_mat,
      show (mCLM (DF_y.comp Dy + idL E_y - Dy)).det =
        LinearMap.det ((DF_y.comp Dy + idL E_y - Dy).toLinearMap) from
        LinearMap.det_toMatrix basisM(m) _]
  rw [hdet_eq, ← mul_assoc] at hs_det
  exact pos_of_mul_pos_left hs_det hM_det_pos.le

/-- Matrix-vector product identity for `kktOrientationMatrix` acting on a block vector. -/
lemma kktOrientationMatrix_mulVec_elim {m : ℕ} {B : Type*} [Fintype B]
    (Ly : Euc(m) →L[ℝ] Euc(m)) (gB : B → Euc(m)) (u : Euc(m)) (μ : B → ℝ) :
    kktOM (fun a b ↦ (Ly (eUnit b 1)).ofLp a) (fun a j ↦ (gB j).ofLp a) *ᵥ
        Sum.elim u.ofLp (fun j ↦ -μ j) =
      Sum.elim (Ly u - ∑ j, μ j • gB j).ofLp (fun j ↦ -⟪gB j, u⟫_ℝ) := by
  let H : Matrix (Fin m) (Fin m) ℝ := fun a b ↦ (Ly (eUnit b 1)).ofLp a
  let G : Matrix (Fin m) B ℝ := fun a j ↦ (gB j).ofLp a
  change kktOM H G *ᵥ Sum.elim u.ofLp (fun j ↦ -μ j) = _
  rw [kktOrientationMatrix_eq_fromBlocks, fromBlocks_mulVec]; ext x; cases x with
  | inl a =>
    simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply]
    have h1 : (H *ᵥ u.ofLp) a = (Ly u).ofLp a := by
      have : H = mCLM Ly := by ext c d; exact (mCLM_apply Ly c d).symm
      rw [this, mCLM_mulVec]
    have h2 : (G *ᵥ fun j ↦ -μ j) a = -(∑ j, μ j • gB j).ofLp a := by
      rw [mulVec, dotProduct, ofLp_sum, Finset.sum_apply, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by simp [G]; ring
    rw [h1, h2, WithLp.ofLp_sub, Pi.sub_apply]; ring
  | inr j =>
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Matrix.zero_mulVec, add_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec, dotProduct,
      ← sum_neg_distrib]
    exact sum_congr rfl fun a _ ↦ by
      change (-Gᵀ) j a * u.ofLp a = -(u.ofLp a * (gB j).ofLp a)
      rw [Matrix.neg_apply, Matrix.transpose_apply]
      dsimp only [G]
      ring

end Helpers

/-! ### 2. Theorem 1.10: Existence of a `PC¹` Implicit Solution Map and BIF -/

section Theorem1_10

variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Euc(n) × Euc(m) → Euc(m)} {g : ι → Euc(n) × Euc(m) → ℝ}
  {xBar : Euc(n)} {yBar : Euc(m)}

/-- Normal-map selection and `PC¹` implicit solution data under MFCQ, CRCQ, and SCOC. -/
lemma exists_pc1_implicitNormalMap_data
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F) (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar) (hCRCQ : HasLowerCRCQ g xBar yBar)
    (hSCOC : HasSCOC F g xBar yBar) :
    let vBar : Euc(m) := yBar - F (xBar, yBar)
    ∃ (U : Set Euc(n)) (V_y : Set Euc(m)) (W : Set (Euc(n) × Euc(m)))
      (proj : Euc(n) × Euc(m) → Euc(m)) (y_J : Finset ι → Euc(n) × Euc(m) → Euc(m))
      (μ_J : ∀ J : Finset ι, Euc(n) × Euc(m) → (J → ℝ)) (v y : Euc(n) → Euc(m)),
      IsOpen U ∧ xBar ∈ U ∧ IsOpen V_y ∧ yBar ∈ V_y ∧ IsOpen W ∧ (xBar, vBar) ∈ W ∧
      IsPC1On v U ∧ IsPC1On y U ∧ v xBar = vBar ∧ y xBar = yBar ∧
      (∀ x ∈ U, y x = proj (x, v x) ∧ (x, v x) ∈ W ∧
        F (x, proj (x, v x)) + v x - proj (x, v x) = 0 ∧ y x ∈ V_y ∧
        VI (LCS(g, x)) (fun z ↦ F (x, z)) (y x) ∧
        ∀ y' ∈ V_y, VI (LCS(g, x)) (fun z ↦ F (x, z)) y' → y' = y x) ∧
      (∀ J ∈ SCOC(F, g, xBar, yBar), ContDiffOn ℝ 1 (y_J J) W ∧ ContDiffOn ℝ 1 (μ_J J) W ∧
        y_J J (xBar, vBar) = yBar ∧ (∃ lam ∈ LMS(F, g, xBar, yBar),
          (∀ i, lam i ≠ 0 → i ∈ J) ∧ ∀ j : J, μ_J J (xBar, vBar) j = lam j.1) ∧
        ∀ p ∈ W, y_J J p - p.2 + ∑ j : J, μ_J J p j • gradY(g j.1, p.1, y_J J p) = 0 ∧
          ∀ j : J, g j.1 (p.1, y_J J p) = 0) ∧
      (∀ p ∈ W, ∃ J ∈ SCOC(F, g, xBar, yBar), proj p = y_J J p ∧
        F (p.1, proj p) + p.2 - proj p = F (p.1, y_J J p) + p.2 - y_J J p ∧
        ∀ j : J, 0 ≤ μ_J J p j) := by
  classical
  intro vBar; let E_y := Euc(m)
  rcases lowerMultiplierSet_nonempty_of_mfcq hg hconv hVI hMFCQ with ⟨lam₀, hlam₀⟩
  rcases exists_pc1_normalMap_coherent_of_mfcq_crcq_scoc hg hconv hF hVI hMFCQ hCRCQ hSCOC with
    ⟨U₀, W, proj, y_J, μ_J, s, hU₀_open, hxBar_U₀, hW_open, hW_mem, _, hCp, hpe, hpb,
      hproj_pc1, hH0, hH_cont, _, hs_sign, hsel, hcov⟩
  let H : Euc(n) × E_y → E_y := fun p ↦ F (p.1, proj p) + p.2 - proj p
  let H_J : Finset ι → Euc(n) × E_y → E_y := fun J p ↦ F (p.1, y_J J p) + p.2 - y_J J p
  rcases hCp xBar hxBar_U₀ with ⟨hne, hcomp, hcvx⟩
  rcases normalMap_dirDeriv_eq_conj_polyhedralCone hg hconv hF hVI hMFCQ hCRCQ hSCOC hlam₀
      hne hcomp hcvx with ⟨S, hneK, hcompK, hcvxK, s₂, hS_symm, _, _, hs₂_sign, _, hH_conj, hcoh_FK⟩
  have hSinv_symm : ∀ u w : E_y, ⟪S.symm u, w⟫_ℝ = ⟪u, S.symm w⟫_ℝ := fun u w ↦ by
    calc ⟪S.symm u, w⟫_ℝ = ⟪S.symm u, S (S.symm w)⟫_ℝ := by rw [S.apply_symm_apply]
      _ = ⟪S (S.symm u), S.symm w⟫_ℝ := (hS_symm _ _).symm
      _ = ⟪u, S.symm w⟫_ℝ := by rw [S.apply_symm_apply]
  let gy : ι → E_y := fun i ↦ gradY(g i, xBar, yBar)
  let eι := (Fintype.equivFin (ι ⊕ ι)).symm
  let aK : Fin (Fintype.card (ι ⊕ ι)) → E_y := fun k ↦ match eι k with
    | Sum.inl i => if i ∈ ACS(g, xBar, yBar) then S.symm (gy i) else 0
    | Sum.inr i => if 0 < lam₀ i then -S.symm (gy i) else 0
  have hSK_eq : S '' criticalCone g xBar yBar lam₀ 0 = {u : E_y | ∀ k, ⟪aK k, u⟫_ℝ ≤ 0} := by
    ext u; rw [show u ∈ S '' criticalCone g xBar yBar lam₀ 0 ↔
      S.symm u ∈ criticalCone g xBar yBar lam₀ 0 from
      ⟨fun ⟨z, hz, h⟩ ↦ by rwa [← h, S.symm_apply_apply],
        fun h ↦ ⟨S.symm u, h, S.apply_symm_apply u⟩⟩]
    change ((∀ i ∈ ACS(g, xBar, yBar), lam₀ i = 0 →
        ⟪gradX(g i, xBar, yBar), 0⟫_ℝ + ⟪gy i, S.symm u⟫_ℝ ≤ 0) ∧
        (∀ i, 0 < lam₀ i → ⟪gradX(g i, xBar, yBar), 0⟫_ℝ + ⟪gy i, S.symm u⟫_ℝ = 0)) ↔ _
    simp only [inner_zero_right, zero_add]
    refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun ha ↦ ⟨fun i hi _ ↦ ?_, fun i hpos ↦ ?_⟩⟩
    · cases h : eι k with
      | inl i =>
        simp only [aK, h]; split_ifs with hi
        · rw [hSinv_symm]; by_cases h0 : lam₀ i = 0
          · exact h1 i hi h0
          · exact le_of_eq (h2 i (lt_of_le_of_ne (hlam₀.1 i) (Ne.symm h0)))
        · simp
      | inr i =>
        simp only [aK, h]; split_ifs with hp
        · rw [inner_neg_left, hSinv_symm, h2 i hp, neg_zero]
        · simp
    · have := ha (eι.symm (Sum.inl i))
      simp only [aK, Equiv.apply_symm_apply, hi, ↓reduceIte] at this
      rwa [← hSinv_symm]
    · have hi : i ∈ ACS(g, xBar, yBar) := (mul_eq_zero.mp (hlam₀.2.2 i)).resolve_left hpos.ne'
      have hle := ha (eι.symm (Sum.inl i)); have hge := ha (eι.symm (Sum.inr i))
      simp only [aK, Equiv.apply_symm_apply, hi, hpos, ↓reduceIte, inner_neg_left] at hle hge
      rw [hSinv_symm] at hle hge; linarith
  let L_y : E_y → E_y := fun y ↦ F (xBar, y) + ∑ i, lam₀ i • gradY(g i, xBar, y)
  let Si := S.symm.toContinuousLinearMap
  let Mtilde : E_y →L[ℝ] E_y := Si.comp ((fderiv ℝ L_y yBar).comp Si)
  let F_Ktilde : E_y → E_y := fun ξ ↦
    let p := hProj (S '' criticalCone g xBar yBar lam₀ 0) hneK hcompK hcvxK ξ; Mtilde p + ξ - p
  have hFK_eq : F_Ktilde = linearNormalMap {u : E_y | ∀ k, ⟪aK k, u⟫_ℝ ≤ 0}
      (hSK_eq ▸ hneK) (hSK_eq ▸ hcompK) (hSK_eq ▸ hcvxK) Mtilde := funext fun ξ ↦ by
    dsimp only [F_Ktilde]; rw [linearNormalMap_apply, hilbertProjection_congr_set hSK_eq]
  rcases normalMap_polyhedralCone_bijective_of_coherent aK Mtilde s₂ hs₂_sign
      (hSK_eq ▸ hneK) (hSK_eq ▸ hcompK) (hSK_eq ▸ hcvxK) (hFK_eq ▸ hcoh_FK) with
    ⟨hFK_bij', _, ⟨cK, hcK_pos, hFK_coerc'⟩, _⟩
  rw [← hFK_eq] at hFK_bij' hFK_coerc'
  have hHx_eq : (fun v ↦ H (xBar, v)) = fun v ↦ F (xBar, hProj (LCS(g, xBar)) hne hcomp hcvx v) +
      v - hProj (LCS(g, xBar)) hne hcomp hcvx v :=
    funext fun v ↦ by simp [H, hpe xBar hxBar_U₀ hne hcomp hcvx v]
  let dH : E_y → E_y := fun dv ↦ dirDeriv (fun v ↦ H (xBar, v)) vBar dv
  have hdH_eq : ∀ dv : E_y, dH dv = S (F_Ktilde (S.symm dv)) := fun dv ↦ by
    have h1 := hH_conj (S.symm dv); rw [S.apply_symm_apply, ← hHx_eq] at h1
    exact S.symm.injective (by rw [S.symm_apply_apply]; exact h1)
  have hdH_bij : Function.Bijective dH := by
    rw [show dH = fun dv ↦ S (F_Ktilde (S.symm dv)) from funext hdH_eq]
    exact S.bijective.comp (hFK_bij'.comp S.symm.bijective)
  have hdH_cont : Continuous dH := by
    rw [show dH = fun dv ↦ S (F_Ktilde (S.symm dv)) from funext hdH_eq, hFK_eq]
    exact S.continuous.comp ((continuous_linearNormalMap _ _ _ _ Mtilde).comp S.symm.continuous)
  have hdH_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ dv : E_y, dH (t • dv) = t • dH dv := fun ht dv ↦ by
    rw [hdH_eq, hdH_eq, map_smul, hFK_eq, linearNormalMap_polyhedralCone_smul aK _ _ _ Mtilde ht,
      map_smul]
  have hdH_coerc : ∃ c > 0, ∀ dv : E_y, c * ‖dv‖ ≤ ‖dH dv‖ := by
    set a₁ : ℝ := ‖S.toContinuousLinearMap‖ + 1; set a₂ : ℝ := ‖Si‖ + 1
    refine ⟨cK / (a₁ * a₂), div_pos hcK_pos (by positivity), fun dv ↦ ?_⟩
    have h1 : ‖dv‖ ≤ a₁ * ‖S.symm dv‖ := by
      calc ‖dv‖ = ‖S.toContinuousLinearMap (S.symm dv)‖ := by simp
        _ ≤ ‖S.toContinuousLinearMap‖ * ‖S.symm dv‖ := S.toContinuousLinearMap.le_opNorm _
        _ ≤ a₁ * ‖S.symm dv‖ := mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _)) (norm_nonneg _)
    have h2 : ‖F_Ktilde (S.symm dv)‖ ≤ a₂ * ‖dH dv‖ := by
      calc ‖F_Ktilde (S.symm dv)‖ = ‖Si (dH dv)‖ := by rw [hdH_eq]; simp [Si]
        _ ≤ ‖Si‖ * ‖dH dv‖ := Si.le_opNorm _
        _ ≤ a₂ * ‖dH dv‖ := mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _)) (norm_nonneg _)
    have h3 : cK * ‖S.symm dv‖ ≤ a₂ * ‖dH dv‖ := (hFK_coerc' (S.symm dv)).trans h2
    have h4 : cK * ‖dv‖ ≤ a₁ * (a₂ * ‖dH dv‖) := (mul_le_mul_of_nonneg_left h1 hcK_pos.le).trans
      (by nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ a₁)])
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < a₁ * a₂)]; linarith
  let ℬ := SCOC(F, g, xBar, yBar); have hℬ_fin : ℬ.Finite := toFinite ℬ
  let eℬ := hℬ_fin.toFinset.equivFin.symm
  let selH : Fin hℬ_fin.toFinset.card → Euc(n) × E_y → E_y := fun k ↦ H_J (eℬ k).1
  have hselH_c1 : ∀ k, ContDiffOn ℝ 1 (selH k) W := fun k ↦
    (hsel (eℬ k).1 (hℬ_fin.mem_toFinset.mp (eℬ k).2)).2.2.1
  have hselH_cov : ∀ p ∈ W, ∃ k, H p = selH k p := fun p hp ↦ by
    rcases hcov p hp with ⟨J, hJ, _, hHJ, _⟩
    exact ⟨eℬ.symm ⟨J, hℬ_fin.mem_toFinset.mpr hJ⟩, by simpa [selH] using hHJ⟩
  have hselH_orient : ∀ k, selH k (xBar, vBar) = 0 →
      0 < s * LinearMap.det ((fderiv ℝ (fun v ↦ selH k (xBar, v)) vBar).toLinearMap) := fun k _ ↦
    (hsel (eℬ k).1 (hℬ_fin.mem_toFinset.mp (eℬ k).2)).2.2.2.2.2.2.2
  have hdH_cov : ∀ dv : E_y, ∃ k, dH dv = fderiv ℝ (fun v ↦ selH k (xBar, v)) vBar dv :=
    fun dv ↦ by
      rcases exists_hasDirDerivAt_of_pc1On
          (hW_open.preimage (continuous_const.prodMk continuous_id))
          hW_mem (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hv ↦ hv)
          (fun k ↦ (hselH_c1 k).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hv ↦ hv)
          (fun v hv ↦ hselH_cov (xBar, v) hv) dv with ⟨k, _, hdir⟩
      exact ⟨k, hdir.eq_dirDeriv⟩
  have hdH_deg : ∀ r > 0,
      TauCeti.brouwerDegree dH (ball 0 r) 0 = if s = 1 then 1 else -1 := fun r hr ↦ by
    let A : Fin hℬ_fin.toFinset.card → (E_y →L[ℝ] E_y) :=
      fun k ↦ fderiv ℝ (fun v ↦ selH k (xBar, v)) vBar
    rcases nonempty_interior_of_iUnion_of_closed (fun k ↦ isClosed_eq hdH_cont (A k).continuous)
        (eq_univ_iff_forall.mpr fun dv ↦ mem_iUnion.mpr (hdH_cov dv)) with ⟨k, ⟨u₀, hu₀⟩⟩
    set c : ℝ := r / (2 * (‖u₀‖ + 1)); have hc_pos : 0 < c := div_pos hr (by positivity)
    set q : E_y := c • u₀
    have hqB : q ∈ ball (0 : E_y) r := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have : c * (‖u₀‖ + 1) = r / 2 := by dsimp [c]; field_simp
      nlinarith [norm_nonneg u₀]
    rcases isOpen_iff.mp isOpen_interior u₀ hu₀ with ⟨ρ, hρ, hρ_sub⟩
    have hfd_q : HasFDerivAt dH (A k) q := (A k).hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds q (mul_pos hc_pos hρ)) fun x hx ↦ by
        have hx' : c⁻¹ • x ∈ ball u₀ ρ := by
          rw [mem_ball, dist_eq_norm, show c⁻¹ • x - u₀ = c⁻¹ • (x - q) by
            rw [smul_sub, show c⁻¹ • q = u₀ from inv_smul_smul₀ hc_pos.ne' u₀],
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
          rw [mem_ball, dist_eq_norm] at hx; exact (inv_mul_lt_iff₀ hc_pos).mpr hx
        have := congrArg (c • ·) (interior_subset (hρ_sub hx') : dH (c⁻¹ • x) = A k (c⁻¹ • x))
        rwa [← hdH_smul hc_pos.le, ← map_smul, smul_inv_smul₀ hc_pos.ne'] at this)
    have hdet_pos : 0 < s * LinearMap.det (A k).toLinearMap :=
      hselH_orient k (hsel (eℬ k).1 (hℬ_fin.mem_toFinset.mp (eℬ k).2)).2.2.2.2.1
    have hdeg_q : TauCeti.brouwerDegree dH (ball 0 r) (dH q) = if s = 1 then 1 else -1 := by
      rw [TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
        hdH_cont.continuousOn hqB rfl (fun _ _ hx ↦ hdH_bij.1 hx) hfd_q (fun h0 ↦ by
          change LinearMap.det (A k).toLinearMap = 0 at h0
          rw [h0, mul_zero] at hdet_pos; linarith)]
      change (SignType.sign (LinearMap.det (A k).toLinearMap) : ℤ) = if s = 1 then 1 else -1
      rcases hs_sign with rfl | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, sign_pos (by linarith)]; rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h, sign_neg (by linarith)]; rfl
    rw [← hdeg_q, ← TauCeti.brouwerDegree_sub_const dH (ball 0 r) (dH q)]; symm
    refine TauCeti.brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball
      (hdH_cont.sub continuous_const).continuousOn hdH_cont.continuousOn fun t ht x hx heq ↦ ?_
    have hseg : (1 - t) • (dH x - dH q) + t • dH x = dH x - dH ((1 - t) • q) := by
      rw [hdH_smul (sub_nonneg.mpr ht.2)]; module
    have hx_eq : x = (1 - t) • q := hdH_bij.1 (sub_eq_zero.mp (hseg ▸ heq))
    have hx_lt : ‖x‖ < r := by
      rw [hx_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      nlinarith [norm_nonneg q, ht.1, show ‖q‖ < r by simpa [mem_ball] using hqB]
    rw [isOpen_ball.frontier_eq] at hx; exact hx.2 (by simpa [mem_ball] using hx_lt)
  rcases exists_pc1_implicitFunction_of_coherentOrientation hW_open hW_mem hH_cont hH0 hselH_c1
      hselH_cov hs_sign hselH_orient hdH_coerc hdH_deg with
    ⟨U₁, V_v, v, hU₁_open, hxBar_U₁, hVv_open, hvBar_Vv, hv_pc1, hv_bar, hv_sol⟩
  let y : Euc(n) → E_y := fun x ↦ proj (x, v x)
  have hy_bar : y xBar = yBar := by dsimp [y]; rw [hv_bar, hpb]
  have hpair_pc1 : IsPC1At (fun x : Euc(n) ↦ (x, v x)) xBar := by
    rcases hv_pc1 with ⟨hv_cont, k, vsel, hvsel, hvcov⟩
    refine ⟨U₁, hU₁_open, hxBar_U₁, continuousOn_id.prodMk hv_cont, k, fun i x ↦ (x, vsel i x),
      fun i ↦ contDiffOn_id.prodMk (hvsel i), fun x hx ↦ ?_⟩
    rcases hvcov x hx with ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  have hy_pc1_at : IsPC1At y xBar :=
    IsPC1At.comp (A := proj) (G := fun x : Euc(n) ↦ (x, v x))
      (⟨W, hW_open, by rwa [hv_bar], hproj_pc1⟩) hpair_pc1
  rcases hy_pc1_at with ⟨U₂, hU₂_open, hxBar_U₂, hy_pc1_U₂⟩
  rcases isOpen_prod_iff.mp (hVv_open.preimage (continuous_snd.sub hF.continuous)) xBar yBar
      hvBar_Vv with ⟨U₃, V_y, hU₃_open, hVy_open, hxBar_U₃, hyBar_Vy, hU₃Vy⟩
  have hxv_open : IsOpen (U₁ ∩ (fun x ↦ (x, v x)) ⁻¹' W) :=
    (continuousOn_id.prodMk hv_pc1.1).isOpen_inter_preimage hU₁_open hW_open
  have hyV_open : IsOpen (U₂ ∩ y ⁻¹' V_y) := hy_pc1_U₂.1.isOpen_inter_preimage hU₂_open hVy_open
  let U : Set Euc(n) := U₀ ∩ (U₁ ∩ (fun x ↦ (x, v x)) ⁻¹' W) ∩ (U₂ ∩ y ⁻¹' V_y) ∩ U₃
  have hU_open : IsOpen U := ((hU₀_open.inter hxv_open).inter hyV_open).inter hU₃_open
  have hxBar_U : xBar ∈ U := ⟨⟨⟨hxBar_U₀, hxBar_U₁, by simpa [hv_bar] using hW_mem⟩,
    hxBar_U₂, by simpa [hy_bar] using hyBar_Vy⟩, hxBar_U₃⟩
  refine ⟨U, V_y, W, proj, y_J, μ_J, v, y, hU_open, hxBar_U, hVy_open, hyBar_Vy, hW_open, hW_mem,
    hv_pc1.mono fun _ hx ↦ hx.1.1.2.1, hy_pc1_U₂.mono fun _ hx ↦ hx.1.2.1, hv_bar, hy_bar,
    fun x hx ↦ ?_, fun J hJ ↦ let ⟨h1, h2, _, h3, _, h4, h5, _⟩ := hsel J hJ; ⟨h1, h2, h3, h4, h5⟩,
    hcov⟩
  rcases hCp x hx.1.1.1 with ⟨hne_x, hcomp_x, hcvx_x⟩
  have hHx : H (x, v x) = 0 := (hv_sol x hx.1.1.2.1).2.1
  have hy_vi : VI (LCS(g, x)) (fun z ↦ F (x, z)) (y x) := by
    rw [isVariationalInequalitySol_iff_hilbertProjection_eq hne_x hcomp_x hcvx_x zero_lt_one,
      one_smul]
    rw [show y x - F (x, y x) = v x by
      have : F (x, y x) + v x - y x = 0 := hHx
      calc y x - F (x, y x) = v x - (F (x, y x) + v x - y x) := by abel
        _ = v x := by rw [this, sub_zero], ← hpe x hx.1.1.1 hne_x hcomp_x hcvx_x (v x)]
  refine ⟨rfl, hx.1.1.2.2, hHx, hx.1.2.2, hy_vi, fun y' hy'V hy'_vi ↦ ?_⟩
  set v' : E_y := y' - F (x, y')
  have hproj_v' : proj (x, v') = y' := by
    rw [hpe x hx.1.1.1 hne_x hcomp_x hcvx_x v']
    simpa [v', one_smul] using (isVariationalInequalitySol_iff_hilbertProjection_eq
      hne_x hcomp_x hcvx_x zero_lt_one).mp hy'_vi
  have hv'_eq : v' = v x := (hv_sol x hx.1.1.2.1).2.2 v' (hU₃Vy (mk_mem_prod hx.2 hy'V))
    (by dsimp [H]; rw [hproj_v']; dsimp [v']; abel)
  rw [← hproj_v', hv'_eq]

/-- **Theorem 1.10 (Existence of a `PC¹` implicit solution map)**: under `C²` convex lower-level
constraints `g`, `C¹` mapping `F`, and MFCQ, CRCQ, and SCOC at `(xBar, yBar)`, there exist open
neighborhoods `U` of `xBar` and `V` of `yBar` and a `PC¹` response map `y : U → V` with
`y xBar = yBar` such that `y x` is the unique solution in `V` of `VI(F(x, ·), C(x))` for every
`x ∈ U`. In particular, the basic implicit function property (`BIF`) holds at `(xBar, yBar)` for
every upper-level feasible set `X` containing `xBar`. -/
theorem exists_pc1_implicitSolutionMap_of_mfcq_crcq_scoc
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ Set.univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F)
    (hVI : GameTheory.IsVariationalInequalitySol (lowerConstraintSet g xBar)
      (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar)
    (hCRCQ : HasLowerCRCQ g xBar yBar)
    (hSCOC : HasSCOC F g xBar yBar) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set (EuclideanSpace ℝ (Fin m)))
      (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      IsOpen U ∧ xBar ∈ U ∧ IsOpen V ∧ yBar ∈ V ∧
      IsPC1On y U ∧ y xBar = yBar ∧
      (∀ x ∈ U, y x ∈ V ∧
        GameTheory.IsVariationalInequalitySol (lowerConstraintSet g x) (fun z ↦ F (x, z)) (y x) ∧
        ∀ y' ∈ V, GameTheory.IsVariationalInequalitySol (lowerConstraintSet g x)
          (fun z ↦ F (x, z)) y' → y' = y x) ∧
      (∀ X : Set (EuclideanSpace ℝ (Fin n)), xBar ∈ X →
        IsBasicImplicitFunctionAt X (lowerConstraintSet g) F xBar yBar y
          (fun d ↦ dirDeriv y xBar d)) ∧
      (∀ X : Set (EuclideanSpace ℝ (Fin n)), xBar ∈ X →
        HasBasicImplicitFunctionProp X (lowerConstraintSet g) F xBar yBar) := by
  rcases exists_pc1_implicitNormalMap_data hg hconv hF hVI hMFCQ hCRCQ hSCOC with
    ⟨U, V, _, _, _, _, _, y, hU_open, hxBar_U, hV_open, hyBar_V, _, _, _, hy_pc1, _, hy_bar,
      hy_sol, _, _⟩
  have hy_pc1_at : IsPC1At y xBar := ⟨U, hU_open, hxBar_U, hy_pc1⟩
  have hbif : ∀ X : Set (Euc(n)), xBar ∈ X →
      IsBasicImplicitFunctionAt X (lowerConstraintSet g) F xBar yBar y
        (fun d ↦ dirDeriv y xBar d) := fun X _ ↦ by
    rcases hy_pc1_at.exists_lipschitzOnWith with ⟨U_lip, hU_lip, K, hLip⟩
    refine ⟨U ∩ U_lip, V, K, inter_mem (hU_open.mem_nhds hxBar_U) hU_lip, hV_open.mem_nhds hyBar_V,
      hLip.mono (inter_subset_left.trans inter_subset_right), hy_bar, fun d _ ↦ ?_,
      fun x hx ↦ (hy_sol x hx.1.1).2.2.2⟩
    exact (hy_pc1_at.exists_hasDirDerivAt d).choose_spec.hasDirDerivAt_dirDeriv
      |>.hasDirDerivWithinAt_of_lipschitzOn hU_lip hLip
  exact ⟨U, V, y, hU_open, hxBar_U, hV_open, hyBar_V, hy_pc1, hy_bar,
    fun x hx ↦ (hy_sol x hx).2.2.2, hbif, fun X hX ↦ ⟨y, fun d ↦ dirDeriv y xBar d, hbif X hX⟩⟩

/-- **BIF Corollary of Theorem 1.10**: under MFCQ, CRCQ, and SCOC at `(xBar, yBar)`, the basic
implicit function property holds for any upper-level feasible set `X` containing `xBar`. -/
theorem hasBasicImplicitFunctionProp_of_mfcq_crcq_scoc
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ Set.univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F)
    (hVI : GameTheory.IsVariationalInequalitySol (lowerConstraintSet g xBar)
      (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar)
    (hCRCQ : HasLowerCRCQ g xBar yBar)
    (hSCOC : HasSCOC F g xBar yBar)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : xBar ∈ X) :
    HasBasicImplicitFunctionProp X (lowerConstraintSet g) F xBar yBar := by
  rcases exists_pc1_implicitSolutionMap_of_mfcq_crcq_scoc hg hconv hF hVI hMFCQ hCRCQ hSCOC with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hbif⟩
  exact hbif X hX

end Theorem1_10

end Papers.arxiv_2604_20988
