module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Trede, Charlotte Ricarda Doll, Elias
   Weber, Daniel Durstewitz, "Topological Out-of-Domain Generalization in Dynamical Systems
   Reconstruction", arXiv:2606.22969 (v1), https://arxiv.org/abs/2606.22969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2606_22969.Benchmarks
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Structural Overparameterization, Sparse Jacobians, Regularization, and Multi-Feature Divergence

Formalizes Section 4.1,
Section 4.2 Corollary 1.2, Appendix G.1, and
Appendix G.4 of `arXiv:2606.22969v1`:
1. **Sparse subspaces**: `FrobeniusSubspace`, `sparseSupportSubspace`,
   `sparseSupportSubspace_orthogonal_eq`, `finrank_orthogonal_eq_sq_sub`,
   `finrank_sparseSupportSubspace`, `surjOn_orthogonal_of_surjective_coupling`.
2. **Proposition 1**: `modelJacobianError`, `prop_1_orthogonal_error_eq`,
   `prop_1_error_norm_theta`, `prop_1_bauer_fike_bound`,
   `prop_1_exists_spurious_spectral_divergence`, `lorenz63_prop_1_instantiation`.
3. **Regularization**: `lowRankCoupling`, `l1Penalty`, `rank_lowRankCoupling_le`,
   `l1Penalty_nonneg`, `l1Penalty_eq_zero_iff`, `l1Penalty_orthogonal_le`,
   `centered_param_independent_of_feature_perturbation`.
4. **Corollary 1.2 & errata (`main.tex:671`, `README.md#formalization-notes`)**:
   `multiFeatureJacobian`,
   `multiFeatureOrthLeakage`, `multiFeatureError`, `cor_1_2_orthogonal_projection_and_bounds`,
   `cor_1_2_multi_feature_divergence`, `cor_1_2_bauer_fike_bound`,
   `counterexample_cor1_2_opNorm_projection`, `counterexample_cor1_2_l2_opNorm_lt`.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_22969

open Asymptotics Filter Function Matrix Set Topology WithLp
open scoped InnerProductSpace Matrix

/-! ### 1. Sparse Support Subspaces and Full-Rank Feature-Coupling Underdetermination -/

section SparseSupport
open scoped Matrix.Norms.Frobenius

private lemma frobenius_smul_eq {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    @HSMul.hSMul ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ) (@instHSMul ℝ (Matrix ι ι ℝ)
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c A = c • A := by
  refine ext_inner_right ℝ fun B ↦ ?_; rw [Matrix.frobenius_inner_smul_left]
  exact @real_inner_smul_left (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusInnerProductSpace A B c

/-- `ℝ`-linear subspace of `Matrix ι ι ℝ` equipped with `Matrix.frobeniusInnerProductSpace`. -/
abbrev FrobeniusSubspace (ι : Type*) [Fintype ι] : Type _ :=
  @Submodule ℝ (Matrix ι ι ℝ) _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule

private def frobeniusLinearEquiv (ι : Type*) [Fintype ι] :
    @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ (EuclideanSpace ℝ (ι × ι))
      (Matrix ι ι ℝ) _ _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @LinearEquiv.mk ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ (EuclideanSpace ℝ (ι × ι))
    (Matrix ι ι ℝ) _ _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (@LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) (EuclideanSpace ℝ (ι × ι)) (Matrix ι ι ℝ) _ _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
      ⟨fun v i j ↦ v.ofLp (i, j), fun _ _ ↦ rfl⟩
      fun c v ↦ (frobenius_smul_eq c fun i j ↦ v.ofLp (i, j)).symm)
    (fun M ↦ toLp 2 fun p ↦ M p.1 p.2) (fun v ↦ by ext ⟨i, j⟩; rfl) (fun _ ↦ rfl)

private lemma frobeniusLinearEquiv_inner {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ (ι × ι)) :
    ⟪frobeniusLinearEquiv ι x, frobeniusLinearEquiv ι y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun p _ ↦ by change x.ofLp p * y.ofLp p = _; simp [mul_comm]

/-- Finite-dimensionality of `Matrix ι ι ℝ` over `ℝ` under `Matrix.frobeniusInnerProductSpace`. -/
scoped instance instModuleFiniteFrobeniusMatrix (ι : Type*) [Fintype ι] :
    @Module.Finite ℝ (Matrix ι ι ℝ) _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Module.Finite.equiv ℝ (EuclideanSpace ℝ (ι × ι)) (Matrix ι ι ℝ) _ _ _ _
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ (frobeniusLinearEquiv ι)

/-- Every `FrobeniusSubspace ι` admits a Frobenius orthogonal projection. -/
scoped instance instHasOrthogonalProjectionFrobeniusSubspace {ι : Type*} [Fintype ι]
    (S : FrobeniusSubspace ι) : S.HasOrthogonalProjection := by
  let e := frobeniusLinearEquiv ι
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (ι × ι)) :=
    { carrier := {x | e x ∈ S}
      add_mem' := fun hx hy ↦ by change e (_ + _) ∈ S; rw [map_add e]; exact S.add_mem hx hy
      zero_mem' := by change e 0 ∈ S; rw [map_zero e]; exact S.zero_mem
      smul_mem' := fun c {x} hx ↦ by change e (c • x) ∈ S; rw [e.map_smul]; exact S.smul_mem c hx }
  refine ⟨fun M ↦ ?_⟩
  obtain ⟨w₀, hw₀, horth₀⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := S₀) (e.symm M)
  refine ⟨e w₀, hw₀, (Submodule.mem_orthogonal S _).mpr fun u hu ↦ ?_⟩
  rw [show M - e w₀ = e (e.symm M - w₀) by rw [map_sub e, e.apply_symm_apply],
    ← e.apply_symm_apply u, frobeniusLinearEquiv_inner]
  exact horth₀ (e.symm u) (by change e (e.symm u) ∈ S; rwa [e.apply_symm_apply])

private lemma starProjection_eq_zero_of_mem_orth {ι : Type*} [Fintype ι] (S : FrobeniusSubspace ι)
    {M : Matrix ι ι ℝ} (hM : M ∈ Sᗮ) : S.starProjection M = 0 :=
  Submodule.eq_starProjection_of_mem_orthogonal S.zero_mem (by simpa using hM)

private lemma starProjection_smul_eq {ι : Type*} [Fintype ι] (U : FrobeniusSubspace ι) (c : ℝ)
    (M : Matrix ι ι ℝ) : U.starProjection (c • M) = c • U.starProjection M :=
  Submodule.eq_starProjection_of_mem_orthogonal
    (frobenius_smul_eq c (U.starProjection M) ▸ U.smul_mem c (U.starProjection_apply_mem M))
    (by rw [← smul_sub, ← frobenius_smul_eq]
        exact Uᗮ.smul_mem c (U.sub_starProjection_mem_orthogonal M))

/-- Subspace `S ⊆ ℝ^{ι × ι}` of matrices vanishing outside `supp`. -/
def sparseSupportSubspace {ι : Type*} [Fintype ι] (supp : Set (ι × ι)) : FrobeniusSubspace ι :=
  @Submodule.mk ℝ (Matrix ι ι ℝ) _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    { carrier := {M | ∀ i j, (i, j) ∉ supp → M i j = 0}
      add_mem' := fun {A B} hA hB i j hij ↦ by simp [hA i j hij, hB i j hij]
      zero_mem' := fun _ _ _ ↦ rfl }
    (fun c {A} hA i j hij ↦ by
      change (@HSMul.hSMul ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ) (@instHSMul ℝ (Matrix ι ι ℝ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c A) i j = 0
      rw [frobenius_smul_eq]; simp [hA i j hij])

/-- Underlying carrier characterization of `sparseSupportSubspace`. -/
theorem sparseSupportSubspace_def {ι : Type*} [Fintype ι] (supp : Set (ι × ι)) :
    (sparseSupportSubspace supp : Set (Matrix ι ι ℝ)) = {M | ∀ i j, (i, j) ∉ supp → M i j = 0} :=
  by rfl

/-- Membership in `sparseSupportSubspace supp` means vanishing off `supp`. -/
@[simp, grind =]
theorem mem_sparseSupportSubspace_iff {ι : Type*} [Fintype ι] {supp : Set (ι × ι)}
    {M : Matrix ι ι ℝ} : M ∈ sparseSupportSubspace supp ↔ ∀ i j, (i, j) ∉ supp → M i j = 0 := by rfl

/-- Dimension of `Sᗮ` under the Frobenius inner product equals `N² - finrank S`. -/
theorem finrank_orthogonal_eq_sq_sub {ι : Type*} [Fintype ι] (S : FrobeniusSubspace ι) :
    Module.finrank ℝ Sᗮ = Fintype.card ι ^ 2 - Module.finrank ℝ S := by
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  have htot : @Module.finrank ℝ (Matrix ι ι ℝ) _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule = Fintype.card ι ^ 2 := by
    rw [← @LinearEquiv.finrank_eq ℝ (EuclideanSpace ℝ (ι × ι)) (Matrix ι ι ℝ) _ _ _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule (frobeniusLinearEquiv ι),
      finrank_euclideanSpace, Fintype.card_prod, sq]
  omega

/-- Frobenius orthogonal complement:
`(sparseSupportSubspace supp)ᗮ = sparseSupportSubspace suppᶜ`. -/
theorem sparseSupportSubspace_orthogonal_eq {ι : Type*} [Fintype ι] (supp : Set (ι × ι)) :
    (sparseSupportSubspace supp)ᗮ = sparseSupportSubspace suppᶜ := by
  classical
  refine SetLike.ext fun M ↦ ?_; rw [Submodule.mem_orthogonal, mem_sparseSupportSubspace_iff]
  refine ⟨fun horth i j hij ↦ ?_, fun hM N hN ↦ ?_⟩
  · have hmem : (i, j) ∈ supp := not_not.mp hij
    have hsingle : Matrix.single i j (1 : ℝ) ∈ sparseSupportSubspace supp := fun a b hab ↦ by
      rw [Matrix.single_apply]; simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      exact fun ha hb ↦ hab (ha ▸ hb ▸ hmem)
    have h0 := horth (Matrix.single i j (1 : ℝ)) hsingle
    rw [Matrix.frobenius_real_inner_eq_sum_mul] at h0; simpa [Matrix.single_apply, ite_and] using h0
  · rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i, j) ∈ supp
    · rw [hM i j (not_not.mpr hij), mul_zero]
    · rw [hN i j hij, zero_mul]

/-- The dimension `k` of `sparseSupportSubspace supp` equals `supp.ncard`. -/
theorem finrank_sparseSupportSubspace {ι : Type*} [Fintype ι] (supp : Set (ι × ι)) :
    Module.finrank ℝ (sparseSupportSubspace supp) = supp.ncard := by
  classical
  let mkMat : (supp → ℝ) → Matrix ι ι ℝ :=
    fun v i j ↦ if h : (i, j) ∈ supp then v ⟨(i, j), h⟩ else 0
  let e : (supp → ℝ) ≃ₗ[ℝ] sparseSupportSubspace supp :=
    { toFun := fun v ↦ ⟨mkMat v, fun i j hij ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hij⟩
      map_add' := fun u v ↦ by
        ext i j; change mkMat (u + v) i j = (mkMat u + mkMat v) i j
        rw [Matrix.add_apply]; by_cases h : (i, j) ∈ supp <;> simp [mkMat, h]
      map_smul' := fun c v ↦ by
        apply Subtype.ext
        change mkMat (c • v) = @HSMul.hSMul ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ) (@instHSMul ℝ
          (Matrix ι ι ℝ) Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c
          (mkMat v)
        rw [frobenius_smul_eq]; ext i j; rw [Matrix.smul_apply]
        by_cases h : (i, j) ∈ supp <;> simp [mkMat, h]
      invFun := fun A p ↦ A.1 p.1.1 p.1.2
      left_inv := fun v ↦ by ext ⟨⟨i, j⟩, h⟩; simp [mkMat, h]
      right_inv := fun A ↦ by ext i j; by_cases h : (i, j) ∈ supp <;> simp [mkMat, h, A.2 i j] }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard]

/-- Dimension of `(sparseSupportSubspace supp)ᗮ` equals `N² - supp.ncard`. -/
theorem finrank_sparseSupportSubspace_orthogonal {ι : Type*} [Fintype ι] (supp : Set (ι × ι)) :
    Module.finrank ℝ (sparseSupportSubspace supp)ᗮ = Fintype.card ι ^ 2 - supp.ncard := by
  rw [finrank_orthogonal_eq_sq_sub, finrank_sparseSupportSubspace]

/-- **Full-rank feature-coupling underdetermination**: the fiber matching
`J₁par ∈ S` surjects onto `Sᗮ` and realizes every `‖Jhat1⊥‖_F = ε > 0` whenever `finrank S < N²`. -/
theorem surjOn_orthogonal_of_surjective_coupling {P ι : Type*} [AddCommGroup P] [Module ℝ P]
    [Fintype ι] {Φ : P →ₗ[ℝ] Matrix ι ι ℝ} (hΦ : Surjective Φ)
    (S : FrobeniusSubspace ι) {J₁par : Matrix ι ι ℝ} (hJ₁par : J₁par ∈ S) :
    SurjOn (fun θv : P ↦ Sᗮ.starProjection (Φ θv))
      {θv : P | S.starProjection (Φ θv) = J₁par} (Sᗮ : Set (Matrix ι ι ℝ)) ∧
      (Module.finrank ℝ S < Fintype.card ι ^ 2 → ∀ ε : ℝ, 0 < ε →
        ∃ θv : P, S.starProjection (Φ θv) = J₁par ∧ ‖Sᗮ.starProjection (Φ θv)‖ = ε) := by
  have hsurj : SurjOn (fun θv : P ↦ Sᗮ.starProjection (Φ θv))
      {θv : P | S.starProjection (Φ θv) = J₁par} (Sᗮ : Set (Matrix ι ι ℝ)) :=
    fun J₁perp hJ₁perp ↦ by
      obtain ⟨θv, hθv⟩ := hΦ (J₁par + J₁perp)
      have hpar0 := starProjection_eq_zero_of_mem_orth S hJ₁perp
      have hperp0 : Sᗮ.starProjection J₁par = 0 := by
        rw [Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.mpr hJ₁par, sub_self]
      exact ⟨θv, by change S.starProjection (Φ θv) = J₁par
                    rw [hθv, map_add, Submodule.starProjection_eq_self_iff.mpr hJ₁par, hpar0,
                      add_zero],
        by dsimp only
           rw [hθv, map_add, hperp0, zero_add, Submodule.starProjection_eq_self_iff.mpr hJ₁perp]⟩
  refine ⟨hsurj, fun hlt ε hε ↦ ?_⟩
  have hpos : 0 < Module.finrank ℝ Sᗮ := by rw [finrank_orthogonal_eq_sq_sub]; omega
  have ⟨W, hW_mem, hW_ne⟩ : ∃ W ∈ Sᗮ, W ≠ 0 := by
    by_contra! hall
    have : Subsingleton Sᗮ := ⟨fun a b ↦ Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
    exact hpos.ne' Module.finrank_zero_of_subsingleton
  have hW_norm : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
  obtain ⟨θv, hθ_par, hθ_perp⟩ := hsurj (by
    change (ε / ‖W‖) • W ∈ Sᗮ; rw [← frobenius_smul_eq]; exact Sᗮ.smul_mem _ hW_mem)
  dsimp only at hθ_perp
  exact ⟨θv, hθ_par, by rw [hθ_perp, norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hW_norm.le),
    div_mul_cancel₀ ε hW_norm.ne']⟩

end SparseSupport

/-! ### 2. Proposition 1: Extrapolation Error, Bauer–Fike Bound, and Spurious Bifurcations -/

section Proposition1
open scoped Matrix.Norms.Frobenius

/-- Model-minus-true Jacobian error `E(p) := (Jhat0 + l(p) • Jhat1) - (J₀ + p • J₁)`. -/
def modelJacobianError {ι : Type*} (J₀ J₁ Jhat0 Jhat1 : Matrix ι ι ℝ) (l : ℝ → ℝ) (p : ℝ) :
    Matrix ι ι ℝ := scalarAffineMap Jhat0 Jhat1 (l p) - (J₀ + p • J₁)

/-- Evaluation of `modelJacobianError`. -/
@[simp, grind =]
theorem modelJacobianError_apply {ι : Type*} (J₀ J₁ Jhat0 Jhat1 : Matrix ι ι ℝ) (l : ℝ → ℝ)
    (p : ℝ) : modelJacobianError J₀ J₁ Jhat0 Jhat1 l p = (Jhat0 + l p • Jhat1) - (J₀ + p • J₁) := by
  simp [modelJacobianError]

/-- **Proposition 1, orthogonal residual identity (`\label{appx:proof_prop1}`, lines 608–615)**. -/
theorem prop_1_orthogonal_error_eq {ι : Type*} [Fintype ι] (S : FrobeniusSubspace ι)
    {J₀ J₁ Jhat0 Jhat1 : Matrix ι ι ℝ} {α : ℝ} (hJ₀ : Jhat0 = J₀)
    (hJ₁ : α • S.starProjection Jhat1 = J₁) (p : ℝ) :
    modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p = (α * p) • Sᗮ.starProjection Jhat1 ∧
      modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p ∈ Sᗮ := by
  have hdecomp : S.starProjection Jhat1 + Sᗮ.starProjection Jhat1 = Jhat1 := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have herr : modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p =
      (α * p) • Sᗮ.starProjection Jhat1 := calc
    modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p
        = (J₀ + (α * p) • (S.starProjection Jhat1 + Sᗮ.starProjection Jhat1)) -
            (J₀ + p • (α • S.starProjection Jhat1)) := by
          rw [modelJacobianError_apply, hJ₀, ← hJ₁, hdecomp]
      _ = (α * p) • Sᗮ.starProjection Jhat1 := by rw [smul_add, smul_smul, mul_comm p α]; abel
  refine ⟨herr, herr ▸ ?_⟩; rw [← frobenius_smul_eq]
  exact Sᗮ.smul_mem (α * p) (Submodule.starProjection_apply_mem Sᗮ Jhat1)

private lemma isTheta_abs_mul_pos {α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) (flt : Filter ℝ) :
    (fun p : ℝ ↦ |α * p| * c) =Θ[flt] (fun p : ℝ ↦ |p|) := by
  have hac : 0 < |α| * c := mul_pos (abs_pos.mpr hα) hc
  refine ⟨isBigO_iff.mpr ⟨|α| * c, Filter.Eventually.of_forall fun p ↦ ?_⟩,
    isBigO_iff.mpr ⟨(|α| * c)⁻¹, Filter.Eventually.of_forall fun p ↦ ?_⟩⟩
  · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hc.le), Real.norm_eq_abs, abs_abs, abs_mul]
    exact le_of_eq (by ring)
  · rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hc.le), abs_mul]
    exact le_of_eq (by field_simp [hac.ne'])

/-- **Proposition 1, `Θ(|p|)` error growth (`\label{appx:proof_prop1}`, line 616)**. -/
theorem prop_1_error_norm_theta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FrobeniusSubspace ι) {J₀ J₁ Jhat0 Jhat1 : Matrix ι ι ℝ} {α : ℝ}
    (hJ₀ : Jhat0 = J₀) (hJ₁ : α • S.starProjection Jhat1 = J₁) (hα : α ≠ 0)
    (hperp : Sᗮ.starProjection Jhat1 ≠ 0) :
    (fun p : ℝ ↦ ‖modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p‖) =Θ[atTop] abs ∧
      (fun p : ℝ ↦ ‖modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p‖) =Θ[atBot] abs ∧
      (fun p : ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p)‖) =Θ[atTop] abs ∧
      (fun p : ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p)‖) =Θ[atBot] abs := by
  have hf_pos : 0 < ‖Sᗮ.starProjection Jhat1‖ := norm_pos_iff.mpr hperp
  have hop_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Sᗮ.starProjection Jhat1)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)).injective).mpr
      hperp)
  simp_rw [fun p ↦ (prop_1_orthogonal_error_eq S hJ₀ hJ₁ p).1, map_smul, norm_smul,
    Real.norm_eq_abs]
  exact ⟨isTheta_abs_mul_pos hα hf_pos atTop, isTheta_abs_mul_pos hα hf_pos atBot,
    isTheta_abs_mul_pos hα hop_pos atTop, isTheta_abs_mul_pos hα hop_pos atBot⟩

private lemma l2_opNorm_map_ofReal_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm (M.map Complex.ofReal) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) M‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (M.map Complex.ofReal)‖ ≤ _
  set TR := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) M
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg TR) fun z ↦ ?_
  let x : EuclideanSpace ℝ ι := toLp 2 fun j ↦ (z.ofLp j).re
  let y : EuclideanSpace ℝ ι := toLp 2 fun j ↦ (z.ofLp j).im
  have hnorm_z : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x, y, Real.norm_eq_abs, sq]
  have hnorm_Mz : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (M.map Complex.ofReal) z‖ ^ 2 =
      ‖TR x‖ ^ 2 + ‖TR y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (M.map Complex.ofReal) z).ofLp i).re =
        (TR x).ofLp i := by simp [TR, x, Matrix.mulVec, dotProduct, Complex.re_sum]
    have him : ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (M.map Complex.ofReal) z).ofLp i).im =
        (TR y).ofLp i := by simp [TR, y, Matrix.mulVec, dotProduct, Complex.im_sum]
    rw [hre, him]; simp [Real.norm_eq_abs, sq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg TR) (norm_nonneg z))).mp ?_
  rw [hnorm_Mz, mul_pow, ← hnorm_z, mul_add]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (TR.le_opNorm x) 2,
    pow_le_pow_left₀ (norm_nonneg _) (TR.le_opNorm y) 2, mul_pow ‖TR‖ ‖x‖ 2, mul_pow ‖TR‖ ‖y‖ 2]

/-- **Proposition 1, complex Bauer–Fike perturbation chain**. -/
theorem prop_1_bauer_fike_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FrobeniusSubspace ι) {J₀ J₁ Jhat0 Jhat1 : Matrix ι ι ℝ} {α p : ℝ}
    {V : Matrix ι ι ℂ} {d : ι → ℂ} (hV : IsUnit V)
    (hdiag : (J₀ + p • J₁).map Complex.ofReal = V * Matrix.diagonal d * V⁻¹)
    (hJ₀ : Jhat0 = J₀) (hJ₁ : α • S.starProjection Jhat1 = J₁) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((scalarAffineMap Jhat0 Jhat1 (α * p)).map Complex.ofReal)) μ) :
    ∃ i : ι,
      ‖μ - d i‖ ≤ V.l2CondNumber * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p)‖ ∧
      V.l2CondNumber * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p)‖ ≤ V.l2CondNumber * |α * p| *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Sᗮ.starProjection Jhat1)‖ ∧
      V.l2CondNumber * |α * p| *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Sᗮ.starProjection Jhat1)‖ ≤
        V.l2CondNumber * |α * p| * ‖Sᗮ.starProjection Jhat1‖ := by
  set E := modelJacobianError J₀ J₁ Jhat0 Jhat1 (fun q ↦ α * q) p
  have hsum : (scalarAffineMap Jhat0 Jhat1 (α * p)).map Complex.ofReal =
      (J₀ + p • J₁).map Complex.ofReal + E.map Complex.ofReal := by
    ext r c; simp [E, modelJacobianError_apply]
  rw [hsum] at hμ
  obtain ⟨i, hi⟩ := Matrix.exists_norm_sub_le_l2CondNumber_mul_of_hasEigenvalue hV hdiag hμ
  have h1 := mul_le_mul_of_nonneg_left (l2_opNorm_map_ofReal_le E) V.l2CondNumber_nonneg
  have h2 : V.l2CondNumber * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) E‖ ≤
      V.l2CondNumber * |α * p| *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Sᗮ.starProjection Jhat1)‖ := by
    rw [show E = (α * p) • Sᗮ.starProjection Jhat1 from (prop_1_orthogonal_error_eq S hJ₀ hJ₁ p).1,
      map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact ⟨i, hi.trans h1, h2, mul_le_mul_of_nonneg_left
    (Matrix.l2_opNorm_le_frobeniusNorm (Sᗮ.starProjection Jhat1))
    (mul_nonneg V.l2CondNumber_nonneg (abs_nonneg (α * p)))⟩

/-- Characterization `(1 : Matrix ι ι ℝ) ∈ Sᗮ ↔ ∀ M ∈ S, M.trace = 0`. -/
theorem one_mem_orthogonal_iff_forall_trace_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FrobeniusSubspace ι) : (1 : Matrix ι ι ℝ) ∈ Sᗮ ↔ ∀ M ∈ S, M.trace = 0 := by
  rw [Submodule.mem_orthogonal]; refine forall₂_congr fun M _ ↦ ?_
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace,
    show (∑ i : ι, ∑ j : ι, M i j * (1 : Matrix ι ι ℝ) i j) = ∑ i : ι, M.diag i from
      Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, Matrix.diag_apply]]

private lemma hasEigenvalue_add_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (μ₀ δ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (A + δ • (1 : Matrix ι ι ℂ))) (μ₀ + δ) ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ₀ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff]
  suffices h : Module.End.eigenspace (Matrix.toLin' (A + δ • (1 : Matrix ι ι ℂ))) (μ₀ + δ) =
      Module.End.eigenspace (Matrix.toLin' A) μ₀ by rw [h]
  ext v; simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  exact add_left_inj (δ • v)

/-- **Proposition 1, unbounded `Θ(|p|)` spectral divergence**
when `1 ∈ Sᗮ`. -/
theorem prop_1_exists_spurious_spectral_divergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : FrobeniusSubspace ι} (h1 : (1 : Matrix ι ι ℝ) ∈ Sᗮ)
    (J₀ : Matrix ι ι ℝ) {J₁ : Matrix ι ι ℝ} (hJ₁ : J₁ ∈ S) {α ε : ℝ} (hα : α ≠ 0) (hε : 0 < ε) :
    let c : ℝ := ε / Real.sqrt (Fintype.card ι : ℝ)
    ∃ Jhat1 : Matrix ι ι ℝ, α • S.starProjection Jhat1 = J₁ ∧ ‖Sᗮ.starProjection Jhat1‖ = ε ∧
      ∀ (p : ℝ) (μ₀ : ℂ),
        Module.End.HasEigenvalue (Matrix.toLin' ((J₀ + p • J₁).map Complex.ofReal)) μ₀ →
          Module.End.HasEigenvalue
            (Matrix.toLin' ((scalarAffineMap J₀ Jhat1 (α * p)).map Complex.ofReal))
            (μ₀ + ((α * p * c : ℝ) : ℂ)) ∧
            ‖(μ₀ + ((α * p * c : ℝ) : ℂ)) - μ₀‖ = c * |α| * |p| ∧
            (-μ₀.re < α * p * c → 0 < (μ₀ + ((α * p * c : ℝ) : ℂ)).re) := by
  intro c
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hc_pos : 0 < c := div_pos hε hsqrt_pos
  let Jhat1 : Matrix ι ι ℝ := α⁻¹ • J₁ + c • (1 : Matrix ι ι ℝ)
  have hc1_mem : c • (1 : Matrix ι ι ℝ) ∈ Sᗮ := by
    rw [← frobenius_smul_eq]; exact Sᗮ.smul_mem c h1
  have hαJ_mem : α⁻¹ • J₁ ∈ S := by rw [← frobenius_smul_eq]; exact S.smul_mem α⁻¹ hJ₁
  have hpar : S.starProjection Jhat1 = α⁻¹ • J₁ := by
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hαJ_mem,
      starProjection_eq_zero_of_mem_orth S hc1_mem, add_zero]
  have hperp : Sᗮ.starProjection Jhat1 = c • (1 : Matrix ι ι ℝ) := by
    rw [Submodule.starProjection_orthogonal_val, hpar]; dsimp [Jhat1]; abel
  refine ⟨Jhat1, by rw [hpar, smul_smul, mul_inv_cancel₀ hα, one_smul], ?_, fun p μ₀ hμ₀ ↦ ?_⟩
  · rw [hperp, Matrix.frobenius_norm_smul_one, Real.norm_of_nonneg hc_pos.le]
    exact div_mul_cancel₀ ε hsqrt_pos.ne'
  · have hmat : (scalarAffineMap J₀ Jhat1 (α * p)).map Complex.ofReal =
        (J₀ + p • J₁).map Complex.ofReal + ((α * p * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
      ext i j; simp only [scalarAffineMap_apply, Jhat1, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Matrix.one_apply]
      by_cases hij : i = j
      · simp [hij]; field_simp [hαc]; ring
      · simp [hij]; field_simp [hαc]
    refine ⟨hmat ▸ (hasEigenvalue_add_smul_one_iff _ μ₀ _).mpr hμ₀, ?_, fun hgt ↦ ?_⟩
    · rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hc_pos]; ring
    · simp only [Complex.add_re, Complex.ofReal_re]; linarith

/-- **Instantiation of Proposition 1 on Lorenz-63**
verifying `lorenz63J1 ∈ S`, `finrank Sᗮ = 8`, `1 ∈ Sᗮ`, and stability crossing for `-β < 0`. -/
theorem lorenz63_prop_1_instantiation (σ : ℝ) {β α ε : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 3)) :
    let S := sparseSupportSubspace {((1 : Fin 3), (0 : Fin 3))}
    let J₀diag : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-σ, -1, -β]
    lorenz63J1 ∈ S ∧ Module.finrank ℝ S = 1 ∧ Module.finrank ℝ Sᗮ = 8 ∧
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Sᗮ ∧
      (∃ Jhat1 : Matrix (Fin 3) (Fin 3) ℝ, α • S.starProjection Jhat1 = lorenz63J1 ∧
        ‖Sᗮ.starProjection Jhat1‖ = ε ∧ ∀ ρ : ℝ, ∃ μ₀ μ : ℂ,
          Module.End.HasEigenvalue
            (Matrix.toLin' ((lorenz63J0 σ β x + ρ • lorenz63J1).map Complex.ofReal)) μ₀ ∧
          Module.End.HasEigenvalue (Matrix.toLin'
            ((scalarAffineMap (lorenz63J0 σ β x) Jhat1 (α * ρ)).map Complex.ofReal)) μ ∧
          ‖μ - μ₀‖ = (ε / Real.sqrt 3) * α * |ρ|) ∧
      (∃ Jhat1 : Matrix (Fin 3) (Fin 3) ℝ, α • S.starProjection Jhat1 = lorenz63J1 ∧
        ‖Sᗮ.starProjection Jhat1‖ = ε ∧ ∀ ρ : ℝ, β * Real.sqrt 3 / (α * ε) < ρ →
          Module.End.HasEigenvalue
            (Matrix.toLin' ((J₀diag + ρ • lorenz63J1).map Complex.ofReal)) ((-β : ℝ) : ℂ) ∧
          ((-β : ℝ) : ℂ).re < 0 ∧ ∃ μ : ℂ, Module.End.HasEigenvalue
            (Matrix.toLin' ((scalarAffineMap J₀diag Jhat1 (α * ρ)).map Complex.ofReal)) μ ∧
            0 < μ.re) := by
  intro S J₀diag
  have hJ1_mem : lorenz63J1 ∈ S := fun i j hij ↦
    (lorenz63_equilibrium_and_sparse_J1 (σ := 0) (β := 0) (ρ := 1) le_rfl le_rfl).2.2.1 i j
      (fun heq ↦ hij (mem_singleton_iff.mpr heq))
  have hdimS : Module.finrank ℝ S = 1 := by rw [finrank_sparseSupportSubspace, Set.ncard_singleton]
  have hdimOrth : Module.finrank ℝ Sᗮ = 8 := by
    rw [finrank_orthogonal_eq_sq_sub, hdimS, Fintype.card_fin]; norm_num
  have h1_orth : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Sᗮ := by
    rw [one_mem_orthogonal_iff_forall_trace_eq_zero]; intro M hM
    rw [Matrix.trace, Fin.sum_univ_three]; simp only [Matrix.diag_apply]
    linarith [hM 0 0 (by simp), hM 1 1 (by simp), hM 2 2 (by simp)]
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  obtain ⟨JhatA, hparA, hperpA, hshiftA⟩ :=
    prop_1_exists_spurious_spectral_divergence h1_orth (lorenz63J0 σ β x) hJ1_mem hα.ne' hε
  obtain ⟨JhatB, hparB, hperpB, hshiftB⟩ :=
    prop_1_exists_spurious_spectral_divergence h1_orth J₀diag hJ1_mem hα.ne' hε
  refine ⟨hJ1_mem, hdimS, hdimOrth, h1_orth, ⟨JhatA, hparA, hperpA, fun ρ ↦ ?_⟩,
    ⟨JhatB, hparB, hperpB, fun ρ hρ ↦ ?_⟩⟩
  · obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue
      (Matrix.toLin' ((lorenz63J0 σ β x + ρ • lorenz63J1).map Complex.ofReal))
    obtain ⟨hμ, hdist, -⟩ := hshiftA ρ μ₀ hμ₀
    exact ⟨μ₀, _, hμ₀, hμ, by rw [hdist, hcard3, abs_of_pos hα]⟩
  · have heig_true : Module.End.HasEigenvalue
        (Matrix.toLin' ((J₀diag + ρ • lorenz63J1).map Complex.ofReal)) ((-β : ℝ) : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![0, 0, (1 : ℂ)]) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; ext i
        fin_cases i <;> simp [J₀diag, lorenz63J1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · intro h0; simpa using congr_fun h0 2
    obtain ⟨heig_mod, -, hre_pos⟩ := hshiftB ρ ((-β : ℝ) : ℂ) heig_true
    refine ⟨heig_true, by simpa using hβ, _, heig_mod, hre_pos ?_⟩
    rw [Complex.ofReal_re, neg_neg, hcard3]
    have hlt : β * Real.sqrt 3 < α * ρ * ε := by linarith [(div_lt_iff₀ (mul_pos hα hε)).mp hρ]
    simpa only [mul_div_assoc] using (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hlt

end Proposition1

/-! ### 3. Low-Rank and `L₁` Sparsity Regularization -/

section Regularization

/-- Low-rank factorization `θ_v = U Vᵀ` (`\label{eq:sparsity_lr}`, lines 191–195). -/
def lowRankCoupling {L Q k' : ℕ} (U : Matrix (Fin L) (Fin k') ℝ)
    (V : Matrix (Fin Q) (Fin k') ℝ) : Matrix (Fin L) (Fin Q) ℝ := U * Vᵀ

/-- Evaluation of `lowRankCoupling`. -/
@[simp, grind =]
theorem lowRankCoupling_eq_mul_transpose {L Q k' : ℕ} (U : Matrix (Fin L) (Fin k') ℝ)
    (V : Matrix (Fin Q) (Fin k') ℝ) : lowRankCoupling U V = U * Vᵀ := by rfl

/-- Entrywise `L₁` sparsity penalty `L_reg = lamReg ‖θ_v‖₁`. -/
def l1Penalty {ιL ιQ : Type*} [Fintype ιL] [Fintype ιQ] (lamReg : ℝ) (θv : Matrix ιL ιQ ℝ) : ℝ :=
  lamReg * ∑ i : ιL, ∑ j : ιQ, |θv i j|

/-- Evaluation of `l1Penalty`. -/
@[simp, grind =]
theorem l1Penalty_apply {ιL ιQ : Type*} [Fintype ιL] [Fintype ιQ] (lamReg : ℝ)
    (θv : Matrix ιL ιQ ℝ) : l1Penalty lamReg θv = lamReg * ∑ i : ιL, ∑ j : ιQ, |θv i j| := by rfl

/-- `lowRankCoupling U V` has matrix rank at most `k'` (`\label{eq:sparsity_lr}`, line 190). -/
theorem rank_lowRankCoupling_le {L Q k' : ℕ} (U : Matrix (Fin L) (Fin k') ℝ)
    (V : Matrix (Fin Q) (Fin k') ℝ) : (lowRankCoupling U V).rank ≤ k' :=
  (Matrix.rank_mul_le_left U Vᵀ).trans (Matrix.rank_le_width U)

/-- Nonnegativity of `l1Penalty lamReg θv` for `0 ≤ lamReg`. -/
theorem l1Penalty_nonneg {ιL ιQ : Type*} [Fintype ιL] [Fintype ιQ] {lamReg : ℝ}
    (hlam : 0 ≤ lamReg) (θv : Matrix ιL ιQ ℝ) : 0 ≤ l1Penalty lamReg θv :=
  mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- For `0 < lamReg`, `l1Penalty lamReg θv = 0` if and only if `θv = 0`. -/
theorem l1Penalty_eq_zero_iff {ιL ιQ : Type*} [Fintype ιL] [Fintype ιQ] {lamReg : ℝ}
    (hlam : 0 < lamReg) (θv : Matrix ιL ιQ ℝ) : l1Penalty lamReg θv = 0 ↔ θv = 0 := by
  rw [l1Penalty_apply, mul_eq_zero, or_iff_right hlam.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp (h i (Finset.mem_univ i)) j
      (Finset.mem_univ j)), fun h i _ ↦ by simp [h]⟩

private lemma sum_sq_le_sq_sum_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : (∑ a ∈ s, f a ^ 2) ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
    nlinarith [ih (fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)),
      mul_nonneg (hf x (Finset.mem_insert_self x t))
        (Finset.sum_nonneg fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))]

section FrobeniusReg
open scoped Matrix.Norms.Frobenius

/-- Quantitative suppression: `lamReg * ‖Sᗮ.starProjection M‖_F ≤ l1Penalty lamReg M`. -/
theorem l1Penalty_orthogonal_le {ι : Type*} [Fintype ι] (S : FrobeniusSubspace ι)
    {lamReg : ℝ} (hlam : 0 ≤ lamReg) (M : Matrix ι ι ℝ) :
    lamReg * ‖Sᗮ.starProjection M‖ ≤ l1Penalty lamReg M := by
  rw [l1Penalty_apply]
  refine mul_le_mul_of_nonneg_left ((Submodule.norm_starProjection_apply_le Sᗮ M).trans ?_) hlam
  refine (sq_le_sq₀ (norm_nonneg M)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [← @real_inner_self_eq_norm_sq (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusInnerProductSpace M, Matrix.frobenius_real_inner_eq_sum_mul,
    show (∑ i : ι, ∑ j : ι, M i j * M i j) = ∑ i : ι, ∑ j : ι, |M i j| ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, sq]]
  exact (Finset.sum_le_sum fun i _ ↦ sum_sq_le_sq_sum_nonneg _ fun _ _ ↦ abs_nonneg _).trans
    (sum_sq_le_sq_sum_nonneg _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Centered parameters `θ_c` do not affect feature-driven Jacobian perturbations
(`\label{eq:sparsity_lr}`, lines 197–198)**. -/
theorem centered_param_independent_of_feature_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wc₁ Wc₂ Wv : Matrix ι ι ℝ) (ψ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι)
    (J₀ J₁ Jhat0₁ Jhat0₂ Jhat1 : Matrix ι ι ℝ) (g : ℝ → ℝ) :
    deriv (fun s ↦ affineDsrJacobian Wc₁ Wv ψ s z) l =
      deriv (fun s ↦ affineDsrJacobian Wc₂ Wv ψ s z) l ∧
      (∀ p : ℝ,
        modelJacobianError J₀ J₁ Jhat0₁ Jhat1 g p - modelJacobianError J₀ J₁ Jhat0₂ Jhat1 g p =
          Jhat0₁ - Jhat0₂) ∧
      (fun p : ℝ ↦ modelJacobianError J₀ J₁ Jhat0₁ Jhat1 g p -
        modelJacobianError J₀ J₁ Jhat0₂ Jhat1 g p) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hdiff : ∀ p : ℝ,
      modelJacobianError J₀ J₁ Jhat0₁ Jhat1 g p - modelJacobianError J₀ J₁ Jhat0₂ Jhat1 g p =
        Jhat0₁ - Jhat0₂ := fun p ↦ by simp only [modelJacobianError_apply]; abel
  exact ⟨(hasDerivAt_affineDsrJacobian Wc₁ Wv ψ l z).deriv.trans
    (hasDerivAt_affineDsrJacobian Wc₂ Wv ψ l z).deriv.symm, hdiff,
    isBigO_iff.mpr ⟨‖Jhat0₁ - Jhat0₂‖, Filter.Eventually.of_forall fun p ↦ by
      rw [hdiff p, norm_one, mul_one]⟩⟩

end FrobeniusReg
end Regularization

/-! ### 4. Corollary 1.2: Multi-Feature Spectral Divergence and Projection Counterexample -/

section Corollary12
open scoped Matrix.Norms.Frobenius

/-- Multi-feature model Jacobian `J_model(l) = Jhat0 + ∑_{i=1}^L l_i • Jhat1_i`. -/
def multiFeatureJacobian {ι : Type*} {L : ℕ} (Jhat0 : Matrix ι ι ℝ)
    (Jhat1 : Fin L → Matrix ι ι ℝ) (l : Fin L → ℝ) : Matrix ι ι ℝ := affineFeatureMap Jhat0 Jhat1 l

/-- Evaluation of `multiFeatureJacobian`. -/
@[simp, grind =]
theorem multiFeatureJacobian_apply {ι : Type*} {L : ℕ} (Jhat0 : Matrix ι ι ℝ)
    (Jhat1 : Fin L → Matrix ι ι ℝ) (l : Fin L → ℝ) :
    multiFeatureJacobian Jhat0 Jhat1 l = Jhat0 + ∑ i : Fin L, l i • Jhat1 i := by
  simp [multiFeatureJacobian]

/-- Multi-feature orthogonal leakage `E⊥(l) = ∑_{i=1}^L l_i • Sᗮ.starProjection (Jhat1_i)`. -/
def multiFeatureOrthLeakage {ι : Type*} [Fintype ι] {L : ℕ} (S : FrobeniusSubspace ι)
    (Jhat1 : Fin L → Matrix ι ι ℝ) (l : Fin L → ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin L, l i • Sᗮ.starProjection (Jhat1 i)

/-- Evaluation of `multiFeatureOrthLeakage`. -/
@[simp, grind =]
theorem multiFeatureOrthLeakage_apply {ι : Type*} [Fintype ι] {L : ℕ}
    (S : FrobeniusSubspace ι) (Jhat1 : Fin L → Matrix ι ι ℝ) (l : Fin L → ℝ) :
    multiFeatureOrthLeakage S Jhat1 l = ∑ i : Fin L, l i • Sᗮ.starProjection (Jhat1 i) := by rfl

/-- `multiFeatureOrthLeakage S Jhat1 l` belongs to `Sᗮ`. -/
theorem multiFeatureOrthLeakage_mem {ι : Type*} [Fintype ι] {L : ℕ}
    (S : FrobeniusSubspace ι) (Jhat1 : Fin L → Matrix ι ι ℝ) (l : Fin L → ℝ) :
    multiFeatureOrthLeakage S Jhat1 l ∈ Sᗮ := by
  rw [multiFeatureOrthLeakage_apply]; refine Sᗮ.sum_mem fun i _ ↦ ?_
  rw [← frobenius_smul_eq]
  exact Sᗮ.smul_mem (l i) (Submodule.starProjection_apply_mem Sᗮ (Jhat1 i))

/-- Multi-feature Jacobian extrapolation error `E(p) := J_model(l(p)) - (J₀ + p • J₁)`. -/
def multiFeatureError {ι : Type*} {L : ℕ} (J₀ J₁ Jhat0 : Matrix ι ι ℝ)
    (Jhat1 : Fin L → Matrix ι ι ℝ) (l : ℝ → Fin L → ℝ) (p : ℝ) : Matrix ι ι ℝ :=
  multiFeatureJacobian Jhat0 Jhat1 (l p) - (J₀ + p • J₁)

/-- Evaluation of `multiFeatureError`. -/
@[simp, grind =]
theorem multiFeatureError_apply {ι : Type*} {L : ℕ} (J₀ J₁ Jhat0 : Matrix ι ι ℝ)
    (Jhat1 : Fin L → Matrix ι ι ℝ) (l : ℝ → Fin L → ℝ) (p : ℝ) :
    multiFeatureError J₀ J₁ Jhat0 Jhat1 l p =
      (Jhat0 + ∑ i : Fin L, l p i • Jhat1 i) - (J₀ + p • J₁) := by simp [multiFeatureError]

/-- **Corollary 1.2, orthogonal projection identity and Frobenius / sharp spectral-norm lower
bounds (`\label{appx:proof_cor1_2}`, lines 667–671)**. -/
theorem cor_1_2_orthogonal_projection_and_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {L : ℕ} (S : FrobeniusSubspace ι) {J₀ J₁ Jhat0 : Matrix ι ι ℝ}
    (Jhat1 : Fin L → Matrix ι ι ℝ) (l : ℝ → Fin L → ℝ) (hJ₁ : J₁ ∈ S) (hJ₀ : Jhat0 - J₀ ∈ S)
    (p : ℝ) :
    Sᗮ.starProjection (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p) =
      multiFeatureOrthLeakage S Jhat1 (l p) ∧
      ‖multiFeatureOrthLeakage S Jhat1 (l p)‖ ≤ ‖multiFeatureError J₀ J₁ Jhat0 Jhat1 l p‖ ∧
      (1 / Real.sqrt (Fintype.card ι : ℝ)) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (multiFeatureOrthLeakage S Jhat1 (l p))‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p)‖ := by
  set E := multiFeatureError J₀ J₁ Jhat0 Jhat1 l p
  set Eperp := multiFeatureOrthLeakage S Jhat1 (l p)
  have hrearr : E = ((Jhat0 - J₀) - p • J₁) + ∑ i : Fin L, l p i • Jhat1 i := by
    simp only [E, multiFeatureError_apply]; abel
  have hpJ1 : p • J₁ ∈ S := by rw [← frobenius_smul_eq]; exact S.smul_mem p hJ₁
  have hS_orth0 : Sᗮ.starProjection ((Jhat0 - J₀) - p • J₁) = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (S.sub_mem hJ₀ hpJ1), sub_self]
  have hproj : Sᗮ.starProjection E = Eperp := by
    rw [hrearr, map_add, hS_orth0, zero_add, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ starProjection_smul_eq Sᗮ (l p i) (Jhat1 i)
  have hfrob : ‖Eperp‖ ≤ ‖E‖ := hproj ▸ Submodule.norm_starProjection_apply_le Sᗮ E
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨hproj, hfrob, ?_⟩; rw [one_div_mul_eq_div, div_le_iff₀' hsqrt_pos]
  exact (Matrix.l2_opNorm_le_frobeniusNorm Eperp).trans
    (hfrob.trans (Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm E))

private lemma isLittleO_rpow_of_lt {r s : ℝ} (hrs : r < s) :
    (fun p : ℝ ↦ p ^ r) =o[atTop] (fun p : ℝ ↦ p ^ s) :=
  isLittleO_of_tendsto'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp h0 using
      absurd h0 (Real.rpow_pos_of_pos hp s).ne')
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hrs)).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; rw [← Real.rpow_sub hp, neg_sub])

private lemma isTheta_norm_smul_add_smul_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → ℝ} {r s : ℝ} {A B : E} (hrs : r < s) (hB : B ≠ 0)
    (hf : (fun p : ℝ ↦ |f p|) =O[atTop] (fun p : ℝ ↦ p ^ r))
    (hg : (fun p : ℝ ↦ |g p|) =Θ[atTop] (fun p : ℝ ↦ p ^ s)) :
    (fun p : ℝ ↦ ‖f p • A + g p • B‖) =Θ[atTop] (fun p : ℝ ↦ p ^ s) := by
  have ho : (fun p : ℝ ↦ f p • A) =o[atTop] (fun p : ℝ ↦ p ^ s) :=
    (isBigO_norm_left.mp (by simpa only [norm_smul, Real.norm_eq_abs, mul_comm _ ‖A‖] using
      (hf.const_mul_left ‖A‖))).trans_isLittleO (isLittleO_rpow_of_lt hrs)
  have hB_theta : (fun p : ℝ ↦ g p • B) =Θ[atTop] (fun p : ℝ ↦ p ^ s) :=
    isTheta_norm_left.mp (by simpa only [norm_smul, Real.norm_eq_abs, mul_comm _ ‖B‖] using
      (hg.const_mul_left (norm_ne_zero_iff.mpr hB)))
  exact (ho.add_isTheta hB_theta).norm_left

private lemma isTheta_two_coord_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ → Fin 2 → ℝ} {m n : ℝ} (hmn : m ≠ n)
    (hl0 : (fun p : ℝ ↦ |l p 0|) =Θ[atTop] (fun p : ℝ ↦ p ^ m))
    (hl1 : (fun p : ℝ ↦ |l p 1|) =Θ[atTop] (fun p : ℝ ↦ p ^ n))
    (A₀ A₁ : E) (hdom : (if m < n then A₁ else A₀) ≠ 0) :
    (fun p : ℝ ↦ ‖l p 0 • A₀ + l p 1 • A₁‖) =Θ[atTop] (fun p : ℝ ↦ p ^ max m n) := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · simp only [hlt, ↓reduceIte] at hdom
    rw [max_eq_right hlt.le]; exact isTheta_norm_smul_add_smul_of_lt hlt hdom hl0.1 hl1
  · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hdom; rw [max_eq_left hgt.le]
    simpa only [add_comm] using isTheta_norm_smul_add_smul_of_lt hgt hdom hl1.1 hl0

/-- **Corollary 1.2, multi-feature `Θ(p^{max m n})` spectral leakage and extrapolation divergence
(`\label{cor:cor_1_2}`, lines 228–233, 665–675)**. -/
theorem cor_1_2_multi_feature_divergence {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : FrobeniusSubspace ι) {J₀ J₁ Jhat0 : Matrix ι ι ℝ}
    (Jhat1 : Fin 2 → Matrix ι ι ℝ) {l : ℝ → Fin 2 → ℝ} {m n : ℝ} (hmn : m ≠ n)
    (hJ₁ : J₁ ∈ S) (hJ₀ : Jhat0 - J₀ ∈ S)
    (hl0 : (fun p : ℝ ↦ |l p 0|) =Θ[atTop] (fun p : ℝ ↦ p ^ m))
    (hl1 : (fun p : ℝ ↦ |l p 1|) =Θ[atTop] (fun p : ℝ ↦ p ^ n))
    (hdom : Sᗮ.starProjection (Jhat1 (if m < n then 1 else 0)) ≠ 0) :
    (fun p : ℝ ↦ ‖multiFeatureOrthLeakage S Jhat1 (l p)‖) =Θ[atTop]
      (fun p : ℝ ↦ p ^ max m n) ∧
      (fun p : ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (multiFeatureOrthLeakage S Jhat1 (l p))‖) =Θ[atTop] (fun p : ℝ ↦ p ^ max m n) ∧
      (fun p : ℝ ↦ p ^ max m n) =O[atTop]
        (fun p : ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
          (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p)‖) ∧
      (0 < max m n → Tendsto (fun p : ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p)‖) atTop atTop) ∧
      (1 ≤ max m n → (fun p : ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p)‖) =Θ[atTop] (fun p : ℝ ↦ p ^ max m n)) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
  have hsum2 : ∀ p : ℝ, multiFeatureOrthLeakage S Jhat1 (l p) =
      l p 0 • Sᗮ.starProjection (Jhat1 0) + l p 1 • Sᗮ.starProjection (Jhat1 1) :=
    fun p ↦ by simp [multiFeatureOrthLeakage_apply, Fin.sum_univ_two]
  have hdom_mat : (if m < n then Sᗮ.starProjection (Jhat1 1)
      else Sᗮ.starProjection (Jhat1 0)) ≠ 0 := by split_ifs at hdom ⊢ <;> exact hdom
  have htheta_frob : (fun p : ℝ ↦ ‖multiFeatureOrthLeakage S Jhat1 (l p)‖) =Θ[atTop]
      (fun p : ℝ ↦ p ^ max m n) := by
    simp_rw [hsum2]; exact isTheta_two_coord_max hmn hl0 hl1 _ _ hdom_mat
  have htheta_op : (fun p : ℝ ↦ ‖T (multiFeatureOrthLeakage S Jhat1 (l p))‖) =Θ[atTop]
      (fun p : ℝ ↦ p ^ max m n) := by
    have hclm_sum : ∀ p : ℝ, T (multiFeatureOrthLeakage S Jhat1 (l p)) =
        l p 0 • T (Sᗮ.starProjection (Jhat1 0)) + l p 1 • T (Sᗮ.starProjection (Jhat1 1)) :=
      fun p ↦ by rw [hsum2 p, map_add, map_smul, map_smul]
    have hdom_T : (if m < n then T (Sᗮ.starProjection (Jhat1 1))
        else T (Sᗮ.starProjection (Jhat1 0))) ≠ 0 := by
      split_ifs at hdom ⊢ <;> exact (map_ne_zero_iff T T.injective).mpr hdom
    simp_rw [hclm_sum]; exact isTheta_two_coord_max hmn hl0 hl1 _ _ hdom_T
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have homega : (fun p : ℝ ↦ p ^ max m n) =O[atTop]
      (fun p : ℝ ↦ ‖T (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p)‖) :=
    htheta_op.2.trans <| isBigO_iff.mpr ⟨Real.sqrt (Fintype.card ι : ℝ),
      Filter.Eventually.of_forall fun p ↦ by
        rw [norm_norm, norm_norm]
        have hbd := (cor_1_2_orthogonal_projection_and_bounds S Jhat1 l hJ₁ hJ₀ p).2.2
        rwa [one_div_mul_eq_div, div_le_iff₀' hsqrt_pos] at hbd⟩
  refine ⟨htheta_frob, htheta_op, homega, fun hmax_pos ↦ ?_, fun hmax1 ↦ ⟨?_, homega⟩⟩
  · obtain ⟨C, hC_pos, hC_ev⟩ := homega.exists_pos; rw [isBigOWith_iff] at hC_ev
    refine Filter.tendsto_atTop_mono' atTop (f₁ := fun p : ℝ ↦ (1 / C) * p ^ max m n) ?_
      ((tendsto_rpow_atTop hmax_pos).const_mul_atTop (div_pos zero_lt_one hC_pos))
    filter_upwards [hC_ev, eventually_gt_atTop (0 : ℝ)] with p hp hp0
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp0 _).le, norm_norm] at hp
    rwa [one_div_mul_eq_div, div_le_iff₀' hC_pos]
  · obtain ⟨C₀, hC₀_pos, hl0_up⟩ := hl0.1.exists_pos
    obtain ⟨C₁, hC₁_pos, hl1_up⟩ := hl1.1.exists_pos
    rw [isBigOWith_iff] at hl0_up hl1_up
    refine isBigO_iff.mpr
      ⟨‖T (Jhat0 - J₀)‖ + C₀ * ‖T (Jhat1 0)‖ + C₁ * ‖T (Jhat1 1)‖ + ‖T J₁‖, ?_⟩
    filter_upwards [hl0_up, hl1_up, eventually_ge_atTop (1 : ℝ)] with p hp0 hp1 hp_ge1
    have hp_pos : 0 < p := zero_lt_one.trans_le hp_ge1
    rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp_pos m).le] at hp0
    rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp_pos n).le] at hp1
    rw [norm_norm, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp_pos (max m n)).le]
    have h1_le : (1 : ℝ) ≤ p ^ max m n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 (zero_le_one.trans hmax1)
    have hp_le : p ≤ p ^ max m n := by simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 hmax1
    have hm_le := Real.rpow_le_rpow_of_exponent_le hp_ge1 (le_max_left m n)
    have hn_le := Real.rpow_le_rpow_of_exponent_le hp_ge1 (le_max_right m n)
    have hdecomp : T (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p) =
        T (Jhat0 - J₀) + l p 0 • T (Jhat1 0) + l p 1 • T (Jhat1 1) - p • T J₁ := by
      have hm : multiFeatureError J₀ J₁ Jhat0 Jhat1 l p =
          (Jhat0 - J₀) + l p 0 • Jhat1 0 + l p 1 • Jhat1 1 - p • J₁ := by
        simp only [multiFeatureError_apply, Fin.sum_univ_two]; abel
      rw [hm, map_sub, map_add, map_add, map_smul, map_smul, map_smul]
    calc ‖T (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p)‖
        ≤ ‖T (Jhat0 - J₀)‖ + ‖l p 0 • T (Jhat1 0)‖ + ‖l p 1 • T (Jhat1 1)‖ + ‖p • T J₁‖ := by
          rw [hdecomp]; exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ = ‖T (Jhat0 - J₀)‖ * 1 + |l p 0| * ‖T (Jhat1 0)‖ + |l p 1| * ‖T (Jhat1 1)‖ +
            p * ‖T J₁‖ := by simp [norm_smul, abs_of_pos hp_pos]
      _ ≤ ‖T (Jhat0 - J₀)‖ * p ^ max m n + (C₀ * p ^ max m n) * ‖T (Jhat1 0)‖ +
            (C₁ * p ^ max m n) * ‖T (Jhat1 1)‖ + p ^ max m n * ‖T J₁‖ :=
          add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1_le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hp0.trans (mul_le_mul_of_nonneg_left hm_le hC₀_pos.le))
              (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right (hp1.trans (mul_le_mul_of_nonneg_left hn_le hC₁_pos.le))
              (norm_nonneg _))) (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _))
      _ = (‖T (Jhat0 - J₀)‖ + C₀ * ‖T (Jhat1 0)‖ + C₁ * ‖T (Jhat1 1)‖ + ‖T J₁‖) * p ^ max m n :=
          by ring

/-- **Corollary 1.2, Bauer–Fike complex eigenvalue bound**. -/
theorem cor_1_2_bauer_fike_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    {J₀ J₁ Jhat0 : Matrix ι ι ℝ} {Jhat1 : Fin L → Matrix ι ι ℝ} {l : ℝ → Fin L → ℝ} {p : ℝ}
    {V : Matrix ι ι ℂ} {d : ι → ℂ} (hV : IsUnit V)
    (hdiag : (J₀ + p • J₁).map Complex.ofReal = V * Matrix.diagonal d * V⁻¹) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((multiFeatureJacobian Jhat0 Jhat1 (l p)).map Complex.ofReal)) μ) :
    ∃ i : ι, ‖μ - d i‖ ≤ V.l2CondNumber *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (multiFeatureError J₀ J₁ Jhat0 Jhat1 l p)‖ := by
  set E := multiFeatureError J₀ J₁ Jhat0 Jhat1 l p
  have hsum : (multiFeatureJacobian Jhat0 Jhat1 (l p)).map Complex.ofReal =
      (J₀ + p • J₁).map Complex.ofReal + E.map Complex.ofReal := by
    ext r c; simp [E, multiFeatureError_apply]
  rw [hsum] at hμ
  obtain ⟨i, hi⟩ := Matrix.exists_norm_sub_le_l2CondNumber_mul_of_hasEigenvalue hV hdiag hμ
  exact ⟨i, hi.trans (mul_le_mul_of_nonneg_left (l2_opNorm_map_ofReal_le E) V.l2CondNumber_nonneg)⟩

/-- Parallel `2 × 2` component `E_∥ = -E_{1,1} ∈ sparseSupportSubspace {(1, 1)}`. -/
def cor12CounterexamplePar : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.single (1 : Fin 2) (1 : Fin 2) 1

/-- Orthogonal `2 × 2` component `E_⊥ = [[1, 1], [1, 0]] ∈ (sparseSupportSubspace {(1, 1)})ᗮ`. -/
def cor12CounterexamplePerp : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 0 else 1

/-- **Errata counterexample to `‖E(p)‖₂ ≥ ‖E⊥(p)‖₂` (`main.tex` line 671;
`README.md#formalization-notes`)**: on `Fin 2` with `S = sparseSupportSubspace {(1, 1)}`,
`‖E_∥ + E_⊥‖₂ ≤ √2 < √13 / √5 ≤ ‖E_⊥‖₂`, so `‖E(p)‖₂ < ‖E⊥(p)‖₂` for all `p ≠ 0`. -/
theorem counterexample_cor1_2_opNorm_projection :
    let S := sparseSupportSubspace {((1 : Fin 2), (1 : Fin 2))}
    let Epar := cor12CounterexamplePar; let Eperp := cor12CounterexamplePerp
    let J₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1
    let Jhat1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Eperp, 0]
    let l : ℝ → Fin 2 → ℝ := fun q ↦ ![q, q ^ 2]
    Module.finrank ℝ S = 1 ∧ Epar ∈ S ∧ Eperp ∈ Sᗮ ∧ J₁ ∈ S ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (Epar + Eperp)‖ <
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) Eperp‖ ∧
      ∀ p : ℝ, p ≠ 0 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (multiFeatureError 0 J₁ 0 Jhat1 l p)‖ <
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
            (multiFeatureOrthLeakage S Jhat1 (l p))‖ := by
  intro S Epar Eperp J₁ Jhat1 l
  have hdim : Module.finrank ℝ S = 1 := by rw [finrank_sparseSupportSubspace, Set.ncard_singleton]
  have hJ1 : J₁ ∈ S := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [J₁] at hij ⊢
  have hperp : Eperp ∈ Sᗮ := by
    rw [sparseSupportSubspace_orthogonal_eq]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Eperp, cor12CounterexamplePerp] at hij ⊢
  have hsum_bound :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (Epar + Eperp)‖ ≤ Real.sqrt 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg v))).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Epar, Eperp, cor12CounterexamplePar, cor12CounterexamplePerp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; linarith
  have hperp_low :
      Real.sqrt 13 / Real.sqrt 5 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) Eperp‖ := by
    let w : EuclideanSpace ℝ (Fin 2) := toLp 2 ![2, 1]
    have hw_norm : ‖w‖ = Real.sqrt 5 := (sq_eq_sq₀ (norm_nonneg w) (Real.sqrt_nonneg 5)).mp
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)];
          simp [w]; norm_num)
    have hEw_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) Eperp w‖ = Real.sqrt 13 :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 13)).mp
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)];
            simp [w, Eperp, cor12CounterexamplePerp, Matrix.vecHead, Matrix.vecTail]; norm_num)
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) Eperp).le_opNorm w
    rw [hEw_norm, hw_norm] at hle; exact (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hle
  have hstrict_num : Real.sqrt 2 < Real.sqrt 13 / Real.sqrt 5 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_mul zero_le_two,
      Real.sqrt_lt_sqrt_iff (by norm_num)]; norm_num
  have hlt := (hsum_bound.trans_lt hstrict_num).trans_le hperp_low
  refine ⟨hdim, S.neg_mem hJ1, hperp, hJ1, hlt, fun p hp ↦ ?_⟩
  have herr_eq : multiFeatureError 0 J₁ 0 Jhat1 l p = p • (Epar + Eperp) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [multiFeatureError_apply, Fin.sum_univ_two, Jhat1, l, J₁, Epar, Eperp,
        cor12CounterexamplePar, cor12CounterexamplePerp]
  have hleak_eq : multiFeatureOrthLeakage S Jhat1 (l p) = p • Eperp := by
    rw [multiFeatureOrthLeakage_apply, Fin.sum_univ_two]
    simp only [Jhat1, l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_zero, smul_zero, add_zero, Submodule.starProjection_eq_self_iff.mpr hperp]
  rw [herr_eq, hleak_eq, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs]
  exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr hp)

end Corollary12

section L2OpCounterexample
open scoped Matrix.Norms.L2Operator

/-- Direct `Matrix.Norms.L2Operator` formulation of the `2 × 2` spectral-norm counterexample. -/
theorem counterexample_cor1_2_l2_opNorm_lt :
    ‖cor12CounterexamplePar + cor12CounterexamplePerp‖ < ‖cor12CounterexamplePerp‖ :=
  counterexample_cor1_2_opNorm_projection.2.2.2.2.1

end L2OpCounterexample
end Papers.arxiv_2606_22969
