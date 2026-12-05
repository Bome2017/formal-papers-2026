module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Kernel-based identification of nonlinear port-Hamiltonian systems", arXiv:2606.12163,
   https://arxiv.org/abs/2606.12163. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12163.Defs
public import Mathlib.Analysis.Convex.Strong

/-!
# Appendix RKHS Theory, Derivative Reproducing Kernels, and Hilbert--Schmidt Representers

This module formalizes Appendix A (`app:RKHS`, `app:derivative`, `app:nonnegative`) of Shali and
van Waarde (`arXiv:2606.12163`), together with the standard-Lean-axioms disproof and sharp
inequality repair for `lem:representer_F`:

1. **Vector-valued RKHS theory (`app:RKHS`)**: feature-map characterization of symmetric positive
   semidefinite matrix kernels (`prop_feature_map`, `symm_posSemidef_iff_gram_posSemidef`),
   finite-sample projection (`lem_representer_G`), representer theorems (`prop_representer_G`,
   `prop_representer_G_sq`), Gram evaluation/norm formulas, and finite-dimensional equivalence
   (`fin_representer_G_iff`).
2. **Partial derivatives in scalar RKHS (`app:derivative`)**: gradient reproducing property
   (`prop_partial_reproducing`, `gradient_rkhs_apply`), projection (`lem_representer_H`),
   derivative representers (`prop_representer_H`, `prop_representer_H_sq`), mixed-derivative
   Gram kernel (`derivKerMat`, `prop_partial_Gram`), and Gram evaluation/norm reduction
   (`representer_H_eval`, `lem_representer_H_norm`, `fin_representer_H_iff`).
3. **Pointwise nonnegative operator models and trace convexity (`app:nonnegative`)**: pointwise
   matrix nonnegativity (`modelF_isNonnegMat`), feature-kernel symmetry and positive
   semidefiniteness (`featureKer_symm_posSemidef`), disproof of the false norm-equality claim in
   `lem:representer_F` (`disproof_lem_representer_F_norm_eq`), repaired contraction lemma
   (`representer_F_lemma`), operator representer theorem (`prop_representer_F`), Gram evaluation
   and Hilbert--Schmidt trace norm (`representer_F_eval`, `lem_representer_F_norm`), and Kronecker
   trace convexity/strong convexity (`rem_tr_convex`).
-/

public noncomputable section

namespace Papers.arxiv_2606_12163

open Filter Metric Set
open scoped InnerProductSpace Matrix MatrixOrder Kronecker Topology

/-! ### Shared Private and Bridge Helpers -/

section Helpers

private lemma inner_toEuclideanCLM {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (v w : Fin p → ℝ) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 v), WithLp.toLp 2 w⟫_ℝ =
      w ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma toLp_eq_sum_basisFun {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    WithLp.toLp 2 c = ∑ i : κ, c i • EuclideanSpace.basisFun κ ℝ i := by
  let e := EuclideanSpace.basisFun κ ℝ
  calc
    WithLp.toLp 2 c = ∑ i : κ, ⟪e i, WithLp.toLp 2 c⟫_ℝ • e i := (e.sum_repr' _).symm
    _ = ∑ i : κ, c i • e i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real κ (WithLp.toLp 2 c) i]

private lemma norm_sq_clm_toLp_eq_dotProduct_featureGramMatrix {κ : Type*} [Fintype κ]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Φ : EuclideanSpace ℝ κ →L[ℝ] W) (c : κ → ℝ) :
    ‖Φ (WithLp.toLp 2 c)‖ ^ 2 = c ⬝ᵥ (ContinuousLinearMap.featureGramMatrix Φ *ᵥ c) := by
  let e := EuclideanSpace.basisFun κ ℝ
  have hΦ : Φ (WithLp.toLp 2 c) = ∑ i : κ, c i • Φ (e i) := by
    rw [toLp_eq_sum_basisFun, map_sum]
    simp only [map_smul, e]
  rw [← real_inner_self_eq_norm_sq, hΦ, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum,
    ContinuousLinearMap.featureGramMatrix_apply, e]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma gramG_eq_featureGramMatrix {N n p : ℕ} (𝒢 : Type*)
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    gramG 𝒢 x = ContinuousLinearMap.featureGramMatrix (kerFunBlockOp 𝒢 x) := by
  ext ia jb
  rw [gramG_apply, ContinuousLinearMap.featureGramMatrix_apply, kerFunBlockOp_basisFun,
    kerFunBlockOp_basisFun, RKHS.kerFun_inner, RKHS.kerFun_apply, real_inner_comm]

private lemma gramH_eq_featureGramMatrix {N n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    gramH ℋ x = ContinuousLinearMap.featureGramMatrix (derivBlockOp ℋ x) := by
  ext ia jb
  rw [gramH_apply, ContinuousLinearMap.featureGramMatrix_apply, derivBlockOp_basisFun,
    derivBlockOp_basisFun]

private lemma gramF_eq_featureGramMatrix {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    gramF φ x = ContinuousLinearMap.featureGramMatrix (phiBlockOp φ x) := by
  ext ia jb
  rw [gramF_apply, featureKer_apply, ContinuousLinearMap.featureGramMatrix_apply,
    phiBlockOp_basisFun, phiBlockOp_basisFun]

private lemma quad_combo_eq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x y : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (x ⬝ᵥ (A *ᵥ x)) + b * (y ⬝ᵥ (A *ᵥ y)) -
        (a • x + b • y) ⬝ᵥ (A *ᵥ (a • x + b • y)) =
      a * b * ((x - y) ⬝ᵥ (A *ᵥ (x - y))) := by
  have hxy : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]
  have ha : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (1 - a) := by ring
      _ = a * b := by rw [← hab]; ring
  have hb : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (1 - b) := by ring
      _ = a * b := by rw [← hab]; ring
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
    sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hxy]
  calc
    a * (x ⬝ᵥ (A *ᵥ x)) + b * (y ⬝ᵥ (A *ᵥ y)) -
        (a * (a * (x ⬝ᵥ (A *ᵥ x)) + b * (y ⬝ᵥ (A *ᵥ x))) +
          b * (a * (y ⬝ᵥ (A *ᵥ x)) + b * (y ⬝ᵥ (A *ᵥ y))))
      = (a - a ^ 2) * (x ⬝ᵥ (A *ᵥ x)) + (b - b ^ 2) * (y ⬝ᵥ (A *ᵥ y)) -
          2 * (a * b) * (y ⬝ᵥ (A *ᵥ x)) := by ring
    _ = a * b * (x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ x) - (y ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ y))) := by
        rw [ha, hb]; ring

private lemma kronecker_combo_eq {κ : Type*} [Fintype κ] {F : Matrix κ κ ℝ} (hF : F.IsSymm)
    {M₁ M₂ : Matrix κ κ ℝ} {a b : ℝ} (hab : a + b = 1) :
    a * (M₁.vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ M₁.vec)) + b * (M₂.vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ M₂.vec)) -
        ((a • M₁ + b • M₂).vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ (a • M₁ + b • M₂).vec)) =
      a * b * ((M₁ - M₂).vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ (M₁ - M₂).vec)) := by
  have hFij (i j : κ) : F i j = F j i := by
    conv_lhs => rw [← hF.eq]
    rfl
  have hFF_symm : (F ⊗ₖ F).IsSymm := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply]
    rw [hFij j₁ i₁, hFij j₂ i₂]
  rw [Matrix.vec_add, Matrix.vec_smul, Matrix.vec_smul, Matrix.vec_sub]
  exact quad_combo_eq hFF_symm M₁.vec M₂.vec hab

end Helpers

/-! ### 1. Reproducing Kernel Hilbert Spaces (`app:RKHS`) -/

section AppendixRKHS

/-- **Feature-map characterization (`prop:feature_map`)**: a matrix-valued map
`g : ℝ^n × ℝ^n → ℝ^{p×p}` is symmetric and positive semidefinite if and only if there exist a real
Hilbert space `W` and a feature map `φ : ℝ^n → (ℝ^p →L[ℝ] W)` such that
`g x y = clmToMat ((φ x).adjoint.comp (φ y))` for all `x, y`. -/
theorem prop_feature_map {n p : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    ((∀ x y, (g x y)ᵀ = g y x) ∧
      ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N → Fin p → ℝ),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (g (x i) (x j) *ᵥ v j)) ↔
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : CompleteSpace W)
        (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W),
        ∀ x y, g x y = clmToMat ((φ x).adjoint.comp (φ y)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let V := EuclideanSpace ℝ (Fin p)
  let K : Matrix E E (V →L[ℝ] V) := Matrix.of fun x y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x y)
  have hKxy (a b : E) : K a b = Matrix.toEuclideanCLM (𝕜 := ℝ) (g a b) := rfl
  have hHerm_iff : K.IsHermitian ↔ ∀ x y, (g x y)ᵀ = g y x := by
    constructor
    · intro hK x y
      have hmat := congrArg clmToMat (hK.apply y x)
      rw [ContinuousLinearMap.star_eq_adjoint, hKxy x y, hKxy y x,
        clmToMat_adjoint, clmToMat_toEuclideanCLM, clmToMat_toEuclideanCLM] at hmat
      exact hmat
    · intro hsym
      refine Matrix.ext fun x y ↦ ?_
      rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint, hKxy y x, hKxy x y,
        ← toEuclideanCLM_clmToMat (Matrix.toEuclideanCLM (𝕜 := ℝ) (g y x)).adjoint,
        clmToMat_adjoint, clmToMat_toEuclideanCLM, hsym y x]
  have hPSD_iff : K.PosSemidef ↔
      (∀ x y, (g x y)ᵀ = g y x) ∧
        ∀ (N : ℕ) (x : Fin N → E) (v : Fin N → Fin p → ℝ),
          0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (g (x i) (x j) *ᵥ v j) := by
    rw [RKHS.posSemidef_iff_re_sum_kernel', hHerm_iff]
    refine and_congr_right fun _ ↦ ⟨fun hvv N x v ↦ ?_, fun hfin vv ↦ ?_⟩
    · let vv : E →₀ V := ∑ i : Fin N, Finsupp.single (x i) (WithLp.toLp 2 (v i))
      have hadd_left (f : E → V → ℝ) (hf0 : ∀ a, f a 0 = 0)
          (hfadd : ∀ a u₁ u₂, f a (u₁ + u₂) = f a u₁ + f a u₂) :
          ∀ (s : Finset (Fin N)) (u : Fin N → V),
            (∑ i ∈ s, Finsupp.single (x i) (u i)).sum f = ∑ i ∈ s, f (x i) (u i) := by
        intro s u
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finsupp.sum_add_index' hf0 hfadd, Finset.sum_insert hi, ih,
            Finsupp.sum_single_index (hf0 _)]
      have h1 : (vv.sum fun a w ↦ vv.sum fun b w' ↦ ⟪K b a w, w'⟫_ℝ) =
          ∑ j : Fin N, vv.sum fun b w' ↦ ⟪K b (x j) (WithLp.toLp 2 (v j)), w'⟫_ℝ := by
        dsimp only [vv]
        refine hadd_left _ (fun _ ↦ by simp [Finsupp.sum]) (fun _ _ _ ↦ ?_) _ _
        simp only [map_add, inner_add_left]
        exact Finsupp.sum_add
      have h2 (j : Fin N) : (vv.sum fun b w' ↦ ⟪K b (x j) (WithLp.toLp 2 (v j)), w'⟫_ℝ) =
          ∑ i : Fin N, ⟪K (x i) (x j) (WithLp.toLp 2 (v j)), WithLp.toLp 2 (v i)⟫_ℝ := by
        dsimp only [vv]
        exact hadd_left _ (fun _ ↦ inner_zero_right _) (fun _ _ _ ↦ inner_add_right _ _ _) _ _
      have hsum : (vv.sum fun a w ↦ vv.sum fun b w' ↦ ⟪K b a w, w'⟫_ℝ) =
          ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (g (x i) (x j) *ᵥ v j) := by
        rw [h1]
        simp_rw [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hKxy, inner_toEuclideanCLM]
      simpa only [RCLike.re_to_real, hsum] using hvv vv
    · let N : ℕ := vv.support.card
      let e : Fin N ≃ vv.support := (Fintype.equivFinOfCardEq (by simp [N])).symm
      let x : Fin N → E := fun i ↦ (e i).1
      let v : Fin N → Fin p → ℝ := fun i ↦ (vv (x i)).ofLp
      have hsum : (vv.sum fun a w ↦ vv.sum fun b w' ↦ ⟪K b a w, w'⟫_ℝ) =
          ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (g (x i) (x j) *ᵥ v j) := by
        simp only [Finsupp.sum]
        rw [← Finset.sum_coe_sort vv.support,
          ← Fintype.sum_equiv e _ (fun a : vv.support ↦
            ∑ b ∈ vv.support, ⟪K b a.1 (vv a.1), vv b⟫_ℝ) (fun _ ↦ rfl)]
        have hinner (j : Fin N) :
            (∑ b ∈ vv.support, ⟪K b (x j) (vv (x j)), vv b⟫_ℝ) =
              ∑ i : Fin N, v i ⬝ᵥ (g (x i) (x j) *ᵥ v j) := by
          rw [← Finset.sum_coe_sort vv.support,
            ← Fintype.sum_equiv e _ (fun b : vv.support ↦
              ⟪K b.1 (x j) (vv (x j)), vv b.1⟫_ℝ) (fun _ ↦ rfl)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hKxy]
          exact inner_toEuclideanCLM (g (x i) (x j)) (v j) (v i)
        exact (Finset.sum_congr rfl fun j _ ↦ hinner j).trans Finset.sum_comm
      simpa only [RCLike.re_to_real, hsum] using hfin N x v
  rw [← hPSD_iff, RKHS.posSemidef_matrixKernel_iff_exists_feature (K := K)]
  constructor
  · rintro ⟨W, hW1, hW2, hW3, φ, hφ⟩
    refine ⟨W, hW1, hW2, hW3, φ, fun x y ↦ ?_⟩
    have hmat := congrArg clmToMat (hφ x y)
    rw [hKxy, clmToMat_toEuclideanCLM] at hmat
    exact hmat
  · rintro ⟨W, hW1, hW2, hW3, φ, hφ⟩
    refine ⟨W, hW1, hW2, hW3, φ, fun x y ↦ ?_⟩
    have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)) (hφ x y)
    rw [toEuclideanCLM_clmToMat] at h
    exact h

/-- Equivalence between symmetry/positive semidefiniteness of `g` and positive semidefiniteness of
all finite block Gram matrices `(g (x i) (x j))_{i,j}`. -/
theorem symm_posSemidef_iff_gram_posSemidef {n p : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin p) (Fin p) ℝ) :
    ((∀ x y, (g x y)ᵀ = g y x) ∧
      ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N → Fin p → ℝ),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (g (x i) (x j) *ᵥ v j)) ↔
      ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n)),
        (Matrix.of fun ia jb : Fin N × Fin p ↦ g (x ia.1) (x jb.1) ia.2 jb.2).PosSemidef := by
  constructor
  · rintro ⟨hsym, hpsd⟩ N x
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      conv_lhs => rw [← hsym (x i) (x j)]
      rfl
    · have hsum : star z ⬝ᵥ
          ((Matrix.of fun ia jb : Fin N × Fin p ↦ g (x ia.1) (x jb.1) ia.2 jb.2) *ᵥ z) =
          ∑ i : Fin N, ∑ j : Fin N,
            (fun a ↦ z (i, a)) ⬝ᵥ (g (x i) (x j) *ᵥ fun b ↦ z (j, b)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hsum]
      exact hpsd N x (fun i a ↦ z (i, a))
  · intro hG
    refine ⟨fun x y ↦ ?_, fun N x v ↦ ?_⟩
    · let xs : Fin 2 → EuclideanSpace ℝ (Fin n) := ![x, y]
      have hH := (hG 2 xs).isHermitian
      ext a b
      have hab := congrFun (congrFun hH (0, b)) (1, a)
      simp only [xs, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hab
      exact hab.symm
    · let z : Fin N × Fin p → ℝ := fun ia ↦ v ia.1 ia.2
      have hz := (hG N x).dotProduct_mulVec_nonneg z
      simp only [star_trivial] at hz
      have hsum : z ⬝ᵥ
          ((Matrix.of fun ia jb : Fin N × Fin p ↦ g (x ia.1) (x jb.1) ia.2 jb.2) *ᵥ z) =
          ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (g (x i) (x j) *ᵥ v j) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, z,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      simpa only [hsum] using hz

/-- **Finite-sample projection lemma (`lem:representer_G`)**: any `G : 𝒢` has a finite kernel
combination `Gbar = ∑ i, RKHS.kerFun 𝒢 (x i) (v i)` matching `G` at all sample points `x i` with
`‖Gbar‖ ≤ ‖G‖`. -/
theorem lem_representer_G {N n p : ℕ} {𝒢 : Type*}
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (G : 𝒢) :
    ∃ v : Fin N → EuclideanSpace ℝ (Fin p),
      let Gbar : 𝒢 := ∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (v i)
      (∀ i : Fin N, Gbar (x i) = G (x i)) ∧ ‖Gbar‖ ≤ ‖G‖ := by
  let Gbar : 𝒢 := RKHS.vecSampleProj 𝒢 x G
  obtain ⟨v, hv⟩ := RKHS.mem_vecSampleSubspace_iff.mp (RKHS.vecSampleProj_mem x G)
  refine ⟨v, fun i ↦ ?_, ?_⟩
  · rw [← hv]; exact RKHS.vecSampleProj_apply x G i
  · rw [← hv]; exact RKHS.norm_vecSampleProj_le x G

private lemma prop_representer_G_aux {N n p : ℕ} {𝒢 : Type*}
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin p)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_mono : MonotoneOn r (Set.Ici 0))
    (hr_tendsto : Tendsto r atTop atTop) :
    ∃ Gbar ∈ {G : 𝒢 | ∃ v : Fin N → EuclideanSpace ℝ (Fin p),
        G = ∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (v i)},
      IsMinOn (fun G : 𝒢 ↦ L (fun i ↦ G (x i)) + r ‖G‖) Set.univ Gbar := by
  obtain ⟨G₀, hmem, hmin⟩ :=
    RKHS.exists_isMinOn_vecSampleSubspace 𝒢 x hL_cont hL_bdd hr_cont hr_mono hr_tendsto
  exact ⟨G₀, RKHS.mem_vecSampleSubspace_iff.mp hmem, hmin⟩

/-- **Vector-valued RKHS representer theorem (`prop:representer`)**: for `α > 0` and a continuous
bounded-below loss `L`, the `‖G‖`-regularized problem attains a global minimizer in the span of
sample kernel sections. -/
theorem prop_representer_G {N n p : ℕ} {𝒢 : Type*}
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin p)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {α : ℝ} (hα : 0 < α) :
    ∃ Gbar ∈ {G : 𝒢 | ∃ v : Fin N → EuclideanSpace ℝ (Fin p),
        G = ∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (v i)},
      IsMinOn (fun G : 𝒢 ↦ L (fun i ↦ G (x i)) + α * ‖G‖) Set.univ Gbar :=
  prop_representer_G_aux x hL_cont hL_bdd (continuous_const.mul continuous_id)
    (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hα.le) (tendsto_id.const_mul_atTop hα)

/-- Squared-norm variant of `prop_representer_G` for `L (fun i ↦ G (x i)) + α * ‖G‖ ^ 2`. -/
theorem prop_representer_G_sq {N n p : ℕ} {𝒢 : Type*}
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin p)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {α : ℝ} (hα : 0 < α) :
    ∃ Gbar ∈ {G : 𝒢 | ∃ v : Fin N → EuclideanSpace ℝ (Fin p),
        G = ∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (v i)},
      IsMinOn (fun G : 𝒢 ↦ L (fun i ↦ G (x i)) + α * ‖G‖ ^ 2) Set.univ Gbar :=
  prop_representer_G_aux x hL_cont hL_bdd (continuous_const.mul (continuous_id.pow 2))
    (fun _ ha _ _ hab ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Set.mem_Ici.mp ha) hab 2)
      hα.le)
    ((tendsto_pow_atTop (by norm_num)).const_mul_atTop hα)

/-- Expressing `kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)` as a sum over sample indices `i : Fin N`. -/
theorem kerFunBlockOp_eq_sum_kerFun {N n p : ℕ} (𝒢 : Type*)
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N × Fin p → ℝ) :
    kerFunBlockOp 𝒢 x (WithLp.toLp 2 v) =
      ∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (WithLp.toLp 2 fun a ↦ v (i, a)) := by
  rw [kerFunBlockOp_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toLp_eq_sum_basisFun (fun a ↦ v (i, a)), map_sum]
  simp only [map_smul]

/-- Equivalence between block-operator representation and sample-indexed kernel sums for `𝒢`. -/
theorem exists_sum_kerFun_iff_exists_kerFunBlockOp {N n p : ℕ} (𝒢 : Type*)
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (G : 𝒢) :
    (∃ v : Fin N → EuclideanSpace ℝ (Fin p), G = ∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (v i)) ↔
      ∃ v : Fin N × Fin p → ℝ, G = kerFunBlockOp 𝒢 x (WithLp.toLp 2 v) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun ia ↦ (v ia.1).ofLp ia.2, ?_⟩
    rw [kerFunBlockOp_eq_sum_kerFun]
  · rintro ⟨v, rfl⟩
    exact ⟨fun i ↦ WithLp.toLp 2 fun a ↦ v (i, a), kerFunBlockOp_eq_sum_kerFun 𝒢 x v⟩

/-- Sample evaluation formula for finite kernel combinations via block rows of `gramG`. -/
theorem representer_G_eval {N n p : ℕ} {𝒢 : Type*}
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N × Fin p → ℝ) (i : Fin N) :
    (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v) (x i)).ofLp = blockRow (gramG 𝒢 x) i *ᵥ v := by
  ext a
  rw [← EuclideanSpace.inner_basisFun_real (Fin p) _ a, ← RKHS.eval_apply, kerFunBlockOp_apply,
    map_sum]
  simp only [map_smul, RKHS.eval_apply, sum_inner, inner_smul_left, starRingEnd_apply,
    star_trivial, RKHS.kerFun_apply, Matrix.mulVec, dotProduct, blockRow_apply, gramG_apply]
  refine Finset.sum_congr rfl fun jb _ ↦ ?_
  change v jb * ⟪RKHS.kernel 𝒢 (x i) (x jb.1) (EuclideanSpace.basisFun (Fin p) ℝ jb.2),
    EuclideanSpace.basisFun (Fin p) ℝ a⟫_ℝ = _
  rw [mul_comm]

/-- Quadratic Gram norm formula `‖G‖^2 = vᵀ G v` for `G = kerFunBlockOp 𝒢 x (toLp 2 v)`. -/
theorem representer_G_norm_sq {N n p : ℕ} {𝒢 : Type*}
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N × Fin p → ℝ) :
    ‖kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)‖ ^ 2 = v ⬝ᵥ (gramG 𝒢 x *ᵥ v) := by
  rw [gramG_eq_featureGramMatrix]
  exact norm_sq_clm_toLp_eq_dotProduct_featureGramMatrix (kerFunBlockOp 𝒢 x) v

/-- Finite-dimensional reduction equivalence for squared-norm RKHS regularization. -/
theorem fin_representer_G_iff {N n p : ℕ} {𝒢 : Type*}
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢] [CompleteSpace 𝒢]
    [RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))]
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin p)) → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (v : Fin N × Fin p → ℝ) :
    IsMinOn (fun G : 𝒢 ↦ L (fun i ↦ G (x i)) + α * ‖G‖ ^ 2) Set.univ
        (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v)) ↔
      IsMinOn
        (fun v' : Fin N × Fin p → ℝ ↦
          L (fun i ↦ WithLp.toLp 2 (blockRow (gramG 𝒢 x) i *ᵥ v')) +
            α * (v' ⬝ᵥ (gramG 𝒢 x *ᵥ v')))
        Set.univ v := by
  have hval (v' : Fin N × Fin p → ℝ) :
      L (fun i ↦ kerFunBlockOp 𝒢 x (WithLp.toLp 2 v') (x i)) +
          α * ‖kerFunBlockOp 𝒢 x (WithLp.toLp 2 v')‖ ^ 2 =
        L (fun i ↦ WithLp.toLp 2 (blockRow (gramG 𝒢 x) i *ᵥ v')) +
          α * (v' ⬝ᵥ (gramG 𝒢 x *ᵥ v')) := by
    have heval : (fun i ↦ kerFunBlockOp 𝒢 x (WithLp.toLp 2 v') (x i)) =
        fun i ↦ WithLp.toLp 2 (blockRow (gramG 𝒢 x) i *ᵥ v') := by
      ext i a; exact congrFun (representer_G_eval x v' i) a
    rw [heval, representer_G_norm_sq]
  constructor
  · intro hmin v' _
    have h0 := hmin (Set.mem_univ (kerFunBlockOp 𝒢 x (WithLp.toLp 2 v')))
    change _ ≤ _ at h0 ⊢
    linarith [hval v, hval v']
  · intro hmin G _
    obtain ⟨w, hw_eq, hw_norm⟩ := lem_representer_G x G
    obtain ⟨v', hv'⟩ := (exists_sum_kerFun_iff_exists_kerFunBlockOp 𝒢 x
      (∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (w i))).mp ⟨w, rfl⟩
    have hmatch : (fun i ↦ kerFunBlockOp 𝒢 x (WithLp.toLp 2 v') (x i)) = fun i ↦ G (x i) := by
      funext i; rw [← hv']; exact hw_eq i
    have hnorm_sq : ‖kerFunBlockOp 𝒢 x (WithLp.toLp 2 v')‖ ^ 2 ≤ ‖G‖ ^ 2 := by
      rw [← hv']
      nlinarith [norm_nonneg (∑ i : Fin N, RKHS.kerFun 𝒢 (x i) (w i)), norm_nonneg G]
    have hstep : L (fun i ↦ kerFunBlockOp 𝒢 x (WithLp.toLp 2 v') (x i)) +
        α * ‖kerFunBlockOp 𝒢 x (WithLp.toLp 2 v')‖ ^ 2 ≤
        L (fun i ↦ G (x i)) + α * ‖G‖ ^ 2 := by
      rw [hmatch]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_sq hα)
    have hmin' := hmin (Set.mem_univ v')
    change _ ≤ _ at hmin' ⊢
    linarith [hval v, hval v']

end AppendixRKHS

/-! ### 2. Partial Derivatives in Reproducing Kernel Hilbert Spaces (`app:derivative`) -/

section AppendixDerivative

/-- Every function in a `C²` real scalar RKHS is differentiable everywhere. -/
theorem differentiable_rkhs {n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (H : ℋ) :
    Differentiable ℝ (⇑H) :=
  (RKHS.contDiff_one_rkhs hk H).differentiable one_ne_zero

/-- The `i`-th partial derivative `(gradient (⇑H) y).ofLp i` equals the directional Fréchet
derivative along `EuclideanSpace.basisFun (Fin n) ℝ i`. -/
theorem gradient_rkhs_eq_fderiv {n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (H : ℋ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gradient (⇑H) y).ofLp i =
      fderiv ℝ (⇑H) y (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [← EuclideanSpace.inner_basisFun_real (Fin n) (gradient (⇑H) y) i]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (⇑H) y))
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
    fderiv ℝ (⇑H) y (EuclideanSpace.basisFun (Fin n) ℝ i)
  rw [toDual_gradient]

/-- **Partial derivative reproducing formula**: `(gradient (⇑H) y).ofLp i` equals the inner
product `⟪H, RKHS.dirDerivKer ℋ y (e i)⟫_ℝ`. -/
theorem gradient_rkhs_apply {n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (H : ℋ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gradient (⇑H) y).ofLp i =
      ⟪H, RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ := by
  rw [gradient_rkhs_eq_fderiv, RKHS.fderiv_rkhs_apply hk]

/-- **Partial derivative reproducing property (`prop:partial_reproducing`)**: for a `C²` scalar
RKHS kernel, the partial derivative kernel sections evaluate to the partial derivatives of the
kernel and reproduce the partial derivatives of every `H : ℋ`. -/
theorem prop_partial_reproducing {n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1)) :
    (∀ x y : EuclideanSpace ℝ (Fin n), ∀ i : Fin n,
      RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ i) x =
        fderiv ℝ (fun z ↦ RKHS.kernel ℋ x z 1) y
          (EuclideanSpace.basisFun (Fin n) ℝ i)) ∧
    (∀ (H : ℋ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      (gradient (⇑H) y).ofLp i =
        ⟪H, RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ) :=
  ⟨fun x y i ↦ RKHS.dirDerivKer_apply ℋ hk y (EuclideanSpace.basisFun (Fin n) ℝ i) x,
    fun H y i ↦ gradient_rkhs_apply hk H y i⟩

/-- Expressing `derivBlockOp ℋ x (WithLp.toLp 2 c)` as a sum over sample indices `i : Fin N`. -/
theorem derivBlockOp_eq_sum_dirDerivKer {N n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (c : Fin N × Fin n → ℝ) :
    derivBlockOp ℋ x (WithLp.toLp 2 c) =
      ∑ i : Fin N, RKHS.dirDerivKer ℋ (x i) (WithLp.toLp 2 fun a ↦ c (i, a)) := by
  rw [derivBlockOp_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RKHS.dirDerivKerCLM_apply ℋ hk, toLp_eq_sum_basisFun (fun a ↦ c (i, a)), map_sum]
  simp only [map_smul, RKHS.dirDerivKerCLM_apply]

/-- Membership characterization of `RKHS.derivSampleSubspace` in terms of `derivBlockOp`. -/
theorem mem_derivSampleSubspace_iff_exists_derivBlockOp {N n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (H : ℋ) :
    H ∈ RKHS.derivSampleSubspace ℋ hk x ↔
      ∃ c : Fin N × Fin n → ℝ, H = derivBlockOp ℋ x (WithLp.toLp 2 c) := by
  rw [RKHS.mem_derivSampleSubspace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun ia ↦ (c ia.1).ofLp ia.2, ?_⟩
    rw [derivBlockOp_eq_sum_dirDerivKer ℋ hk]
  · rintro ⟨c, rfl⟩
    exact ⟨fun i ↦ WithLp.toLp 2 fun a ↦ c (i, a), derivBlockOp_eq_sum_dirDerivKer ℋ hk x c⟩

/-- **Derivative finite-sample projection lemma (`lem:representer_H`)**: every `H : ℋ` admits
`Hbar = derivBlockOp ℋ x (toLp 2 c)` matching `gradient (⇑H)` at all `x i` with `‖Hbar‖ ≤ ‖H‖`. -/
theorem lem_representer_H {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (H : ℋ) :
    ∃ c : Fin N × Fin n → ℝ,
      let Hbar : ℋ := derivBlockOp ℋ x (WithLp.toLp 2 c)
      (∀ i : Fin N, gradient (⇑Hbar) (x i) = gradient (⇑H) (x i)) ∧ ‖Hbar‖ ≤ ‖H‖ := by
  let Hbar : ℋ := RKHS.derivSampleProj ℋ hk x H
  obtain ⟨c, hc⟩ :=
    (mem_derivSampleSubspace_iff_exists_derivBlockOp ℋ hk x Hbar).mp
      (RKHS.derivSampleProj_mem hk x H)
  refine ⟨c, fun i ↦ ?_, ?_⟩
  · rw [← hc]
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (⇑Hbar) (x i)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ (⇑H) (x i))
    rw [RKHS.fderiv_derivSampleProj hk x H i]
  · rw [← hc]; exact RKHS.norm_derivSampleProj_le hk x H

private lemma prop_representer_H_aux {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {r : ℝ → ℝ} (hr_cont : Continuous r) (hr_mono : MonotoneOn r (Set.Ici 0))
    (hr_tendsto : Tendsto r atTop atTop) :
    ∃ Hbar ∈ {H : ℋ | ∃ c : Fin N × Fin n → ℝ, H = derivBlockOp ℋ x (WithLp.toLp 2 c)},
      IsMinOn (fun H : ℋ ↦ L (fun i ↦ gradient (⇑H) (x i)) + r ‖H‖) Set.univ Hbar := by
  let E := EuclideanSpace ℝ (Fin n)
  let L' : (Fin N → (E →L[ℝ] ℝ)) → ℝ :=
    fun d ↦ L (fun i ↦ (InnerProductSpace.toDual ℝ E).symm (d i))
  have hL'_cont : Continuous L' :=
    hL_cont.comp (continuous_pi fun i ↦
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (continuous_apply i))
  have hL'_bdd : BddBelow (Set.range L') := by
    obtain ⟨m, hm⟩ := hL_bdd
    refine ⟨m, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact hm (Set.mem_range_self _)
  obtain ⟨H₀, hmem, hmin⟩ :=
    RKHS.exists_isMinOn_derivSampleSubspace ℋ hk x hL'_cont hL'_bdd hr_cont hr_mono hr_tendsto
  exact ⟨H₀, (mem_derivSampleSubspace_iff_exists_derivBlockOp ℋ hk x H₀).mp hmem, hmin⟩

/-- **Derivative RKHS representer theorem (`prop:representer_H`)**: for `β > 0` and a continuous
bounded-below loss `L`, `H ↦ L (fun i ↦ gradient (⇑H) (x i)) + β * ‖H‖` attains a global minimum
in the span of `derivBlockOp ℋ x`. -/
theorem prop_representer_H {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {β : ℝ} (hβ : 0 < β) :
    ∃ Hbar ∈ {H : ℋ | ∃ c : Fin N × Fin n → ℝ, H = derivBlockOp ℋ x (WithLp.toLp 2 c)},
      IsMinOn (fun H : ℋ ↦ L (fun i ↦ gradient (⇑H) (x i)) + β * ‖H‖) Set.univ Hbar :=
  prop_representer_H_aux hk x hL_cont hL_bdd (continuous_const.mul continuous_id)
    (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hβ.le) (tendsto_id.const_mul_atTop hβ)

/-- Squared-norm variant of `prop_representer_H` for
`L (fun i ↦ gradient (⇑H) (x i)) + β * ‖H‖ ^ 2`. -/
theorem prop_representer_H_sq {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {β : ℝ} (hβ : 0 < β) :
    ∃ Hbar ∈ {H : ℋ | ∃ c : Fin N × Fin n → ℝ, H = derivBlockOp ℋ x (WithLp.toLp 2 c)},
      IsMinOn (fun H : ℋ ↦ L (fun i ↦ gradient (⇑H) (x i)) + β * ‖H‖ ^ 2) Set.univ Hbar :=
  prop_representer_H_aux hk x hL_cont hL_bdd (continuous_const.mul (continuous_id.pow 2))
    (fun _ ha _ _ hab ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Set.mem_Ici.mp ha) hab 2)
      hβ.le)
    ((tendsto_pow_atTop (by norm_num)).const_mul_atTop hβ)

/-- Matrix representation of the mixed derivative kernel `(dirDerivKerCLM x)† (dirDerivKerCLM y)`.
-/
def derivKerMat {n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  clmToMat ((RKHS.dirDerivKerCLM ℋ hk x).adjoint.comp (RKHS.dirDerivKerCLM ℋ hk y))

/-- Definitional characterization of `derivKerMat`. -/
theorem derivKerMat_def {n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x y : EuclideanSpace ℝ (Fin n)) :
    derivKerMat ℋ hk x y =
      clmToMat ((RKHS.dirDerivKerCLM ℋ hk x).adjoint.comp (RKHS.dirDerivKerCLM ℋ hk y)) := by
  rfl

/-- Inner-product entry formula for `derivKerMat`. -/
@[simp]
theorem derivKerMat_apply {n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x y : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    derivKerMat ℋ hk x y a b =
      ⟪RKHS.dirDerivKer ℋ x (EuclideanSpace.basisFun (Fin n) ℝ a),
        RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ b)⟫_ℝ := by
  rw [derivKerMat_def, clmToMat_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, RKHS.dirDerivKerCLM_apply, RKHS.dirDerivKerCLM_apply,
    real_inner_comm]

/-- Mixed second-derivative entry formula for `derivKerMat`. -/
theorem derivKerMat_eq_mixed_fderiv {n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x y : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    derivKerMat ℋ hk x y a b =
      fderiv ℝ (fun x' ↦
          fderiv ℝ (fun y' ↦ RKHS.kernel ℋ x' y' 1) y (EuclideanSpace.basisFun (Fin n) ℝ b))
        x (EuclideanSpace.basisFun (Fin n) ℝ a) := by
  rw [derivKerMat_apply, real_inner_comm, RKHS.inner_dirDerivKer ℋ hk]

/-- Symmetry of `derivKerMat` under swapping arguments and transposing. -/
theorem derivKerMat_symm {n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x y : EuclideanSpace ℝ (Fin n)) :
    (derivKerMat ℋ hk x y)ᵀ = derivKerMat ℋ hk y x := by
  ext a b
  rw [Matrix.transpose_apply, derivKerMat_apply, derivKerMat_apply, real_inner_comm]

/-- **Partial-derivative Gram kernel (`prop:partial_Gram`)**: `derivKerMat ℋ hk` is symmetric and
positive semidefinite in the sense of `prop_feature_map`. -/
theorem prop_partial_Gram {n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1)) :
    (∀ x y, (derivKerMat ℋ hk x y)ᵀ = derivKerMat ℋ hk y x) ∧
      ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N → Fin n → ℝ),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (derivKerMat ℋ hk (x i) (x j) *ᵥ v j) := by
  refine ⟨derivKerMat_symm ℋ hk, fun N x v ↦ ?_⟩
  let S : ℋ := ∑ i : Fin N, RKHS.dirDerivKerCLM ℋ hk (x i) (WithLp.toLp 2 (v i))
  have hsum : ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (derivKerMat ℋ hk (x i) (x j) *ᵥ v j) =
      ‖S‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [S, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toLp_eq_sum_basisFun (v i), toLp_eq_sum_basisFun (v j), map_sum, map_sum]
    simp only [map_smul, RKHS.dirDerivKerCLM_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, dotProduct, Matrix.mulVec,
      Finset.mul_sum, derivKerMat_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [real_inner_comm]
    ring
  rw [hsum]
  exact sq_nonneg _

/-- Entrywise identification of `gramH ℋ x` with the blocks of `derivKerMat ℋ hk`. -/
theorem gramH_eq_derivKerMat {N n : ℕ} (ℋ : Type*)
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin N) (a b : Fin n) :
    gramH ℋ x (i, a) (j, b) = derivKerMat ℋ hk (x i) (x j) a b := by
  rw [gramH_apply, derivKerMat_apply]

/-- Sample gradient evaluation formula `∂H(x_i) = H_i c` for `H = derivBlockOp ℋ x (toLp 2 c)`.
-/
theorem representer_H_eval {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (c : Fin N × Fin n → ℝ) (i : Fin N) :
    (gradient (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c))) (x i)).ofLp =
      blockRow (gramH ℋ x) i *ᵥ c := by
  ext a
  rw [gradient_rkhs_apply hk, derivBlockOp_apply]
  simp only [sum_inner, inner_smul_left, starRingEnd_apply, star_trivial, Matrix.mulVec,
    dotProduct, blockRow_apply, gramH_apply]
  refine Finset.sum_congr rfl fun jb _ ↦ ?_
  change c jb * ⟪RKHS.dirDerivKer ℋ (x jb.1) (EuclideanSpace.basisFun (Fin n) ℝ jb.2),
    RKHS.dirDerivKer ℋ (x i) (EuclideanSpace.basisFun (Fin n) ℝ a)⟫_ℝ = _
  rw [real_inner_comm, mul_comm]

/-- Quadratic Gram norm identity (`lem:representer_H_norm`) for `H = derivBlockOp ℋ x (toLp 2 c)`.
-/
theorem lem_representer_H_norm {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (c : Fin N × Fin n → ℝ) :
    ‖derivBlockOp ℋ x (WithLp.toLp 2 c)‖ ^ 2 = c ⬝ᵥ (gramH ℋ x *ᵥ c) := by
  rw [gramH_eq_featureGramMatrix]
  exact norm_sq_clm_toLp_eq_dotProduct_featureGramMatrix (derivBlockOp ℋ x) c

/-- Finite-dimensional reduction equivalence for squared-norm derivative regularization. -/
theorem fin_representer_H_iff {N n : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ}
    {β : ℝ} (hβ : 0 ≤ β) (c : Fin N × Fin n → ℝ) :
    IsMinOn (fun H : ℋ ↦ L (fun i ↦ gradient (⇑H) (x i)) + β * ‖H‖ ^ 2) Set.univ
        (derivBlockOp ℋ x (WithLp.toLp 2 c)) ↔
      IsMinOn
        (fun c' : Fin N × Fin n → ℝ ↦
          L (fun i ↦ WithLp.toLp 2 (blockRow (gramH ℋ x) i *ᵥ c')) +
            β * (c' ⬝ᵥ (gramH ℋ x *ᵥ c')))
        Set.univ c := by
  have hval (c' : Fin N × Fin n → ℝ) :
      L (fun i ↦ gradient (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c'))) (x i)) +
          β * ‖derivBlockOp ℋ x (WithLp.toLp 2 c')‖ ^ 2 =
        L (fun i ↦ WithLp.toLp 2 (blockRow (gramH ℋ x) i *ᵥ c')) +
          β * (c' ⬝ᵥ (gramH ℋ x *ᵥ c')) := by
    have heval : (fun i ↦ gradient (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c'))) (x i)) =
        fun i ↦ WithLp.toLp 2 (blockRow (gramH ℋ x) i *ᵥ c') := by
      ext i a; exact congrFun (representer_H_eval hk x c' i) a
    rw [heval, lem_representer_H_norm]
  constructor
  · intro hmin c' _
    have h0 := hmin (Set.mem_univ (derivBlockOp ℋ x (WithLp.toLp 2 c')))
    change _ ≤ _ at h0 ⊢
    linarith [hval c, hval c']
  · intro hmin H _
    obtain ⟨c', hc'_eq, hc'_norm⟩ := lem_representer_H hk x H
    have hmatch :
        (fun i ↦ gradient (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c'))) (x i)) =
          fun i ↦ gradient (⇑H) (x i) := funext hc'_eq
    have hnorm_sq : ‖derivBlockOp ℋ x (WithLp.toLp 2 c')‖ ^ 2 ≤ ‖H‖ ^ 2 := by
      nlinarith [norm_nonneg (derivBlockOp ℋ x (WithLp.toLp 2 c')), norm_nonneg H]
    have hstep :
        L (fun i ↦ gradient (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c'))) (x i)) +
            β * ‖derivBlockOp ℋ x (WithLp.toLp 2 c')‖ ^ 2 ≤
          L (fun i ↦ gradient (⇑H) (x i)) + β * ‖H‖ ^ 2 := by
      rw [hmatch]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_sq hβ)
    have hmin' := hmin (Set.mem_univ c')
    change _ ≤ _ at hmin' ⊢
    linarith [hval c, hval c']

end AppendixDerivative

/-! ### 3. Pointwise Nonnegative Maps and Hilbert--Schmidt Representers (`app:nonnegative`) -/

section AppendixNonnegative

/-- Quadratic-form identity `v ⬝ᵥ (modelF φ Q x *ᵥ v) = ⟪Q (φ x (toLp 2 v)), φ x (toLp 2 v)⟫_ℝ`.
-/
theorem modelF_dotProduct_mulVec {n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (Q : W →L[ℝ] W) (x : EuclideanSpace ℝ (Fin n)) (v : Fin p → ℝ) :
    v ⬝ᵥ (modelF φ Q x *ᵥ v) =
      ⟪Q (φ x (WithLp.toLp 2 v)), φ x (WithLp.toLp 2 v)⟫_ℝ := by
  let vLp : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  calc
    v ⬝ᵥ (modelF φ Q x *ᵥ v) = vLp.ofLp ⬝ᵥ (modelF φ Q x *ᵥ vLp.ofLp) := rfl
    _ = ⟪((φ x).adjoint.comp (Q.comp (φ x))) vLp, vLp⟫_ℝ := by
      rw [modelF_def, clmToMat_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    _ = ⟪Q (φ x vLp), φ x vLp⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]

/-- Operator-matrix roundtrip `Matrix.toEuclideanCLM (modelF φ Q x) = (φ x)† ∘ Q ∘ φ x`. -/
theorem toEuclideanCLM_modelF {n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (Q : W →L[ℝ] W) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (modelF φ Q x) = (φ x).adjoint.comp (Q.comp (φ x)) := by
  rw [modelF_def, toEuclideanCLM_clmToMat]

/-- If `Q` is a nonnegative Hilbert-space operator, then `modelF φ Q` is pointwise nonnegative. -/
theorem modelF_isNonnegMat {n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    {Q : W →L[ℝ] W} (hQ : Q.IsNonnegOp) (x : EuclideanSpace ℝ (Fin n)) :
    IsNonnegMat (modelF φ Q x) := by
  rw [isNonnegMat_iff]
  intro v
  rw [modelF_dotProduct_mulVec]
  exact (ContinuousLinearMap.isNonnegOp_iff Q).mp hQ _

/-- The feature kernel `featureKer φ` is symmetric and positive semidefinite. -/
theorem featureKer_symm_posSemidef {n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W) :
    (∀ x y, (featureKer φ x y)ᵀ = featureKer φ y x) ∧
      ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n)) (v : Fin N → Fin p → ℝ),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (featureKer φ (x i) (x j) *ᵥ v j) := by
  refine ⟨fun x y ↦ ?_, fun N x v ↦ ?_⟩
  · ext a b
    rw [Matrix.transpose_apply, featureKer_apply, featureKer_apply, real_inner_comm]
  · let S : W := ∑ i : Fin N, φ (x i) (WithLp.toLp 2 (v i))
    have hsum : ∑ i : Fin N, ∑ j : Fin N, v i ⬝ᵥ (featureKer φ (x i) (x j) *ᵥ v j) =
        ‖S‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [S, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [toLp_eq_sum_basisFun (v i), toLp_eq_sum_basisFun (v j), map_sum, map_sum]
      simp only [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum,
        featureKer_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_comm]
      ring
    rw [hsum]
    exact sq_nonneg _

/-- Concrete counterexample witnessing that `lem:representer_F`'s claimed Hilbert--Schmidt norm
equality fails even for nonnegative finite-dimensional operators. -/
theorem exists_counterexample_lem_representer_F_norm_eq :
    ∃ (n p N : ℕ) (_ : NeZero n) (_ : NeZero p) (_ : NeZero N) (W : Type)
      (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : CompleteSpace W)
      (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
      (x : Fin N → EuclideanSpace ℝ (Fin n)) (Q : W →L[ℝ] W),
      Q.IsHilbertSchmidt ∧ Q.IsNonnegOp ∧
        ∀ M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ,
          let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
            (phiBlockOp φ x).adjoint
          (∀ i, modelF φ Qbar (x i) = modelF φ Q (x i)) →
            Qbar.hilbertSchmidtNorm ≠ Q.hilbertSchmidtNorm := by
  let W := EuclideanSpace ℝ (Fin 2)
  let e₀ : W := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : W := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let e10 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] W :=
    fun _ ↦ ContinuousLinearMap.smulRight (innerSL ℝ e10) e₀
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Q : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
  have hQ_hs : Q.IsHilbertSchmidt :=
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional Q
  have hQ_nn : Q.IsNonnegOp :=
    (ContinuousLinearMap.isNonnegOp_iff Q).mpr fun _ ↦ real_inner_self_nonneg
  have he0_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have he1_norm : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hQ_sq : Q.hilbertSchmidtNorm ^ 2 = 2 := by
    rw [← hQ_hs.tsum_norm_sq_apply b, tsum_fintype, Fin.sum_univ_two]
    simp only [Q, ContinuousLinearMap.id_apply, b, OrthonormalBasis.coe_toHilbertBasis]
    change ‖e₀‖ ^ 2 + ‖e₁‖ ^ 2 = 2
    rw [he0_norm, he1_norm]
    norm_num
  have hphi_e10 : φ 0 e10 = e₀ := by
    have he10_norm : ‖e10‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
    simp [φ, he10_norm]
  refine ⟨1, 1, 1, inferInstance, inferInstance, inferInstance, W, inferInstance, inferInstance,
    inferInstance, φ, x, Q, hQ_hs, hQ_nn, fun M hmatch hnorm_eq ↦ ?_⟩
  let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
  change Qbar.hilbertSchmidtNorm = Q.hilbertSchmidtNorm at hnorm_eq
  change ∀ i, modelF φ Qbar (x i) = modelF φ Q (x i) at hmatch
  have hphi_adj_e0 : (phiBlockOp φ x).adjoint e₀ =
      EuclideanSpace.basisFun (Fin 1 × Fin 1) ℝ (0, 0) := by
    ext ⟨i, a⟩
    rw [← EuclideanSpace.inner_basisFun_real (Fin 1 × Fin 1) _ (i, a),
      ContinuousLinearMap.adjoint_inner_left, phiBlockOp_basisFun]
    fin_cases i; fin_cases a
    dsimp only [x]
    change ⟪e₀, φ 0 e10⟫_ℝ = ((EuclideanSpace.basisFun (Fin 1 × Fin 1) ℝ) (0, 0)).ofLp (0, 0)
    rw [hphi_e10, real_inner_self_eq_norm_sq, he0_norm, one_pow]
    simp [EuclideanSpace.basisFun_apply]
  have hphi_adj_e1 : (phiBlockOp φ x).adjoint e₁ = 0 := by
    ext ⟨i, a⟩
    rw [← EuclideanSpace.inner_basisFun_real (Fin 1 × Fin 1) _ (i, a),
      ContinuousLinearMap.adjoint_inner_left, phiBlockOp_basisFun]
    fin_cases i; fin_cases a
    dsimp only [x]
    change ⟪e₁, φ 0 e10⟫_ℝ = (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)).ofLp (0, 0)
    rw [hphi_e10, real_inner_comm, he01]
    rfl
  have hQbar_e0 : Qbar e₀ = M (0, 0) (0, 0) • e₀ := by
    dsimp only [Qbar]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hphi_adj_e0]
    have hM_e0 : Matrix.toEuclideanCLM (𝕜 := ℝ) M
        (EuclideanSpace.basisFun (Fin 1 × Fin 1) ℝ (0, 0)) =
        M (0, 0) (0, 0) • EuclideanSpace.basisFun (Fin 1 × Fin 1) ℝ (0, 0) := by
      ext ⟨i, a⟩
      fin_cases i; fin_cases a
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    rw [hM_e0, map_smul, phiBlockOp_basisFun]
    dsimp only [x]
    change M (0, 0) (0, 0) • φ 0 e10 = M (0, 0) (0, 0) • e₀
    rw [hphi_e10]
  have hQbar_e1 : Qbar e₁ = 0 := by
    dsimp only [Qbar]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hphi_adj_e1,
      map_zero, map_zero]
  have hm_eq : M (0, 0) (0, 0) = 1 := by
    have h00 := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) (hmatch 0)
    rw [modelF_apply, modelF_apply] at h00
    dsimp only [x, Q] at h00
    change ⟪Qbar (φ 0 e10), φ 0 e10⟫_ℝ = ⟪ContinuousLinearMap.id ℝ W (φ 0 e10), φ 0 e10⟫_ℝ
      at h00
    rw [hphi_e10, hQbar_e0, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one] at h00
    exact h00
  have hQbar_hs : Qbar.IsHilbertSchmidt :=
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional Qbar
  have hQbar_sq : Qbar.hilbertSchmidtNorm ^ 2 = 1 := by
    rw [← hQbar_hs.tsum_norm_sq_apply b, tsum_fintype, Fin.sum_univ_two]
    simp only [b, OrthonormalBasis.coe_toHilbertBasis]
    change ‖Qbar e₀‖ ^ 2 + ‖Qbar e₁‖ ^ 2 = 1
    rw [hQbar_e0, hm_eq, one_smul, hQbar_e1, he0_norm, norm_zero]
    norm_num
  have hsq_eq : Qbar.hilbertSchmidtNorm ^ 2 = Q.hilbertSchmidtNorm ^ 2 := by rw [hnorm_eq]
  rw [hQbar_sq, hQ_sq] at hsq_eq
  norm_num at hsq_eq

/-- **Standard-Lean-axioms disproof of `lem:representer_F` norm equality**: the claim that
the projected finite-rank operator `Qbar` preserves `‖Qbar‖_{HS} = ‖Q‖_{HS}` is false. -/
theorem disproof_lem_representer_F_norm_eq :
    ¬ (∀ (n p N : ℕ) [NeZero n] [NeZero p] [NeZero N] (W : Type) [NormedAddCommGroup W]
      [InnerProductSpace ℝ W] [CompleteSpace W]
      (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
      (x : Fin N → EuclideanSpace ℝ (Fin n)) (Q : W →L[ℝ] W),
      Q.IsHilbertSchmidt → Q.IsNonnegOp →
      ∃ M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ,
        let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
          (phiBlockOp φ x).adjoint
        (∀ i, modelF φ Qbar (x i) = modelF φ Q (x i)) ∧
        Qbar.hilbertSchmidtNorm = Q.hilbertSchmidtNorm ∧
        (Q.IsNonnegOp → IsNonnegMat M)) := by
  intro hforall
  obtain ⟨n, p, N, hn, hp, hN, W, hW1, hW2, hW3, φ, x, Q, hQ_hs, hQ_nn, hcontra⟩ :=
    exists_counterexample_lem_representer_F_norm_eq
  obtain ⟨M, hmatch, hnorm, _⟩ := hforall n p N W φ x Q hQ_hs hQ_nn
  exact hcontra M hmatch hnorm

private def phiBlockFamily {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) : Fin N × Fin p → ℝ →L[ℝ] W :=
  fun ia ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (φ (x ia.1) (EuclideanSpace.basisFun (Fin p) ℝ ia.2))

private lemma featureBlockOp_phiBlockFamily {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.featureBlockOp (phiBlockFamily φ x) = phiBlockOp φ x := by
  ext c
  rw [ContinuousLinearMap.featureBlockOp_apply, phiBlockOp_apply]
  refine Finset.sum_congr rfl fun ia _ ↦ ?_
  simp [phiBlockFamily]

private lemma starProjection_phiBlockFamily_comp_feature {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    (LinearMap.range
      (ContinuousLinearMap.featureBlockOp (phiBlockFamily φ x)).toLinearMap).starProjection ∘L
        φ (x i) =
      φ (x i) := by
  classical
  ext v
  refine Submodule.starProjection_eq_self_iff.mpr ?_
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  have hv : v = ∑ a : Fin p, v.ofLp a • e a := by
    calc
      v = ∑ a : Fin p, ⟪e a, v⟫_ℝ • e a := (e.sum_repr' v).symm
      _ = ∑ a : Fin p, v.ofLp a • e a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [real_inner_comm, EuclideanSpace.inner_basisFun_real (Fin p) v a]
  let c : EuclideanSpace ℝ (Fin N × Fin p) :=
    WithLp.toLp 2 fun jb : Fin N × Fin p ↦ if jb.1 = i then v.ofLp jb.2 else 0
  refine ⟨c, ?_⟩
  change ContinuousLinearMap.featureBlockOp (phiBlockFamily φ x) c = φ (x i) v
  rw [featureBlockOp_phiBlockFamily, phiBlockOp_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [c, ite_true]
    conv_rhs => rw [hv, map_sum]
    simp only [map_smul, e]
  · intro j _ hj; simp [c, hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Repaired finite-rank operator projection lemma (`lem:representer_F`)**: for every
Hilbert--Schmidt operator `Q`, there exists a matrix `M` such that
`Qbar = phiBlockOp φ x ∘L toEuclideanCLM M ∘L (phiBlockOp φ x).adjoint` is Hilbert--Schmidt,
matches `modelF φ Q (x i)` at all sample points, satisfies the repaired contraction inequality
`Qbar.hilbertSchmidtNorm ≤ Q.hilbertSchmidtNorm`, and preserves nonnegativity into `Qbar` and `M`.
-/
theorem representer_F_lemma {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) {Q : W →L[ℝ] W}
    (hQ : Q.IsHilbertSchmidt) :
    ∃ M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ,
      let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
        (phiBlockOp φ x).adjoint
      Qbar.IsHilbertSchmidt ∧
      (∀ i : Fin N, modelF φ Qbar (x i) = modelF φ Q (x i)) ∧
      Qbar.hilbertSchmidtNorm ≤ Q.hilbertSchmidtNorm ∧
      (Q.IsNonnegOp → Qbar.IsNonnegOp ∧ IsNonnegMat M) := by
  let φb := phiBlockFamily φ x
  have hΦ_eq : ContinuousLinearMap.featureBlockOp φb = phiBlockOp φ x :=
    featureBlockOp_phiBlockFamily φ x
  obtain ⟨Mop, hMop_eq, hMop_nn⟩ := ContinuousLinearMap.exists_projOp_eq_featureBlockOp φb Q
  let M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Mop
  have hM_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) M = Mop :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply Mop
  have hQbar_eq :
      phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint =
        ContinuousLinearMap.projOp φb Q := by
    rw [hMop_eq, hΦ_eq, hM_clm]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [hQbar_eq]; exact hQ.projOp φb
  · intro i
    rw [hQbar_eq, modelF_def, modelF_def]
    congr 1
    let P := (LinearMap.range (ContinuousLinearMap.featureBlockOp φb).toLinearMap).starProjection
    have hR : P ∘L φ (x i) = φ (x i) :=
      starProjection_phiBlockFamily_comp_feature φ x i
    have hL : (φ (x i)).adjoint ∘L P = (φ (x i)).adjoint := by
      have hadj := congrArg ContinuousLinearMap.adjoint hR
      rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection _).adjoint_eq]
        at hadj
      exact hadj
    calc
      (φ (x i)).adjoint ∘L ((ContinuousLinearMap.projOp φb Q) ∘L φ (x i))
          = ((φ (x i)).adjoint ∘L P) ∘L Q ∘L (P ∘L φ (x i)) := by
            rw [ContinuousLinearMap.projOp_def]; simp only [ContinuousLinearMap.comp_assoc, P]
      _ = (φ (x i)).adjoint.comp (Q.comp (φ (x i))) := by rw [hL, hR]
  · rw [hQbar_eq]; exact ContinuousLinearMap.hilbertSchmidtNorm_projOp_le φb hQ
  · intro hQ_nn
    refine ⟨?_, ?_⟩
    · rw [hQbar_eq]; exact hQ_nn.projOp φb
    · rw [isNonnegMat_iff_toEuclideanCLM_isNonnegOp, hM_clm]; exact hMop_nn hQ_nn

/-- Pointwise evaluation formula for `modelF φ (phiBlockOp φ x ∘L toEuclideanCLM M ∘L ...) y` as
a double block sum `∑ i j, featureKer φ y (x i) * M_{ij} * (featureKer φ y (x j))ᵀ`. -/
theorem modelF_phiBlockOp_eq {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    modelF φ (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
        (phiBlockOp φ x).adjoint) y =
      ∑ i : Fin N, ∑ j : Fin N,
        featureKer φ y (x i) * Matrix.of (fun a b : Fin p ↦ M (i, a) (j, b)) *
          (featureKer φ y (x j))ᵀ := by
  ext a b
  rw [modelF_apply]
  simp only [ContinuousLinearMap.comp_apply]
  set z : EuclideanSpace ℝ (Fin N × Fin p) :=
    (phiBlockOp φ x).adjoint (φ y (EuclideanSpace.basisFun (Fin p) ℝ b))
  have hz (jd : Fin N × Fin p) : z.ofLp jd = featureKer φ y (x jd.1) b jd.2 := by
    rw [← EuclideanSpace.inner_basisFun_real (Fin N × Fin p) z jd]
    simp only [z, ContinuousLinearMap.adjoint_inner_left, phiBlockOp_basisFun, featureKer_apply]
  have hMz : (Matrix.toEuclideanCLM (𝕜 := ℝ) M z).ofLp = M *ᵥ z.ofLp :=
    Matrix.ofLp_toEuclideanCLM M z
  have hΦ : phiBlockOp φ x (Matrix.toEuclideanCLM (𝕜 := ℝ) M z) =
      ∑ ic : Fin N × Fin p,
        (M *ᵥ z.ofLp) ic • φ (x ic.1) (EuclideanSpace.basisFun (Fin p) ℝ ic.2) := by
    rw [phiBlockOp_apply]; simp only [hMz]
  rw [hΦ, sum_inner]
  simp only [inner_smul_left, Matrix.mulVec, dotProduct]
  have hker (ic : Fin N × Fin p) :
      ⟪φ (x ic.1) (EuclideanSpace.basisFun (Fin p) ℝ ic.2),
        φ y (EuclideanSpace.basisFun (Fin p) ℝ a)⟫_ℝ = featureKer φ y (x ic.1) a ic.2 := by
    rw [featureKer_apply, real_inner_comm]
  simp_rw [hker, hz]
  simp only [starRingEnd_apply, star_trivial, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- **Nonnegative Hilbert--Schmidt operator representer theorem (`prop:representer_F`)**: for
`γ > 0` and a continuous bounded-below loss `L`, the empirical problem over nonnegative
Hilbert--Schmidt operators attains a minimizer `Qbar` factored through `phiBlockOp φ x` with
nonnegative matrix `M`, and `modelF φ Qbar` has the kernel-sum expansion. -/
theorem prop_representer_F {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    {L : (Fin N → Matrix (Fin p) (Fin p) ℝ) → ℝ}
    (hL_cont : Continuous L) (hL_bdd : BddBelow (Set.range L))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ (M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ),
      let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
        (phiBlockOp φ x).adjoint
      IsNonnegMat M ∧
      Qbar.IsHilbertSchmidt ∧
      Qbar.IsNonnegOp ∧
      IsMinOn
        (fun Q : W →L[ℝ] W ↦ L (fun i ↦ modelF φ Q (x i)) + γ * Q.hilbertSchmidtNorm ^ 2)
        {Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} Qbar ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        modelF φ Qbar y =
          ∑ i : Fin N, ∑ j : Fin N,
            featureKer φ y (x i) * Matrix.of (fun a b : Fin p ↦ M (i, a) (j, b)) *
              (featureKer φ y (x j))ᵀ) := by
  let V := EuclideanSpace ℝ (Fin p)
  let φpts : Fin N → V →L[ℝ] W := fun i ↦ φ (x i)
  let Lop : (Fin N → V →L[ℝ] V) → ℝ := fun T ↦ L (fun i ↦ clmToMat (T i))
  have hclm_cont : Continuous (clmToMat (m := p) (n := p)) := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [clmToMat_def, Matrix.of_apply]
    exact ((ContinuousLinearMap.apply ℝ V (EuclideanSpace.basisFun (Fin p) ℝ b)).continuous).inner
      continuous_const
  have hLop_cont : Continuous Lop :=
    hL_cont.comp (continuous_pi fun i ↦ hclm_cont.comp (continuous_apply i))
  have hLop_bdd : BddBelow (Set.range Lop) := by
    obtain ⟨m, hm⟩ := hL_bdd
    refine ⟨m, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact hm (Set.mem_range_self _)
  obtain ⟨Q₀, hQ₀_mem, hQ₀_min, _⟩ :=
    ContinuousLinearMap.exists_isMinOn_hilbertSchmidt_nonneg φpts Lop hLop_cont hLop_bdd hγ
  obtain ⟨M, hQbar_hs, hmatch, hnorm, hnn⟩ := representer_F_lemma φ x hQ₀_mem.1
  let Qbar := phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L (phiBlockOp φ x).adjoint
  obtain ⟨hQbar_nn, hM_nn⟩ := hnn hQ₀_mem.2
  refine ⟨M, hM_nn, hQbar_hs, hQbar_nn, ?_, modelF_phiBlockOp_eq φ x M⟩
  intro Q hQ
  have hQbar_cost :
      L (fun i ↦ modelF φ Qbar (x i)) + γ * Qbar.hilbertSchmidtNorm ^ 2 ≤
        L (fun i ↦ modelF φ Q₀ (x i)) + γ * Q₀.hilbertSchmidtNorm ^ 2 := by
    have hL_eq : (fun i ↦ modelF φ Qbar (x i)) = fun i ↦ modelF φ Q₀ (x i) := funext hmatch
    have hsq : Qbar.hilbertSchmidtNorm ^ 2 ≤ Q₀.hilbertSchmidtNorm ^ 2 := by
      nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg Qbar,
        ContinuousLinearMap.hilbertSchmidtNorm_nonneg Q₀]
    rw [hL_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hγ.le)
  have hQ₀_cost := hQ₀_min hQ
  change Lop (fun i ↦ (φpts i).adjoint ∘L Q₀ ∘L φpts i) + γ * Q₀.hilbertSchmidtNorm ^ 2 ≤
    Lop (fun i ↦ (φpts i).adjoint ∘L Q ∘L φpts i) + γ * Q.hilbertSchmidtNorm ^ 2 at hQ₀_cost
  dsimp only [Lop, φpts] at hQ₀_cost
  have hM_eq (Q' : W →L[ℝ] W) (i : Fin N) :
      clmToMat ((φ (x i)).adjoint ∘L Q' ∘L φ (x i)) = modelF φ Q' (x i) := by
    rw [modelF_def]
  simp_rw [hM_eq] at hQ₀_cost
  exact hQbar_cost.trans hQ₀_cost

/-- Sample evaluation formula `F(x_i) = F_i M F_iᵀ` for factored operator models. -/
theorem representer_F_eval {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) (i : Fin N) :
    modelF φ (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
        (phiBlockOp φ x).adjoint) (x i) =
      blockRow (gramF φ x) i * M * (blockRow (gramF φ x) i)ᵀ := by
  rw [modelF_phiBlockOp_eq]
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    blockRow_apply, gramF_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  simp only [Finset.sum_mul]

/-- Hilbert--Schmidt Gram trace identity (`lem:representer_F_norm`):
`‖Q‖_{HS}^2 = tr(F M F Mᵀ)` for `Q = phiBlockOp φ x ∘L toEuclideanCLM M ∘L (phiBlockOp φ x)†`. -/
theorem lem_representer_F_norm {N n p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) :
    (phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘L
        (phiBlockOp φ x).adjoint).hilbertSchmidtNorm ^ 2 =
      (gramF φ x * M * gramF φ x * Mᵀ).trace := by
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = (Matrix.toEuclideanLin M).toContinuousLinearMap :=
    rfl
  rw [hM, gramF_eq_featureGramMatrix]
  exact ContinuousLinearMap.sq_hilbertSchmidtNorm_comp_adjoint_eq_trace (phiBlockOp φ x) M

/-- Positive semidefiniteness of `F ⊗ₖ F` and convexity of `M ↦ (F * M * F * Mᵀ).trace`
(`rem:tr_convex`). -/
theorem rem_tr_convex_psd {κ : Type*} [Fintype κ] {F : Matrix κ κ ℝ} (hF : F.PosSemidef) :
    (F ⊗ₖ F).PosSemidef ∧
      ConvexOn ℝ Set.univ (fun M : Matrix κ κ ℝ ↦ (F * M * F * Mᵀ).trace) := by
  have hFF : (F ⊗ₖ F).PosSemidef := hF.kronecker hF
  have hF_symm : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hF.isHermitian
  refine ⟨hFF, convex_univ, fun M₁ _ M₂ _ a b ha hb hab ↦ ?_⟩
  have hid : a * (F * M₁ * F * M₁ᵀ).trace + b * (F * M₂ * F * M₂ᵀ).trace -
      (F * (a • M₁ + b • M₂) * F * (a • M₁ + b • M₂)ᵀ).trace =
      a * b * ((M₁ - M₂).vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ (M₁ - M₂).vec)) := by
    rw [Matrix.trace_mul_kronecker_vec hF_symm M₁, Matrix.trace_mul_kronecker_vec hF_symm M₂,
      Matrix.trace_mul_kronecker_vec hF_symm (a • M₁ + b • M₂)]
    exact kronecker_combo_eq hF_symm hab
  have hnonneg : 0 ≤ a * b * ((M₁ - M₂).vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ (M₁ - M₂).vec)) :=
    mul_nonneg (mul_nonneg ha hb) (hFF.dotProduct_mulVec_nonneg (M₁ - M₂).vec)
  dsimp only [smul_eq_mul]
  linarith

/-- Spectral Loewner lower bound `lambdaMin F hF • 1 ≤ F` for any Hermitian real matrix. -/
theorem lambdaMin_smul_one_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Matrix κ κ ℝ} (hF : F.IsHermitian) :
    lambdaMin F hF • (1 : Matrix κ κ ℝ) ≤ F := by
  rw [Matrix.le_iff]
  have hF_diag : F = Unitary.conjStarAlgAut ℝ _ hF.eigenvectorUnitary
      (Matrix.diagonal hF.eigenvalues) := hF.spectral_theorem
  have h1_diag : lambdaMin F hF • (1 : Matrix κ κ ℝ) =
      Unitary.conjStarAlgAut ℝ _ hF.eigenvectorUnitary
        (Matrix.diagonal fun _ : κ ↦ lambdaMin F hF) := by
    have hdiag1 : Matrix.diagonal (fun _ : κ ↦ lambdaMin F hF) =
        lambdaMin F hF • (1 : Matrix κ κ ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag1, map_smul, map_one]
  have hsub : F - lambdaMin F hF • (1 : Matrix κ κ ℝ) =
      Unitary.conjStarAlgAut ℝ _ hF.eigenvectorUnitary
        (Matrix.diagonal fun i : κ ↦ hF.eigenvalues i - lambdaMin F hF) := by
    conv_lhs =>
      arg 1
      rw [hF_diag]
    conv_lhs =>
      arg 2
      rw [h1_diag]
    rw [← map_sub, Matrix.diagonal_sub]
  rw [hsub, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (Matrix.PosSemidef.diagonal fun i ↦
    sub_nonneg.mpr (lambdaMin_le_eigenvalue hF i)).mul_mul_conjTranspose_same _

private lemma eigenvectorBasis_dotProduct_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (i : κ) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h1, one_pow]
  rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq

private lemma exists_rankOne_trace_mul_eq {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {F : Matrix κ κ ℝ} (hF : F.IsHermitian) :
    ∃ M : Matrix κ κ ℝ, (Mᵀ * M).trace = 1 ∧ (F * M * F * Mᵀ).trace = lambdaMin F hF ^ 2 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hF.eigenvalues Finset.univ_nonempty
  have hi₀_eq : hF.eigenvalues i₀ = lambdaMin F hF := by
    refine le_antisymm ?_ (lambdaMin_le_eigenvalue hF i₀)
    rw [lambdaMin_def]
    exact le_ciInf (ι := κ) fun j ↦ hi₀ j (Finset.mem_univ j)
  let u : EuclideanSpace ℝ κ := hF.eigenvectorBasis i₀
  have hu_norm : u.ofLp ⬝ᵥ u.ofLp = 1 := eigenvectorBasis_dotProduct_self hF i₀
  have hu_eig : F *ᵥ u.ofLp = lambdaMin F hF • u.ofLp := by
    simpa [u, hi₀_eq] using hF.mulVec_eigenvectorBasis i₀
  let M : Matrix κ κ ℝ := Matrix.of fun i j ↦ u.ofLp i * u.ofLp j
  have hM_symm : Mᵀ = M := by ext i j; simp [M, mul_comm]
  have hFM : F * M = lambdaMin F hF • M := by
    ext i j
    have hrow : (F *ᵥ u.ofLp) i = lambdaMin F hF * u.ofLp i := congrFun hu_eig i
    calc
      (F * M) i j = (∑ k : κ, F i k * u.ofLp k) * u.ofLp j := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [M]; ring
      _ = (F *ᵥ u.ofLp) i * u.ofLp j := rfl
      _ = lambdaMin F hF * (u.ofLp i * u.ofLp j) := by rw [hrow]; ring
  have hM_sq_trace : (Mᵀ * M).trace = 1 := by
    rw [hM_symm]
    calc
      (M * M).trace = ∑ i : κ, ∑ k : κ, (u.ofLp i * u.ofLp k) * (u.ofLp k * u.ofLp i) := by
        simp [Matrix.trace, Matrix.mul_apply, M]
      _ = (u.ofLp ⬝ᵥ u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp) := by
        simp only [dotProduct, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      _ = 1 := by rw [hu_norm, mul_one]
  refine ⟨M, hM_sq_trace, ?_⟩
  have hmul : F * M * F * Mᵀ = lambdaMin F hF ^ 2 • (Mᵀ * M) := by
    calc
      F * M * F * Mᵀ = (F * M) * (F * M) := by rw [hM_symm, Matrix.mul_assoc]
      _ = (lambdaMin F hF • M) * (lambdaMin F hF • M) := by rw [hFM]
      _ = lambdaMin F hF ^ 2 • (M * M) := by simp [smul_smul, sq]
      _ = lambdaMin F hF ^ 2 • (Mᵀ * M) := by rw [hM_symm]
  rw [hmul, Matrix.trace_smul, smul_eq_mul, hM_sq_trace, mul_one]

/-- Eigenvalue characterization `lambdaMin (F ⊗ₖ F) = (lambdaMin F) ^ 2` for positive semidefinite
matrices on a nonempty finite index type. -/
theorem lambdaMin_kronecker_self {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {F : Matrix κ κ ℝ} (hF : F.PosSemidef) (hFF : (F ⊗ₖ F).IsHermitian) :
    lambdaMin (F ⊗ₖ F) hFF = lambdaMin F hF.isHermitian ^ 2 := by
  have hlam_nn : 0 ≤ lambdaMin F hF.isHermitian := by
    rw [lambdaMin_def]; exact le_ciInf (ι := κ) fun i ↦ hF.eigenvalues_nonneg i
  have hle : lambdaMin F hF.isHermitian ^ 2 • (1 : Matrix (κ × κ) (κ × κ) ℝ) ≤ F ⊗ₖ F :=
    Matrix.smul_sq_one_le_kronecker hlam_nn (lambdaMin_smul_one_le hF.isHermitian)
  have hlower : lambdaMin F hF.isHermitian ^ 2 ≤ lambdaMin (F ⊗ₖ F) hFF := by
    rw [lambdaMin_def (F ⊗ₖ F) hFF]
    refine le_ciInf fun p ↦ ?_
    have hv_norm := eigenvectorBasis_dotProduct_self hFF p
    have hv_eig : (F ⊗ₖ F) *ᵥ (hFF.eigenvectorBasis p).ofLp =
        hFF.eigenvalues p • (hFF.eigenvectorBasis p).ofLp := hFF.mulVec_eigenvectorBasis p
    have hpsd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (hFF.eigenvectorBasis p).ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv_eig, hv_norm, mul_one] at hpsd
    linarith
  obtain ⟨M, hM_sq, hFM_tr⟩ := exists_rankOne_trace_mul_eq hF.isHermitian
  have hF_symm : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hF.isHermitian
  have hupper : lambdaMin (F ⊗ₖ F) hFF ≤ lambdaMin F hF.isHermitian ^ 2 := by
    have hquad := (Matrix.le_iff.mp (lambdaMin_smul_one_le hFF)).dotProduct_mulVec_nonneg M.vec
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.vec_dotProduct_vec, hM_sq, mul_one,
      ← Matrix.trace_mul_kronecker_vec hF_symm M, hFM_tr] at hquad
    linarith
  exact le_antisymm hupper hlower

/-- Spectral trace lower bound `lambdaMin F ^ 2 * tr(Mᵀ M) ≤ tr(F M F Mᵀ)` for PSD `F`. -/
theorem trace_mul_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Matrix κ κ ℝ} (hF : F.PosSemidef) (M : Matrix κ κ ℝ) :
    lambdaMin F hF.isHermitian ^ 2 * (Mᵀ * M).trace ≤ (F * M * F * Mᵀ).trace := by
  by_cases hne : Nonempty κ
  · have hlam_nn : 0 ≤ lambdaMin F hF.isHermitian := by
      rw [lambdaMin_def]; exact le_ciInf (ι := κ) fun i ↦ hF.eigenvalues_nonneg i
    exact Matrix.smul_sq_trace_mul_le_trace_mul_kronecker hlam_nn
      (lambdaMin_smul_one_le hF.isHermitian) M
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    simp [Matrix.trace]

/-- Sharpness witness for `trace_mul_lower_bound`: there exists `M ≠ 0` attaining equality. -/
theorem exists_trace_mul_eq_lambdaMin_sq {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {F : Matrix κ κ ℝ} (hF : F.PosSemidef) :
    ∃ M : Matrix κ κ ℝ,
      M ≠ 0 ∧ (F * M * F * Mᵀ).trace = lambdaMin F hF.isHermitian ^ 2 * (Mᵀ * M).trace := by
  obtain ⟨M, hM_sq, hFM_tr⟩ := exists_rankOne_trace_mul_eq hF.isHermitian
  refine ⟨M, ?_, ?_⟩
  · intro hM0
    rw [hM0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero] at hM_sq
    norm_num at hM_sq
  · rw [hFM_tr, hM_sq, mul_one]

section FrobeniusStrongConvexity

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_trace {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : 0 ≤ ∑ i : κ, ∑ j : κ, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.sq_sqrt hsum]
  simp only [Real.norm_eq_abs, Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq_abs, sq]

/-- Strong convexity of `M ↦ (F * M * F * Mᵀ).trace` in the Frobenius norm with sharp parameter
`2 * lambdaMin F ^ 2` (and hence also `lambdaMin F ^ 2`). -/
theorem rem_tr_convex_strongConvexOn {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Matrix κ κ ℝ} (hF : F.PosDef) :
    StrongConvexOn Set.univ (2 * lambdaMin F hF.isHermitian ^ 2)
      (fun M : Matrix κ κ ℝ ↦ (F * M * F * Mᵀ).trace) := by
  refine ⟨convex_univ, fun M₁ _ M₂ _ a b ha hb hab ↦ ?_⟩
  have hF_symm : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hF.isHermitian
  have hid : a * (F * M₁ * F * M₁ᵀ).trace + b * (F * M₂ * F * M₂ᵀ).trace -
      (F * (a • M₁ + b • M₂) * F * (a • M₁ + b • M₂)ᵀ).trace =
      a * b * ((M₁ - M₂).vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ (M₁ - M₂).vec)) := by
    rw [Matrix.trace_mul_kronecker_vec hF_symm M₁, Matrix.trace_mul_kronecker_vec hF_symm M₂,
      Matrix.trace_mul_kronecker_vec hF_symm (a • M₁ + b • M₂)]
    exact kronecker_combo_eq hF_symm hab
  have hbound : lambdaMin F hF.isHermitian ^ 2 * ‖M₁ - M₂‖ ^ 2 ≤
      (M₁ - M₂).vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ (M₁ - M₂).vec) := by
    rw [frobenius_norm_sq_eq_trace (M₁ - M₂), ← Matrix.trace_mul_kronecker_vec hF_symm (M₁ - M₂)]
    exact trace_mul_lower_bound hF.posSemidef (M₁ - M₂)
  have hmul : a * b * (lambdaMin F hF.isHermitian ^ 2 * ‖M₁ - M₂‖ ^ 2) ≤
      a * b * ((M₁ - M₂).vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ (M₁ - M₂).vec)) :=
    mul_le_mul_of_nonneg_left hbound (mul_nonneg ha hb)
  have hhalf : 2 * lambdaMin F hF.isHermitian ^ 2 / 2 * ‖M₁ - M₂‖ ^ 2 =
      lambdaMin F hF.isHermitian ^ 2 * ‖M₁ - M₂‖ ^ 2 := by ring
  dsimp only [smul_eq_mul]
  rw [hhalf]
  linarith

/-- **Kronecker trace convexity and strong convexity (`rem:tr_convex`)**: packages the trace
vectorization identity, Kronecker PSD and convexity for PSD `F`, and strong convexity with
spectral parameter `lambdaMin (F ⊗ₖ F) = lambdaMin F ^ 2` when `F.PosDef`. -/
theorem rem_tr_convex {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {F : Matrix κ κ ℝ} (hF : F.PosSemidef) :
    (∀ M : Matrix κ κ ℝ, (F * M * F * Mᵀ).trace = M.vec ⬝ᵥ ((F ⊗ₖ F) *ᵥ M.vec)) ∧
    (F ⊗ₖ F).PosSemidef ∧
    ConvexOn ℝ Set.univ (fun M : Matrix κ κ ℝ ↦ (F * M * F * Mᵀ).trace) ∧
    lambdaMin (F ⊗ₖ F) (hF.kronecker hF).isHermitian = lambdaMin F hF.isHermitian ^ 2 ∧
    (F.PosDef →
      0 < lambdaMin F hF.isHermitian ^ 2 ∧
      StrongConvexOn Set.univ (lambdaMin F hF.isHermitian ^ 2)
        (fun M : Matrix κ κ ℝ ↦ (F * M * F * Mᵀ).trace) ∧
      StrongConvexOn Set.univ (2 * lambdaMin F hF.isHermitian ^ 2)
        (fun M : Matrix κ κ ℝ ↦ (F * M * F * Mᵀ).trace)) := by
  have hF_symm : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hF.isHermitian
  obtain ⟨hFF, hconv⟩ := rem_tr_convex_psd hF
  refine ⟨fun M ↦ Matrix.trace_mul_kronecker_vec hF_symm M, hFF, hconv,
    lambdaMin_kronecker_self hF hFF.isHermitian, fun hF_pd ↦ ?_⟩
  have hpos : 0 < lambdaMin F hF_pd.isHermitian ^ 2 :=
    sq_pos_of_pos (lambdaMin_pos_of_posDef hF_pd)
  have hsc2 := rem_tr_convex_strongConvexOn hF_pd
  have hle : lambdaMin F hF_pd.isHermitian ^ 2 ≤ 2 * lambdaMin F hF_pd.isHermitian ^ 2 := by
    linarith [sq_nonneg (lambdaMin F hF_pd.isHermitian)]
  exact ⟨hpos, hsc2.mono hle, hsc2⟩

end FrobeniusStrongConvexity

end AppendixNonnegative

end Papers.arxiv_2606_12163
