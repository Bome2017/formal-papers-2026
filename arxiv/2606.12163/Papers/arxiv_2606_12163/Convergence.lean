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

public import Papers.arxiv_2606_12163.AlgorithmReformulation
import Mathlib.Basic.Real.Basic

/-!
# Convergence Analysis of the Sequential SDP Algorithm and Singular Gram Reduction (§5.3)

Formalization of Section 5.3 of Shali and van Waarde (`arXiv:2606.12163`), proved under standard
Lean axioms:

1. Well-definedness of the algorithm map `algMap`, its iterates `algSeq`, and compactness of the
   invariant feasible sublevel set `sublevelSet`.
2. Monotonicity and quadratic growth (`lem_monotone_mem_subproblemSet_self`,
   `lem_monotone_quadratic_growth`), sublevel-set invariance (`algMap_mapsTo_sublevelSet`), and
   strict descent off fixed points (`algMap_strict_monotone`).
3. Uniform interior feasibility (`lem_bar_vartheta`) and quantitative interior approximation
   (`lem_dense`) on `sublevelSet`.
4. Uniform continuity and continuity of `algMap` on `sublevelSet` (`lem_continuous_algMap`,
   `continuousOn_algMap`).
5. KKT stationarity (`IsKKTStationary`), exact fixed-point characterization
   (`algMap_eq_self_iff_isKKTStationary`), and global convergence of `algSeq` via Meyer's monotone
   fixed-point theorem (`thm_convergence`).
6. Orthogonal subspace reduction for singular positive semidefinite Gram matrices
   (`subspace_reduction_gram`).
-/

public noncomputable section

namespace Papers.arxiv_2606_12163

open scoped InnerProductSpace Matrix MatrixOrder Topology

/-! ### Private Matrix, Continuity, and Lipschitz Helpers -/

section PrivateHelpers

variable {N n : ℕ}

private lemma le_card_mul_bound_smul_one_of_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ a b : ι, |S a b| ≤ K) :
    S ≤ ((Fintype.card ι : ℝ) * K) • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul ((Fintype.card ι : ℝ) * K)).sub hS)) fun w ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  have h1 : w ⬝ᵥ (S *ᵥ w) ≤ ∑ a : ι, ∑ b : ι, (K / 2) * (w a ^ 2 + w b ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    have hmul : w a * (S a b * w b) ≤ K * (|w a| * |w b|) := by
      calc w a * (S a b * w b) ≤ |w a * (S a b * w b)| := le_abs_self _
        _ = |S a b| * (|w a| * |w b|) := by rw [abs_mul, abs_mul]; ring
        _ ≤ K * (|w a| * |w b|) := mul_le_mul_of_nonneg_right (hbound a b) (by positivity)
    have ham : |w a| * |w b| ≤ (w a ^ 2 + w b ^ 2) / 2 := by
      nlinarith [sq_nonneg (|w a| - |w b|), sq_abs (w a), sq_abs (w b)]
    nlinarith
  have h2 : ∑ a : ι, ∑ b : ι, (K / 2) * (w a ^ 2 + w b ^ 2) =
      (Fintype.card ι : ℝ) * K * (w ⬝ᵥ w) := by
    have hsum : ∀ a : ι, ∑ b : ι, (K / 2) * (w a ^ 2 + w b ^ 2) =
        (K / 2) * ((Fintype.card ι : ℝ) * w a ^ 2 + ∑ b : ι, w b ^ 2) := fun a ↦ by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    simp_rw [hsum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hdot : ∑ b : ι, w b ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
    rw [hdot]; ring
  linarith

private lemma one_blockIdx_eq (N n : ℕ) :
    (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ) =
      Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin N ↦ (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ))
        0 0 (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) := by
  ext (⟨a, i⟩ | a) (⟨b, j⟩ | b)
  · by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply, Matrix.blockDiagonal_apply]
    · simp [Matrix.blockDiagonal_apply, hij]
  · simp
  · simp
  · simp [Matrix.one_apply]

private lemma posSemidef_fromBlocks_diag {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have _ := Fintype.ofFinite ι₁
  have _ := Fintype.ofFinite ι₂
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.fromBlocks hA.isHermitian Matrix.conjTranspose_zero hB.isHermitian)
    fun v ↦ ?_
  have hq : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
        star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, Function.comp_apply]
  rw [hq]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma blockDiagonal_posSemidef_of_forall {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] {f : ι → Matrix κ κ ℝ} (hf : ∀ i, (f i).PosSemidef) :
    (Matrix.blockDiagonal f).PosSemidef := by
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite κ
  have hH : (Matrix.blockDiagonal f).IsHermitian := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply] using
        congr_fun (congr_fun (hf i).isHermitian a) b
    · simp [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply, hij, Ne.symm hij]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  have hq : star v ⬝ᵥ (Matrix.blockDiagonal f *ᵥ v) =
      ∑ i : ι, star (fun a ↦ v (a, i)) ⬝ᵥ (f i *ᵥ fun a ↦ v (a, i)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, star_trivial,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
  rw [hq]
  exact Finset.sum_nonneg fun i _ ↦ (hf i).dotProduct_mulVec_nonneg _

private lemma fromBlocks_sub_eq {ι₁ ι₂ κ₁ κ₂ R : Type*} [AddCommGroup R]
    (A₁ A₂ : Matrix ι₁ κ₁ R) (B₁ B₂ : Matrix ι₁ κ₂ R)
    (C₁ C₂ : Matrix ι₂ κ₁ R) (D₁ D₂ : Matrix ι₂ κ₂ R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  simp only [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

private lemma smul_le_smul_loewner {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix ι ι ℝ} (hAB : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hAB).smul hc

private lemma sub_le_sub_left_loewner {ι : Type*} {A B C : Matrix ι ι ℝ} (h : A ≤ B) :
    C - B ≤ C - A := by
  rw [Matrix.le_iff] at h ⊢
  simpa only [sub_sub_sub_cancel_left] using h

private lemma add_le_add_loewner {ι : Type*} {A₁ B₁ A₂ B₂ : Matrix ι ι ℝ}
    (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) : A₁ + A₂ ≤ B₁ + B₂ := by
  rw [Matrix.le_iff] at h₁ h₂ ⊢
  rw [show B₁ + B₂ - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) by abel]
  exact h₁.add h₂

private def lmiX_clm (F : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) :
    Theta N n →L[ℝ] Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ lmiX F i (thetaM θ)
      map_add' := fun _ _ ↦ by simp [thetaM_add, lmiX_add]
      map_smul' := fun _ _ ↦ by simp [thetaM_smul, lmiX_smul] }

private def lmiY_clm (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N) :
    Theta N n →L[ℝ] Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ lmiY H i (thetaC θ)
      map_add' := fun _ _ ↦ by simp [thetaC_add, lmiY_add]
      map_smul' := fun _ _ ↦ by simp [thetaC_smul, lmiY_smul] }

private def entryCLM' {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] Matrix ι κ ℝ) (a : ι) (b : κ) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    ({ toFun := fun d ↦ L d a b
       map_add' := fun _ _ ↦ by simp
       map_smul' := fun _ _ ↦ by simp } : E →ₗ[ℝ] ℝ)

private lemma lmiAk_sub_lmiAk_eq (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (i : Fin N)
    (ϑ θ θ' : Theta N n) :
    lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) -
        lmiAk F H i (thetaM θ') (thetaC θ') (thetaM ϑ) (thetaC ϑ) =
      ((lmiX_clm F i (ϑ - θ))ᵀ * lmiX_clm F i (θ - θ') +
        (lmiX_clm F i (θ - θ'))ᵀ * lmiX_clm F i (ϑ - θ')) +
      ((lmiY_clm H i (ϑ - θ))ᵀ * lmiY_clm H i (θ - θ') +
        (lmiY_clm H i (θ - θ'))ᵀ * lmiY_clm H i (ϑ - θ')) := by
  have hx : ∀ a b : Theta N n, lmiX_clm F i (a - b) = lmiX F i (thetaM a) - lmiX F i (thetaM b) :=
    fun a b ↦ by rw [map_sub]; rfl
  have hy : ∀ a b : Theta N n, lmiY_clm H i (a - b) = lmiY H i (thetaC a) - lmiY H i (thetaC b) :=
    fun a b ↦ by rw [map_sub]; rfl
  rw [lmiAk_def, lmiAk_def, lmiA_def, lmiA_def, lmiA_fderiv_def, lmiA_fderiv_def,
    hx, hx, hx, hy, hy, hy]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

private lemma abs_mat_prod_entry_le {E m r : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype m]
    (L : E →L[ℝ] Matrix m r ℝ) (x y : E) (a b : r) :
    |((L x)ᵀ * L y) a b| ≤
      (∑ k : m, ‖entryCLM' L k a‖ * ‖entryCLM' L k b‖) * ‖x‖ * ‖y‖ := by
  rw [Matrix.mul_apply]
  calc |∑ k : m, (L x)ᵀ a k * L y k b|
      ≤ ∑ k : m, |(L x)ᵀ a k * L y k b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : m, |entryCLM' L k a x| * |entryCLM' L k b y| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, Matrix.transpose_apply]; rfl
    _ ≤ ∑ k : m, (‖entryCLM' L k a‖ * ‖x‖) * (‖entryCLM' L k b‖ * ‖y‖) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul ((entryCLM' L k a).le_opNorm x)
          ((entryCLM' L k b).le_opNorm y) (abs_nonneg _) (by positivity)
    _ = (∑ k : m, ‖entryCLM' L k a‖ * ‖entryCLM' L k b‖) * ‖x‖ * ‖y‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma continuous_lmiAk_entry (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c : Fin N × Fin n → ℝ)
    (a b : Fin n ⊕ Fin 1) :
    Continuous (fun θ : Theta N n ↦
      lmiAk F H i (thetaM θ) (thetaC θ) M c a b) := by
  let ϑ : Theta N n := mkTheta 0 M c 0
  have heq : (fun θ : Theta N n ↦ lmiAk F H i (thetaM θ) (thetaC θ) M c a b) =
      fun θ ↦ -(∑ k : Fin n ⊕ Fin 1, entryCLM' (lmiX_clm F i) k a θ *
          entryCLM' (lmiX_clm F i) k b θ +
        ∑ k : Fin n ⊕ Fin 1, entryCLM' (lmiY_clm H i) k a θ *
          entryCLM' (lmiY_clm H i) k b θ) +
      ((∑ k : Fin n ⊕ Fin 1, entryCLM' (lmiX_clm F i) k a ϑ *
          entryCLM' (lmiX_clm F i) k b θ) +
       (∑ k : Fin n ⊕ Fin 1, entryCLM' (lmiX_clm F i) k a θ *
          entryCLM' (lmiX_clm F i) k b ϑ) +
       (∑ k : Fin n ⊕ Fin 1, entryCLM' (lmiY_clm H i) k a ϑ *
          entryCLM' (lmiY_clm H i) k b θ) +
       (∑ k : Fin n ⊕ Fin 1, entryCLM' (lmiY_clm H i) k a θ *
          entryCLM' (lmiY_clm H i) k b ϑ)) := by
    funext θ
    simp only [lmiAk_def, lmiA_def, lmiA_fderiv_def, Matrix.add_apply, Matrix.neg_apply,
      Matrix.mul_apply, Matrix.transpose_apply, entryCLM', LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, lmiX_clm, lmiY_clm, ϑ, thetaM_mkTheta, thetaC_mkTheta]
  rw [heq]
  fun_prop

private lemma exists_lipschitz_objF (α β γ : ℝ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.IsSymm) (hH : H.IsSymm) (hG : G.IsSymm) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ Lf : ℝ, 0 < Lf ∧ ∀ θ ∈ Metric.closedBall (0 : Theta N n) μ,
      ∀ θ' ∈ Metric.closedBall (0 : Theta N n) μ,
        |objF α β γ F H G θ - objF α β γ F H G θ'| ≤ Lf * ‖θ - θ'‖ := by
  let L : Theta N n →L[ℝ] StrongDual ℝ (Theta N n) := LinearMap.toContinuousLinearMap
    { toFun := objF_fderiv α β γ F H G
      map_add' := fun _ _ ↦ by
        ext d
        simp only [add_apply, objF_fderiv_apply, thetaP_add, thetaM_add,
          thetaC_add, thetaV_add, dotProduct_add, add_dotProduct, Matrix.mul_add, Matrix.add_mul,
          Matrix.transpose_add, Matrix.trace_add, Matrix.mulVec_add]
        ring
      map_smul' := fun _ _ ↦ by
        ext d
        simp only [smul_apply, objF_fderiv_apply, thetaP_smul, thetaM_smul,
          thetaC_smul, thetaV_smul, dotProduct_smul, smul_dotProduct, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.transpose_smul, Matrix.trace_smul, Matrix.mulVec_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hdiff : ∀ θ θ' : Theta N n,
      objF α β γ F H G θ - objF α β γ F H G θ' = (1 / 2 : ℝ) * L (θ + θ') (θ - θ') := by
    intro θ θ'
    have htr : (F * thetaM θ' * F * (thetaM θ)ᵀ).trace =
        (F * thetaM θ * F * (thetaM θ')ᵀ).trace := calc
      (F * thetaM θ' * F * (thetaM θ)ᵀ).trace
          = ((F * thetaM θ' * F * (thetaM θ)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (thetaM θ * Fᵀ * (thetaM θ')ᵀ * Fᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (F * thetaM θ * F * (thetaM θ')ᵀ).trace := by
            rw [hF.eq]
            simpa only [Matrix.mul_assoc] using
              Matrix.trace_mul_cycle (thetaM θ) (F * (thetaM θ')ᵀ) F
    have hHsym : thetaC θ' ⬝ᵥ (H *ᵥ thetaC θ) = thetaC θ ⬝ᵥ (H *ᵥ thetaC θ') := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hH.eq]
    have hGsym : thetaV θ' ⬝ᵥ (G *ᵥ thetaV θ) = thetaV θ ⬝ᵥ (G *ᵥ thetaV θ') := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hG.eq]
    change objF α β γ F H G θ - objF α β γ F H G θ' =
      (1 / 2 : ℝ) * objF_fderiv α β γ F H G (θ + θ') (θ - θ')
    rw [objF_def, objF_def, objF_fderiv_apply_of_isSymm α β γ hF hH hG]
    simp only [thetaP_add, thetaP_sub, thetaM_add, thetaM_sub, thetaC_add, thetaC_sub,
      thetaV_add, thetaV_sub, add_dotProduct, dotProduct_sub, Matrix.mul_add, Matrix.add_mul,
      Matrix.transpose_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mulVec_sub, dotProduct_comm (thetaP θ') (thetaP θ), htr, hHsym, hGsym]
    ring
  refine ⟨‖L‖ * μ + 1, by positivity, fun θ hθ θ' hθ' ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hθ hθ'
  rw [hdiff θ θ', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : |L (θ + θ') (θ - θ')| ≤ ‖L‖ * ‖θ + θ'‖ * ‖θ - θ'‖ := by
    calc |L (θ + θ') (θ - θ')| = ‖L (θ + θ') (θ - θ')‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L (θ + θ')‖ * ‖θ - θ'‖ := (L (θ + θ')).le_opNorm (θ - θ')
      _ ≤ (‖L‖ * ‖θ + θ'‖) * ‖θ - θ'‖ :=
            mul_le_mul_of_nonneg_right (L.le_opNorm (θ + θ')) (norm_nonneg _)
      _ = ‖L‖ * ‖θ + θ'‖ * ‖θ - θ'‖ := rfl
  have hsum : ‖θ + θ'‖ ≤ 2 * μ := le_trans (norm_add_le θ θ') (by linarith)
  have h2 : ‖L‖ * ‖θ + θ'‖ * ‖θ - θ'‖ ≤ ‖L‖ * (2 * μ) * ‖θ - θ'‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (norm_nonneg L)) (norm_nonneg _)
  nlinarith [norm_nonneg (θ - θ')]

private lemma exists_lipschitz_blockD_loewner
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ LD : ℝ, 0 < LD ∧
      ∀ ϑ ∈ Metric.closedBall (0 : Theta N n) μ,
        ∀ θ ∈ Metric.closedBall (0 : Theta N n) μ,
          ∀ θ' ∈ Metric.closedBall (0 : Theta N n) μ,
            blockD F H G xDot u ϑ θ' - blockD F H G xDot u ϑ θ ≤
              (LD * ‖θ - θ'‖) • (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ) := by
  let cx : Fin N → Fin n ⊕ Fin 1 → Fin n ⊕ Fin 1 → ℝ := fun i a b ↦
    ∑ k : Fin n ⊕ Fin 1, ‖entryCLM' (lmiX_clm F i) k a‖ * ‖entryCLM' (lmiX_clm F i) k b‖
  let cy : Fin N → Fin n ⊕ Fin 1 → Fin n ⊕ Fin 1 → ℝ := fun i a b ↦
    ∑ k : Fin n ⊕ Fin 1, ‖entryCLM' (lmiY_clm H i) k a‖ * ‖entryCLM' (lmiY_clm H i) k b‖
  let cTerm : Fin N → Fin n ⊕ Fin 1 → Fin n ⊕ Fin 1 → ℝ := fun i a b ↦ cx i a b + cy i a b
  have hcx_nn : ∀ i a b, 0 ≤ cx i a b := fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcy_nn : ∀ i a b, 0 ≤ cy i a b := fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcTerm_nn : ∀ i a b, 0 ≤ cTerm i a b := fun i a b ↦ add_nonneg (hcx_nn i a b) (hcy_nn i a b)
  let C : ℝ := ∑ i : Fin N, ∑ a : Fin n ⊕ Fin 1, ∑ b : Fin n ⊕ Fin 1, cTerm i a b
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      hcTerm_nn i a b
  let K : ℝ := 4 * μ * C
  have hK_nn : 0 ≤ K := by positivity
  let LD : ℝ := (Fintype.card (Fin n ⊕ Fin 1) : ℝ) * K + 1
  have hLD_pos : 0 < LD := by positivity
  refine ⟨LD, hLD_pos, fun ϑ hϑ θ hθ θ' hθ' ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hϑ hθ hθ'
  have hsub_eq : blockD F H G xDot u ϑ θ' - blockD F H G xDot u ϑ θ =
      Matrix.fromBlocks
        (Matrix.blockDiagonal fun i : Fin N ↦
          lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) -
            lmiAk F H i (thetaM θ') (thetaC θ') (thetaM ϑ) (thetaC ϑ))
        0 0 0 := by
    rw [lmiAk_eq_subproblem_block, lmiAk_eq_subproblem_block, fromBlocks_sub_eq,
      ← Matrix.blockDiagonal_sub]
    simp only [sub_self]
    congr 1; congr 1; funext i; simp only [Pi.sub_apply]; abel
  have hsym_block : ∀ i : Fin N,
      (lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) -
        lmiAk F H i (thetaM θ') (thetaC θ') (thetaM ϑ) (thetaC ϑ)).IsSymm := by
    intro i
    have hD_sym : (blockD F H G xDot u ϑ θ' - blockD F H G xDot u ϑ θ).IsSymm :=
      ((isPsdConvexOn_blockD_fst F H G xDot u θ').isSymm (Set.mem_univ ϑ)).sub
        ((isPsdConvexOn_blockD_fst F H G xDot u θ).isSymm (Set.mem_univ ϑ))
    rw [hsub_eq] at hD_sym
    ext a b
    simpa [Matrix.IsSymm, Matrix.transpose_apply, Matrix.blockDiagonal_apply] using
      congr_fun (congr_fun hD_sym (.inl (a, i))) (.inl (b, i))
  have hbound : ∀ (i : Fin N) (a b : Fin n ⊕ Fin 1),
      |(lmiAk F H i (thetaM θ) (thetaC θ) (thetaM ϑ) (thetaC ϑ) -
          lmiAk F H i (thetaM θ') (thetaC θ') (thetaM ϑ) (thetaC ϑ)) a b| ≤
        K * ‖θ - θ'‖ := by
    intro i a b
    rw [lmiAk_sub_lmiAk_eq]
    have h1 : |((lmiX_clm F i (ϑ - θ))ᵀ * lmiX_clm F i (θ - θ')) a b| ≤
        cx i a b * ‖ϑ - θ‖ * ‖θ - θ'‖ := abs_mat_prod_entry_le (lmiX_clm F i) (ϑ - θ) (θ - θ') a b
    have h2 : |((lmiX_clm F i (θ - θ'))ᵀ * lmiX_clm F i (ϑ - θ')) a b| ≤
        cx i a b * ‖θ - θ'‖ * ‖ϑ - θ'‖ := abs_mat_prod_entry_le (lmiX_clm F i) (θ - θ') (ϑ - θ') a b
    have h3 : |((lmiY_clm H i (ϑ - θ))ᵀ * lmiY_clm H i (θ - θ')) a b| ≤
        cy i a b * ‖ϑ - θ‖ * ‖θ - θ'‖ := abs_mat_prod_entry_le (lmiY_clm H i) (ϑ - θ) (θ - θ') a b
    have h4 : |((lmiY_clm H i (θ - θ'))ᵀ * lmiY_clm H i (ϑ - θ')) a b| ≤
        cy i a b * ‖θ - θ'‖ * ‖ϑ - θ'‖ := abs_mat_prod_entry_le (lmiY_clm H i) (θ - θ') (ϑ - θ') a b
    have hnorm1 : ‖ϑ - θ‖ ≤ 2 * μ := le_trans (norm_sub_le ϑ θ) (by linarith)
    have hnorm2 : ‖ϑ - θ'‖ ≤ 2 * μ := le_trans (norm_sub_le ϑ θ') (by linarith)
    have hc_le : cTerm i a b ≤ C := by
      have h1' : cTerm i a b ≤ ∑ b' : Fin n ⊕ Fin 1, cTerm i a b' :=
        Finset.single_le_sum (f := fun b' ↦ cTerm i a b') (fun b' _ ↦ hcTerm_nn i a b')
          (Finset.mem_univ b)
      have h2' : ∑ b' : Fin n ⊕ Fin 1, cTerm i a b' ≤
          ∑ a' : Fin n ⊕ Fin 1, ∑ b' : Fin n ⊕ Fin 1, cTerm i a' b' :=
        Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin n ⊕ Fin 1, cTerm i a' b')
          (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hcTerm_nn i a' b') (Finset.mem_univ a)
      have h3' : ∑ a' : Fin n ⊕ Fin 1, ∑ b' : Fin n ⊕ Fin 1, cTerm i a' b' ≤ C :=
        Finset.single_le_sum
          (f := fun i' ↦ ∑ a' : Fin n ⊕ Fin 1, ∑ b' : Fin n ⊕ Fin 1, cTerm i' a' b')
          (fun i' _ ↦ Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hcTerm_nn i' a' b')
          (Finset.mem_univ i)
      linarith
    have htri : |(((lmiX_clm F i (ϑ - θ))ᵀ * lmiX_clm F i (θ - θ') +
          (lmiX_clm F i (θ - θ'))ᵀ * lmiX_clm F i (ϑ - θ')) +
        ((lmiY_clm H i (ϑ - θ))ᵀ * lmiY_clm H i (θ - θ') +
          (lmiY_clm H i (θ - θ'))ᵀ * lmiY_clm H i (ϑ - θ'))) a b| ≤
        |((lmiX_clm F i (ϑ - θ))ᵀ * lmiX_clm F i (θ - θ')) a b| +
        |((lmiX_clm F i (θ - θ'))ᵀ * lmiX_clm F i (ϑ - θ')) a b| +
        |((lmiY_clm H i (ϑ - θ))ᵀ * lmiY_clm H i (θ - θ')) a b| +
        |((lmiY_clm H i (θ - θ'))ᵀ * lmiY_clm H i (ϑ - θ')) a b| := by
      simp only [Matrix.add_apply]
      have ha1 := abs_add_le
        (((lmiX_clm F i (ϑ - θ))ᵀ * lmiX_clm F i (θ - θ')) a b +
          ((lmiX_clm F i (θ - θ'))ᵀ * lmiX_clm F i (ϑ - θ')) a b)
        (((lmiY_clm H i (ϑ - θ))ᵀ * lmiY_clm H i (θ - θ')) a b +
          ((lmiY_clm H i (θ - θ'))ᵀ * lmiY_clm H i (ϑ - θ')) a b)
      have ha2 := abs_add_le
        (((lmiX_clm F i (ϑ - θ))ᵀ * lmiX_clm F i (θ - θ')) a b)
        (((lmiX_clm F i (θ - θ'))ᵀ * lmiX_clm F i (ϑ - θ')) a b)
      have ha3 := abs_add_le
        (((lmiY_clm H i (ϑ - θ))ᵀ * lmiY_clm H i (θ - θ')) a b)
        (((lmiY_clm H i (θ - θ'))ᵀ * lmiY_clm H i (ϑ - θ')) a b)
      linarith
    have hnn := norm_nonneg (θ - θ')
    have hsum_le : cx i a b * ‖ϑ - θ‖ * ‖θ - θ'‖ + cx i a b * ‖θ - θ'‖ * ‖ϑ - θ'‖ +
        cy i a b * ‖ϑ - θ‖ * ‖θ - θ'‖ + cy i a b * ‖θ - θ'‖ * ‖ϑ - θ'‖ ≤ K * ‖θ - θ'‖ := calc
      cx i a b * ‖ϑ - θ‖ * ‖θ - θ'‖ + cx i a b * ‖θ - θ'‖ * ‖ϑ - θ'‖ +
          cy i a b * ‖ϑ - θ‖ * ‖θ - θ'‖ + cy i a b * ‖θ - θ'‖ * ‖ϑ - θ'‖
          = cTerm i a b * (‖ϑ - θ‖ + ‖ϑ - θ'‖) * ‖θ - θ'‖ := by dsimp only [cTerm]; ring
      _ ≤ cTerm i a b * (4 * μ) * ‖θ - θ'‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (hcTerm_nn i a b)) hnn
      _ ≤ C * (4 * μ) * ‖θ - θ'‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_le (by positivity)) hnn
      _ = K * ‖θ - θ'‖ := by dsimp only [K]; ring
    linarith
  rw [hsub_eq, one_blockIdx_eq, Matrix.fromBlocks_smul, Matrix.le_iff,
    fromBlocks_sub_eq, ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_sub]
  simp only [smul_zero, sub_zero]
  refine posSemidef_fromBlocks_diag
    (blockDiagonal_posSemidef_of_forall (κ := Fin n ⊕ Fin 1) fun i : Fin N ↦ ?_)
    ((Matrix.PosSemidef.one (n := Fin N × Fin n)).smul
      (mul_nonneg hLD_pos.le (norm_nonneg (θ - θ'))))
  have hle_i := le_card_mul_bound_smul_one_of_abs_le (hsym_block i)
    (mul_nonneg hK_nn (norm_nonneg _)) (hbound i)
  have hle_LD : ((Fintype.card (Fin n ⊕ Fin 1) : ℝ) * (K * ‖θ - θ'‖)) •
        (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) ≤
      (LD * ‖θ - θ'‖) • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (by dsimp only [LD]; nlinarith [norm_nonneg (θ - θ')])
  exact Matrix.le_iff.mp (le_trans hle_i hle_LD)

end PrivateHelpers

/-! ### 1. Algorithm Map, Iterates, and Compactness of the Sublevel Set -/

section AlgorithmMapAndSublevel

variable {N n : ℕ}

/-- Every convexified subproblem feasible set `subproblemSet` is nonempty. -/
theorem nonempty_subproblemSet (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    (subproblemSet F H G xDot u θ).Nonempty :=
  let ⟨ϑ, _, hmem⟩ := exists_strictly_feasible_subproblemSet F H G xDot u θ
  ⟨ϑ, hmem⟩

/-- Diagonal identity `D(θ, θ) = B(θ) - A(θ)`. -/
@[simp]
theorem blockD_self (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    blockD F H G xDot u θ θ = blockB F H θ - blockA F H G xDot u θ := by
  rw [blockD_def, sub_self, map_zero, sub_zero]

/-- Self-membership in `subproblemSet` coincides with membership in `feasibleSet`. -/
theorem mem_subproblemSet_self_iff {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ : Theta N n} :
    θ ∈ subproblemSet F H G xDot u θ ↔ θ ∈ feasibleSet F H G xDot u := by
  rw [mem_subproblemSet_iff, blockD_self, mem_feasibleSet_iff]

/-- Equivalence between `sublevelSet` membership and feasibility plus objective sublevel bound. -/
theorem mem_sublevelSet_iff_feasible {α β γ : ℝ}
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ₀ θ : Theta N n} :
    θ ∈ sublevelSet α β γ F H G xDot u θ₀ ↔
      θ ∈ feasibleSet F H G xDot u ∧ objF α β γ F H G θ ≤ objF α β γ F H G θ₀ := by
  rw [mem_sublevelSet_iff, mem_subproblemSet_self_iff]

/-- The algorithm update map `S(θ) = argmin_{ϑ ∈ C(θ)} f(ϑ)`, well-defined by uniqueness of the
minimizer when `F, H, G` are positive definite and `α, β, γ > 0`. -/
def algMap [NeZero N] [NeZero n] {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) : Theta N n :=
  Classical.choose
    (existsUnique_isMinOn_subproblemSet_of_posDef hα hβ hγ hF hH hG xDot u θ)

/-- The algorithm update `algMap θ` lies in the convexified subproblem set `subproblemSet θ`. -/
theorem algMap_mem_subproblemSet [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    algMap hα hβ hγ hF hH hG xDot u θ ∈ subproblemSet F H G xDot u θ :=
  (Classical.choose_spec
    (existsUnique_isMinOn_subproblemSet_of_posDef hα hβ hγ hF hH hG xDot u θ)).1.1

/-- The algorithm update `algMap θ` globally minimizes `objF` on `subproblemSet θ`. -/
theorem isMinOn_algMap [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    IsMinOn (objF α β γ F H G) (subproblemSet F H G xDot u θ)
      (algMap hα hβ hγ hF hH hG xDot u θ) :=
  (Classical.choose_spec
    (existsUnique_isMinOn_subproblemSet_of_posDef hα hβ hγ hF hH hG xDot u θ)).1.2

/-- Uniqueness characterization: any minimizer of `objF` on `subproblemSet θ` equals `algMap θ`. -/
theorem algMap_eq_of_isMinOn [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) {θ ϑ : Theta N n}
    (hϑ_mem : ϑ ∈ subproblemSet F H G xDot u θ)
    (hϑ_min : IsMinOn (objF α β γ F H G) (subproblemSet F H G xDot u θ) ϑ) :
    algMap hα hβ hγ hF hH hG xDot u θ = ϑ :=
  ((Classical.choose_spec
    (existsUnique_isMinOn_subproblemSet_of_posDef hα hβ hγ hF hH hG xDot u θ)).2 ϑ
    ⟨hϑ_mem, hϑ_min⟩).symm

/-- Fixed-point iterate sequence generated by the sequential SDP algorithm from `θ₀`. -/
def algSeq [NeZero N] [NeZero n] {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ₀ : Theta N n) : ℕ → Theta N n
  | 0 => θ₀
  | k + 1 => algMap hα hβ hγ hF hH hG xDot u (algSeq hα hβ hγ hF hH hG xDot u θ₀ k)

/-- Initial iterate of `algSeq`. -/
@[simp]
theorem algSeq_zero [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) :
    algSeq hα hβ hγ hF hH hG xDot u θ₀ 0 = θ₀ := by
  rfl

/-- Successor step of `algSeq`. -/
@[simp]
theorem algSeq_succ [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) (k : ℕ) :
    algSeq hα hβ hγ hF hH hG xDot u θ₀ (k + 1) =
      algMap hα hβ hγ hF hH hG xDot u (algSeq hα hβ hγ hF hH hG xDot u θ₀ k) := by
  rfl

/-- Any feasible initial point `θ₀` lies in its own feasible sublevel set `sublevelSet`. -/
theorem mem_sublevelSet_self (α β γ : ℝ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ₀ : Theta N n}
    (hθ₀ : θ₀ ∈ feasibleSet F H G xDot u) :
    θ₀ ∈ sublevelSet α β γ F H G xDot u θ₀ :=
  mem_sublevelSet_iff_feasible.mpr ⟨hθ₀, le_rfl⟩

/-- The feasible sublevel set `sublevelSet` is compact when `F, H, G` are positive definite and
`α, β, γ > 0`. -/
theorem isCompact_sublevelSet [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) :
    IsCompact (sublevelSet α β γ F H G xDot u θ₀) := by
  have hclosed : IsClosed (sublevelSet α β γ F H G xDot u θ₀) := by
    rw [show sublevelSet α β γ F H G xDot u θ₀ =
        feasibleSet F H G xDot u ∩ {θ | objF α β γ F H G θ ≤ objF α β γ F H G θ₀} by
      ext θ; exact mem_sublevelSet_iff_feasible]
    exact (isClosed_feasibleSet F H G xDot u).inter
      (isClosed_le (continuous_objF α β γ F H G) continuous_const)
  have hbdd : Bornology.IsBounded (sublevelSet α β γ F H G xDot u θ₀) := by
    set ρ := rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian
    have hρ : 0 < ρ := rhoF_pos hα hβ hγ hF hH hG
    rw [Metric.isBounded_iff_subset_closedBall (0 : Theta N n)]
    refine ⟨√(max 0 (objF α β γ F H G θ₀) / ρ), fun θ hθ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle := le_trans (rhoF_mul_norm_sq_le_objF hα hβ hγ hF hH hG θ)
      (le_trans (mem_sublevelSet_iff.mp hθ).2 (le_max_right 0 _))
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hρ).mpr (by linarith))
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

end AlgorithmMapAndSublevel

/-! ### 2. Monotonicity, Quadratic Growth, and Sublevel Invariance -/

section Monotonicity

variable {N n : ℕ}

/-- Every point `ϑ` feasible for a convexified subproblem `subproblemSet θ` is feasible for the
original problem (`ϑ ∈ subproblemSet ϑ`). -/
theorem mem_subproblemSet_self_of_mem_subproblemSet
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ ϑ : Theta N n}
    (hϑ : ϑ ∈ subproblemSet F H G xDot u θ) :
    ϑ ∈ subproblemSet F H G xDot u ϑ := by
  rw [mem_subproblemSet_iff] at hϑ ⊢
  rw [blockD_self]
  have hlin := (isPsdConvexOn_blockA F H G xDot u).add_fderiv_sub_le
    (hasFDerivAt_blockA F H G xDot u θ) ϑ
  have hstep : blockB F H ϑ - blockA F H G xDot u ϑ ≤ blockD F H G xDot u ϑ θ := by
    rw [blockD_def, ← sub_add_eq_sub_sub]
    exact sub_le_sub_left_loewner hlin
  exact le_trans hstep hϑ

/-- Self-feasibility of the update: `algMap θ` is feasible for the next subproblem
`subproblemSet (algMap θ)` (and thus feasible for the original problem). -/
theorem lem_monotone_mem_subproblemSet_self [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    algMap hα hβ hγ hF hH hG xDot u θ ∈
      subproblemSet F H G xDot u (algMap hα hβ hγ hF hH hG xDot u θ) :=
  mem_subproblemSet_self_of_mem_subproblemSet
    (algMap_mem_subproblemSet hα hβ hγ hF hH hG xDot u θ)

/-- Quadratic growth of `objF` around the subproblem minimizer `algMap θ` over
`subproblemSet θ`. -/
theorem lem_monotone_quadratic_growth [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ ϑ : Theta N n) (hϑ : ϑ ∈ subproblemSet F H G xDot u θ) :
    objF α β γ F H G (algMap hα hβ hγ hF hH hG xDot u θ) ≤
      objF α β γ F H G ϑ -
        (1 / 2 : ℝ) * rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian *
          ‖ϑ - algMap hα hβ hγ hF hH hG xDot u θ‖ ^ 2 := by
  set s := algMap hα hβ hγ hF hH hG xDot u θ
  set ρ := rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian
  have hs_mem : s ∈ subproblemSet F H G xDot u θ :=
    algMap_mem_subproblemSet hα hβ hγ hF hH hG xDot u θ
  have hs_min : IsMinOn (objF α β γ F H G) (subproblemSet F H G xDot u θ) s :=
    isMinOn_algMap hα hβ hγ hF hH hG xDot u θ
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      objF α β γ F H G s ≤
        objF α β γ F H G ϑ - (1 / 2 : ℝ) * ρ * (1 - t) * ‖ϑ - s‖ ^ 2 := by
    intro t ⟨ht0, ht1⟩
    have hcombo_mem : t • ϑ + (1 - t) • s ∈ subproblemSet F H G xDot u θ :=
      convex_subproblemSet F H G xDot u θ hϑ hs_mem ht0.le (sub_nonneg.mpr ht1) (by ring)
    have hmin_le : objF α β γ F H G s ≤ objF α β γ F H G (t • ϑ + (1 - t) • s) :=
      hs_min hcombo_mem
    have hsc := objF_le_convex_combo_sub_rhoF hα hβ hγ hF hH hG ϑ s
      ht0.le (sub_nonneg.mpr ht1) (by ring)
    have hmul : t * objF α β γ F H G s ≤
        t * (objF α β γ F H G ϑ - (1 / 2 : ℝ) * ρ * (1 - t) * ‖ϑ - s‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht0
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ objF α β γ F H G ϑ - (1 / 2 : ℝ) * ρ * (1 - t) * ‖ϑ - s‖ ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (objF α β γ F H G ϑ - (1 / 2 : ℝ) * ρ * ‖ϑ - s‖ ^ 2)) := by
    have h0 : objF α β γ F H G ϑ - (1 / 2 : ℝ) * ρ * (1 - 0) * ‖ϑ - s‖ ^ 2 =
        objF α β γ F H G ϑ - (1 / 2 : ℝ) * ρ * ‖ϑ - s‖ ^ 2 := by ring
    rw [← h0]
    exact (((continuous_const.sub continuous_id).const_mul ((1 / 2 : ℝ) * ρ)).mul_const
      (‖ϑ - s‖ ^ 2) |> continuous_const.sub).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) hbound)

/-- Sublevel-set invariance: `algMap` maps the feasible sublevel set `sublevelSet` into itself. -/
theorem algMap_mapsTo_sublevelSet [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) :
    ∀ θ ∈ sublevelSet α β γ F H G xDot u θ₀,
      algMap hα hβ hγ hF hH hG xDot u θ ∈ sublevelSet α β γ F H G xDot u θ₀ := by
  intro θ hθ
  rw [mem_sublevelSet_iff] at hθ ⊢
  refine ⟨lem_monotone_mem_subproblemSet_self hα hβ hγ hF hH hG xDot u θ, ?_⟩
  have hqg := lem_monotone_quadratic_growth hα hβ hγ hF hH hG xDot u θ θ hθ.1
  have hρ := rhoF_pos hα hβ hγ hF hH hG
  nlinarith [sq_nonneg ‖θ - algMap hα hβ hγ hF hH hG xDot u θ‖, hθ.2]

/-- Strict descent: `algMap` strictly decreases `objF` at every non-fixed point in
`sublevelSet`. -/
theorem algMap_strict_monotone [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) :
    ∀ θ ∈ sublevelSet α β γ F H G xDot u θ₀,
      algMap hα hβ hγ hF hH hG xDot u θ ≠ θ →
        objF α β γ F H G (algMap hα hβ hγ hF hH hG xDot u θ) < objF α β γ F H G θ := by
  intro θ hθ hne
  have hqg := lem_monotone_quadratic_growth hα hβ hγ hF hH hG xDot u θ θ
    (mem_sublevelSet_iff.mp hθ).1
  have hρ := rhoF_pos hα hβ hγ hF hH hG
  have hnorm_pos : 0 < ‖θ - algMap hα hβ hγ hF hH hG xDot u θ‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  nlinarith [sq_pos_of_pos hnorm_pos]

end Monotonicity

/-! ### 3. Uniform Interior Feasibility and Quantitative Interior Approximation -/

section UniformInteriorAndDensity

variable {N n : ℕ}

/-- Uniform strict interior point: there exists `θBar` such that `D(θBar, θ) ≤ -I` for all
`θ ∈ sublevelSet`. -/
theorem lem_bar_vartheta [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) :
    ∃ θBar : Theta N n, ∀ θ ∈ sublevelSet α β γ F H G xDot u θ₀,
      blockD F H G xDot u θBar θ ≤ -(1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ) := by
  let S : Fin N → Theta N n → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fun i θ ↦
    lmiB F H i 1 0 - lmiAk F H i (thetaM θ) (thetaC θ) 1 0 - lmiZ G xDot u i 0
  let g : Theta N n → ℝ := fun θ ↦
    ∑ i : Fin N, ∑ a : Fin n ⊕ Fin 1, ∑ b : Fin n ⊕ Fin 1, |S i θ a b|
  have hg_cont : Continuous g := by
    have hEntry : ∀ (i : Fin N) (a b : Fin n ⊕ Fin 1),
        Continuous (fun θ : Theta N n ↦ |S i θ a b|) := fun i a b ↦ by
      have heq : (fun θ : Theta N n ↦ S i θ a b) =
          fun θ ↦ lmiB F H i 1 0 a b - lmiAk F H i (thetaM θ) (thetaC θ) 1 0 a b -
            lmiZ G xDot u i 0 a b := by
        funext θ; simp [S]
      exact ((continuous_const.sub (continuous_lmiAk_entry F H i 1 0 a b)).sub
        continuous_const).abs.congr (fun θ ↦ congrArg abs (congrFun heq θ).symm)
    dsimp only [g]
    fun_prop
  obtain ⟨C, hC_nn, hC_bound⟩ :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ sublevelSet α β γ F H G xDot u θ₀, g θ ≤ C := by
    by_cases hne : (sublevelSet α β γ F H G xDot u θ₀).Nonempty
    · obtain ⟨θm, _, hmax⟩ := (isCompact_sublevelSet hα hβ hγ hF hH hG xDot u θ₀).exists_isMaxOn
        hne hg_cont.continuousOn
      refine ⟨max 0 (g θm), le_max_left _ _, fun θ hθ ↦ le_trans (hmax hθ) (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun θ hθ ↦ by simp [hne] at hθ⟩
  let pBar : ℝ := (Fintype.card (Fin n ⊕ Fin 1) : ℝ) * C + 1
  let θBar : Theta N n := mkTheta (fun _ ↦ pBar) 1 0 0
  refine ⟨θBar, fun θ hθ ↦ ?_⟩
  have hsym_S : ∀ i : Fin N, (S i θ).IsSymm := by
    intro i
    have hD_sym := (isPsdConvexOn_blockD_fst F H G xDot u θ).isSymm (Set.mem_univ (mkTheta 0 1 0 0))
    rw [lmiAk_eq_subproblem_block] at hD_sym
    ext a b
    simpa [S, Matrix.IsSymm, Matrix.transpose_apply, Matrix.blockDiagonal_apply,
      thetaP_mkTheta, thetaM_mkTheta, thetaC_mkTheta, thetaV_mkTheta] using
      congr_fun (congr_fun hD_sym (.inl (a, i))) (.inl (b, i))
  have hbound_S : ∀ (i : Fin N) (a b : Fin n ⊕ Fin 1), |S i θ a b| ≤ C := by
    intro i a b
    have h1 : |S i θ a b| ≤ ∑ b' : Fin n ⊕ Fin 1, |S i θ a b'| :=
      Finset.single_le_sum (f := fun b' ↦ |S i θ a b'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b' : Fin n ⊕ Fin 1, |S i θ a b'| ≤
        ∑ a' : Fin n ⊕ Fin 1, ∑ b' : Fin n ⊕ Fin 1, |S i θ a' b'| :=
      Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin n ⊕ Fin 1, |S i θ a' b'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
    have h3 : (∑ a' : Fin n ⊕ Fin 1, ∑ b' : Fin n ⊕ Fin 1, |S i θ a' b'|) ≤ g θ :=
      Finset.single_le_sum
        (f := fun i' ↦ ∑ a' : Fin n ⊕ Fin 1, ∑ b' : Fin n ⊕ Fin 1, |S i' θ a' b'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    linarith [hC_bound θ hθ]
  rw [lmiAk_eq_subproblem_block, one_blockIdx_eq, Matrix.fromBlocks_neg,
    ← Matrix.blockDiagonal_neg, Matrix.le_iff, fromBlocks_sub_eq, ← Matrix.blockDiagonal_sub]
  simp only [neg_zero, sub_zero, sub_neg_eq_add, θBar, thetaP_mkTheta, thetaM_mkTheta,
    thetaC_mkTheta, thetaV_mkTheta, Matrix.transpose_one]
  refine posSemidef_fromBlocks_diag (blockDiagonal_posSemidef_of_forall fun i ↦ ?_) ?_
  · simp only [Pi.sub_apply, Pi.neg_apply]
    have hrew : -(1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ) -
        (lmiB F H i 1 0 - lmiAk F H i (thetaM θ) (thetaC θ) 1 0 - lmiZ G xDot u i 0 - pBar • 1) =
        ((Fintype.card (Fin n ⊕ Fin 1) : ℝ) * C) • 1 - S i θ := by
      dsimp only [pBar, S]; rw [add_smul, one_smul]; abel
    rw [hrew]
    exact Matrix.le_iff.mp (le_card_mul_bound_smul_one_of_abs_le (hsym_S i) hC_nn (hbound_S i))
  · have h1 : -(1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) + (1 + 1) = 1 := by abel
    rw [h1]
    exact Matrix.PosSemidef.one

/-- Quantitative interior approximation on `sublevelSet`: for every `ε ∈ (0, 1]` and
`θ ∈ sublevelSet`, there exists `ϑ ∈ closedBall 0 μ` satisfying `D(ϑ, θ) ≤ -ε I` and
`‖ϑ - algMap θ‖ ≤ 2 ε μ`. -/
theorem lem_dense [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n)
    {θBar : Theta N n}
    (hθBar : ∀ θ ∈ sublevelSet α β γ F H G xDot u θ₀,
      blockD F H G xDot u θBar θ ≤ -(1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ))
    {μ : ℝ} (hμ_bar : ‖θBar‖ ≤ μ)
    (hμ_sub : ∀ ϑ ∈ sublevelSet α β γ F H G xDot u θ₀, ‖ϑ‖ ≤ μ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {θ : Theta N n} (hθ : θ ∈ sublevelSet α β γ F H G xDot u θ₀) :
    ∃ ϑ ∈ Metric.closedBall (0 : Theta N n) μ,
      blockD F H G xDot u ϑ θ ≤ -(ε • (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ)) ∧
        ‖ϑ - algMap hα hβ hγ hF hH hG xDot u θ‖ ≤ 2 * ε * μ := by
  set s := algMap hα hβ hγ hF hH hG xDot u θ
  let ϑ : Theta N n := ε • θBar + (1 - ε) • s
  have hs_sub : s ∈ sublevelSet α β γ F H G xDot u θ₀ :=
    algMap_mapsTo_sublevelSet hα hβ hγ hF hH hG xDot u θ₀ θ hθ
  have hs_norm : ‖s‖ ≤ μ := hμ_sub s hs_sub
  have hε0 : 0 ≤ ε := hε.1.le
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  refine ⟨ϑ, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖ϑ‖ ≤ ‖ε • θBar‖ + ‖(1 - ε) • s‖ := norm_add_le _ _
      _ = ε * ‖θBar‖ + (1 - ε) * ‖s‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hε0, Real.norm_of_nonneg h1ε]
      _ ≤ ε * μ + (1 - ε) * μ := by nlinarith
      _ = μ := by ring
  · have hconv := (isPsdConvexOn_blockD_fst F H G xDot u θ).le_combo
      (Set.mem_univ θBar) (Set.mem_univ s) hε0 h1ε (by ring)
    have h1 : ε • blockD F H G xDot u θBar θ ≤
        -(ε • (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ)) := by
      simpa only [smul_neg] using smul_le_smul_loewner hε0 (hθBar θ hθ)
    have h2 : (1 - ε) • blockD F H G xDot u s θ ≤ 0 := by
      simpa only [smul_zero] using smul_le_smul_loewner h1ε
        (mem_subproblemSet_iff.mp (algMap_mem_subproblemSet hα hβ hγ hF hH hG xDot u θ))
    have h3 : ε • blockD F H G xDot u θBar θ + (1 - ε) • blockD F H G xDot u s θ ≤
        -(ε • (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ)) := by
      simpa only [add_zero] using add_le_add_loewner h1 h2
    exact le_trans hconv h3
  · have hsub : ϑ - s = ε • (θBar - s) := by dsimp only [ϑ]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hε0]
    have htri : ‖θBar - s‖ ≤ 2 * μ := le_trans (norm_sub_le θBar s) (by linarith)
    nlinarith

end UniformInteriorAndDensity

/-! ### 4. Uniform Continuity and Continuity of the Algorithm Map -/

section ContinuityOfAlgMap

variable {N n : ℕ}

/-- Uniform continuity of the algorithm map `algMap` on `sublevelSet`. -/
theorem lem_continuous_algMap [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) :
    UniformContinuousOn (algMap hα hβ hγ hF hH hG xDot u)
      (sublevelSet α β γ F H G xDot u θ₀) := by
  set S := algMap hα hβ hγ hF hH hG xDot u
  set K := sublevelSet α β γ F H G xDot u θ₀
  set ρ := rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian
  have hρ : 0 < ρ := rhoF_pos hα hβ hγ hF hH hG
  obtain ⟨θBar, hθBar⟩ := lem_bar_vartheta hα hβ hγ hF hH hG xDot u θ₀
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Theta N n)).mp
    (isCompact_sublevelSet hα hβ hγ hF hH hG xDot u θ₀).isBounded
  set μ : ℝ := max 1 (max ‖θBar‖ R)
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμ_bar : ‖θBar‖ ≤ μ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hμ_sub : ∀ ϑ ∈ K, ‖ϑ‖ ≤ μ := fun ϑ hϑ ↦ by
    have hle : ‖ϑ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hϑ
    exact le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨Lf, hLf, hLipF⟩ := exists_lipschitz_objF α β γ
    (Matrix.isHermitian_iff_isSymm.mp hF.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian) hμ_pos.le
  obtain ⟨LD, hLD, hLipD⟩ := exists_lipschitz_blockD_loewner F H G xDot u hμ_pos.le
  have hmain : ∀ {δ : ℝ}, 0 < δ → δ * LD ≤ 1 →
      ∀ {θ θ' : Theta N n}, θ ∈ K → θ' ∈ K → ‖θ - θ'‖ < δ →
        objF α β γ F H G (S θ) ≤ objF α β γ F H G (S θ') →
          ‖S θ - S θ'‖ ≤ 2 * δ * μ * LD + 2 * √(δ * μ * (Lf / ρ) * LD) := by
    intro δ hδ hδLD θ θ' hθ hθ' hdist hfle
    obtain ⟨ϑ, hϑ_ball, hϑ_D, hϑ_near⟩ := lem_dense hα hβ hγ hF hH hG xDot u θ₀
      hθBar hμ_bar hμ_sub ⟨mul_pos hδ hLD, hδLD⟩ hθ
    have hθ_ball : θ ∈ Metric.closedBall (0 : Theta N n) μ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hμ_sub θ hθ
    have hθ'_ball : θ' ∈ Metric.closedBall (0 : Theta N n) μ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hμ_sub θ' hθ'
    have hSθ_ball : S θ ∈ Metric.closedBall (0 : Theta N n) μ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hμ_sub (S θ) (algMap_mapsTo_sublevelSet hα hβ hγ hF hH hG xDot u θ₀ θ hθ)
    have hD_le : blockD F H G xDot u ϑ θ' ≤ 0 := by
      have hlip := hLipD ϑ hϑ_ball θ hθ_ball θ' hθ'_ball
      have hsc_le : (LD * ‖θ - θ'‖) • (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ) ≤
          (δ * LD) • (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (by nlinarith)
      have hdiff_le : blockD F H G xDot u ϑ θ' - blockD F H G xDot u ϑ θ ≤
          (δ * LD) • (1 : Matrix (BlockIdx N n) (BlockIdx N n) ℝ) := le_trans hlip hsc_le
      have hadd := add_le_add_loewner hdiff_le hϑ_D
      simpa only [sub_add_cancel, add_neg_cancel] using hadd
    have hϑ_mem' : ϑ ∈ subproblemSet F H G xDot u θ' := mem_subproblemSet_iff.mpr hD_le
    have hqg := lem_monotone_quadratic_growth hα hβ hγ hF hH hG xDot u θ' ϑ hϑ_mem'
    have hf_diff : objF α β γ F H G ϑ - objF α β γ F H G (S θ') ≤ 2 * δ * μ * Lf * LD := by
      have h1 : objF α β γ F H G ϑ - objF α β γ F H G (S θ') ≤
          objF α β γ F H G ϑ - objF α β γ F H G (S θ) := by linarith
      have h2 : objF α β γ F H G ϑ - objF α β γ F H G (S θ) ≤ Lf * ‖ϑ - S θ‖ :=
        le_trans (le_abs_self _) (hLipF ϑ hϑ_ball (S θ) hSθ_ball)
      nlinarith
    have hsq_le : ‖ϑ - S θ'‖ ^ 2 ≤ (2 * √(δ * μ * (Lf / ρ) * LD)) ^ 2 := by
      have hnn : 0 ≤ δ * μ * (Lf / ρ) * LD := by positivity
      rw [mul_pow, Real.sq_sqrt hnn]
      have hq2 : (1 / 2 : ℝ) * ρ * ‖ϑ - S θ'‖ ^ 2 ≤ 2 * δ * μ * Lf * LD := by linarith
      have hdiv : ‖ϑ - S θ'‖ ^ 2 ≤ (2 * δ * μ * Lf * LD) / ((1 / 2 : ℝ) * ρ) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have heq : (2 * δ * μ * Lf * LD) / ((1 / 2 : ℝ) * ρ) =
          (2 : ℝ) ^ 2 * (δ * μ * (Lf / ρ) * LD) := by field_simp [hρ.ne']
      linarith
    have hnorm' : ‖ϑ - S θ'‖ ≤ 2 * √(δ * μ * (Lf / ρ) * LD) := by
      nlinarith [sq_nonneg (‖ϑ - S θ'‖ - 2 * √(δ * μ * (Lf / ρ) * LD)),
        norm_nonneg (ϑ - S θ'), Real.sqrt_nonneg (δ * μ * (Lf / ρ) * LD)]
    have htri : ‖S θ - S θ'‖ ≤ ‖ϑ - S θ‖ + ‖ϑ - S θ'‖ := by
      have hrew : S θ - S θ' = -(ϑ - S θ) + (ϑ - S θ') := by abel
      rw [hrew]
      simpa only [norm_neg] using norm_add_le (-(ϑ - S θ)) (ϑ - S θ')
    nlinarith
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  let δ : ℝ := min (1 / LD)
    (min (ε / (4 * μ * LD + 1)) (ε ^ 2 * ρ / (16 * μ * Lf * LD + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδLD : δ * LD ≤ 1 := by
    calc δ * LD ≤ (1 / LD) * LD := mul_le_mul_of_nonneg_right (min_le_left _ _) hLD.le
      _ = 1 := one_div_mul_cancel hLD.ne'
  have hterm1 : 2 * δ * μ * LD < ε / 2 := by
    have hδ1 : δ ≤ ε / (4 * μ * LD + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hden : 0 < 4 * μ * LD + 1 := by positivity
    have hmul : δ * (4 * μ * LD + 1) ≤ ε := (le_div_iff₀ hden).mp hδ1
    nlinarith
  have hterm2 : 2 * √(δ * μ * (Lf / ρ) * LD) < ε / 2 := by
    have hδ2 : δ ≤ ε ^ 2 * ρ / (16 * μ * Lf * LD + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hden : 0 < 16 * μ * Lf * LD + 1 := by positivity
    have hmul : δ * (16 * μ * Lf * LD + 1) ≤ ε ^ 2 * ρ := (le_div_iff₀ hden).mp hδ2
    have hlt_sq : δ * μ * (Lf / ρ) * LD < (ε / 4) ^ 2 := by
      have h1 : δ * μ * Lf * LD < ε ^ 2 * ρ / 16 := by nlinarith
      have h2 : δ * μ * (Lf / ρ) * LD = (δ * μ * Lf * LD) / ρ := by ring
      rw [h2, div_lt_iff₀ hρ]
      nlinarith
    have hsqrt : √(δ * μ * (Lf / ρ) * LD) < ε / 4 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / 4)]
      exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
    linarith
  refine ⟨δ, hδ_pos, fun θ hθ θ' hθ' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  rcases le_total (objF α β γ F H G (S θ)) (objF α β γ F H G (S θ')) with hle | hle
  · exact lt_of_le_of_lt (hmain hδ_pos hδLD hθ hθ' hdist hle) (by linarith)
  · have hdist' : ‖θ' - θ‖ < δ := by rwa [norm_sub_rev]
    have hres := hmain hδ_pos hδLD hθ' hθ hdist' hle
    rw [norm_sub_rev] at hres
    linarith

/-- Continuity of the algorithm map `algMap` on `sublevelSet`. -/
theorem continuousOn_algMap [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ₀ : Theta N n) :
    ContinuousOn (algMap hα hβ hγ hF hH hG xDot u)
      (sublevelSet α β γ F H G xDot u θ₀) :=
  (lem_continuous_algMap hα hβ hγ hF hH hG xDot u θ₀).continuousOn

end ContinuityOfAlgMap

/-! ### 5. KKT Stationarity and Global Convergence Theorem -/

section ConvergenceTheorem

variable {N n : ℕ}

/-- Generalized KKT stationarity for the nonlinear SDP problem `min f(θ) s.t. B(θ) - A(θ) ≤ 0`. -/
def IsKKTStationary (α β γ : ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ : Theta N n) : Prop :=
  θ ∈ feasibleSet F H G xDot u ∧
    ∃ Λ : Matrix (BlockIdx N n) (BlockIdx N n) ℝ,
      Λ.PosSemidef ∧
      ((blockB F H θ - blockA F H G xDot u θ) * Λ).trace = 0 ∧
      ∀ d : Theta N n,
        objF_fderiv α β γ F H G θ d +
          ((blockB_fderiv F H θ d - blockA_fderiv F H G u θ d) * Λ).trace = 0

/-- Definitional unfolding of `IsKKTStationary`. -/
theorem isKKTStationary_def (α β γ : ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ : Theta N n) :
    IsKKTStationary α β γ F H G xDot u θ =
      (θ ∈ feasibleSet F H G xDot u ∧
        ∃ Λ : Matrix (BlockIdx N n) (BlockIdx N n) ℝ,
          Λ.PosSemidef ∧
          ((blockB F H θ - blockA F H G xDot u θ) * Λ).trace = 0 ∧
          ∀ d : Theta N n,
            objF_fderiv α β γ F H G θ d +
              ((blockB_fderiv F H θ d - blockA_fderiv F H G u θ d) * Λ).trace = 0) := by
  rfl

/-- Characterization of `IsKKTStationary`. -/
@[simp]
theorem isKKTStationary_iff {α β γ : ℝ}
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ}
    {θ : Theta N n} :
    IsKKTStationary α β γ F H G xDot u θ ↔
      θ ∈ feasibleSet F H G xDot u ∧
        ∃ Λ : Matrix (BlockIdx N n) (BlockIdx N n) ℝ,
          Λ.PosSemidef ∧
          ((blockB F H θ - blockA F H G xDot u θ) * Λ).trace = 0 ∧
          ∀ d : Theta N n,
            objF_fderiv α β γ F H G θ d +
              ((blockB_fderiv F H θ d - blockA_fderiv F H G u θ d) * Λ).trace = 0 := by
  rfl

/-- Exact equivalence between fixed points of `algMap` and KKT stationary points of the compact
nonlinear SDP. -/
theorem algMap_eq_self_iff_isKKTStationary [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) (θ : Theta N n) :
    algMap hα hβ hγ hF hH hG xDot u θ = θ ↔
      IsKKTStationary α β γ F H G xDot u θ := by
  have hSlater : ∃ xHat : Theta N n, (-(blockD F H G xDot u xHat θ)).PosDef :=
    let ⟨xHat, hpd, _⟩ := exists_strictly_feasible_subproblemSet F H G xDot u θ
    ⟨xHat, hpd⟩
  have hconv_f := convexOn_objF hα.le hβ.le hγ.le hF.posSemidef hH.posSemidef hG.posSemidef
  have hf' := hasFDerivAt_objF α β γ F H G θ
  have hD_conv := isPsdConvexOn_blockD_fst F H G xDot u θ
  have hD' := hasFDerivAt_blockD_fst F H G xDot u θ θ
  constructor
  · intro hfix
    have hθ_sub : θ ∈ subproblemSet F H G xDot u θ := by
      have h := algMap_mem_subproblemSet hα hβ hγ hF hH hG xDot u θ
      rwa [hfix] at h
    have hθ_min : IsMinOn (objF α β γ F H G) {x | blockD F H G xDot u x θ ≤ 0} θ := by
      have hmin := isMinOn_algMap hα hβ hγ hF hH hG xDot u θ
      rwa [hfix, show subproblemSet F H G xDot u θ = {x | blockD F H G xDot u x θ ≤ 0} by
        ext x; exact mem_subproblemSet_iff] at hmin
    have hkkt := (Optimization.isMinOn_iff_exists_kkt_of_psdConvex_slater
      hconv_f hf' hD_conv hD' (mem_subproblemSet_iff.mp hθ_sub) hSlater).mp hθ_min
    refine isKKTStationary_iff.mpr ⟨mem_subproblemSet_self_iff.mp hθ_sub, ?_⟩
    simpa only [blockD_self, sub_apply] using hkkt
  · intro hkkt
    obtain ⟨hfeas, hmult⟩ := isKKTStationary_iff.mp hkkt
    have hθ_sub : θ ∈ subproblemSet F H G xDot u θ := mem_subproblemSet_self_iff.mpr hfeas
    have hkkt' : ∃ Λ : Matrix (BlockIdx N n) (BlockIdx N n) ℝ,
        Λ.PosSemidef ∧ (blockD F H G xDot u θ θ * Λ).trace = 0 ∧
        ∀ d : Theta N n, objF_fderiv α β γ F H G θ d +
          ((blockB_fderiv F H θ - blockA_fderiv F H G u θ) d * Λ).trace = 0 := by
      simpa only [blockD_self, sub_apply] using hmult
    have hθ_min := (Optimization.isMinOn_iff_exists_kkt_of_psdConvex_slater
      hconv_f hf' hD_conv hD' (mem_subproblemSet_iff.mp hθ_sub) hSlater).mpr hkkt'
    have hθ_min' : IsMinOn (objF α β γ F H G) (subproblemSet F H G xDot u θ) θ := by
      rwa [show {x | blockD F H G xDot u x θ ≤ 0} = subproblemSet F H G xDot u θ by
        ext x; exact mem_subproblemSet_iff.symm] at hθ_min
    exact algMap_eq_of_isMinOn hα hβ hγ hF hH hG xDot u hθ_sub hθ_min'

/-- **Global convergence of the sequential SDP algorithm**: when `F, H, G` are positive definite,
`α, β, γ > 0`, and `θ₀` is feasible, the cluster-point set of `algSeq` is nonempty, compact,
connected, and consists entirely of KKT stationary points in `sublevelSet`; successive steps vanish
in norm; the objective sequence converges to a common value on all cluster points; and either the
entire sequence converges to a KKT stationary point or its cluster-point set is a nontrivial
continuum of KKT stationary points. -/
theorem thm_convergence [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ₀ : Theta N n) (hθ₀ : θ₀ ∈ feasibleSet F H G xDot u) :
    let seq := algSeq hα hβ hγ hF hH hG xDot u θ₀
    let K := sublevelSet α β γ F H G xDot u θ₀
    (Optimization.clusterSet seq).Nonempty ∧
    IsCompact (Optimization.clusterSet seq) ∧
    IsConnected (Optimization.clusterSet seq) ∧
    (∀ θStar ∈ Optimization.clusterSet seq,
      θStar ∈ K ∧ IsKKTStationary α β γ F H G xDot u θStar) ∧
    Filter.Tendsto (fun k ↦ ‖seq (k + 1) - seq k‖) Filter.atTop (𝓝 0) ∧
    (∃ fStar : ℝ,
      Filter.Tendsto (fun k ↦ objF α β γ F H G (seq k)) Filter.atTop (𝓝 fStar) ∧
      ∀ θStar ∈ Optimization.clusterSet seq, objF α β γ F H G θStar = fStar) ∧
    ((∃ θStar ∈ K, IsKKTStationary α β γ F H G xDot u θStar ∧
        Filter.Tendsto seq Filter.atTop (𝓝 θStar)) ∨
      (Optimization.clusterSet seq).Nontrivial) := by
  dsimp only
  obtain ⟨hne, hcomp, hconn, hsub, hstep, hval, hdich⟩ :=
    Optimization.meyer_monotone_convergence
      (isCompact_sublevelSet hα hβ hγ hF hH hG xDot u θ₀)
      (algMap_mapsTo_sublevelSet hα hβ hγ hF hH hG xDot u θ₀)
      (continuousOn_algMap hα hβ hγ hF hH hG xDot u θ₀)
      (continuous_objF α β γ F H G).continuousOn
      (algMap_strict_monotone hα hβ hγ hF hH hG xDot u θ₀)
      (mem_sublevelSet_self α β γ hθ₀)
      (algSeq_succ hα hβ hγ hF hH hG xDot u θ₀)
  refine ⟨hne, hcomp, hconn, fun θStar hθStar ↦ ?_, ?_, hval, ?_⟩
  · obtain ⟨hK, hfix⟩ := hsub hθStar
    exact ⟨hK, (algMap_eq_self_iff_isKKTStationary hα hβ hγ hF hH hG xDot u θStar).mp hfix⟩
  · simpa only [dist_eq_norm] using hstep
  · rcases hdich with ⟨θStar, hK, hfix, hlim⟩ | hnt
    · exact Or.inl ⟨θStar, hK,
        (algMap_eq_self_iff_isKKTStationary hα hβ hγ hF hH hG xDot u θStar).mp hfix, hlim⟩
    · exact Or.inr hnt

end ConvergenceTheorem

/-! ### 6. Orthogonal Subspace Reduction for Singular Gram Matrices -/

section SubspaceReduction

/-- Orthogonal spectral subspace reduction for a possibly singular positive semidefinite Gram
matrix `A : Matrix κ κ ℝ`: there exist orthonormal column matrices `T₁ : Matrix κ (Fin r) ℝ`
(spanning `im A`) and `T₂ : Matrix κ (Fin s) ℝ` (spanning `ker A`) with `r + s = Fintype.card κ`
such that `A₁ = T₁ᵀ * A * T₁` is positive definite, `T₁ * T₁ᵀ + T₂ * T₂ᵀ = 1`, `A * T₂ = 0`,
`T₂ᵀ * A = 0`, `A = T₁ * A₁ * T₁ᵀ`, and all vector quadratic/linear forms (`v ⬝ᵥ (A *ᵥ v)`,
`A *ᵥ v`) and matrix trace/sandwich forms (`A * M * A`, `(A * M * A * Mᵀ).trace`) reduce exactly
to the positive definite matrix `A₁`. -/
theorem subspace_reduction_gram {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.PosSemidef) :
    ∃ (r s : ℕ) (T₁ : Matrix κ (Fin r) ℝ) (T₂ : Matrix κ (Fin s) ℝ),
      r + s = Fintype.card κ ∧
      T₁ᵀ * T₁ = 1 ∧
      T₂ᵀ * T₂ = 1 ∧
      T₁ᵀ * T₂ = 0 ∧
      T₁ * T₁ᵀ + T₂ * T₂ᵀ = 1 ∧
      T₂ᵀ * A = 0 ∧
      A * T₂ = 0 ∧
      (T₁ᵀ * A * T₁).PosDef ∧
      A = T₁ * (T₁ᵀ * A * T₁) * T₁ᵀ ∧
      (∀ v : κ → ℝ, v = T₁ *ᵥ (T₁ᵀ *ᵥ v) + T₂ *ᵥ (T₂ᵀ *ᵥ v)) ∧
      (∀ (v₁ : Fin r → ℝ) (v₂ : Fin s → ℝ),
        let v := T₁ *ᵥ v₁ + T₂ *ᵥ v₂
        let A₁ := T₁ᵀ * A * T₁
        v ⬝ᵥ (A *ᵥ v) = v₁ ⬝ᵥ (A₁ *ᵥ v₁) ∧ A *ᵥ v = T₁ *ᵥ (A₁ *ᵥ v₁)) ∧
      (∀ M : Matrix κ κ ℝ,
        let M₁ := T₁ᵀ * M * T₁
        let A₁ := T₁ᵀ * A * T₁
        A * M * A = T₁ * (A₁ * M₁ * A₁) * T₁ᵀ ∧
        (A * M * A * Mᵀ).trace = (A₁ * M₁ * A₁ * M₁ᵀ).trace) := by
  classical
  let hH := hA.isHermitian
  let U : Matrix κ κ ℝ := hH.eigenvectorUnitary
  let ev : κ → ℝ := hH.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.spectral_theorem
  let PosIdx := {k : κ // 0 < ev k}
  let KerIdx := {k : κ // ev k = 0}
  let r : ℕ := Fintype.card PosIdx
  let s : ℕ := Fintype.card KerIdx
  let e₁ : Fin r ≃ PosIdx := (Fintype.equivFin PosIdx).symm
  let e₂ : Fin s ≃ KerIdx := (Fintype.equivFin KerIdx).symm
  let T₁ : Matrix κ (Fin r) ℝ := Matrix.of fun i a ↦ U i (e₁ a).1
  let T₂ : Matrix κ (Fin s) ℝ := Matrix.of fun i b ↦ U i (e₂ b).1
  have hrs : r + s = Fintype.card κ := by
    let eSum : PosIdx ⊕ KerIdx ≃ κ :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun k ↦
          if hk : 0 < ev k then Sum.inl ⟨k, hk⟩
          else Sum.inr ⟨k, le_antisymm (not_lt.mp hk) (hA.eigenvalues_nonneg k)⟩
        left_inv := fun x ↦ by
          rcases x with ⟨k, hk⟩ | ⟨k, hk⟩
          · simp [hk]
          · simp [hk]
        right_inv := fun k ↦ by
          by_cases hk : 0 < ev k <;> simp [hk] }
    rw [← Fintype.card_sum, Fintype.card_congr eSum]
  have hT₁_orth : T₁ᵀ * T₁ = 1 := by
    ext a b
    have hmul := congr_fun (congr_fun hUt_mul (e₁ a).1) (e₁ b).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₁, Matrix.of_apply] at hmul ⊢
    rw [hmul, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (e₁ a).1 ≠ (e₁ b).1 := fun h ↦ hab (e₁.injective (Subtype.ext h))
      simp [hab, hne]
  have hT₂_orth : T₂ᵀ * T₂ = 1 := by
    ext a b
    have hmul := congr_fun (congr_fun hUt_mul (e₂ a).1) (e₂ b).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₂, Matrix.of_apply] at hmul ⊢
    rw [hmul, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (e₂ a).1 ≠ (e₂ b).1 := fun h ↦ hab (e₂.injective (Subtype.ext h))
      simp [hab, hne]
  have hT₁T₂ : T₁ᵀ * T₂ = 0 := by
    ext a b
    have hmul := congr_fun (congr_fun hUt_mul (e₁ a).1) (e₂ b).1
    have hne : (e₁ a).1 ≠ (e₂ b).1 := fun h ↦ by
      have hpos := (e₁ a).2
      have hzero := (e₂ b).2
      rw [h] at hpos; linarith
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₁, T₂, Matrix.of_apply,
      Matrix.zero_apply] at hmul ⊢
    rw [hmul, Matrix.one_apply_ne hne]
  have hcompl : T₁ * T₁ᵀ + T₂ * T₂ᵀ = 1 := by
    ext i j
    have hmul := congr_fun (congr_fun hU_mul i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, T₁, T₂,
      Matrix.of_apply] at hmul ⊢
    rw [← hmul]
    have hsum1 : ∑ a : Fin r, U i (e₁ a).1 * U j (e₁ a).1 =
        ∑ k ∈ Finset.univ.filter (fun k : κ ↦ 0 < ev k), U i k * U j k := by
      calc ∑ a : Fin r, U i (e₁ a).1 * U j (e₁ a).1
          = ∑ x : PosIdx, U i x.1 * U j x.1 :=
              Fintype.sum_equiv e₁ _ (fun x : PosIdx ↦ U i x.1 * U j x.1) fun _ ↦ rfl
        _ = ∑ k ∈ Finset.univ.filter (fun k : κ ↦ 0 < ev k), U i k * U j k :=
              (Finset.sum_subtype (Finset.univ.filter fun k : κ ↦ 0 < ev k)
                (fun k ↦ by simp) (fun k ↦ U i k * U j k)).symm
    have hsum2 : ∑ b : Fin s, U i (e₂ b).1 * U j (e₂ b).1 =
        ∑ k ∈ Finset.univ.filter (fun k : κ ↦ ¬ 0 < ev k), U i k * U j k := by
      calc ∑ b : Fin s, U i (e₂ b).1 * U j (e₂ b).1
          = ∑ x : KerIdx, U i x.1 * U j x.1 :=
              Fintype.sum_equiv e₂ _ (fun x : KerIdx ↦ U i x.1 * U j x.1) fun _ ↦ rfl
        _ = ∑ k ∈ Finset.univ.filter (fun k : κ ↦ ¬ 0 < ev k), U i k * U j k :=
              (Finset.sum_subtype (Finset.univ.filter fun k : κ ↦ ¬ 0 < ev k) (fun k ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
                exact ⟨fun hk ↦ le_antisymm hk (hA.eigenvalues_nonneg k), fun hk ↦ hk.le⟩)
                (fun k ↦ U i k * U j k)).symm
    rw [hsum1, hsum2, Finset.sum_filter_add_sum_filter_not]
  have hUtT₁ : ∀ k a, (Uᵀ * T₁) k a = if k = (e₁ a).1 then 1 else 0 := fun k a ↦ by
    have hmul := congr_fun (congr_fun hUt_mul k) (e₁ a).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₁, Matrix.of_apply] at hmul ⊢
    rw [hmul, Matrix.one_apply]
  have hUtT₂ : ∀ k b, (Uᵀ * T₂) k b = if k = (e₂ b).1 then 1 else 0 := fun k b ↦ by
    have hmul := congr_fun (congr_fun hUt_mul k) (e₂ b).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T₂, Matrix.of_apply] at hmul ⊢
    rw [hmul, Matrix.one_apply]
  have hAT₂ : A * T₂ = 0 := by
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc]
    have hd : Matrix.diagonal ev * (Uᵀ * T₂) = 0 := by
      ext k b
      simp only [Matrix.diagonal_mul, hUtT₂, Matrix.zero_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hk
      · subst hk; exact (e₂ b).2
      · rfl
    rw [hd, Matrix.mul_zero]
  have hT₂A : T₂ᵀ * A = 0 := by
    have hAs : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hH
    rw [show T₂ᵀ * A = (Aᵀ * T₂)ᵀ by simp [Matrix.transpose_mul], hAs, hAT₂, Matrix.transpose_zero]
  have hA₁_eq : T₁ᵀ * A * T₁ = Matrix.diagonal (fun a : Fin r ↦ ev (e₁ a).1) := by
    have hT₁U : ∀ a k, (T₁ᵀ * U) a k = if (e₁ a).1 = k then 1 else 0 := fun a k ↦ by
      have hmul := congr_fun (congr_fun hUt_mul (e₁ a).1) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, T₁, Matrix.of_apply] at hmul ⊢
      rw [hmul, Matrix.one_apply]
    rw [hspec]
    have hassoc : T₁ᵀ * (U * Matrix.diagonal ev * Uᵀ) * T₁ =
        (T₁ᵀ * U) * (Matrix.diagonal ev * (Uᵀ * T₁)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    ext a b
    simp only [Matrix.mul_apply, hT₁U, hUtT₁, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (e₁ a).1]
    · simp only [↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (e₁ a).1 ≠ (e₁ b).1 := fun h ↦ hab (e₁.injective (Subtype.ext h))
        simp [hab, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA₁_pd : (T₁ᵀ * A * T₁).PosDef := by
    rw [hA₁_eq]
    exact Matrix.posDef_diagonal_iff.mpr fun a ↦ (e₁ a).2
  have hA_recon : A = T₁ * (T₁ᵀ * A * T₁) * T₁ᵀ := by
    have hAT₂' : A * (T₂ * T₂ᵀ) = 0 := by rw [← Matrix.mul_assoc, hAT₂, Matrix.zero_mul]
    calc A = (1 : Matrix κ κ ℝ) * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (T₁ * T₁ᵀ + T₂ * T₂ᵀ) * A * (T₁ * T₁ᵀ + T₂ * T₂ᵀ) := by rw [hcompl]
      _ = T₁ * (T₁ᵀ * A * T₁) * T₁ᵀ := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hT₂A, hAT₂',
              Matrix.mul_zero, add_zero]
  refine ⟨r, s, T₁, T₂, hrs, hT₁_orth, hT₂_orth, hT₁T₂, hcompl, hT₂A, hAT₂, hA₁_pd, hA_recon,
    ?_, ?_, ?_⟩
  · intro v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hcompl, Matrix.one_mulVec]
  · intro v₁ v₂
    dsimp only
    have hAv : A *ᵥ (T₁ *ᵥ v₁ + T₂ *ᵥ v₂) = T₁ *ᵥ ((T₁ᵀ * A * T₁) *ᵥ v₁) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAT₂, Matrix.zero_mulVec,
        add_zero, Matrix.mulVec_mulVec]
      congr 1
      calc A * T₁ = (T₁ * (T₁ᵀ * A * T₁) * T₁ᵀ) * T₁ := by rw [← hA_recon]
        _ = T₁ * (T₁ᵀ * A * T₁) * (T₁ᵀ * T₁) := by simp only [Matrix.mul_assoc]
        _ = T₁ * (T₁ᵀ * A * T₁) := by rw [hT₁_orth, Matrix.mul_one]
    refine ⟨?_, hAv⟩
    rw [hAv, add_dotProduct]
    have h1 : (T₁ *ᵥ v₁) ⬝ᵥ (T₁ *ᵥ ((T₁ᵀ * A * T₁) *ᵥ v₁)) = v₁ ⬝ᵥ ((T₁ᵀ * A * T₁) *ᵥ v₁) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hT₁_orth, Matrix.one_mulVec, dotProduct_comm]
    have h2 : (T₂ *ᵥ v₂) ⬝ᵥ (T₁ *ᵥ ((T₁ᵀ * A * T₁) *ᵥ v₁)) = 0 := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hT₁T₂, Matrix.zero_mulVec, dotProduct_zero]
    rw [h1, h2, add_zero]
  · intro M
    dsimp only
    have hAMA : A * M * A = T₁ * (T₁ᵀ * A * T₁ * (T₁ᵀ * M * T₁) * (T₁ᵀ * A * T₁)) * T₁ᵀ := by
      conv_lhs => rw [hA_recon]
      simp only [Matrix.mul_assoc]
    refine ⟨hAMA, ?_⟩
    rw [hAMA]
    calc (T₁ * (T₁ᵀ * A * T₁ * (T₁ᵀ * M * T₁) * (T₁ᵀ * A * T₁)) * T₁ᵀ * Mᵀ).trace
        = (T₁ * ((T₁ᵀ * A * T₁ * (T₁ᵀ * M * T₁) * (T₁ᵀ * A * T₁)) * (T₁ᵀ * Mᵀ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((T₁ᵀ * A * T₁ * (T₁ᵀ * M * T₁) * (T₁ᵀ * A * T₁)) * (T₁ᵀ * Mᵀ) * T₁).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (T₁ᵀ * A * T₁ * (T₁ᵀ * M * T₁) * (T₁ᵀ * A * T₁) * (T₁ᵀ * M * T₁)ᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

end SubspaceReduction

end Papers.arxiv_2606_12163
