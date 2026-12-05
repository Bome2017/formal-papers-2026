module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16118.AposterioriBounds
public import Papers.arxiv_2604_16118.OperatorRanks
public import Papers.arxiv_2604_16118.Preconditioning

/-!
# Outer Perturbed Inverse Iteration, Main Convergence and Rank Bounds, and Intermediate Ranks

Formalization of Section 3.2 (`sec:eocc`: `eq:defrbest`, Theorem `thm:main`) and Section 4.6
(`sec:outeriter`: `kappadef`, Theorem `thm:quasioptr`, proof of `thm:main`, Remark
`rem:intermediateranks`(i)–(ii), Algorithm `alg:outerpinvit`) of Bachmayr, Krämer, and Pfeffer
(`arXiv:2604.16118v1`), under standard Lean axioms.

## Main declarations

- `rBest`, `kappaA`, `aNormSectorTrunc`, `aNorm_sub_sectorTTTruncRanks_le`,
  `aNorm_sub_aNormSectorTrunc_le`, `maxTTRank_aNormSectorTrunc_le_of_aNorm_sub_le`: best
  approximation rank (`eq:defrbest`), modified quasi-optimality constant `κ` (`kappadef`), and
  sector `A`-norm TT-SVD truncation.
- `outerEta`, `outerTheta`, `outerInnerTol`, `outerStep_error_and_rank_bound`, `quasioptr_bounds`,
  `outerpinvit_termination_sound`: Theorem `thm:quasioptr` and Algorithm `alg:outerpinvit`.
- `outerStepCountConst`, `requiredInnerSteps_outer_le_const_mul_log`,
  `main_convergence_and_rank_bounds`, `main_with_sqPrecondOp`, `main_nonvacuous_witness`:
  Theorem `thm:main`, exponential-sum specialization, and nontrivial `K = 2, N = 1` witness.
- `maxTTRank_precondH_mulVec_le_general`, `maxTTRank_precondH_mulVec_le_banded`,
  `intermediate_rank_bound_general`, `intermediate_rank_bound_banded`: Remark
  `rem:intermediateranks`(i)–(ii).

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
- Section 3.2 (`sec:eocc`, `eq:defrbest`, `thm:main`, L803–844): `rBest`,
  `main_convergence_and_rank_bounds`, `main_with_sqPrecondOp`.
- Section 4.6 (`sec:outeriter`, `kappadef`, `thm:quasioptr`, `rem:intermediateranks`,
  `alg:outerpinvit`, L1512–1614): `kappaA`, `aNormSectorTrunc`, `quasioptr_bounds`,
  `outerpinvit_termination_sound`, `intermediate_rank_bound_general`,
  `intermediate_rank_bound_banded`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_16118
open scoped InnerProductSpace Matrix
public section
noncomputable section

section PrivateHelpers
private abbrev FockVec (K : ℕ) := EuclideanSpace ℝ (Fin K → Fin 2)
private abbrev FockOp (K : ℕ) := FockVec K →ₗ[ℝ] FockVec K
private abbrev FockMat (K : ℕ) := Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ
private def sectorProjMat (K N : ℕ) : FockMat K :=
  Matrix.diagonal fun α ↦ if occCount α = N then 1 else 0
private def sectorExtendOp (K N : ℕ) (A : FockOp K) : FockOp K :=
  (sectorProjMat K N).toEuclideanLin ∘ₗ A ∘ₗ (sectorProjMat K N).toEuclideanLin +
    (LinearMap.id - (sectorProjMat K N).toEuclideanLin)

private lemma sectorExtendOp_props {K N : ℕ} {A : FockOp K} {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hspec : ∀ z ∈ fockSectorSubmodule K N,
      (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2) :
    (∀ z : FockVec K, (1 - c) * ‖z‖ ^ 2 ≤ ⟪sectorExtendOp K N A z, z⟫_ℝ ∧
      ⟪sectorExtendOp K N A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2) ∧
    (∀ z ∈ fockSectorSubmodule K N, ⟪sectorExtendOp K N A z, z⟫_ℝ = ⟪A z, z⟫_ℝ) ∧
    ((∀ x ∈ fockSectorSubmodule K N, ∀ y ∈ fockSectorSubmodule K N, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) →
      (sectorExtendOp K N A).IsSymmetric) := by
  have hof : ∀ (z : FockVec K) (α : Fin K → Fin 2), ((sectorProjMat K N).toEuclideanLin z).ofLp α =
      if occCount α = N then z.ofLp α else 0 := fun z α ↦ by
    change ((sectorProjMat K N) *ᵥ z.ofLp) α = _
    rw [sectorProjMat, Matrix.mulVec_diagonal]; split_ifs <;> ring
  have hmem : ∀ z : FockVec K, (sectorProjMat K N).toEuclideanLin z ∈ fockSectorSubmodule K N :=
    fun z ↦ by
      rw [mem_fockSectorSubmodule_iff, TensorTrain.inQuantumSector_iff]; intro α hne; rw [hof]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by rwa [← occCount_eq_sum_fermionWeight]) hne
  have hsymP : ∀ u v : FockVec K,
      ⟪(sectorProjMat K N).toEuclideanLin u, v⟫_ℝ = ⟪u, (sectorProjMat K N).toEuclideanLin v⟫_ℝ :=
    fun u v ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hof]; split_ifs <;> ring
  have heq : ∀ z : FockVec K, ⟪sectorExtendOp K N A z, z⟫_ℝ =
      ⟪A ((sectorProjMat K N).toEuclideanLin z), (sectorProjMat K N).toEuclideanLin z⟫_ℝ +
        ‖z - (sectorProjMat K N).toEuclideanLin z‖ ^ 2 := fun z ↦ by
    have hcomp : ⟪z - (sectorProjMat K N).toEuclideanLin z, z⟫_ℝ =
        ‖z - (sectorProjMat K N).toEuclideanLin z‖ ^ 2 := by
      rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hof, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring
    simp only [sectorExtendOp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, inner_add_left]; rw [hsymP, hcomp]
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun hAs x y ↦ ?_⟩
  · have hsplit : ‖z‖ ^ 2 = ‖(sectorProjMat K N).toEuclideanLin z‖ ^ 2 +
        ‖z - (sectorProjMat K N).toEuclideanLin z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [PiLp.sub_apply, hof, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
    rw [heq, hsplit]; have hP := hspec _ (hmem z)
    exact ⟨by nlinarith [hc.1, hP.1, sq_nonneg ‖z - (sectorProjMat K N).toEuclideanLin z‖],
      by nlinarith [hc.1, hP.2, sq_nonneg ‖z - (sectorProjMat K N).toEuclideanLin z‖]⟩
  · have hself : (sectorProjMat K N).toEuclideanLin z = z := by
      ext α; rw [hof]; by_cases hα : occCount α = N
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hα h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
        exact ((TensorTrain.inQuantumSector_iff.mp ((mem_fockSectorSubmodule_iff K N z).mp hz)) α
          (by rwa [← occCount_eq_sum_fermionWeight])).symm
    rw [heq, hself, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  · simp only [sectorExtendOp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hsymP, hAs _ (hmem x) _ (hmem y), ← hsymP, hsymP x y]

private lemma aNorm_add_le_sector {K N : ℕ} {A : FockOp K} {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hAs : ∀ x ∈ fockSectorSubmodule K N, ∀ y ∈ fockSectorSubmodule K N, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hspec : ∀ z ∈ fockSectorSubmodule K N,
      (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {u v : FockVec K} (hu : u ∈ fockSectorSubmodule K N) (hv : v ∈ fockSectorSubmodule K N) :
    aNorm A (u + v) ≤ aNorm A u + aNorm A v := by
  obtain ⟨hse, hme, hsym⟩ := sectorExtendOp_props hc hspec
  have hm : ∀ w ∈ fockSectorSubmodule K N, aNorm (sectorExtendOp K N A) w = aNorm A w :=
    fun w hw ↦ by rw [aNorm_def, aNorm_def, hme w hw]
  rw [← hm _ ((fockSectorSubmodule K N).add_mem hu hv), ← hm u hu, ← hm v hv]
  exact aNorm_add_le (hsym hAs) (fun z hz ↦ by
    nlinarith [(hse z).1, hc.2, sq_pos_of_pos (norm_pos_iff.mpr hz)]) u v

private lemma inQuantumSector_symm_of_mem {K N : ℕ} {x : FockVec K}
    (hx : x ∈ fockSectorSubmodule K N) :
    TensorTrain.InQuantumSector fermionWeight N ((TensorTrain.tensorEuclideanEquiv K 2).symm x) :=
  (tensorEuclideanEquiv_mem_fockSectorSubmodule_iff K N _).mp (by
    rwa [LinearEquiv.apply_symm_apply])
private lemma aNorm_zero_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) : aNorm A 0 = 0 := by rw [aNorm_def, map_zero, inner_zero_left, Real.sqrt_zero]
private lemma toEuclideanLin_mul_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
end PrivateHelpers

/-! ### 1. Best Approximation Rank `rBest`, `kappaA`, and Sector `A`-Norm Truncation -/

section BestRankAndTruncation
/-- Best maximum MPS rank for `A`-norm error `ε` in `fockSectorSubmodule K N` (`eq:defrbest`). -/
def rBest (K N : ℕ)
    (A : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2))
    (u : EuclideanSpace ℝ (Fin K → Fin 2)) (ε : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ y ∈ fockSectorSubmodule K N,
    TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm y) ≤ r ∧ aNorm A (u - y) ≤ ε}
/-- Definitional expansion of `rBest`. -/
theorem rBest_def (K N : ℕ)
    (A : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2))
    (u : EuclideanSpace ℝ (Fin K → Fin 2)) (ε : ℝ) :
    rBest K N A u ε = sInf {r : ℕ | ∃ y ∈ fockSectorSubmodule K N,
      TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm y) ≤ r ∧
        aNorm A (u - y) ≤ ε} := by rfl

/-- Modified TT-SVD quasi-optimality constant `κ = √((1 + c) / (1 - c)) √(K - 1)` (`kappadef`). -/
def kappaA (c : ℝ) (K : ℕ) : ℝ := Real.sqrt ((1 + c) / (1 - c)) * Real.sqrt ((K : ℝ) - 1)
/-- Definitional expansion of `kappaA`. -/
theorem kappaA_def (c : ℝ) (K : ℕ) :
    kappaA c K = Real.sqrt ((1 + c) / (1 - c)) * Real.sqrt ((K : ℝ) - 1) := by rfl
/-- Nonnegativity of `kappaA`. -/
theorem kappaA_nonneg (c : ℝ) (K : ℕ) : 0 ≤ kappaA c K :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Strict positivity of `kappaA` for `c ∈ [0, 1)` and `2 ≤ K`. -/
theorem kappaA_pos {c : ℝ} {K : ℕ} (hc : c ∈ Set.Ico (0 : ℝ) 1) (hK : 2 ≤ K) : 0 < kappaA c K := by
  rw [kappaA_def]; have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  exact mul_pos (Real.sqrt_pos.mpr (div_pos (by linarith [hc.1]) (by linarith [hc.2])))
    (Real.sqrt_pos.mpr (by linarith))

/-- Nonzero scalar multiplication preserves `TensorTrain.maxTTRank`. -/
theorem maxTTRank_smul_of_ne_zero {d n : ℕ} {a : ℝ} (ha : a ≠ 0) (X : (Fin d → Fin n) → ℝ) :
    TensorTrain.maxTTRank (a • X) = TensorTrain.maxTTRank X := by
  rw [TensorTrain.maxTTRank_def, TensorTrain.maxTTRank_def,
    TensorTrain.ttRankVec_smul_of_ne_zero ha]
/-- Scalar multiplication does not increase `TensorTrain.maxTTRank`. -/
theorem maxTTRank_smul_le {d n : ℕ} (a : ℝ) (X : (Fin d → Fin n) → ℝ) :
    TensorTrain.maxTTRank (a • X) ≤ TensorTrain.maxTTRank X := by
  by_cases ha : a = 0
  · subst ha; rw [zero_smul, TensorTrain.maxTTRank_zero]; exact Nat.zero_le _
  · exact le_of_eq (maxTTRank_smul_of_ne_zero ha X)

/-- Sector-preserving `A`-norm TT truncation at tolerance `ε` via `TensorTrain.sectorTTTruncTol`. -/
def aNormSectorTrunc (K : ℕ) (c ε : ℝ) (x : EuclideanSpace ℝ (Fin K → Fin 2)) :
    EuclideanSpace ℝ (Fin K → Fin 2) :=
  TensorTrain.tensorEuclideanEquiv K 2
    (TensorTrain.sectorTTTruncTol fermionWeight (ε / Real.sqrt (1 + c))
      ((TensorTrain.tensorEuclideanEquiv K 2).symm x))
/-- Definitional expansion of `aNormSectorTrunc`. -/
theorem aNormSectorTrunc_def (K : ℕ) (c ε : ℝ) (x : EuclideanSpace ℝ (Fin K → Fin 2)) :
    aNormSectorTrunc K c ε x = TensorTrain.tensorEuclideanEquiv K 2
      (TensorTrain.sectorTTTruncTol fermionWeight (ε / Real.sqrt (1 + c))
        ((TensorTrain.tensorEuclideanEquiv K 2).symm x)) := by rfl

section
variable {K N : ℕ}
variable {A : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2)}

/-- Attainment of `rBest` for `u ∈ fockSectorSubmodule K N` and `0 ≤ ε`. -/
theorem exists_mem_fockSector_maxTTRank_le_rBest {u : EuclideanSpace ℝ (Fin K → Fin 2)} {ε : ℝ}
    (hu : u ∈ fockSectorSubmodule K N) (hε : 0 ≤ ε) :
    ∃ y ∈ fockSectorSubmodule K N,
      TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm y) ≤ rBest K N A u ε ∧
        aNorm A (u - y) ≤ ε :=
  Nat.sInf_mem (s := {r : ℕ | ∃ y ∈ fockSectorSubmodule K N,
      TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm y) ≤ r ∧
        aNorm A (u - y) ≤ ε}) ⟨_, u, hu, le_rfl, by rw [sub_self, aNorm_zero_eq]; exact hε⟩
/-- Upper bound on `rBest` from any feasible sector approximation `y`. -/
theorem rBest_le_of_exists {u y : EuclideanSpace ℝ (Fin K → Fin 2)} {ε : ℝ} {r : ℕ}
    (hy : y ∈ fockSectorSubmodule K N)
    (hr : TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm y) ≤ r)
    (herr : aNorm A (u - y) ≤ ε) : rBest K N A u ε ≤ r := Nat.sInf_le ⟨y, hy, hr, herr⟩
/-- Antitonicity of `rBest` in the error tolerance `ε`. -/
theorem rBest_antitone {u : EuclideanSpace ℝ (Fin K → Fin 2)} {ε₁ ε₂ : ℝ}
    (hu : u ∈ fockSectorSubmodule K N) (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    rBest K N A u ε₂ ≤ rBest K N A u ε₁ := by
  obtain ⟨y, hy, hr, herr⟩ := exists_mem_fockSector_maxTTRank_le_rBest (A := A) hu hε₁
  exact rBest_le_of_exists hy hr (herr.trans hle)

/-- Sector TT-SVD quasi-optimality in the `A`-norm (`BKPsqpinvit.tex`, Sec. 4.6). -/
theorem aNorm_sub_sectorTTTruncRanks_le (hK : 1 ≤ K) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hspec : ∀ z ∈ fockSectorSubmodule K N,
      (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {s : Fin (K - 1) → ℕ} {x y : EuclideanSpace ℝ (Fin K → Fin 2)}
    (hx : x ∈ fockSectorSubmodule K N) (hy : y ∈ fockSectorSubmodule K N)
    (hy_rank : ∀ k : Fin (K - 1),
      TensorTrain.ttRankVec ((TensorTrain.tensorEuclideanEquiv K 2).symm y) k ≤ s k) :
    aNorm A (x - TensorTrain.tensorEuclideanEquiv K 2 (TensorTrain.sectorTTTruncRanks fermionWeight
      s ((TensorTrain.tensorEuclideanEquiv K 2).symm x))) ≤ kappaA c K * aNorm A (x - y) := by
  let X := (TensorTrain.tensorEuclideanEquiv K 2).symm x; have hX := inQuantumSector_symm_of_mem hx
  obtain ⟨hse, hme, _⟩ := sectorExtendOp_props hc hspec
  have htm : TensorTrain.tensorEuclideanEquiv K 2
      (TensorTrain.sectorTTTruncRanks fermionWeight s X) ∈ fockSectorSubmodule K N :=
    (tensorEuclideanEquiv_mem_fockSectorSubmodule_iff K N _).mpr
      (TensorTrain.inQuantumSector_sectorTTTruncRanks hK s hX)
  have hq := TensorTrain.sqrt_inner_sub_sectorTTTruncRanks_le hK hX hy_rank
    (A := sectorExtendOp K N A) (c_low := 1 - c) (c_high := 1 + c) (by linarith [hc.2])
    (by linarith [hc.1]) (fun z ↦ (hse z).1) (fun z ↦ (hse z).2)
  rw [show TensorTrain.tensorEuclideanEquiv K 2 (X - TensorTrain.sectorTTTruncRanks fermionWeight s
        X) = x - TensorTrain.tensorEuclideanEquiv K 2 (TensorTrain.sectorTTTruncRanks fermionWeight
        s X) by rw [map_sub, LinearEquiv.apply_symm_apply],
    show TensorTrain.tensorEuclideanEquiv K 2 (X - (TensorTrain.tensorEuclideanEquiv K 2).symm y) =
        x - y by rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply],
    hme _ ((fockSectorSubmodule K N).sub_mem hx htm),
    hme _ ((fockSectorSubmodule K N).sub_mem hx hy)] at hq
  simpa only [aNorm_def, kappaA_def] using hq

/-- Sector invariance of `aNormSectorTrunc`. -/
theorem aNormSectorTrunc_mem_fockSector (hK : 1 ≤ K) (c ε : ℝ)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    aNormSectorTrunc K c ε x ∈ fockSectorSubmodule K N := by
  rw [aNormSectorTrunc_def, tensorEuclideanEquiv_mem_fockSectorSubmodule_iff]
  exact TensorTrain.inQuantumSector_sectorTTTruncTol hK _ (inQuantumSector_symm_of_mem hx)

/-- Prescribed `A`-norm accuracy of `aNormSectorTrunc`. -/
theorem aNorm_sub_aNormSectorTrunc_le (hK : 1 ≤ K) {c ε : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hε : 0 ≤ ε) (hup : ∀ z ∈ fockSectorSubmodule K N, ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {x : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N) :
    aNorm A (x - aNormSectorTrunc K c ε x) ≤ ε := by
  have h1c : 0 < 1 + c := by linarith [hc.1]
  have hs := Real.sqrt_pos.mpr h1c
  have htol := TensorTrain.norm_sub_sectorTTTruncTol_le hK (div_nonneg hε hs.le)
    (inQuantumSector_symm_of_mem hx); rw [map_sub, LinearEquiv.apply_symm_apply] at htol
  have ha_le : aNorm A (x - aNormSectorTrunc K c ε x) ≤
      Real.sqrt (1 + c) * ‖x - aNormSectorTrunc K c ε x‖ := by
    rw [aNorm_def, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul h1c.le]
    exact Real.sqrt_le_sqrt
      (hup _ ((fockSectorSubmodule K N).sub_mem hx (aNormSectorTrunc_mem_fockSector hK c ε hx)))
  exact ha_le.trans ((mul_le_mul_of_nonneg_left htol hs.le).trans_eq (mul_div_cancel₀ ε hs.ne'))

/-- Adaptive `A`-norm rank quasi-optimality of `aNormSectorTrunc`. -/
theorem maxTTRank_aNormSectorTrunc_le_of_aNorm_sub_le {c ε : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hlow : ∀ z ∈ fockSectorSubmodule K N, (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    {x y : EuclideanSpace ℝ (Fin K → Fin 2)} (hx : x ∈ fockSectorSubmodule K N)
    (hy : y ∈ fockSectorSubmodule K N) (hdist : kappaA c K * aNorm A (x - y) ≤ ε) :
    TensorTrain.maxTTRank
        ((TensorTrain.tensorEuclideanEquiv K 2).symm (aNormSectorTrunc K c ε x)) ≤
      TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm y) := by
  rw [aNormSectorTrunc_def, LinearEquiv.symm_apply_apply]
  have h1c : 0 < 1 + c := by linarith [hc.1]
  have h1mc : 0 < 1 - c := by linarith [hc.2]
  have ha_ge : Real.sqrt (1 - c) * ‖x - y‖ ≤ aNorm A (x - y) := by
    rw [aNorm_def, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul h1mc.le]
    exact Real.sqrt_le_sqrt (hlow _ ((fockSectorSubmodule K N).sub_mem hx hy))
  refine TensorTrain.maxTTRank_sectorTTTruncTol_le_of_dist_le fermionWeight ?_
  rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    le_div_iff₀ (Real.sqrt_pos.mpr h1c), show Real.sqrt ((K : ℝ) - 1) * ‖x - y‖ * Real.sqrt (1 + c)
      = kappaA c K * (Real.sqrt (1 - c) * ‖x - y‖) by
      rw [kappaA_def, Real.sqrt_div h1c.le]; field_simp [(Real.sqrt_pos.mpr h1mc).ne']]
  exact (mul_le_mul_of_nonneg_left ha_ge (kappaA_nonneg c K)).trans hdist
end
end BestRankAndTruncation

/-! ### 2. Outer Iteration Parameters, Theorem `thm:quasioptr`, and Termination Soundness -/

section OuterIterationBounds
/-- Outer error tolerance sequence `η_out^m = 2^{-m} η_0` (`BKPsqpinvit.tex`, Sec. 3.2 & 4.6). -/
def outerEta (η₀ : ℝ) (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ m * η₀
/-- Definitional expansion of `outerEta`. -/
theorem outerEta_def (η₀ : ℝ) (m : ℕ) : outerEta η₀ m = (2 : ℝ)⁻¹ ^ m * η₀ := by rfl
/-- Base value `outerEta η₀ 0 = η₀`. -/
@[simp] theorem outerEta_zero (η₀ : ℝ) : outerEta η₀ 0 = η₀ := by
  rw [outerEta_def, pow_zero, one_mul]
/-- Recurrence `outerEta η₀ (m + 1) = outerEta η₀ m / 2`. -/
theorem outerEta_succ (η₀ : ℝ) (m : ℕ) : outerEta η₀ (m + 1) = outerEta η₀ m / 2 := by
  rw [outerEta_def, outerEta_def, pow_succ]; ring
/-- Nonnegativity of `outerEta`. -/
theorem outerEta_nonneg {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (m : ℕ) : 0 ≤ outerEta η₀ m := by
  rw [outerEta_def]; positivity
/-- Monotone upper bound `outerEta η₀ m ≤ η₀`. -/
theorem outerEta_le_init {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (m : ℕ) : outerEta η₀ m ≤ η₀ := by
  rw [outerEta_def]; nlinarith [pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
/-- Outer truncation factor `θ = ((1 + α) κ) / (2 (1 + (1 + α) κ))`. -/
def outerTheta (α κ : ℝ) : ℝ := ((1 + α) * κ) / (2 * (1 + (1 + α) * κ))
/-- Definitional expansion of `outerTheta`. -/
theorem outerTheta_def (α κ : ℝ) :
    outerTheta α κ = ((1 + α) * κ) / (2 * (1 + (1 + α) * κ)) := by rfl
/-- Nonnegativity of `outerTheta`. -/
theorem outerTheta_nonneg {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) : 0 ≤ outerTheta α κ := by
  rw [outerTheta_def]; positivity
/-- Inner PINVIT target tolerance `τ_m = η_out^m / (2 (1 + (1 + α) κ))`. -/
def outerInnerTol (α κ η₀ : ℝ) (m : ℕ) : ℝ := outerEta η₀ m / (2 * (1 + (1 + α) * κ))
/-- Definitional expansion of `outerInnerTol`. -/
theorem outerInnerTol_def (α κ η₀ : ℝ) (m : ℕ) :
    outerInnerTol α κ η₀ m = outerEta η₀ m / (2 * (1 + (1 + α) * κ)) := by rfl
/-- Exact error-budget split `τ_m + θ η_out^m = η_out^{m+1}`. -/
theorem outerInnerTol_add_theta_mul_outerEta {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (η₀ : ℝ)
    (m : ℕ) : outerInnerTol α κ η₀ m + outerTheta α κ * outerEta η₀ m = outerEta η₀ (m + 1) := by
  have hden : 1 + (1 + α) * κ ≠ 0 := by positivity
  rw [outerInnerTol_def, outerTheta_def, outerEta_succ]; field_simp [hden]

section
variable {K N : ℕ}
variable {A : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2)}

/-- One-step error and quasi-optimal rank preservation for outer truncation (`thm:quasioptr`). -/
theorem outerStep_error_and_rank_bound (hK : 1 ≤ K) {c α η₀ : ℝ}
    (hc : c ∈ Set.Ico (0 : ℝ) 1) (hα : 0 < α) (hη₀ : 0 ≤ η₀)
    (hAs : ∀ x ∈ fockSectorSubmodule K N, ∀ y ∈ fockSectorSubmodule K N, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hspec : ∀ z ∈ fockSectorSubmodule K N,
      (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {u_1 yPlus : EuclideanSpace ℝ (Fin K → Fin 2)} (hu1 : u_1 ∈ fockSectorSubmodule K N)
    (hyPlus : yPlus ∈ fockSectorSubmodule K N) (m : ℕ)
    (hinner : aNorm A (u_1 - yPlus) ≤ outerInnerTol α (kappaA c K) η₀ m) :
    let yNext := aNormSectorTrunc K c (outerTheta α (kappaA c K) * outerEta η₀ m) yPlus
    yNext ∈ fockSectorSubmodule K N ∧ aNorm A (u_1 - yNext) ≤ outerEta η₀ (m + 1) ∧
      TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm yNext) ≤
        rBest K N A u_1 ((1 + (1 + α) * kappaA c K)⁻¹ * α * outerEta η₀ (m + 1)) := by
  intro yNext; set κ := kappaA c K; have hκ_nn : 0 ≤ κ := kappaA_nonneg c K
  have hyNext_mem := aNormSectorTrunc_mem_fockSector hK c (outerTheta α κ * outerEta η₀ m) hyPlus
  refine ⟨hyNext_mem, ?_, ?_⟩
  · have htri := aNorm_add_le_sector hc hAs hspec ((fockSectorSubmodule K N).sub_mem hu1 hyPlus)
      ((fockSectorSubmodule K N).sub_mem hyPlus hyNext_mem)
    rw [show (u_1 - yPlus) + (yPlus - yNext) = u_1 - yNext by abel] at htri
    have htrunc := aNorm_sub_aNormSectorTrunc_le hK hc
      (mul_nonneg (outerTheta_nonneg hα hκ_nn) (outerEta_nonneg hη₀ m))
      (fun z hz ↦ (hspec z hz).2) hyPlus
    linarith [outerInnerTol_add_theta_mul_outerEta hα hκ_nn η₀ m]
  · set ε_best := (1 + (1 + α) * κ)⁻¹ * α * outerEta η₀ (m + 1)
    obtain ⟨z, hz_mem, hz_rank, hz_err⟩ := exists_mem_fockSector_maxTTRank_le_rBest (A := A)
      (ε := ε_best) hu1 (by dsimp [ε_best]; have := outerEta_nonneg hη₀ (m + 1); positivity)
    have hdist_z : aNorm A (yPlus - z) ≤ outerInnerTol α κ η₀ m + ε_best := by
      have htri := aNorm_add_le_sector hc hAs hspec ((fockSectorSubmodule K N).sub_mem hyPlus hu1)
        ((fockSectorSubmodule K N).sub_mem hu1 hz_mem)
      rw [show (yPlus - u_1) + (u_1 - z) = yPlus - z by abel,
        show yPlus - u_1 = -(u_1 - yPlus) by abel, aNorm_neg] at htri; linarith
    have hκ_mul : κ * aNorm A (yPlus - z) ≤ outerTheta α κ * outerEta η₀ m := by
      have hden : 1 + (1 + α) * κ ≠ 0 := by positivity
      refine (mul_le_mul_of_nonneg_left hdist_z hκ_nn).trans_eq ?_
      dsimp [ε_best]; rw [outerInnerTol_def, outerTheta_def, outerEta_succ]; field_simp [hden]
    exact (maxTTRank_aNormSectorTrunc_le_of_aNorm_sub_le hc (fun z hz ↦ (hspec z hz).1)
      hyPlus hz_mem hκ_mul).trans hz_rank

/-- **Theorem `thm:quasioptr` (`BKPsqpinvit.tex`, Sec. 4.6)**: inductive error decay and
quasi-optimal MPS rank bounds for Algorithm `alg:outerpinvit`. -/
theorem quasioptr_bounds (hK : 1 ≤ K) {c α η₀ : ℝ}
    (hc : c ∈ Set.Ico (0 : ℝ) 1) (hα : 0 < α) (hη₀ : 0 ≤ η₀)
    (hAs : ∀ x ∈ fockSectorSubmodule K N, ∀ y ∈ fockSectorSubmodule K N, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hspec : ∀ z ∈ fockSectorSubmodule K N,
      (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {u_1 : EuclideanSpace ℝ (Fin K → Fin 2)} (hu1 : u_1 ∈ fockSectorSubmodule K N)
    (y yPlus : ℕ → EuclideanSpace ℝ (Fin K → Fin 2)) (hy0_mem : y 0 ∈ fockSectorSubmodule K N)
    (hy0_err : aNorm A (u_1 - y 0) ≤ η₀)
    (hstep : ∀ m : ℕ, y m ∈ fockSectorSubmodule K N → aNorm A (u_1 - y m) ≤ outerEta η₀ m →
      yPlus m ∈ fockSectorSubmodule K N ∧
        aNorm A (u_1 - yPlus m) ≤ outerInnerTol α (kappaA c K) η₀ m ∧
        y (m + 1) = aNormSectorTrunc K c (outerTheta α (kappaA c K) * outerEta η₀ m) (yPlus m)) :
    (∀ m : ℕ, y m ∈ fockSectorSubmodule K N ∧ aNorm A (u_1 - y m) ≤ outerEta η₀ m) ∧
      ∀ m : ℕ, 1 ≤ m →
        TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm (y m)) ≤
          rBest K N A u_1 ((1 + (1 + α) * kappaA c K)⁻¹ * α * outerEta η₀ m) := by
  have hmain : ∀ m : ℕ, y m ∈ fockSectorSubmodule K N ∧ aNorm A (u_1 - y m) ≤ outerEta η₀ m := by
    intro m; induction m with
    | zero => exact ⟨hy0_mem, by rwa [outerEta_zero]⟩
    | succ m ih =>
      obtain ⟨hyP_mem, hyP_err, hy_eq⟩ := hstep m ih.1 ih.2
      have h := outerStep_error_and_rank_bound hK hc hα hη₀ hAs hspec hu1 hyP_mem m hyP_err
      rw [hy_eq]; exact ⟨h.1, h.2.1⟩
  refine ⟨hmain, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨hyP_mem, hyP_err, hy_eq⟩ := hstep k (hmain k).1 (hmain k).2; rw [hy_eq]
  exact (outerStep_error_and_rank_bound hK hc hα hη₀ hAs hspec hu1 hyP_mem k hyP_err).2.2
end

/-- **Termination soundness of `alg:outerpinvit` (`BKPsqpinvit.tex`, Sec. 4.6)**:
the residual stopping test implies `|λ(y⁺) - λ₁| < λ₁ τ`. -/
theorem outerpinvit_termination_sound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V} (hAs : A.IsSymmetric)
    (hAp : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) (hEs : E.IsSymmetric) (hEp : ∀ z ≠ 0, 0 < ⟪E z, z⟫_ℝ)
    {lam_1 lam_2 δ τ : ℝ} (hlam1 : 0 < lam_1) (hgap_lt : lam_1 < lam_2) {u_1 yPlus : V}
    (hu1 : aNorm A u_1 = 1) (hev : A u_1 = lam_1 • E u_1)
    (hspec : ∀ w : V, aInner A u_1 w = 0 → ⟪E w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪A w, w⟫_ℝ)
    (hδ : gapDelta0 lam_1 lam_2 ≤ δ) (hy : yPlus ≠ 0)
    (hρ : relRes A E hAp yPlus ^ 2 ≤ 1 / (4 * δ * (δ - 1)))
    (hsin : Real.sin (aAcuteAngle A hAs hAp u_1 yPlus) ^ 2 ≤ δ / (2 * δ - 1))
    (hterm : (bFun δ (relRes A E hAp yPlus) /
        (1 - bFun δ (relRes A E hAp yPlus) * relRes A E hAp yPlus ^ 2)) *
        relRes A E hAp yPlus ^ 2 < τ) : |rayleighLambda A E yPlus - lam_1| < lam_1 * τ := by
  have hge : lam_1 ≤ rayleighLambda A E yPlus := by
    have h1 := (raylangleb_sin_sq hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec le_rfl hy).2
    have hsub : 0 ≤ 1 - lam_1 / rayleighLambda A E yPlus := nonneg_of_mul_nonneg_right
      (le_trans (sq_nonneg _) h1) (lt_trans zero_lt_one (gapDelta0_gt_one hlam1 hgap_lt))
    exact (div_le_one (rayleighLambda_pos hAp hEp hy)).mp (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  exact ((div_lt_iff₀ hlam1).mp (lt_of_le_of_lt
    (rel_eig_err_le hAs hAp hEs hEp hlam1 hgap_lt hu1 hev hspec hδ hy hρ hsin) hterm)).trans_eq
    (mul_comm τ lam_1)
end OuterIterationBounds

/-! ### 3. Main Theorem `thm:main` and Preconditioned Specialization -/

section MainTheorem
/-- `resVec A E z` lies in `fockSectorSubmodule K N` when `A`, `E` preserve the sector. -/
theorem resVec_mem_fockSector {K N : ℕ}
    {A E : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2)}
    (hA : ∀ x ∈ fockSectorSubmodule K N, A x ∈ fockSectorSubmodule K N)
    (hE : ∀ x ∈ fockSectorSubmodule K N, E x ∈ fockSectorSubmodule K N)
    {z : EuclideanSpace ℝ (Fin K → Fin 2)} (hz : z ∈ fockSectorSubmodule K N) :
    resVec A E z ∈ fockSectorSubmodule K N := by
  rw [resVec_def]
  exact (fockSectorSubmodule K N).sub_mem (hA z hz) ((fockSectorSubmodule K N).smul_mem _ (hE z hz))
/-- Positive definiteness of `A.restrict hA` from a `(1 - c)` lower spectral bound. -/
theorem sector_restrict_pos {K N : ℕ}
    {A : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2)} {c : ℝ}
    (hc : c < 1) (hA : ∀ x ∈ fockSectorSubmodule K N, A x ∈ fockSectorSubmodule K N)
    (hlow : ∀ z ∈ fockSectorSubmodule K N, (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    (z : fockSectorSubmodule K N) (hz : z ≠ 0) : 0 < ⟪A.restrict hA z, z⟫_ℝ :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hc) (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    hz (Subtype.ext h0)))) (hlow z.1 z.2)
/-- `S * H_γ * S` preserves `fockSectorSubmodule K N` whenever `H_γ` does. -/
theorem sqPrecond_conj_mapsTo_sector {K N : ℕ} (d : Fin K → ℝ)
    {H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ} (t_min t_max C_lower C_upper c₀ : ℝ)
    (hH : ∀ x ∈ fockSectorSubmodule K N, H_γ.toEuclideanLin x ∈ fockSectorSubmodule K N)
    {z : EuclideanSpace ℝ (Fin K → Fin 2)} (hz : z ∈ fockSectorSubmodule K N) :
    (sqPrecondOp d t_min t_max C_lower C_upper c₀ * H_γ *
      sqPrecondOp d t_min t_max C_lower C_upper c₀).toEuclideanLin z ∈ fockSectorSubmodule K N := by
  rw [toEuclideanLin_mul_apply_eq, toEuclideanLin_mul_apply_eq]
  exact sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀
    (hH _ (sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀ hz))
/-- `S * S` preserves `fockSectorSubmodule K N`. -/
theorem sqPrecond_sq_mapsTo_sector {K N : ℕ} (d : Fin K → ℝ) (t_min t_max C_lower C_upper c₀ : ℝ)
    {z : EuclideanSpace ℝ (Fin K → Fin 2)} (hz : z ∈ fockSectorSubmodule K N) :
    (sqPrecondOp d t_min t_max C_lower C_upper c₀ *
      sqPrecondOp d t_min t_max C_lower C_upper c₀).toEuclideanLin z ∈ fockSectorSubmodule K N := by
  rw [toEuclideanLin_mul_apply_eq]
  exact sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀
    (sqPrecondOp_mapsTo_sector d t_min t_max C_lower C_upper c₀ hz)

/-- Explicit `K`- and `m`-independent logarithmic step-count prefactor `C` in Theorem `thm:main`. -/
def outerStepCountConst (α c δ t_eig ε : ℝ) : ℝ :=
  let C_u := 2 * (1 + (1 + α) * Real.sqrt ((1 + c) / (1 - c)))
  (Real.log (4 * C_u ^ 2 * δ) / Real.log 2 + 1) / (-Real.log (innerConvFactor t_eig ε δ))
/-- Definitional expansion of `outerStepCountConst`. -/
theorem outerStepCountConst_def (α c δ t_eig ε : ℝ) :
    outerStepCountConst α c δ t_eig ε =
      (Real.log (4 * (2 * (1 + (1 + α) * Real.sqrt ((1 + c) / (1 - c)))) ^ 2 * δ) / Real.log 2 +
        1) / (-Real.log (innerConvFactor t_eig ε δ)) := by rfl

/-- Uniform `O(log K)` bound on `requiredInnerSteps` for `u_K = 2 (1 + (1 + α) κ_A(c, K))`. -/
theorem requiredInnerSteps_outer_le_const_mul_log {α c δ t_eig ε : ℝ} {K : ℕ}
    (hK : 2 ≤ K) (hα : 0 < α) (hδ : 1 < δ)
    (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    0 < outerStepCountConst α c δ t_eig ε ∧
      0 < requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig ε ∧
      requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig ε ≤
        outerStepCountConst α c δ t_eig ε * Real.log (K : ℝ) := by
  set C_u : ℝ := 2 * (1 + (1 + α) * Real.sqrt ((1 + c) / (1 - c)))
  set u_K : ℝ := 2 * (1 + (1 + α) * kappaA c K)
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hnn := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + α) (Real.sqrt_nonneg ((1 + c) / (1 - c)))
  have hreq := requiredInnerSteps_le_const_mul_log ht hε hδ
    (show 1 ≤ u_K by have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + α) (kappaA_nonneg c K)
                     dsimp [u_K]; linarith) (show 1 ≤ C_u by dsimp [C_u]; linarith) hKR
    (show u_K ≤ C_u * Real.sqrt (K : ℝ) by
      have h1 : Real.sqrt ((K : ℝ) - 1) ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have h2 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      dsimp [u_K, C_u]; rw [kappaA_def]; nlinarith)
  rw [show (Real.log (4 * C_u ^ 2 * δ) / Real.log 2 + 1) / (-Real.log (innerConvFactor t_eig ε δ)) =
      outerStepCountConst α c δ t_eig ε by rw [outerStepCountConst_def]] at hreq
  exact ⟨by nlinarith [hreq.1, hreq.2, Real.log_pos (by linarith : (1 : ℝ) < K)], hreq.1, hreq.2⟩

/-- **Theorem `thm:main` (`BKPsqpinvit.tex`, Sec. 3.2 & 4.6)**: `K`- and `m`-independent constants
`C, c₁, c₂ > 0` yielding `O(log K)` inner steps per outer step, geometric `A`-norm error decay, and
quasi-optimal MPS ranks at every outer step `m ≥ 1`. -/
theorem main_convergence_and_rank_bounds {K N : ℕ} (hK : 2 ≤ K)
    {A E : EuclideanSpace ℝ (Fin K → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin K → Fin 2)}
    (hA_maps : ∀ x ∈ fockSectorSubmodule K N, A x ∈ fockSectorSubmodule K N)
    (hE_maps : ∀ x ∈ fockSectorSubmodule K N, E x ∈ fockSectorSubmodule K N)
    (hAs : ∀ x ∈ fockSectorSubmodule K N, ∀ y ∈ fockSectorSubmodule K N, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hEs : ∀ x ∈ fockSectorSubmodule K N, ∀ y ∈ fockSectorSubmodule K N, ⟪E x, y⟫_ℝ = ⟪x, E y⟫_ℝ)
    (hEp : ∀ z ∈ fockSectorSubmodule K N, z ≠ 0 → 0 < ⟪E z, z⟫_ℝ)
    {c α η₀ ω_c ε_iter ε_num t_eig lam_1 lam_2 δ : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) (hα : 0 < α)
    (hη₀ : 0 < η₀) (hεi : 0 ≤ ε_iter) (hεn : 0 ≤ ε_num) (hε_lt : ε_iter + ε_num < 1)
    (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1) (hspecA : ∀ z ∈ fockSectorSubmodule K N,
      (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    (hprecond : ∀ z ∈ fockSectorSubmodule K N, ‖z - ω_c • A z‖ ≤ ε_iter * ‖z‖)
    (hlam1 : 0 < lam_1) (hgap_lt : lam_1 < lam_2) (hδ : gapDelta0 lam_1 lam_2 ≤ δ)
    (hη₀_init : η₀ ≤ 1 / (Real.sqrt 2 * δ)) {u_1 : EuclideanSpace ℝ (Fin K → Fin 2)}
    (hu1_mem : u_1 ∈ fockSectorSubmodule K N) (hu1_norm : aNorm A u_1 = 1)
    (hev : A u_1 = lam_1 • E u_1) (hspec_gap : ∀ w ∈ fockSectorSubmodule K N,
      aInner A u_1 w = 0 → ⟪E w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪A w, w⟫_ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin K → Fin 2)) (x : ℕ → ℕ → EuclideanSpace ℝ (Fin K → Fin 2))
    (nStep : ℕ → ℕ) (hy0_mem : y 0 ∈ fockSectorSubmodule K N) (hy0_err : aNorm A (u_1 - y 0) ≤ η₀)
    (hx_mem : ∀ m k, x m k ∈ fockSectorSubmodule K N) (hx0 : ∀ m, x m 0 = y m)
    (hnStep : ∀ m, requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig (ε_iter + ε_num) ≤
      (nStep m : ℝ))
    (hinner_step : ∀ m, ∀ k < nStep m, x m (k + 1) ≠ 0 ∧
      ∃ x_c ∈ fockSectorSubmodule K N, ∃ x_star ∈ fockSectorSubmodule K N,
        aNorm A (x_c - pinvitStep A E (x m k) ω_c) ≤ ε_num * aInvNorm (A.restrict hA_maps)
          (sector_restrict_pos hc.2 hA_maps fun z hz ↦ (hspecA z hz).1)
          ⟨resVec A E (x m k), resVec_mem_fockSector hA_maps hE_maps (hx_mem m k)⟩ ∧
        rayleighLambda A E x_star ≤ rayleighLambda A E x_c ∧
        rayleighLambda A E x_star ≤ rayleighLambda A E (x m k) ∧
        rayleighLambda A E (x m (k + 1)) ≤ rayleighLambda A E x_star +
          t_eig * (rayleighLambda A E (x m k) - rayleighLambda A E x_star))
    (horient : ∀ m, 0 ≤ aInner A u_1 (x m (nStep m)))
    (hy_succ : ∀ m, y (m + 1) = aNormSectorTrunc K c (outerTheta α (kappaA c K) * outerEta η₀ m)
      ((aNorm A (x m (nStep m)))⁻¹ • x m (nStep m))) :
    let C := outerStepCountConst α c δ t_eig (ε_iter + ε_num); let c₁ := α
    let c₂ := (1 + α) * Real.sqrt ((1 + c) / (1 - c))
    0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (0 < requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig (ε_iter + ε_num) ∧
        requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig (ε_iter + ε_num) ≤
          C * Real.log (K : ℝ)) ∧
      (∀ m : ℕ, y m ∈ fockSectorSubmodule K N ∧ aNorm A (u_1 - y m) ≤ outerEta η₀ m) ∧
      ∀ m : ℕ, 1 ≤ m →
        TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm (y m)) ≤
          rBest K N A u_1 ((c₁ * outerEta η₀ m) / (1 + c₂ * Real.sqrt ((K : ℝ) - 1))) := by
  intro C c₁ c₂
  have hδ1 := (inv_le_one_sub_inv_of_ge_gapDelta0 hlam1 hgap_lt hδ).1
  obtain ⟨hC_pos, hreq_pos, hreq_le⟩ := requiredInnerSteps_outer_le_const_mul_log hK hα hδ1 ht
    ⟨add_nonneg hεi hεn, hε_lt⟩
  let A_sec := A.restrict hA_maps; let E_sec := E.restrict hE_maps
  have hAs_s : A_sec.IsSymmetric := fun u v ↦ hAs u.1 u.2 v.1 v.2
  have hAp_s := sector_restrict_pos hc.2 hA_maps fun z hz ↦ (hspecA z hz).1
  have hEs_s : E_sec.IsSymmetric := fun u v ↦ hEs u.1 u.2 v.1 v.2
  have hEp_s : ∀ z : fockSectorSubmodule K N, z ≠ 0 → 0 < ⟪E_sec z, z⟫_ℝ :=
    fun z hz ↦ hEp z.1 z.2 (fun h0 ↦ hz (Subtype.ext h0))
  have hpre_s : ‖toAInnerCLM A_sec hAs_s hAp_s (LinearMap.id - ω_c • A_sec)‖ ≤ ε_iter := by
    rw [aNorm_id_sub_smul_eq_norm]
    exact ContinuousLinearMap.opNorm_le_bound _ hεi fun z ↦ by simpa [A_sec] using hprecond z.1 z.2
  have haN : ∀ z : fockSectorSubmodule K N, aNorm A_sec z = aNorm A z.1 := fun _ ↦ by
    rw [aNorm_def, aNorm_def]; rfl
  have haI : ∀ u v : fockSectorSubmodule K N, aInner A_sec u v = aInner A u.1 v.1 := fun _ _ ↦ by
    rw [aInner_def, aInner_def]; rfl
  have hray : ∀ z : fockSectorSubmodule K N,
      rayleighLambda A_sec E_sec z = rayleighLambda A E z.1 := fun _ ↦ by
    rw [rayleighLambda_def, rayleighLambda_def]; rfl
  let u₁s : fockSectorSubmodule K N := ⟨u_1, hu1_mem⟩
  have hu1s_n : aNorm A_sec u₁s = 1 := (haN u₁s).trans hu1_norm
  set u_K : ℝ := 2 * (1 + (1 + α) * kappaA c K)
  have huK_ge : 1 ≤ u_K := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + α) (kappaA_nonneg c K); dsimp [u_K]; linarith
  have hη₀_lt1 : η₀ < 1 := lt_of_le_of_lt hη₀_init ((div_lt_one (by positivity)).mpr (by
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith))
  let yPlus : ℕ → FockVec K := fun m ↦ (aNorm A (x m (nStep m)))⁻¹ • x m (nStep m)
  obtain ⟨herr_all, hrank_all⟩ := quasioptr_bounds (by omega : 1 ≤ K) hc hα hη₀.le hAs hspecA
    hu1_mem y yPlus hy0_mem hy0_err (fun m _ hym_err ↦ by
      have hym_le := hym_err.trans (outerEta_le_init hη₀.le m)
      let xm : ℕ → fockSectorSubmodule K N := fun k ↦ ⟨x m k, hx_mem m k⟩
      have hxm0_ne : xm 0 ≠ 0 := fun h0 ↦ by
        have hym0 : y m = 0 := by rw [← hx0 m]; exact congrArg Subtype.val h0
        rw [hym0, sub_zero, hu1_norm] at hym_le; linarith
      have hspecs : ∀ w : fockSectorSubmodule K N,
          aInner A_sec u₁s w = 0 → ⟪E_sec w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪A_sec w, w⟫_ℝ :=
        fun w hw ↦ hspec_gap w.1 w.2 ((haI u₁s w).symm.trans hw)
      have hxm0_init : 1 - 1 / (2 * δ ^ 2) ≤ lam_1 / rayleighLambda A_sec E_sec (xm 0) := by
        have hsin1 := (raylangleb_sin_sq hAs_s hAp_s hEs_s hEp_s hlam1 hgap_lt hu1s_n
          (Subtype.ext hev) hspecs hδ hxm0_ne).1
        have hsin2 := sin_aAcuteAngle_le_aNorm_sub hAs_s hAp_s hu1s_n hxm0_ne
        rw [haN (u₁s - xm 0)] at hsin2; change Real.sin _ ≤ aNorm A (u_1 - x m 0) at hsin2
        rw [hx0 m] at hsin2
        have hsin_sq := pow_le_pow_left₀ (by rw [aAcuteAngle_def]; exact sin_acuteAngle_nonneg _ _)
          (hsin2.trans hym_le) 2
        have hη_sq := pow_le_pow_left₀ hη₀.le hη₀_init 2
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hη_sq; linarith
      have hred := innerpinvit_error_reduction hAs_s hAp_s hEs_s hEp_s hlam1 hgap_lt hu1s_n
        (Subtype.ext hev) hspecs hδ huK_ge hεi hεn hε_lt ht hpre_s xm hxm0_ne hxm0_init (hnStep m)
        (fun k hk ↦ by
          obtain ⟨hxk1, x_c, hxc_mem, x_star, hxs_mem, hpert, hopt_c, hopt_x, hmodq⟩ :=
            hinner_step m k hk
          refine ⟨fun h0 ↦ hxk1 (congrArg Subtype.val h0), ⟨x_c, hxc_mem⟩, ⟨x_star, hxs_mem⟩, ?_,
            by simpa only [hray] using hopt_c, by simpa only [hray] using hopt_x,
            by simpa only [hray] using hmodq⟩
          have hres : (resVec A_sec E_sec (xm k)).1 = resVec A E (x m k) := by
            rw [resVec_def, resVec_def, hray]; rfl
          have hpinv : (pinvitStep A_sec E_sec (xm k) ω_c).1 = pinvitStep A E (x m k) ω_c := by
            rw [pinvitStep_def, pinvitStep_def]
            change x m k - ω_c • (resVec A_sec E_sec (xm k)).1 = _; rw [hres]
          rw [haN]; change aNorm A (x_c - (pinvitStep A_sec E_sec (xm k) ω_c).1) ≤ _
          rw [hpinv, show resVec A_sec E_sec (xm k) = ⟨resVec A E (x m k),
            resVec_mem_fockSector hA_maps hE_maps (hx_mem m k)⟩ from Subtype.ext hres]; exact hpert)
        ((haI u₁s (xm (nStep m))).symm ▸ horient m)
      refine ⟨(fockSectorSubmodule K N).smul_mem _ (hx_mem m (nStep m)), ?_, hy_succ m⟩
      rw [haN, haN, haN] at hred
      change aNorm A (u_1 - yPlus m) ≤ (1 / u_K) * aNorm A (u_1 - x m 0) at hred; rw [hx0 m] at hred
      exact hred.trans ((mul_le_mul_of_nonneg_left hym_err (by positivity)).trans_eq
        (by rw [outerInnerTol_def]; dsimp [u_K]; ring)))
  refine ⟨hC_pos, hα, mul_pos (by linarith) (Real.sqrt_pos.mpr (div_pos (by linarith [hc.1])
    (by linarith [hc.2]))), ⟨hreq_pos, hreq_le⟩, herr_all, fun m hm ↦ ?_⟩
  rw [show (c₁ * outerEta η₀ m) / (1 + c₂ * Real.sqrt ((K : ℝ) - 1)) =
      (1 + (1 + α) * kappaA c K)⁻¹ * α * outerEta η₀ m by dsimp [c₁, c₂]; rw [kappaA_def]; ring]
  exact hrank_all m hm

/-- Specialization of Theorem `thm:main` to `S = sqPrecondOp d t_min t_max C_lower C_upper c₀`. -/
theorem main_with_sqPrecondOp {K N : ℕ} (hK : 2 ≤ K) {d : Fin K → ℝ}
    {H_γ : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℝ}
    {t_min t_max C_lower C_upper c₀ α η₀ ε_num t_eig lam_1 lam_2 δ : ℝ}
    (ht_min : 0 < t_min) (ht_le : t_min ≤ t_max) (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hCl : 0 < C_lower) (hCu : C_lower ≤ C_upper) (hH_symm : H_γ.IsHermitian)
    (hH_maps : ∀ x ∈ fockSectorSubmodule K N, H_γ.toEuclideanLin x ∈ fockSectorSubmodule K N)
    (hspecD : ∀ α_cfg : Fin K → Fin 2, occCount α_cfg = N →
      (∑ i : Fin K, d i * ((α_cfg i).1 : ℝ)) ∈ Set.Icc t_min t_max)
    (hHLU : ∀ x ∈ fockSectorSubmodule K N, C_lower * ⟪x, x⟫_ℝ ≤
        ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(diagOneParticleInvSqrtOp d * H_γ * diagOneParticleInvSqrtOp d).toEuclideanLin x, x⟫_ℝ ≤
        C_upper * ⟪x, x⟫_ℝ) (hα : 0 < α) (hη₀ : 0 < η₀) (hεn : 0 ≤ ε_num)
    (hε_lt : precondC C_lower C_upper c₀ + ε_num < 1) (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1)
    (hlam1 : 0 < lam_1) (hgap_lt : lam_1 < lam_2) (hδ : gapDelta0 lam_1 lam_2 ≤ δ)
    (hη₀_init : η₀ ≤ 1 / (Real.sqrt 2 * δ)) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀; let A := (S * H_γ * S).toEuclideanLin
    let E := (S * S).toEuclideanLin; let c := precondC C_lower C_upper c₀
    let C := outerStepCountConst α c δ t_eig (c + ε_num); let c₁ := α
    let c₂ := (1 + α) * Real.sqrt ((1 + c) / (1 - c))
    let hAm := fun z hz ↦ sqPrecond_conj_mapsTo_sector d t_min t_max C_lower C_upper c₀ hH_maps hz
    let hEm := fun z hz ↦ sqPrecond_sq_mapsTo_sector d t_min t_max C_lower C_upper c₀ hz
    ∀ {u_1 : EuclideanSpace ℝ (Fin K → Fin 2)}, u_1 ∈ fockSectorSubmodule K N → aNorm A u_1 = 1 →
      A u_1 = lam_1 • E u_1 → (∀ w ∈ fockSectorSubmodule K N, aInner A u_1 w = 0 →
        ⟪E w, w⟫_ℝ ≤ lam_2⁻¹ * ⟪A w, w⟫_ℝ) →
      ∀ (y : ℕ → EuclideanSpace ℝ (Fin K → Fin 2)) (x : ℕ → ℕ → EuclideanSpace ℝ (Fin K → Fin 2))
        (nStep : ℕ → ℕ), y 0 ∈ fockSectorSubmodule K N → aNorm A (u_1 - y 0) ≤ η₀ →
        ∀ (hx_mem : ∀ m k, x m k ∈ fockSectorSubmodule K N), (∀ m, x m 0 = y m) →
        (∀ m, requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig (c + ε_num) ≤
          (nStep m : ℝ)) →
        (∀ m, ∀ k < nStep m, x m (k + 1) ≠ 0 ∧
          ∃ x_c ∈ fockSectorSubmodule K N, ∃ x_star ∈ fockSectorSubmodule K N,
            aNorm A (x_c - pinvitStep A E (x m k) 1) ≤ ε_num * aInvNorm (A.restrict hAm)
              (sector_restrict_pos (precondC_mem_Ioo hCl hCu hc₀).2 hAm fun z hz ↦ by
                simpa [A, S, real_inner_self_eq_norm_sq] using
                  (lrprecond_spectral_equiv ht_min ht_le hc₀ hCl hCu hspecD hHLU hz).1)
              ⟨resVec A E (x m k), resVec_mem_fockSector hAm hEm (hx_mem m k)⟩ ∧
            rayleighLambda A E x_star ≤ rayleighLambda A E x_c ∧
            rayleighLambda A E x_star ≤ rayleighLambda A E (x m k) ∧
            rayleighLambda A E (x m (k + 1)) ≤ rayleighLambda A E x_star +
              t_eig * (rayleighLambda A E (x m k) - rayleighLambda A E x_star)) →
        (∀ m, 0 ≤ aInner A u_1 (x m (nStep m))) →
        (∀ m, y (m + 1) = aNormSectorTrunc K c (outerTheta α (kappaA c K) * outerEta η₀ m)
          ((aNorm A (x m (nStep m)))⁻¹ • x m (nStep m))) →
        0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
          (0 < requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig (c + ε_num) ∧
            requiredInnerSteps (2 * (1 + (1 + α) * kappaA c K)) δ t_eig (c + ε_num) ≤
              C * Real.log (K : ℝ)) ∧
          (∀ m : ℕ, y m ∈ fockSectorSubmodule K N ∧ aNorm A (u_1 - y m) ≤ outerEta η₀ m) ∧
          ∀ m : ℕ, 1 ≤ m →
            TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv K 2).symm (y m)) ≤
              rBest K N A u_1 ((c₁ * outerEta η₀ m) / (1 + c₂ * Real.sqrt ((K : ℝ) - 1))) := by
  intro S A E c C c₁ c₂ hAm hEm u_1 hu1_mem hu1_norm hev hspec_gap y x nStep hy0_mem hy0_err
    hx_mem hx0 hnStep hinner_step horient hy_succ
  have hc_ioo := precondC_mem_Ioo hCl hCu hc₀
  have hS_symm := isHermitian_sqPrecondOp d t_min t_max C_lower C_upper c₀
  have hsym : ∀ {M : FockMat K}, M.IsHermitian → ∀ u v : FockVec K,
      ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := fun {M} hM u v ↦ by
    rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
      Matrix.adjoint_toEuclideanCLM, hM.eq, Matrix.toEuclideanCLM_apply]
  exact main_convergence_and_rank_bounds hK hAm hEm
    (fun u _ v _ ↦ hsym (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hS_symm.eq, hH_symm.eq, Matrix.mul_assoc]) u v)
    (fun u _ v _ ↦ hsym (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS_symm.eq]) u v)
    (fun z _ hz ↦ by
      rw [show E z = S.toEuclideanLin (S.toEuclideanLin z) from toEuclideanLin_mul_apply_eq S S z,
        hsym hS_symm, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun hSz ↦ hz (WithLp.ofLp_injective 2
        ((posDef_sqPrecondOp d ht_min ht_le hCl hCu hc₀).mulVec_injective
          (show S *ᵥ z.ofLp = S *ᵥ 0 by rw [Matrix.mulVec_zero]; exact congrArg WithLp.ofLp hSz)))))
    ⟨hc_ioo.1.le, hc_ioo.2⟩ hα hη₀ hc_ioo.1.le hεn hε_lt ht
    (fun z hz ↦ by simpa [A, S, c, real_inner_self_eq_norm_sq] using
      lrprecond_spectral_equiv ht_min ht_le hc₀ hCl hCu hspecD hHLU hz)
    (fun z hz ↦ by rw [one_smul]; exact lrprecond_norm_sub_le ht_min ht_le hc₀ hCl hCu hH_symm
                     hH_maps hspecD hHLU hz)
    hlam1 hgap_lt hδ hη₀_init hu1_mem hu1_norm hev hspec_gap y x nStep hy0_mem hy0_err hx_mem hx0
    hnStep hinner_step horient hy_succ
end MainTheorem

/-! ### 4. Intermediate Rank Bounds (Remark `rem:intermediateranks`(i)–(ii)) -/

section IntermediateRanks
private lemma maxTTRank_conj_shifted_le {K R_t R_v : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ γ : ℝ) {t : Fin K → Fin K → ℝ}
    {v : Fin K → Fin K → Fin K → Fin K → ℝ} (ht : maxMpoRank (oneParticleOp t) ≤ R_t)
    (hv : maxMpoRank (twoParticleOp v) ≤ R_v) (X : (Fin K → Fin 2) → ℝ) :
    TensorTrain.maxTTRank ((sqPrecondOp d t_min t_max C_lower C_upper c₀ *
        shiftedHamiltonian (hamiltonianOp t v) γ *
        sqPrecondOp d t_min t_max C_lower C_upper c₀) *ᵥ X) ≤
      ((NumericalAnalysis.invSqrtUpperIdx c₀ + 1 -
        NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)).toNat) ^ 2 *
        (R_t + R_v + 1) * TensorTrain.maxTTRank X := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hH : maxMpoRank (shiftedHamiltonian (hamiltonianOp t v) γ) ≤ R_t + R_v + 1 := by
    rw [shiftedHamiltonian_def, hamiltonianOp_def]
    exact (maxMpoRank_add_le _ _).trans (Nat.add_le_add ((maxMpoRank_add_le _ _).trans
      (Nat.add_le_add ht hv)) ((maxMpoRank_smul_le γ 1).trans (by
        rw [← kronProdMatrix_one K]; exact maxMpoRank_kronProdMatrix_le_one _)))
  exact (((maxTTRank_sqPrecondOp_mulVec_le d t_min t_max C_lower C_upper c₀ _).trans
    ((Nat.mul_le_mul_left _ (maxTTRank_mulVec_le _ _)).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (maxTTRank_sqPrecondOp_mulVec_le d t_min t_max C_lower C_upper c₀ X)))
    )).trans_eq (by ring)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hH))

/-- One-step MPS rank bound for `E = S * S` acting on `X`. -/
theorem maxTTRank_sqPrecondOp_sq_mulVec_le {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ : ℝ) (X : (Fin K → Fin 2) → ℝ) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let M_cnt := (NumericalAnalysis.invSqrtUpperIdx c₀ + 1 -
      NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)).toNat
    TensorTrain.maxTTRank ((S * S) *ᵥ X) ≤ M_cnt ^ 2 * TensorTrain.maxTTRank X := by
  intro S M_cnt; rw [← Matrix.mulVec_mulVec]
  exact ((maxTTRank_sqPrecondOp_mulVec_le d t_min t_max C_lower C_upper c₀ _).trans
    (Nat.mul_le_mul_left _ (maxTTRank_sqPrecondOp_mulVec_le d t_min t_max C_lower C_upper c₀ X))
    ).trans_eq (by ring)

/-- General one-step MPS rank bound for `A = S * (H + γ I) * S` acting on `X`. -/
theorem maxTTRank_precondH_mulVec_le_general {K : ℕ} (d : Fin K → ℝ)
    (t_min t_max C_lower C_upper c₀ γ : ℝ) (t : Fin K → Fin K → ℝ)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ) (X : (Fin K → Fin 2) → ℝ) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let H_γ := shiftedHamiltonian (hamiltonianOp t v) γ
    let M_cnt := (NumericalAnalysis.invSqrtUpperIdx c₀ + 1 -
      NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)).toNat
    TensorTrain.maxTTRank ((S * H_γ * S) *ᵥ X) ≤
      M_cnt ^ 2 * ((K + 2) + ((K ^ 2 + 3 * K) / 2 + 2) + 1) * TensorTrain.maxTTRank X :=
  maxTTRank_conj_shifted_le d t_min t_max C_lower C_upper c₀ γ
    (maxMpoRank_oneParticleOp_le t) (maxMpoRank_twoParticleOp_le v) X

/-- Banded one-step MPS rank bound for `A = S * (H + γ I) * S` acting on `X`. -/
theorem maxTTRank_precondH_mulVec_le_banded {K d_band dtilde : ℕ} (hdtilde : 1 ≤ dtilde)
    (d : Fin K → ℝ) (t_min t_max C_lower C_upper c₀ γ : ℝ) (t : Fin K → Fin K → ℝ)
    (ht : ∀ i j : Fin K, (d_band : ℤ) < |(i : ℤ) - j| → t i j = 0)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    (hv : ∀ i j k l : Fin K, (dtilde : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
      (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) → v i j k l = 0)
    (X : (Fin K → Fin 2) → ℝ) :
    let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
    let H_γ := shiftedHamiltonian (hamiltonianOp t v) γ
    let M_cnt := (NumericalAnalysis.invSqrtUpperIdx c₀ + 1 -
      NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)).toNat
    TensorTrain.maxTTRank ((S * H_γ * S) *ᵥ X) ≤
      M_cnt ^ 2 * ((2 * d_band + 2) + (dtilde ^ 2 + 3 * dtilde) + 1) * TensorTrain.maxTTRank X :=
  maxTTRank_conj_shifted_le d t_min t_max C_lower C_upper c₀ γ
    (maxMpoRank_oneParticleOp_banded_le t ht)
    (by have h0 := maxMpoRank_twoParticleOp_banded_le hdtilde v hv; split_ifs at h0 <;> omega) X

private lemma intermediate_rank_of_log_le {K R_A R_E r_m n : ℕ} {C_n E_exp : ℝ}
    (hK : 2 ≤ K) (hCn : 0 ≤ C_n) (A E : FockMat K)
    (hA : ∀ Z, TensorTrain.maxTTRank (A *ᵥ Z) ≤ R_A * TensorTrain.maxTTRank Z)
    (hE : ∀ Z, TensorTrain.maxTTRank (E *ᵥ Z) ≤ R_E * TensorTrain.maxTTRank Z)
    (X : ℕ → (Fin K → Fin 2) → ℝ) (hX0 : TensorTrain.maxTTRank (X 0) ≤ r_m)
    (hn : (n : ℝ) ≤ C_n * Real.log (K : ℝ))
    (hstep : ∀ k < n, ∃ a b e : ℝ, TensorTrain.maxTTRank (X (k + 1)) ≤
      TensorTrain.maxTTRank (a • X k + b • (A *ᵥ X k) + e • (E *ᵥ X k)))
    (hlog : Real.log ((1 + R_A + R_E : ℕ) : ℝ) ≤ E_exp) :
    (TensorTrain.maxTTRank (X n) : ℝ) ≤ (K : ℝ) ^ (C_n * E_exp) * (r_m : ℝ) := by
  have hadd : ∀ U V : (Fin K → Fin 2) → ℝ,
      TensorTrain.maxTTRank (U + V) ≤ TensorTrain.maxTTRank U + TensorTrain.maxTTRank V :=
    fun U V ↦ TensorTrain.maxTTRank_le_iff.mpr fun j ↦ (TensorTrain.ttRankVec_add_le U V j).trans
      (Nat.add_le_add (TensorTrain.ttRankVec_le_maxTTRank U j)
        (TensorTrain.ttRankVec_le_maxTTRank V j))
  have hnat : TensorTrain.maxTTRank (X n) ≤ (1 + R_A + R_E) ^ n * r_m := by
    suffices h : TensorTrain.maxTTRank (X n) ≤
        (1 + R_A + R_E) ^ n * TensorTrain.maxTTRank (X 0) from h.trans (Nat.mul_le_mul_left _ hX0)
    clear hn hX0; induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨a, b, e, hk⟩ := hstep k (Nat.lt_succ_self k)
      have hlin : TensorTrain.maxTTRank (a • X k + b • (A *ᵥ X k) + e • (E *ᵥ X k)) ≤
          (1 + R_A + R_E) * TensorTrain.maxTTRank (X k) :=
        ((hadd _ _).trans (Nat.add_le_add_right (hadd _ _) _)).trans ((Nat.add_le_add
          (Nat.add_le_add (maxTTRank_smul_le a _) ((maxTTRank_smul_le b _).trans (hA (X k))))
          ((maxTTRank_smul_le e _).trans (hE (X k)))).trans_eq (by ring))
      exact ((hk.trans hlin).trans (Nat.mul_le_mul_left _ (ih fun j hj ↦
        hstep j (Nat.lt_succ_of_lt hj)))).trans_eq (by rw [pow_succ']; ring)
  set R_step : ℕ := 1 + R_A + R_E
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hR1 : (1 : ℝ) ≤ (R_step : ℝ) := by exact_mod_cast (by dsimp [R_step]; omega : 1 ≤ R_step)
  have hpow : (R_step : ℝ) ^ n ≤ (K : ℝ) ^ (C_n * E_exp) := by
    rw [Real.rpow_def_of_pos hKR, ← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < R_step) n),
      Real.log_pow]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hn (Real.log_nonneg hR1)).trans
      ((mul_le_mul_of_nonneg_left hlog (mul_nonneg hCn
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))))).trans_eq (by ring)))
  exact (show (TensorTrain.maxTTRank (X n) : ℝ) ≤ (R_step : ℝ) ^ n * (r_m : ℝ) by
    exact_mod_cast hnat).trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg r_m))

/-- **Remark `rem:intermediateranks`(i) (`BKPsqpinvit.tex`, Sec. 4.6)**:
intermediate MPS rank bound after `n ≤ C_n log K` inner steps for a general Hamiltonian. -/
theorem intermediate_rank_bound_general {K : ℕ} (hK : 2 ≤ K) (d : Fin K → ℝ)
    {t_min t_max C_lower C_upper c₀ γ C_n : ℝ} (ht_min : 0 < t_min) (ht_le : t_min ≤ t_max)
    (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) (hCn : 0 ≤ C_n) (t : Fin K → Fin K → ℝ)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ) (X : ℕ → (Fin K → Fin 2) → ℝ) {r_m n : ℕ}
    (hX0 : TensorTrain.maxTTRank (X 0) ≤ r_m) (hn : (n : ℝ) ≤ C_n * Real.log (K : ℝ))
    (hstep : ∀ k < n, ∃ a b e : ℝ, let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
      let A := S * shiftedHamiltonian (hamiltonianOp t v) γ * S; let E := S * S
      TensorTrain.maxTTRank (X (k + 1)) ≤
        TensorTrain.maxTTRank (a • X k + b • (A *ᵥ X k) + e • (E *ᵥ X k))) :
    let M_cnt := (NumericalAnalysis.invSqrtUpperIdx c₀ + 1 -
      NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)).toNat
    (TensorTrain.maxTTRank (X n) : ℝ) ≤
      (K : ℝ) ^ ((5 * C_n) * (Real.log (K : ℝ) + 2 * (M_cnt : ℝ))) * (r_m : ℝ) := by
  intro M_cnt; set S := sqPrecondOp d t_min t_max C_lower C_upper c₀
  set R_H : ℕ := (K + 2) + ((K ^ 2 + 3 * K) / 2 + 2) + 1
  have hM_le := NumericalAnalysis.invSqrtLowerIdx_le_invSqrtUpperIdx hc₀
    ((one_le_div ht_min).mpr ht_le)
  have hM_pos : 1 ≤ M_cnt := by dsimp [M_cnt]; omega
  have hR_le : 1 + M_cnt ^ 2 * R_H + M_cnt ^ 2 ≤ K ^ 5 * M_cnt ^ 2 := by
    have hRH : R_H + 1 ≤ 4 * K ^ 2 := by
      have := Nat.div_mul_le_self (K ^ 2 + 3 * K) 2; have : 2 * K ≤ K ^ 2 := by nlinarith
      dsimp [R_H]; omega
    have h5 : 5 ≤ K ^ 3 := by have := Nat.pow_le_pow_left hK 3; omega
    calc 1 + M_cnt ^ 2 * R_H + M_cnt ^ 2 = 1 + M_cnt ^ 2 * (R_H + 1) := by ring
      _ ≤ 5 * K ^ 2 * M_cnt ^ 2 := by nlinarith
      _ ≤ K ^ 3 * K ^ 2 * M_cnt ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5)
      _ = K ^ 5 * M_cnt ^ 2 := by ring
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hMR : (0 : ℝ) < (M_cnt : ℝ) := by exact_mod_cast (by omega : 0 < M_cnt)
  have hlogR : Real.log ((1 + M_cnt ^ 2 * R_H + M_cnt ^ 2 : ℕ) : ℝ) ≤
      5 * (Real.log (K : ℝ) + 2 * (M_cnt : ℝ)) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 1 + M_cnt ^ 2 * R_H + M_cnt ^ 2))
      (show ((1 + M_cnt ^ 2 * R_H + M_cnt ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 5 * (M_cnt : ℝ) ^ 2 by
        exact_mod_cast hR_le)
    rw [Real.log_mul (pow_ne_zero 5 hKR.ne') (pow_ne_zero 2 hMR.ne'), Real.log_pow,
      Real.log_pow] at h1
    have hlogM := (Real.log_le_sub_one_of_pos hMR).trans (by linarith : (M_cnt : ℝ) - 1 ≤ M_cnt)
    push_cast at h1 ⊢; nlinarith
  rw [show (5 * C_n) * (Real.log (K : ℝ) + 2 * (M_cnt : ℝ)) =
      C_n * (5 * (Real.log (K : ℝ) + 2 * (M_cnt : ℝ))) by ring]
  exact intermediate_rank_of_log_le hK hCn (S * shiftedHamiltonian (hamiltonianOp t v) γ * S)
    (S * S) (maxTTRank_precondH_mulVec_le_general d t_min t_max C_lower C_upper c₀ γ t v)
    (maxTTRank_sqPrecondOp_sq_mulVec_le d t_min t_max C_lower C_upper c₀) X hX0 hn hstep hlogR

/-- **Remark `rem:intermediateranks`(ii) (`BKPsqpinvit.tex`, Sec. 4.6)**:
intermediate MPS rank bound after `n ≤ C_n log K` inner steps for a banded Hamiltonian. -/
theorem intermediate_rank_bound_banded {K d_band dtilde : ℕ} (hK : 2 ≤ K)
    (hdtilde : 1 ≤ dtilde) (d : Fin K → ℝ) {t_min t_max C_lower C_upper c₀ γ C_n : ℝ}
    (ht_min : 0 < t_min) (ht_le : t_min ≤ t_max) (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) (hCn : 0 ≤ C_n)
    (t : Fin K → Fin K → ℝ) (ht : ∀ i j : Fin K, (d_band : ℤ) < |(i : ℤ) - j| → t i j = 0)
    (v : Fin K → Fin K → Fin K → Fin K → ℝ)
    (hv : ∀ i j k l : Fin K, (dtilde : ℤ) < max |(i : ℤ) - j| (max |(i : ℤ) - k| (max |(i : ℤ) - l|
      (max |(j : ℤ) - k| (max |(j : ℤ) - l| |(k : ℤ) - l|)))) → v i j k l = 0)
    (X : ℕ → (Fin K → Fin 2) → ℝ) {r_m n : ℕ} (hX0 : TensorTrain.maxTTRank (X 0) ≤ r_m)
    (hn : (n : ℝ) ≤ C_n * Real.log (K : ℝ))
    (hstep : ∀ k < n, ∃ a b e : ℝ, let S := sqPrecondOp d t_min t_max C_lower C_upper c₀
      let A := S * shiftedHamiltonian (hamiltonianOp t v) γ * S; let E := S * S
      TensorTrain.maxTTRank (X (k + 1)) ≤
        TensorTrain.maxTTRank (a • X k + b • (A *ᵥ X k) + e • (E *ᵥ X k))) :
    let M_cnt := (NumericalAnalysis.invSqrtUpperIdx c₀ + 1 -
      NumericalAnalysis.invSqrtLowerIdx c₀ (t_max / t_min)).toNat
    (TensorTrain.maxTTRank (X n) : ℝ) ≤ (K : ℝ) ^ ((3 * C_n) *
      (Real.log (max (d_band : ℝ) ((dtilde : ℝ) ^ 2)) + 2 * (M_cnt : ℝ))) * (r_m : ℝ) := by
  intro M_cnt; set S := sqPrecondOp d t_min t_max C_lower C_upper c₀
  set R_H : ℕ := (2 * d_band + 2) + (dtilde ^ 2 + 3 * dtilde) + 1
  set D_band : ℕ := max d_band (dtilde ^ 2)
  have hM_le := NumericalAnalysis.invSqrtLowerIdx_le_invSqrtUpperIdx hc₀
    ((one_le_div ht_min).mpr ht_le)
  have hM_pos : 1 ≤ M_cnt := by dsimp [M_cnt]; omega
  have hD_pos : 1 ≤ D_band := le_trans (by nlinarith) (le_max_right _ _)
  have hR_le : 1 + M_cnt ^ 2 * R_H + M_cnt ^ 2 ≤ 11 * D_band * M_cnt ^ 2 := by
    have hd_le : d_band ≤ D_band := le_max_left _ _
    have hdt2_le : dtilde ^ 2 ≤ D_band := le_max_right _ _
    have hdt_le : dtilde ≤ D_band := le_trans (by nlinarith) hdt2_le
    have hRH : R_H + 1 ≤ 10 * D_band := by dsimp [R_H]; omega
    nlinarith
  have hMR : (0 : ℝ) < (M_cnt : ℝ) := by exact_mod_cast (by omega : 0 < M_cnt)
  have hDR : (0 : ℝ) < (D_band : ℝ) := by exact_mod_cast (by omega : 0 < D_band)
  have hD_cast : (D_band : ℝ) = max (d_band : ℝ) ((dtilde : ℝ) ^ 2) := by
    dsimp [D_band]; push_cast; rfl
  have hlog11 : Real.log 11 ≤ 4 := by
    have hpow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 4
    rw [← Real.exp_nat_mul] at hpow4
    exact (Real.log_le_log (by norm_num) (by norm_num at hpow4 ⊢; linarith)).trans_eq
      (Real.log_exp 4)
  have hlogR : Real.log ((1 + M_cnt ^ 2 * R_H + M_cnt ^ 2 : ℕ) : ℝ) ≤
      3 * (Real.log (max (d_band : ℝ) ((dtilde : ℝ) ^ 2)) + 2 * (M_cnt : ℝ)) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 1 + M_cnt ^ 2 * R_H + M_cnt ^ 2))
      (show ((1 + M_cnt ^ 2 * R_H + M_cnt ^ 2 : ℕ) : ℝ) ≤ 11 * (D_band : ℝ) * (M_cnt : ℝ) ^ 2 by
        exact_mod_cast hR_le)
    rw [Real.log_mul (mul_ne_zero (by norm_num) hDR.ne') (pow_ne_zero 2 hMR.ne'),
      Real.log_mul (by norm_num) hDR.ne', Real.log_pow, hD_cast] at h1
    have hlogM := (Real.log_le_sub_one_of_pos hMR).trans (by linarith : (M_cnt : ℝ) - 1 ≤ M_cnt)
    have hM_ge1 : (1 : ℝ) ≤ (M_cnt : ℝ) := by exact_mod_cast hM_pos
    have hlogD : 0 ≤ Real.log (max (d_band : ℝ) ((dtilde : ℝ) ^ 2)) := by
      rw [← hD_cast]; exact Real.log_nonneg (by exact_mod_cast hD_pos)
    push_cast at h1 ⊢; nlinarith
  rw [show (3 * C_n) * (Real.log (max (d_band : ℝ) ((dtilde : ℝ) ^ 2)) + 2 * (M_cnt : ℝ)) =
      C_n * (3 * (Real.log (max (d_band : ℝ) ((dtilde : ℝ) ^ 2)) + 2 * (M_cnt : ℝ))) by ring]
  exact intermediate_rank_of_log_le hK hCn (S * shiftedHamiltonian (hamiltonianOp t v) γ * S)
    (S * S) (maxTTRank_precondH_mulVec_le_banded hdtilde d t_min t_max C_lower C_upper c₀ γ t ht v
      hv) (maxTTRank_sqPrecondOp_sq_mulVec_le d t_min t_max C_lower C_upper c₀) X hX0 hn hstep hlogR
end IntermediateRanks

/-! ### 5. Non-Vacuity / Joint-Hypothesis Witness on `fockSectorSubmodule 2 1` -/

section NonVacuityWitness
private lemma fock21_basis_mem (b : Fin 2 → Fin 2) (hb : occCount b = 1) (c : ℝ) :
    (WithLp.toLp 2 (fun α ↦ if α = b then c else 0) : FockVec 2) ∈ fockSectorSubmodule 2 1 := by
  rw [mem_fockSectorSubmodule_iff, TensorTrain.inQuantumSector_iff]; intro α hne
  have hnb : α ≠ b := fun h ↦ hne (by rw [h, ← occCount_eq_sum_fermionWeight, hb])
  simp [hnb]

private lemma fock21_sum_eq (z : FockVec 2) (hz : z ∈ fockSectorSubmodule 2 1)
    (f : (Fin 2 → Fin 2) → ℝ → ℝ) (hf0 : ∀ α, f α 0 = 0) :
    (∑ α : Fin 2 → Fin 2, f α (z.ofLp α)) =
      f ![1, 0] (z.ofLp ![1, 0]) + f ![0, 1] (z.ofLp ![0, 1]) := by
  have hocc : ∀ α : Fin 2 → Fin 2, occCount α = 1 ↔ α = ![1, 0] ∨ α = ![0, 1] := fun α ↦ by
    rw [occCount_def]; revert α; decide
  rw [← Finset.sum_subset (Finset.subset_univ ({![1, 0], ![0, 1]} : Finset (Fin 2 → Fin 2)))]
  · exact Finset.sum_pair (by decide)
  · intro α _ hα; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    rw [(TensorTrain.inQuantumSector_iff.mp ((mem_fockSectorSubmodule_iff 2 1 z).mp hz)) α
      (by rw [← occCount_eq_sum_fermionWeight, ne_eq, hocc]
          rintro (rfl | rfl) <;> [exact hα.1 rfl; exact hα.2 rfl]), hf0]

/-- **Non-vacuity / joint-hypothesis witness**: on `fockSectorSubmodule 2 1` (`dim = 2`),
`A = diagOneParticleOp ![2 / 3, 4 / 3]` and `E = id` have distinct eigenvalues `2/3 < 4/3` and
jointly satisfy every hypothesis and conclusion of `quasioptr_bounds` and
`main_convergence_and_rank_bounds` from a non-eigenvector initial state. -/
theorem main_nonvacuous_witness :
    let A := (diagOneParticleOp (![2 / 3, 4 / 3] : Fin 2 → ℝ)).toEuclideanLin
    let E : EuclideanSpace ℝ (Fin 2 → Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 → Fin 2) := LinearMap.id
    let u_1 : EuclideanSpace ℝ (Fin 2 → Fin 2) :=
      WithLp.toLp 2 (fun α ↦ if α = ![1, 0] then Real.sqrt (3 / 2) else 0)
    Module.finrank ℝ (fockSectorSubmodule 2 1) = 2 ∧
      u_1 ∈ fockSectorSubmodule 2 1 ∧ aNorm A u_1 = 1 ∧ A u_1 = (2 / 3 : ℝ) • E u_1 ∧
      ∃ (y : ℕ → EuclideanSpace ℝ (Fin 2 → Fin 2)) (C c₁ c₂ : ℝ),
        0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
          0 < requiredInnerSteps (2 * (1 + (1 + 1) * kappaA (1 / 3) 2)) 2 (1 / 2) (1 / 3 + 1 / 3) ∧
          requiredInnerSteps (2 * (1 + (1 + 1) * kappaA (1 / 3) 2)) 2 (1 / 2) (1 / 3 + 1 / 3) ≤
            C * Real.log 2 ∧
          (∀ m : ℕ, y m ∈ fockSectorSubmodule 2 1 ∧ aNorm A (u_1 - y m) ≤ outerEta (1 / 4) m) ∧
          ∀ m : ℕ, 1 ≤ m →
            TensorTrain.maxTTRank ((TensorTrain.tensorEuclideanEquiv 2 2).symm (y m)) ≤
              rBest 2 1 A u_1 ((c₁ * outerEta (1 / 4) m) / (1 + c₂ * Real.sqrt (2 - 1))) := by
  intro A E u_1
  have hA_app : ∀ (z : FockVec 2) (α : Fin 2 → Fin 2),
      (A z).ofLp α = ((2 / 3 : ℝ) * ((α 0).1 : ℝ) + (4 / 3 : ℝ) * ((α 1).1 : ℝ)) * z.ofLp α :=
    fun z α ↦ by
      change ((diagOneParticleOp (![2 / 3, 4 / 3] : Fin 2 → ℝ)) *ᵥ z.ofLp) α = _
      rw [diagOneParticleOp_eq_diagonal, Matrix.mulVec_diagonal, Fin.sum_univ_two]; simp
  have hA_inn : ∀ z ∈ fockSectorSubmodule 2 1,
      ⟪A z, z⟫_ℝ = (2 / 3 : ℝ) * (z.ofLp ![1, 0]) ^ 2 + (4 / 3 : ℝ) * (z.ofLp ![0, 1]) ^ 2 :=
    fun z hz ↦ by
      rw [PiLp.inner_apply, show (∑ α : Fin 2 → Fin 2, ⟪(A z).ofLp α, z.ofLp α⟫_ℝ) =
        ∑ α : Fin 2 → Fin 2, z.ofLp α * (((2 / 3 : ℝ) * ((α 0).1 : ℝ) +
          (4 / 3 : ℝ) * ((α 1).1 : ℝ)) * z.ofLp α) from Finset.sum_congr rfl fun α _ ↦ by
          simp [RCLike.inner_apply, hA_app],
        fock21_sum_eq z hz (fun α t ↦ t * (((2 / 3 : ℝ) * ((α 0).1 : ℝ) +
          (4 / 3 : ℝ) * ((α 1).1 : ℝ)) * t)) (fun _ ↦ by ring)]; norm_num; ring
  have hnorm_sq : ∀ z ∈ fockSectorSubmodule 2 1,
      ‖z‖ ^ 2 = (z.ofLp ![1, 0]) ^ 2 + (z.ofLp ![0, 1]) ^ 2 := fun z hz ↦ by
    rw [PiLp.norm_sq_eq_of_L2, show (∑ α : Fin 2 → Fin 2, ‖z.ofLp α‖ ^ 2) = ∑ α : Fin 2 → Fin 2,
      (z.ofLp α) ^ 2 from Finset.sum_congr rfl fun α _ ↦ by simp [Real.norm_eq_abs]]
    exact fock21_sum_eq z hz (fun _ t ↦ t ^ 2) (fun _ ↦ by ring)
  have hu1_mem : u_1 ∈ fockSectorSubmodule 2 1 :=
    fock21_basis_mem ![1, 0] (by rw [occCount_def]; decide) _
  have hu1_norm : aNorm A u_1 = 1 := by
    rw [aNorm_def, hA_inn u_1 hu1_mem, show u_1.ofLp ![1, 0] = Real.sqrt (3 / 2) by simp [u_1],
      show u_1.ofLp ![0, 1] = 0 by simp [u_1, show (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] by decide],
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
  have hev : A u_1 = (2 / 3 : ℝ) • E u_1 := by
    ext α; rw [hA_app]; simp only [E, LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, u_1]
    by_cases hα : α = ![1, 0]
    · subst hα; norm_num
    · simp [hα]
  have hA_maps : ∀ z ∈ fockSectorSubmodule 2 1, A z ∈ fockSectorSubmodule 2 1 :=
    fun _ hz ↦ diagOneParticleOp_mapsTo_sector _ hz
  have hspecA : ∀ z ∈ fockSectorSubmodule 2 1,
      (1 - (1 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ (1 + (1 / 3 : ℝ)) * ‖z‖ ^ 2 :=
    fun z hz ↦ by
      rw [hA_inn z hz, hnorm_sq z hz]
      exact ⟨by nlinarith [sq_nonneg (z.ofLp ![0, 1])], by nlinarith [sq_nonneg (z.ofLp ![1, 0])]⟩
  let u_2 : FockVec 2 := WithLp.toLp 2 (fun α ↦ if α = ![0, 1] then Real.sqrt (3 / 4) else 0)
  have hu2_mem : u_2 ∈ fockSectorSubmodule 2 1 :=
    fock21_basis_mem ![0, 1] (by rw [occCount_def]; decide) _
  let y : ℕ → FockVec 2
    | 0 => u_1 + (1 / 8 : ℝ) • u_2
    | m + 1 => aNormSectorTrunc 2 (1 / 3) (outerTheta 1 (kappaA (1 / 3) 2) * outerEta (1 / 4) m) u_1
  let n0 : ℕ := ⌈requiredInnerSteps (2 * (1 + (1 + 1) * kappaA (1 / 3) 2)) 2 (1 / 2)
    (1 / 3 + 1 / 3)⌉₊
  let x : ℕ → ℕ → FockVec 2 := fun m k ↦ if k = 0 then y m else u_1
  have hn0_pos : 0 < n0 := Nat.ceil_pos.mpr (requiredInnerSteps_outer_le_const_mul_log (K := 2)
    le_rfl zero_lt_one (by norm_num) (by norm_num) (by norm_num)).2.1
  have hu1_ne : u_1 ≠ 0 := fun h0 ↦ by rw [h0, aNorm_zero_eq] at hu1_norm; norm_num at hu1_norm
  have hy_mem : ∀ m, y m ∈ fockSectorSubmodule 2 1 := fun m ↦ by
    cases m with
    | zero =>
      exact (fockSectorSubmodule 2 1).add_mem hu1_mem ((fockSectorSubmodule 2 1).smul_mem _ hu2_mem)
    | succ _ => exact aNormSectorTrunc_mem_fockSector (by decide) _ _ hu1_mem
  have hy_ne : ∀ m, y m ≠ 0 := fun m ↦ by
    cases m with
    | zero =>
      intro h0; have h1 := congrArg (fun z : FockVec 2 ↦ z.ofLp ![1, 0]) h0
      have hne : (![1, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by decide
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_1, u_2, ↓reduceIte, hne,
        mul_zero, add_zero, PiLp.zero_apply] at h1
      exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne' h1
    | succ j =>
      intro h0; have hκ := kappaA_nonneg (1 / 3) 2
      have hθ : outerTheta 1 (kappaA (1 / 3) 2) ≤ 1 / 2 := by
        rw [outerTheta_def, div_le_iff₀ (by positivity)]; linarith
      have htol := aNorm_sub_aNormSectorTrunc_le (K := 2) (N := 1) (by decide)
        (by norm_num : (1 / 3 : ℝ) ∈ Set.Ico 0 1) (mul_nonneg (outerTheta_nonneg zero_lt_one hκ)
          (outerEta_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j)) (fun z hz ↦ (hspecA z hz).2) hu1_mem
      have hle : outerTheta 1 (kappaA (1 / 3) 2) * outerEta (1 / 4) j ≤ 1 / 8 := by
        nlinarith [outerEta_le_init (by norm_num : (0 : ℝ) ≤ 1 / 4) j,
          outerEta_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j, outerTheta_nonneg zero_lt_one hκ]
      change aNorm A (u_1 - y (j + 1)) ≤ _ at htol; rw [h0, sub_zero, hu1_norm] at htol; linarith
  have hlam_min : ∀ z ∈ fockSectorSubmodule 2 1, z ≠ 0 → (2 / 3 : ℝ) ≤ rayleighLambda A E z :=
    fun z hz hzne ↦ by
      rw [rayleighLambda_def, show ⟪E z, z⟫_ℝ = ‖z‖ ^ 2 from real_inner_self_eq_norm_sq z,
        le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hzne)), hA_inn z hz, hnorm_sq z hz]
      nlinarith [sq_nonneg (z.ofLp ![0, 1])]
  have hlam_u1 : rayleighLambda A E u_1 = 2 / 3 := by
    rw [rayleighLambda_def, hev, real_inner_smul_left]
    exact mul_div_cancel_right₀ (2 / 3) (by
      rw [show ⟪E u_1, u_1⟫_ℝ = ‖u_1‖ ^ 2 from real_inner_self_eq_norm_sq u_1]
      exact (sq_pos_of_pos (norm_pos_iff.mpr hu1_ne)).ne')
  have hmain := main_convergence_and_rank_bounds (K := 2) (N := 1) le_rfl hA_maps (fun _ hz ↦ hz)
    (fun u _ v _ ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [RCLike.inner_apply, hA_app]; ring)
    (fun _ _ _ _ ↦ rfl) (fun z _ hz ↦ by
      rw [show ⟪E z, z⟫_ℝ = ‖z‖ ^ 2 from real_inner_self_eq_norm_sq z]
      exact sq_pos_of_pos (norm_pos_iff.mpr hz))
    (c := 1 / 3) (α := 1) (η₀ := 1 / 4) (ω_c := 1) (ε_iter := 1 / 3) (ε_num := 1 / 3)
    (t_eig := 1 / 2) (lam_1 := 2 / 3) (lam_2 := 4 / 3) (δ := 2)
    (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hspecA (fun z hz ↦ by
      rw [one_smul]; refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (by norm_num)
        (norm_nonneg z)) ?_
      rw [← pow_two, ← pow_two, mul_pow, hnorm_sq _ ((fockSectorSubmodule 2 1).sub_mem hz
        (hA_maps z hz)), hnorm_sq z hz,
        show (z - A z).ofLp ![1, 0] = (1 / 3 : ℝ) * z.ofLp ![1, 0] by
          simp only [PiLp.sub_apply, hA_app]; norm_num; ring,
        show (z - A z).ofLp ![0, 1] = -(1 / 3 : ℝ) * z.ofLp ![0, 1] by
          simp only [PiLp.sub_apply, hA_app]; norm_num; ring]; linarith)
    (by norm_num) (by norm_num) (by rw [gapDelta0_def]; norm_num)
    (by rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])
    hu1_mem hu1_norm hev (fun w hw horth ↦ by
      rw [aInner_def, hev, real_inner_smul_left] at horth
      have hEw : ⟪E u_1, w⟫_ℝ = Real.sqrt (3 / 2) * w.ofLp ![1, 0] := by
        rw [PiLp.inner_apply, Finset.sum_eq_single (![1, 0] : Fin 2 → Fin 2)]
        · simp [E, u_1, RCLike.inner_apply, mul_comm]
        · intro α _ hα; simp [E, u_1, hα]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hEw] at horth
      have hw10 : w.ofLp ![1, 0] = 0 := (mul_eq_zero.mp (by linarith :
        ((2 / 3 : ℝ) * Real.sqrt (3 / 2)) * w.ofLp ![1, 0] = 0)).resolve_left
        (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')
      rw [show ⟪E w, w⟫_ℝ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w, hnorm_sq w hw, hA_inn w hw,
        hw10]; linarith)
    y x (fun _ ↦ n0) (hy_mem 0) (by
      rw [show u_1 - y 0 = (-(1 / 8 : ℝ)) • u_2 by dsimp [y]; rw [neg_smul]; abel, aNorm_def,
        hA_inn _ ((fockSectorSubmodule 2 1).smul_mem _ hu2_mem),
        show ((-(1 / 8 : ℝ)) • u_2).ofLp ![1, 0] = 0 by simp [u_2],
        show ((-(1 / 8 : ℝ)) • u_2).ofLp ![0, 1] = -(1 / 8 : ℝ) * Real.sqrt (3 / 4) by simp [u_2],
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4),
        show (2 / 3 : ℝ) * 0 ^ 2 + (4 / 3 : ℝ) * ((-(1 / 8 : ℝ)) ^ 2 * (3 / 4)) =
          (1 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]; norm_num)
    (fun m k ↦ by by_cases h : k = 0 <;> simp [x, h, hy_mem, hu1_mem])
    (fun m ↦ by simp [x]) (fun _ ↦ Nat.le_ceil _)
    (fun m k _ ↦ by
      have hxmk_mem : x m k ∈ fockSectorSubmodule 2 1 := by
        by_cases h : k = 0 <;> simp [x, h, hy_mem, hu1_mem]
      have hxmk_ne : x m k ≠ 0 := by by_cases h : k = 0 <;> simp [x, h, hy_ne, hu1_ne]
      have hxc_mem : pinvitStep A E (x m k) 1 ∈ fockSectorSubmodule 2 1 := by
        rw [pinvitStep_def]; exact (fockSectorSubmodule 2 1).sub_mem hxmk_mem
          ((fockSectorSubmodule 2 1).smul_mem _ (resVec_mem_fockSector hA_maps (fun _ hz ↦ hz)
            hxmk_mem))
      have hxc_ne : pinvitStep A E (x m k) 1 ≠ 0 := fun h0 ↦ by
        have hzz : ⟪x m k, x m k⟫_ℝ ≠ 0 := by
          rw [real_inner_self_eq_norm_sq]; exact (sq_pos_of_pos (norm_pos_iff.mpr hxmk_ne)).ne'
        have hinn : ⟪pinvitStep A E (x m k) 1, x m k⟫_ℝ = ⟪x m k, x m k⟫_ℝ := by
          rw [pinvitStep_def, resVec_def, one_smul, rayleighLambda_def, inner_sub_left,
            inner_sub_left, real_inner_smul_left]
          change ⟪x m k, x m k⟫_ℝ - (⟪A (x m k), x m k⟫_ℝ - ⟪A (x m k), x m k⟫_ℝ /
            ⟪x m k, x m k⟫_ℝ * ⟪x m k, x m k⟫_ℝ) = ⟪x m k, x m k⟫_ℝ
          rw [div_mul_cancel₀ _ hzz, sub_self, sub_zero]
        rw [h0, inner_zero_left] at hinn; exact hzz hinn.symm
      have hx_succ : x m (k + 1) = u_1 := by simp [x]
      refine ⟨by rw [hx_succ]; exact hu1_ne, pinvitStep A E (x m k) 1, hxc_mem, u_1, hu1_mem,
        by rw [sub_self, aNorm_zero_eq]; exact mul_nonneg (by norm_num) (aInvNorm_nonneg _ _ _),
        by rw [hlam_u1]; exact hlam_min _ hxc_mem hxc_ne,
        by rw [hlam_u1]; exact hlam_min _ hxmk_mem hxmk_ne, ?_⟩
      rw [hx_succ]; linarith [hlam_min _ hxmk_mem hxmk_ne, hlam_u1])
    (fun m ↦ by
      rw [show x m n0 = u_1 by simp [x, hn0_pos.ne'], aInner_def, hA_inn u_1 hu1_mem]; positivity)
    (fun m ↦ by rw [show x m n0 = u_1 by simp [x, hn0_pos.ne'], hu1_norm, inv_one, one_smul])
  exact ⟨by rw [finrank_fockSectorSubmodule]; decide, hu1_mem, hu1_norm, hev, y,
    outerStepCountConst 1 (1 / 3) 2 (1 / 2) (1 / 3 + 1 / 3), 1,
    (1 + 1) * Real.sqrt ((1 + 1 / 3) / (1 - 1 / 3)),
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1.1, by simpa using hmain.2.2.2.1.2,
    hmain.2.2.2.2.1, fun m hm ↦ by simpa using hmain.2.2.2.2.2 m hm⟩
end NonVacuityWitness

end
end
end Papers.arxiv_2604_16118
