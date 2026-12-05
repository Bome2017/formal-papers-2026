module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_13201.Defs
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Sinkhorn Linearization, Restricted Hessian Sandwich, and Schur Complement

Tangent-space KKT characterization, reduced marginal constraint matrix, restricted tangent-space
Hessian spectral sandwich, exact Sinkhorn sensitivity operator, and Schur-complement representation
for `arXiv:2608.13201v1` under standard Lean axioms (`Matrix.Norms.Elementwise` on `Matrix`).

## Main declarations
- `dotProduct_mulVec_eq_inner`, `posSemidef_of_inner_nonneg`, `inner_nonneg_of_posSemidef`.
- `isSinkhornPlan_iff_tangentProj_eq_zero`, `vecTangentProjCLM`, `planDiagCLM`, `invPlanDiagCLM`.
- `ReducedMargIdx`, `reducedConstraintMat`, `kktBlockLM`, `bijective_kktBlockLM`.
- `tangentBasisIsometry`, `restrictedHessian`, `restrictedHessianCLE`,
  `restrictedHessian_inv_sandwich`, `planSensitivityOfPlanCLM`, `planSensitivityCLM`,
  `schurComplementCLM`, `neg_planSensitivityCLM_eq_schurComplement`.

## Source correspondence
- `sections/sinkhorn_linearization.tex`: KKT tangent equation `(31)` (14–35), reduced constraint
  matrix `A` and KKT operator (46–64), restricted Hessian `(33)` and Lemma 3.1 `(34)`
  (`lem:sandwich`, 65–123), exact linearization `(35)` and Schur complement `(36)` (124–156).
-/
public section
namespace Papers.arxiv_2608_13201
open Matrix
open scoped InnerProductSpace MatrixOrder
local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ
variable {F K d : ℕ} {C : Mat K} {a b : Fin K → ℝ} {ε : ℝ} {π : Mat K} {Φ : Fin F → Mat K}

section QuadHelpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem dotProduct_mulVec_eq_inner (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    star x ⬝ᵥ M *ᵥ x = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct,
    star_trivial]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem toEuclideanLin_smul_one (r : ℝ) (z : EuclideanSpace ℝ ι) :
    (r • (1 : Matrix ι ι ℝ)).toEuclideanLin z = r • z := by ext i; simp
theorem posSemidef_of_inner_nonneg {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (h : ∀ z : EuclideanSpace ℝ ι, 0 ≤ ⟪z, M.toEuclideanLin z⟫_ℝ) : M.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun x ↦ by
    rw [dotProduct_mulVec_eq_inner]; exact h (WithLp.toLp 2 x)⟩
theorem inner_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v.ofLp
  rwa [dotProduct_mulVec_eq_inner, WithLp.toLp_ofLp] at h
end QuadHelpers

/-- Tangent-projection KKT characterization of a positive transport coupling. -/
theorem isSinkhornPlan_iff_tangentProj_eq_zero (hab : IsPositiveMarginalPair a b)
    (hπ_mem : π ∈ Matrix.transportPolytope a b) (hπ_pos : ∀ i j, 0 < π i j) :
    IsSinkhornPlan C a b ε π ↔ tangentProj (C + ε • π.map Real.log) = 0 := by
  have := hab.neZero_K; rw [isSinkhornPlan_iff, tangentProj_eq_zero_iff, mem_gaugeSubspace_iff]
  refine ⟨fun ⟨_, _, α, β, hk⟩ ↦ ⟨-α, -β, fun i j ↦ ?_⟩,
    fun ⟨α, β, h⟩ ↦ ⟨hπ_mem, hπ_pos, -α, -β, fun i j ↦ ?_⟩⟩
  · have h := hk i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Pi.neg_apply, smul_eq_mul]
    linarith
  · have h0 := h i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h0
    simp only [Pi.neg_apply]; linarith

theorem tangentProj_add_log_sinkhornPlan (C : Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) : tangentProj (C + ε • (sinkhornPlan C a b ε).map Real.log) = 0 :=
  (isSinkhornPlan_iff_tangentProj_eq_zero hab (sinkhornPlan_mem_transportPolytope C hab ε)
    (sinkhornPlan_pos C hab hε)).mp (isSinkhornPlan_sinkhornPlan C hab hε)

/-- Orthogonal projection onto `vecTangentSubspace K` as a continuous linear map on `VecMat K`. -/
noncomputable def vecTangentProjCLM (K : ℕ) : VecMat K →L[ℝ] VecMat K :=
  (vecTangentSubspace K).starProjection
theorem vecTangentProjCLM_def (K : ℕ) :
    vecTangentProjCLM K = (vecTangentSubspace K).starProjection := by rfl
@[simp, grind =] theorem vecTangentProjCLM_vecEquiv [NeZero K] (M : Mat K) :
    vecTangentProjCLM K (vecEquiv K M) = vecEquiv K (tangentProj M) :=
  starProjection_vecTangentSubspace_vecEquiv M
theorem vecTangentProjCLM_mem (u : VecMat K) : vecTangentProjCLM K u ∈ vecTangentSubspace K :=
  Submodule.starProjection_apply_mem _ u
theorem vecTangentProjCLM_eq_self_of_mem {u : VecMat K} (hu : u ∈ vecTangentSubspace K) :
    vecTangentProjCLM K u = u := Submodule.starProjection_eq_self_iff.mpr hu
theorem vecTangentProjCLM_eq_zero_iff [NeZero K] {u : VecMat K} :
    vecTangentProjCLM K u = 0 ↔ u ∈ vecGaugeSubspace K := by
  rw [vecTangentProjCLM_def, Submodule.starProjection_apply_eq_zero_iff,
    vecTangentSubspace_eq_orthogonal, Submodule.orthogonal_orthogonal]
theorem vecTangentProjCLM_adjoint : (vecTangentProjCLM K).adjoint = vecTangentProjCLM K :=
  ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, vecTangentProjCLM_def,
      Submodule.inner_starProjection_left_eq_right]
theorem norm_vecTangentProjCLM_apply_le (u : VecMat K) : ‖vecTangentProjCLM K u‖ ≤ ‖u‖ :=
  Submodule.norm_starProjection_apply_le _ u

/-- Diagonal multiplication operator `D_π` on `VecMat K`. -/
noncomputable def planDiagCLM (π : Mat K) : VecMat K →L[ℝ] VecMat K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ π p.1 p.2 * x p
      map_add' := fun _ _ ↦ by ext p; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_left_comm] }
/-- Inverse diagonal multiplication operator `D_π⁻¹` on `VecMat K`. -/
noncomputable def invPlanDiagCLM (π : Mat K) : VecMat K →L[ℝ] VecMat K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ x p / π p.1 p.2
      map_add' := fun _ _ ↦ by ext p; simp [add_div]
      map_smul' := fun _ _ ↦ by ext p; simp [mul_div_assoc] }
section PlanDiagAPI
variable (π) (x y : VecMat K)
@[simp, grind =] theorem planDiagCLM_apply (p) : planDiagCLM π x p = π p.1 p.2 * x p := by rfl
@[simp, grind =] theorem invPlanDiagCLM_apply (p) : invPlanDiagCLM π x p = x p / π p.1 p.2 := by rfl
theorem inner_planDiagCLM : ⟪x, planDiagCLM π y⟫_ℝ = ∑ p, π p.1 p.2 * x p * y p := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, planDiagCLM_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem inner_invPlanDiagCLM : ⟪x, invPlanDiagCLM π y⟫_ℝ = ∑ p, x p * y p / π p.1 p.2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, invPlanDiagCLM_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem planDiagCLM_adjoint : (planDiagCLM π).adjoint = planDiagCLM π :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, inner_planDiagCLM,
      inner_planDiagCLM]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem invPlanDiagCLM_adjoint : (invPlanDiagCLM π).adjoint = invPlanDiagCLM π :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, inner_invPlanDiagCLM,
      inner_invPlanDiagCLM]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end PlanDiagAPI
theorem invPlanDiagCLM_planDiagCLM (hπ : ∀ i j, 0 < π i j) (x : VecMat K) :
    invPlanDiagCLM π (planDiagCLM π x) = x := by
  ext p; simp [mul_div_cancel_left₀ _ (hπ p.1 p.2).ne']
theorem planDiagCLM_invPlanDiagCLM (hπ : ∀ i j, 0 < π i j) (x : VecMat K) :
    planDiagCLM π (invPlanDiagCLM π x) = x := by ext p; simp [mul_div_cancel₀ _ (hπ p.1 p.2).ne']
private theorem eq_zero_of_inner_invPlanDiagCLM_eq_zero (hπ : ∀ i j, 0 < π i j) {u : VecMat K}
    (h : ⟪u, invPlanDiagCLM π u⟫_ℝ = 0) : u = 0 := by
  rw [inner_invPlanDiagCLM] at h; ext p
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    div_nonneg (mul_self_nonneg (u q)) (hπ q.1 q.2).le).mp h p (Finset.mem_univ p)
  exact mul_self_eq_zero.mp ((div_eq_zero_iff.mp hp).resolve_right (hπ p.1 p.2).ne')

/-- Reduced marginal-constraint index type of `K` rows and the first `K - 1` columns. -/
abbrev ReducedMargIdx (K : ℕ) : Type := Fin K ⊕ Fin (K - 1)
theorem card_reducedMargIdx [NeZero K] : Fintype.card (ReducedMargIdx K) = 2 * K - 1 := by
  have := Nat.pos_of_neZero K; simp only [Fintype.card_sum, Fintype.card_fin]; omega
/-- Reduced `(2K - 1) × K^2` marginal-constraint matrix with the last column sum deleted. -/
def reducedConstraintMat (K : ℕ) : Matrix (ReducedMargIdx K) (Fin K × Fin K) ℝ
  | Sum.inl i, p => if p.1 = i then 1 else 0
  | Sum.inr j, p => if p.2 = Fin.castLE (Nat.sub_le K 1) j then 1 else 0
theorem reducedConstraintMat_def (K : ℕ) : reducedConstraintMat K = fun r p ↦ match r with
    | Sum.inl i => if p.1 = i then 1 else 0
    | Sum.inr j => if p.2 = Fin.castLE (Nat.sub_le K 1) j then 1 else 0 := by
  ext r p; rcases r <;> rfl
@[simp, grind =] theorem reducedConstraintMat_inl (i : Fin K) (p : Fin K × Fin K) :
    reducedConstraintMat K (Sum.inl i) p = if p.1 = i then 1 else 0 := by rfl
@[simp, grind =] theorem reducedConstraintMat_inr (j : Fin (K - 1)) (p : Fin K × Fin K) :
    reducedConstraintMat K (Sum.inr j) p = if p.2 = Fin.castLE (Nat.sub_le K 1) j then 1 else 0 :=
  by rfl
private theorem reducedConstraintMat_mulVec_inl (x : Fin K × Fin K → ℝ) (i : Fin K) :
    (reducedConstraintMat K *ᵥ x) (Sum.inl i) = ∑ j : Fin K, x (i, j) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  exacts [by simp, fun i' _ hi' ↦ by simp [hi'], by simp]
private theorem reducedConstraintMat_mulVec_inr (x : Fin K × Fin K → ℝ) (j : Fin (K - 1)) :
    (reducedConstraintMat K *ᵥ x) (Sum.inr j) =
      ∑ i : Fin K, x (i, Fin.castLE (Nat.sub_le K 1) j) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single (Fin.castLE (Nat.sub_le K 1) j)]
  exacts [by simp, fun j' _ hj' ↦ by simp [hj'], by simp]
private theorem reducedConstraintMat_transpose_mulVec (v : ReducedMargIdx K → ℝ) (i j : Fin K) :
    ((reducedConstraintMat K)ᵀ *ᵥ v) (i, j) =
      v (Sum.inl i) + if h : j.1 < K - 1 then v (Sum.inr ⟨j.1, h⟩) else 0 := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [transpose_apply, reducedConstraintMat_inl, reducedConstraintMat_inr, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; congr 1; split_ifs with h
  · have hj : j = Fin.castLE (Nat.sub_le K 1) ⟨j.1, h⟩ := Fin.ext rfl
    rw [Finset.sum_eq_single ⟨j.1, h⟩]; · simp [← hj]
    · intro m _ hm; rw [ite_eq_right_iff]; intro heq
      exact (hm (Fin.ext (by simpa using congr_arg Fin.val heq.symm))).elim
    · simp
  · exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun heq ↦ (h (heq ▸ m.2)).elim
theorem ker_reducedConstraintMat_toEuclideanLin [NeZero K] :
    LinearMap.ker (reducedConstraintMat K).toEuclideanLin = vecTangentSubspace K := by
  ext x; rw [LinearMap.mem_ker, mem_vecTangentSubspace_iff, mem_tangentSubspace_iff,
    hasMarginals_def]; simp only [Pi.zero_apply, vecEquiv_symm_apply]
  refine ⟨fun hx ↦ ?_, fun ⟨hrow, hcol⟩ ↦ ?_⟩
  · have hx0 : ∀ r, (reducedConstraintMat K *ᵥ x.ofLp) r = 0 := fun r ↦ by
      simpa [Matrix.toLpLin_apply] using congr_arg (fun w ↦ w.ofLp r) hx
    have hrow : ∀ i : Fin K, ∑ j, x (i, j) = 0 := fun i ↦ by
      simpa [reducedConstraintMat_mulVec_inl] using hx0 (Sum.inl i)
    refine ⟨hrow, fun j ↦ ?_⟩; by_cases hj : j.1 < K - 1
    · simpa [reducedConstraintMat_mulVec_inr] using hx0 (Sum.inr ⟨j.1, hj⟩)
    · have hK : 1 ≤ K := Nat.pos_of_neZero K
      have hj_eq : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := Fin.ext (by have := j.2; dsimp; omega)
      have htot : ∑ j', ∑ i, x (i, j') = 0 := by rw [Finset.sum_comm]; simp [hrow]
      have hoth : ∀ j' ≠ j, ∑ i, x (i, j') = 0 := fun j' hj' ↦ by
        have hj'lt : j'.1 < K - 1 := by
          have := j'.2; have : j'.1 ≠ K - 1 := fun h ↦ hj' (hj_eq.symm ▸ Fin.ext (by simpa using h))
          omega
        simpa [reducedConstraintMat_mulVec_inr] using hx0 (Sum.inr ⟨j'.1, hj'lt⟩)
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_eq_zero fun j' hj' ↦ hoth j' (Finset.ne_of_mem_erase hj'), add_zero] at htot
  · ext r; simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
    rcases r with i | j
    exacts [reducedConstraintMat_mulVec_inl _ i ▸ hrow i,
      reducedConstraintMat_mulVec_inr _ j ▸ hcol _]
theorem range_reducedConstraintMat_transpose_toEuclideanLin [NeZero K] :
    LinearMap.range (reducedConstraintMat K)ᵀ.toEuclideanLin = vecGaugeSubspace K := by
  ext x; rw [LinearMap.mem_range, mem_vecGaugeSubspace_iff, mem_gaugeSubspace_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨fun i ↦ v (Sum.inl i),
      fun j ↦ if h : j.1 < K - 1 then v (Sum.inr ⟨j.1, h⟩) else 0, fun i j ↦ ?_⟩,
    fun ⟨α, β, hαβ⟩ ↦ ?_⟩
  · simpa [Matrix.toLpLin_apply, reducedConstraintMat_transpose_mulVec] using
      (congr_arg (fun w ↦ w.ofLp (i, j)) hv).symm
  · have hK : 1 ≤ K := Nat.pos_of_neZero K; let c := β ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    refine ⟨WithLp.toLp 2 fun r ↦ match r with
      | Sum.inl i => α i + c | Sum.inr j => β (Fin.castLE (Nat.sub_le K 1) j) - c, ?_⟩
    ext ⟨i, j⟩; have h := hαβ i j; simp only [vecEquiv_symm_apply] at h
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, reducedConstraintMat_transpose_mulVec]
    split_ifs with hj
    · rw [h]; dsimp [Fin.castLE]; ring
    · have hj_eq : j = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := Fin.ext (by have := j.2; dsimp; omega)
      rw [h, hj_eq]; dsimp [c]; ring
theorem injective_reducedConstraintMat_transpose_mulVecLin [NeZero K] :
    Function.Injective (reducedConstraintMat K)ᵀ.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv; have hK : 1 ≤ K := Nat.pos_of_neZero K
  let j_last : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  have hinl : ∀ i, v (Sum.inl i) = 0 := fun i ↦ by
    simpa [reducedConstraintMat_transpose_mulVec, j_last] using congr_fun hv (i, j_last)
  ext r; rcases r with i | m
  · exact hinl i
  · simpa [reducedConstraintMat_transpose_mulVec, hinl, m.2] using
      congr_fun hv (⟨0, hK⟩, Fin.castLE (Nat.sub_le K 1) m)
theorem surjective_reducedConstraintMat_mulVecLin [NeZero K] :
    Function.Surjective (reducedConstraintMat K).mulVecLin := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (reducedConstraintMat K).toEuclideanLin
  rw [ker_reducedConstraintMat_toEuclideanLin, finrank_vecTangentSubspace, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin] at hrn
  have hK : 1 ≤ K := Nat.pos_of_neZero K; have h2K : 1 ≤ 2 * K := by omega
  have htop : LinearMap.range (reducedConstraintMat K).toEuclideanLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_euclideanSpace, card_reducedMargIdx]; zify [hK, h2K] at hrn ⊢; nlinarith)
  intro y; obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp htop (WithLp.toLp 2 y)
  exact ⟨x.ofLp, by simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp hx⟩

/-- KKT saddle-point block linear operator `(u, v) ↦ (ε D_π⁻¹ u + Aᵀ v, A u)`. -/
noncomputable def kktBlockLM (π : Mat K) (ε : ℝ) :
    (VecMat K × (ReducedMargIdx K → ℝ)) →ₗ[ℝ] (VecMat K × (ReducedMargIdx K → ℝ)) where
  toFun p := (ε • invPlanDiagCLM π p.1 + WithLp.toLp 2 ((reducedConstraintMat K)ᵀ *ᵥ p.2),
    reducedConstraintMat K *ᵥ p.1.ofLp)
  map_add' _ _ := Prod.ext (by ext; simp [mulVec_add]; ring) (by simp [mulVec_add])
  map_smul' _ _ := Prod.ext (by ext; simp [mulVec_smul]; ring) (by simp [mulVec_smul])
@[simp, grind =] theorem kktBlockLM_apply (π : Mat K) (ε : ℝ)
    (p : VecMat K × (ReducedMargIdx K → ℝ)) : kktBlockLM π ε p =
      (ε • invPlanDiagCLM π p.1 + WithLp.toLp 2 ((reducedConstraintMat K)ᵀ *ᵥ p.2),
        reducedConstraintMat K *ᵥ p.1.ofLp) := by rfl
theorem ker_kktBlockLM_eq_bot [NeZero K] (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j) :
    LinearMap.ker (kktBlockLM π ε) = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro ⟨u, v⟩ huv
  rw [LinearMap.mem_ker, kktBlockLM_apply, Prod.mk_eq_zero] at huv; obtain ⟨h1, h2⟩ := huv
  dsimp only at h1 h2
  have hu_tan : u ∈ vecTangentSubspace K := by
    rw [← ker_reducedConstraintMat_toEuclideanLin, LinearMap.mem_ker]
    ext r; simpa [Matrix.toLpLin_apply] using congr_fun h2 r
  have hv_g : WithLp.toLp 2 ((reducedConstraintMat K)ᵀ *ᵥ v) ∈ vecGaugeSubspace K :=
    (range_reducedConstraintMat_transpose_toEuclideanLin (K := K)) ▸ ⟨WithLp.toLp 2 v, rfl⟩
  have horth : ⟪u, WithLp.toLp 2 ((reducedConstraintMat K)ᵀ *ᵥ v)⟫_ℝ = 0 := by
    rw [vecTangentSubspace_eq_orthogonal] at hu_tan; rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu_tan _ hv_g
  have h0 := congr_arg (fun w : VecMat K ↦ ⟪u, w⟫_ℝ) h1
  rw [inner_add_right, real_inner_smul_right, horth, add_zero, inner_zero_right] at h0
  have hu0 := eq_zero_of_inner_invPlanDiagCLM_eq_zero hπ ((mul_eq_zero.mp h0).resolve_left hε.ne')
  subst hu0; refine Prod.ext rfl (injective_reducedConstraintMat_transpose_mulVecLin ?_)
  simp only [Prod.snd_zero, mulVecLin_apply, mulVec_zero]
  simpa only [map_zero, smul_zero, zero_add, WithLp.ofLp_toLp, WithLp.ofLp_zero] using
    congr_arg WithLp.ofLp h1
theorem bijective_kktBlockLM [NeZero K] (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j) :
    Function.Bijective (kktBlockLM π ε) := by
  have hinj := LinearMap.ker_eq_bot.mp (ker_kktBlockLM_eq_bot hε hπ)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Canonical orthonormal basis isometry of `vecTangentSubspace K`. -/
noncomputable def tangentBasisIsometry (K : ℕ) [NeZero K] :
    EuclideanSpace ℝ (Fin ((K - 1) ^ 2)) →ₗᵢ[ℝ] VecMat K :=
  (vecTangentSubspace K).subtypeₗᵢ.comp
    (((stdOrthonormalBasis ℝ (vecTangentSubspace K)).reindex
      (finCongr (finrank_vecTangentSubspace K))).repr.symm.toLinearIsometry)
theorem range_tangentBasisIsometry [NeZero K] :
    LinearMap.range (tangentBasisIsometry K).toLinearMap = vecTangentSubspace K := by
  ext x; simp only [tangentBasisIsometry, LinearIsometry.coe_toLinearMap, LinearIsometry.coe_comp,
    LinearMap.mem_range, Function.comp_apply, Submodule.coe_subtypeₗᵢ]
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ Subtype.coe_prop _, fun hx ↦
    ⟨((stdOrthonormalBasis ℝ (vecTangentSubspace K)).reindex
      (finCongr (finrank_vecTangentSubspace K))).repr ⟨x, hx⟩, by simp⟩⟩

section OrthonormalBasisProps
variable (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K)
theorem adjoint_comp_linearIsometry :
    B.toContinuousLinearMap.adjoint.comp B.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  ContinuousLinearMap.ext fun z ↦ ext_inner_left ℝ fun w ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.id_apply, B.coe_toContinuousLinearMap, B.inner_map_map]
theorem comp_adjoint_eq_vecTangentProjCLM
    (hB : LinearMap.range B.toLinearMap = vecTangentSubspace K) :
    B.toContinuousLinearMap.comp B.toContinuousLinearMap.adjoint = vecTangentProjCLM K :=
  ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ by
    have hv_decomp : v = vecTangentProjCLM K v + (v - vecTangentProjCLM K v) := by abel
    have hv_orth : v - vecTangentProjCLM K v ∈ (vecTangentSubspace K)ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
        rw [inner_sub_right, ← vecTangentProjCLM_adjoint, ContinuousLinearMap.adjoint_inner_right,
          vecTangentProjCLM_eq_self_of_mem hw, sub_self]
    obtain ⟨z, hz⟩ : vecTangentProjCLM K v ∈ LinearMap.range B.toLinearMap :=
      hB.symm ▸ vecTangentProjCLM_mem v
    have hadj_orth : B.toContinuousLinearMap.adjoint (v - vecTangentProjCLM K v) = 0 :=
      ext_inner_left ℝ fun w ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, B.coe_toContinuousLinearMap]
        exact (Submodule.mem_orthogonal _ _).mp hv_orth (B w) (hB ▸ LinearMap.mem_range_self _ w)
    have hadj_tan : B.toContinuousLinearMap.adjoint (vecTangentProjCLM K v) = z :=
      hz ▸ DFunLike.congr_fun (adjoint_comp_linearIsometry B) z
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [hv_decomp]
    rw [map_add, hadj_tan, hadj_orth, add_zero, ContinuousLinearMap.adjoint_inner_right,
      B.coe_toContinuousLinearMap]
    rw [LinearIsometry.coe_toLinearMap] at hz
    rw [hz, ← vecTangentProjCLM_adjoint, ContinuousLinearMap.adjoint_inner_left,
      vecTangentProjCLM_adjoint]
theorem norm_adjoint_eq_norm_vecTangentProjCLM
    (hB : LinearMap.range B.toLinearMap = vecTangentSubspace K) (u : VecMat K) :
    ‖B.toContinuousLinearMap.adjoint u‖ = ‖vecTangentProjCLM K u‖ := by
  rw [← B.norm_map, ← B.coe_toContinuousLinearMap, ← ContinuousLinearMap.comp_apply,
    comp_adjoint_eq_vecTangentProjCLM B hB]
end OrthonormalBasisProps

/-- Restricted tangent-space Hessian as a continuous linear operator on `ℝ^d`. -/
noncomputable def restrictedHessianCLM (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K)
    (π : Mat K) (ε : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ε • B.toContinuousLinearMap.adjoint.comp ((invPlanDiagCLM π).comp B.toContinuousLinearMap)
/-- Restricted tangent-space Hessian matrix `H_T = ε Bᵀ D_π⁻¹ B`. -/
noncomputable def restrictedHessian (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K)
    (π : Mat K) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (restrictedHessianCLM B π ε)

section RestrictedHessianAPI
variable (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K) (π : Mat K) (ε : ℝ)
theorem restrictedHessianCLM_def : restrictedHessianCLM B π ε =
    ε • B.toContinuousLinearMap.adjoint.comp ((invPlanDiagCLM π).comp B.toContinuousLinearMap) :=
  by rfl
@[simp, grind =] theorem restrictedHessianCLM_apply (z : EuclideanSpace ℝ (Fin d)) :
    restrictedHessianCLM B π ε z =
      ε • B.toContinuousLinearMap.adjoint (invPlanDiagCLM π (B z)) := by rfl
theorem restrictedHessian_def : restrictedHessian B π ε =
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (restrictedHessianCLM B π ε) := by rfl
@[simp, grind =] theorem toEuclideanCLM_restrictedHessian :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (restrictedHessian B π ε) =
      restrictedHessianCLM B π ε :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply _
theorem toEuclideanLin_restrictedHessian (z : EuclideanSpace ℝ (Fin d)) :
    (restrictedHessian B π ε).toEuclideanLin z = restrictedHessianCLM B π ε z := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_restrictedHessian]
theorem inner_restrictedHessian_toEuclideanLin (w z : EuclideanSpace ℝ (Fin d)) :
    ⟪w, (restrictedHessian B π ε).toEuclideanLin z⟫_ℝ =
      ε * ∑ p, B w p * B z p / π p.1 p.2 := by
  rw [toEuclideanLin_restrictedHessian, restrictedHessianCLM, smul_apply, real_inner_smul_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, B.coe_toContinuousLinearMap, inner_invPlanDiagCLM]
theorem restrictedHessian_isSymm : (restrictedHessian B π ε).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]
  have hadj : (restrictedHessianCLM B π ε).adjoint = restrictedHessianCLM B π ε :=
    ContinuousLinearMap.ext fun z ↦ ext_inner_left ℝ fun w ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, ← toEuclideanLin_restrictedHessian,
        ← toEuclideanLin_restrictedHessian,
        real_inner_comm _ ((restrictedHessian B π ε).toEuclideanLin _),
        inner_restrictedHessian_toEuclideanLin, inner_restrictedHessian_toEuclideanLin]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (restrictedHessian B π ε)ᴴ =
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (restrictedHessian B π ε)
  rw [← Matrix.adjoint_toEuclideanCLM, toEuclideanCLM_restrictedHessian, hadj]
theorem restrictedHessian_posDef (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j) :
    (restrictedHessian B π ε).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (restrictedHessian_isSymm B π ε), fun x hx0 ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  rw [dotProduct_mulVec_eq_inner, inner_restrictedHessian_toEuclideanLin]; refine mul_pos hε ?_
  by_contra hle; push Not at hle
  have h0 := le_antisymm hle (Finset.sum_nonneg fun p _ ↦
    div_nonneg (mul_self_nonneg _) (hπ p.1 p.2).le)
  have hBz := eq_zero_of_inner_invPlanDiagCLM_eq_zero hπ (u := B z) (by rwa [inner_invPlanDiagCLM])
  exact hx0 (congr_arg WithLp.ofLp (B.injective (by simpa using hBz)))
/-- Continuous linear equivalence induced by the positive-definite restricted Hessian. -/
noncomputable def restrictedHessianCLE (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (restrictedHessian B π ε).toEuclideanCLE (restrictedHessian_posDef B π ε hε hπ).det_pos.ne'
@[simp, grind =] theorem restrictedHessianCLE_apply (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j)
    (z : EuclideanSpace ℝ (Fin d)) :
    restrictedHessianCLE B π ε hε hπ z = restrictedHessianCLM B π ε z := by
  rw [restrictedHessianCLE, Matrix.toEuclideanCLE_apply, toEuclideanLin_restrictedHessian]
@[simp, grind =] theorem restrictedHessianCLE_symm_apply (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j)
    (z : EuclideanSpace ℝ (Fin d)) :
    (restrictedHessianCLE B π ε hε hπ).symm z = (restrictedHessian B π ε)⁻¹.toEuclideanLin z :=
  Matrix.toEuclideanCLE_symm_apply _ _ z
private theorem pos_K_of_ne_zero (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K)
    (hd : d ≠ 0) : 0 < K := by
  by_contra hK0; push Not at hK0; interval_cases K
  have hfin := LinearMap.finrank_le_finrank_of_injective (f := B.toLinearMap) B.injective
  simp [finrank_euclideanSpace] at hfin; omega
theorem restrictedHessian_sandwich (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j) :
    (ε / planMax π) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ restrictedHessian B π ε ∧
      restrictedHessian B π ε ≤ (ε / planMin π) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have : IsEmpty (Fin 0) := Fin.isEmpty
    exact ⟨(Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ _).le,
      (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ _).le⟩
  have : NeZero K := ⟨(pos_K_of_ne_zero B hd).ne'⟩
  have hmin_pos : 0 < planMin π := by
    simp [matMin_def, Finset.univ_nonempty, Finset.lt_inf'_iff, hπ]
  have hsymm := restrictedHessian_isSymm B π ε
  constructor <;> rw [Matrix.le_iff]
  · refine posSemidef_of_inner_nonneg (hsymm.sub (isSymm_one.smul _)) fun z ↦ ?_
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ← B.norm_map, PiLp.norm_sq_eq_of_L2,
      inner_restrictedHessian_toEuclideanLin, sub_nonneg, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact div_le_div_of_nonneg_left (mul_self_nonneg _) (hπ p.1 p.2) (le_matMax π p.1 p.2)
  · refine posSemidef_of_inner_nonneg ((isSymm_one.smul _).sub hsymm) fun z ↦ ?_
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ← B.norm_map, PiLp.norm_sq_eq_of_L2,
      inner_restrictedHessian_toEuclideanLin, sub_nonneg, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact div_le_div_of_nonneg_left (mul_self_nonneg _) hmin_pos (matMin_le π p.1 p.2)
/-- Spectral Loewner sandwich for the inverse of the restricted tangent-space Hessian. -/
theorem restrictedHessian_inv_sandwich (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j) :
    (planMin π / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ (restrictedHessian B π ε)⁻¹ ∧
      (restrictedHessian B π ε)⁻¹ ≤ (planMax π / ε) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have : IsEmpty (Fin 0) := Fin.isEmpty
    exact ⟨(Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ _).le,
      (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ _).le⟩
  have hKd := pos_K_of_ne_zero B hd; have : NeZero K := ⟨hKd.ne'⟩
  have hmin : 0 < planMin π := by simp [matMin_def, Finset.univ_nonempty, Finset.lt_inf'_iff, hπ]
  have hmax : 0 < planMax π := lt_of_lt_of_le hmin
    ((matMin_le π ⟨0, hKd⟩ ⟨0, hKd⟩).trans (le_matMax π ⟨0, hKd⟩ ⟨0, hKd⟩))
  obtain ⟨hlo, hhi⟩ := restrictedHessian_sandwich B π ε hε hπ
  have hinv_s (r : ℝ) (hr : r ≠ 0) : (r • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = r⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, inv_mul_cancel₀ hr])
  exact ⟨by simpa [hinv_s _ (div_pos hε hmin).ne', inv_div] using
      (restrictedHessian_posDef B π ε hε hπ).inv_le_inv hhi,
    by simpa [hinv_s _ (div_pos hε hmax).ne', inv_div] using
      (Matrix.PosDef.one.smul (div_pos hε hmax)).inv_le_inv hlo⟩
theorem inner_restrictedHessian_inv_sandwich (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j)
    (z : EuclideanSpace ℝ (Fin d)) :
    (planMin π / ε) * ‖z‖ ^ 2 ≤ ⟪z, (restrictedHessian B π ε)⁻¹.toEuclideanLin z⟫_ℝ ∧
      ⟪z, (restrictedHessian B π ε)⁻¹.toEuclideanLin z⟫_ℝ ≤ (planMax π / ε) * ‖z‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := restrictedHessian_inv_sandwich B π ε hε hπ
  have h1 := inner_nonneg_of_posSemidef (Matrix.le_iff.mp hlo) z
  have h2 := inner_nonneg_of_posSemidef (Matrix.le_iff.mp hhi) z
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
    real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg] at h1 h2; exact ⟨h1, h2⟩
theorem norm_restrictedHessian_inv_sandwich (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j)
    (z : EuclideanSpace ℝ (Fin d)) :
    (planMin π / ε) * ‖z‖ ≤ ‖(restrictedHessian B π ε)⁻¹.toEuclideanLin z‖ ∧
      ‖(restrictedHessian B π ε)⁻¹.toEuclideanLin z‖ ≤ (planMax π / ε) * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0; · simp
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have : Nonempty (Fin d) :=
    not_isEmpty_iff.mp fun _ ↦ hz0 (Subsingleton.elim _ _)
  obtain ⟨hlo_in, _⟩ := inner_restrictedHessian_inv_sandwich B π ε hε hπ z
  refine ⟨by nlinarith [real_inner_le_norm z ((restrictedHessian B π ε)⁻¹.toEuclideanLin z)], ?_⟩
  open scoped Matrix.Norms.L2Operator in
  · obtain ⟨_, hhi_mat⟩ := restrictedHessian_inv_sandwich B π ε hε hπ
    have hinv_pd := (restrictedHessian_posDef B π ε hε hπ).inv
    have hnorm_le : ‖(restrictedHessian B π ε)⁻¹‖ ≤ planMax π / ε := by
      rw [← hinv_pd.posSemidef.lambdaMax_eq_norm]
      exact ((Matrix.isHermitian_iff_isSymm.mp hinv_pd.isHermitian).lambdaMax_le_iff_le_smul_one
        _).mpr hhi_mat
    have happ : ‖(restrictedHessian B π ε)⁻¹.toEuclideanLin z‖ ≤
        ‖(restrictedHessian B π ε)⁻¹‖ * ‖z‖ := by
      simpa [Matrix.l2_opNorm_def] using ContinuousLinearMap.le_opNorm
        (LinearMap.toContinuousLinearMap (restrictedHessian B π ε)⁻¹.toEuclideanLin) z
    exact happ.trans (mul_le_mul_of_nonneg_right hnorm_le hzn.le)
end RestrictedHessianAPI

open scoped Matrix.Norms.Elementwise

/-- Plan sensitivity operator `B H_T⁻¹ Bᵀ` for a coupling `π` and regularization `ε`. -/
noncomputable def planSensitivityOfPlanCLM (π : Mat K) (ε : ℝ) : VecMat K →L[ℝ] VecMat K :=
  if hK : K = 0 then 0 else
    have : NeZero K := ⟨hK⟩; let B := tangentBasisIsometry K
    B.toContinuousLinearMap.comp ((Matrix.toEuclideanCLM (n := Fin ((K - 1) ^ 2)) (𝕜 := ℝ)
      (restrictedHessian B π ε)⁻¹).comp B.toContinuousLinearMap.adjoint)
theorem planSensitivityOfPlanCLM_def (π : Mat K) (ε : ℝ) : planSensitivityOfPlanCLM π ε =
    if hK : K = 0 then 0 else
      have : NeZero K := ⟨hK⟩; let B := tangentBasisIsometry K
      B.toContinuousLinearMap.comp ((Matrix.toEuclideanCLM (n := Fin ((K - 1) ^ 2)) (𝕜 := ℝ)
        (restrictedHessian B π ε)⁻¹).comp B.toContinuousLinearMap.adjoint) := by rfl
/-- Plan sensitivity operator `B H_T⁻¹ Bᵀ` evaluated at `sinkhornPlan C a b ε`. -/
noncomputable def planSensitivityCLM (a b : Fin K → ℝ) (C : Mat K) (ε : ℝ) :
    VecMat K →L[ℝ] VecMat K := planSensitivityOfPlanCLM (sinkhornPlan C a b ε) ε
theorem planSensitivityCLM_def (a b : Fin K → ℝ) (C : Mat K) (ε : ℝ) :
    planSensitivityCLM a b C ε = planSensitivityOfPlanCLM (sinkhornPlan C a b ε) ε := by rfl
private theorem basisSensitivity_kkt {B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K}
    (hB : LinearMap.range B.toLinearMap = vecTangentSubspace K) (hε : 0 < ε)
    (hπ : ∀ i j, 0 < π i j) (u : VecMat K) :
    let x := B ((restrictedHessian B π ε)⁻¹.toEuclideanLin (B.toContinuousLinearMap.adjoint u))
    x ∈ vecTangentSubspace K ∧ vecTangentProjCLM K (ε • invPlanDiagCLM π x - u) = 0 := by
  intro x; refine ⟨hB ▸ LinearMap.mem_range_self B.toLinearMap _, ?_⟩
  have hadj : B.toContinuousLinearMap.adjoint (ε • invPlanDiagCLM π x) =
      B.toContinuousLinearMap.adjoint u := by
    have h1 : B.toContinuousLinearMap.adjoint (ε • invPlanDiagCLM π x) =
        restrictedHessianCLE B π ε hε hπ ((restrictedHessianCLE B π ε hε hπ).symm
          (B.toContinuousLinearMap.adjoint u)) := by
      rw [restrictedHessianCLE_apply, restrictedHessianCLE_symm_apply]; simp [restrictedHessianCLM,
        x]
    exact h1.trans ((restrictedHessianCLE B π ε hε hπ).apply_symm_apply _)
  rw [← comp_adjoint_eq_vecTangentProjCLM B hB, ContinuousLinearMap.comp_apply, map_sub, hadj,
    sub_self, map_zero]
theorem eq_planSensitivityOfPlanCLM_of_kkt [NeZero K] (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j)
    {x u : VecMat K} (hx : x ∈ vecTangentSubspace K)
    (hkkt : vecTangentProjCLM K (ε • invPlanDiagCLM π x - u) = 0) :
    x = planSensitivityOfPlanCLM π ε u := by
  have hK0 : K ≠ 0 := NeZero.ne K
  have hS : planSensitivityOfPlanCLM π ε u = (tangentBasisIsometry K)
      ((restrictedHessian (tangentBasisIsometry K) π ε)⁻¹.toEuclideanLin
        ((tangentBasisIsometry K).toContinuousLinearMap.adjoint u)) := by
    rw [planSensitivityOfPlanCLM_def, dite_eq_right_of_eq_false (eq_false hK0)]
    simp [Matrix.toEuclideanCLM_apply]
  obtain ⟨hy, hy_kkt⟩ := basisSensitivity_kkt (range_tangentBasisIsometry (K := K)) hε hπ u
  rw [hS]; set y := (tangentBasisIsometry K) _
  have hw_tan : x - y ∈ vecTangentSubspace K := Submodule.sub_mem _ hx hy
  have hw_g : ε • invPlanDiagCLM π (x - y) ∈ vecGaugeSubspace K := by
    rw [← vecTangentProjCLM_eq_zero_iff]
    have : ε • invPlanDiagCLM π (x - y) =
        (ε • invPlanDiagCLM π x - u) - (ε • invPlanDiagCLM π y - u) := by
      rw [map_sub, smul_sub]; abel
    rw [this, map_sub, hkkt, hy_kkt, sub_zero]
  have horth : ⟪x - y, ε • invPlanDiagCLM π (x - y)⟫_ℝ = 0 := by
    rw [vecTangentSubspace_eq_orthogonal] at hw_tan; rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hw_tan _ hw_g
  rw [real_inner_smul_right] at horth
  exact sub_eq_zero.mp
    (eq_zero_of_inner_invPlanDiagCLM_eq_zero hπ ((mul_eq_zero.mp horth).resolve_left hε.ne'))
/-- Basis independence of the plan sensitivity operator across orthonormal tangent bases. -/
theorem planSensitivityOfPlanCLM_eq_basis [NeZero K] {B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K}
    (hB : LinearMap.range B.toLinearMap = vecTangentSubspace K) (hε : 0 < ε)
    (hπ : ∀ i j, 0 < π i j) : planSensitivityOfPlanCLM π ε = B.toContinuousLinearMap.comp
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (restrictedHessian B π ε)⁻¹).comp
        B.toContinuousLinearMap.adjoint) :=
  ContinuousLinearMap.ext fun u ↦ by
    obtain ⟨hx, hkkt⟩ := basisSensitivity_kkt hB hε hπ u
    simpa [Matrix.toEuclideanCLM_apply] using
      (eq_planSensitivityOfPlanCLM_of_kkt hε hπ hx hkkt).symm
theorem planSensitivityCLM_eq_basis (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    {B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] VecMat K}
    (hB : LinearMap.range B.toLinearMap = vecTangentSubspace K) :
    planSensitivityCLM a b C ε = B.toContinuousLinearMap.comp
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (restrictedHessian B (sinkhornPlan C a b ε) ε)⁻¹).comp B.toContinuousLinearMap.adjoint) :=
  have := hab.neZero_K; planSensitivityOfPlanCLM_eq_basis hB hε (sinkhornPlan_pos C hab hε)
theorem planSensitivityOfPlanCLM_mem_tangent (π : Mat K) (ε : ℝ) (u : VecMat K) :
    planSensitivityOfPlanCLM π ε u ∈ vecTangentSubspace K := by
  by_cases hK : K = 0; · simp [planSensitivityOfPlanCLM_def, hK]
  have : NeZero K :=
    ⟨hK⟩; rw [planSensitivityOfPlanCLM_def, dite_eq_right_of_eq_false (eq_false hK)]
  exact range_tangentBasisIsometry (K := K) ▸ LinearMap.mem_range_self _ _
theorem planSensitivityCLM_mem_tangent (a b : Fin K → ℝ) (C : Mat K) (ε : ℝ) (u : VecMat K) :
    planSensitivityCLM a b C ε u ∈ vecTangentSubspace K :=
      planSensitivityOfPlanCLM_mem_tangent _ _ u
theorem planSensitivityOfPlanCLM_adjoint (π : Mat K) (ε : ℝ) :
    (planSensitivityOfPlanCLM π ε).adjoint = planSensitivityOfPlanCLM π ε := by
  by_cases hK : K = 0; · simp [planSensitivityOfPlanCLM_def, hK]
  have : NeZero K := ⟨hK⟩; let B := tangentBasisIsometry K
  have hs : ((restrictedHessian B π ε)⁻¹)ᴴ = (restrictedHessian B π ε)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.isHermitian_iff_isSymm.mpr (restrictedHessian_isSymm B π ε)).eq]
  rw [planSensitivityOfPlanCLM_def, dite_eq_right_of_eq_false (eq_false hK)]
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    Matrix.adjoint_toEuclideanCLM]
  change (B.toContinuousLinearMap.comp (Matrix.toEuclideanCLM (n := Fin ((K - 1) ^ 2)) (𝕜 := ℝ)
    ((restrictedHessian B π ε)⁻¹)ᴴ)).comp B.toContinuousLinearMap.adjoint = _
  rw [hs, ContinuousLinearMap.comp_assoc]
theorem planSensitivityCLM_adjoint (a b : Fin K → ℝ) (C : Mat K) (ε : ℝ) :
    (planSensitivityCLM a b C ε).adjoint = planSensitivityCLM a b C ε :=
  planSensitivityOfPlanCLM_adjoint _ _
theorem inner_planSensitivityOfPlanCLM_sandwich (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j)
    (u : VecMat K) :
    (planMin π / ε) * ‖vecTangentProjCLM K u‖ ^ 2 ≤ ⟪u, planSensitivityOfPlanCLM π ε u⟫_ℝ ∧
      ⟪u, planSensitivityOfPlanCLM π ε u⟫_ℝ ≤ (planMax π / ε) * ‖vecTangentProjCLM K u‖ ^ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [Subsingleton.elim (vecTangentProjCLM 0 u) 0,
      Subsingleton.elim (planSensitivityOfPlanCLM π ε u) 0]; simp
  have : NeZero K := ⟨hK⟩; let B := tangentBasisIsometry K
  have hin : ⟪u, planSensitivityOfPlanCLM π ε u⟫_ℝ = ⟪B.toContinuousLinearMap.adjoint u,
      (restrictedHessian B π ε)⁻¹.toEuclideanLin (B.toContinuousLinearMap.adjoint u)⟫_ℝ := by
    rw [planSensitivityOfPlanCLM_def, dite_eq_right_of_eq_false (eq_false hK)]
    simp only [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [hin, ← norm_adjoint_eq_norm_vecTangentProjCLM B range_tangentBasisIsometry u]
  exact inner_restrictedHessian_inv_sandwich B π ε hε hπ _
theorem inner_planSensitivityCLM_sandwich (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (u : VecMat K) :
    (planMin (sinkhornPlan C a b ε) / ε) * ‖vecTangentProjCLM K u‖ ^ 2 ≤
        ⟪u, planSensitivityCLM a b C ε u⟫_ℝ ∧
      ⟪u, planSensitivityCLM a b C ε u⟫_ℝ ≤
        (planMax (sinkhornPlan C a b ε) / ε) * ‖vecTangentProjCLM K u‖ ^ 2 :=
  inner_planSensitivityOfPlanCLM_sandwich hε (sinkhornPlan_pos C hab hε) u
theorem norm_planSensitivityOfPlanCLM_sandwich (hε : 0 < ε) (hπ : ∀ i j, 0 < π i j)
    (u : VecMat K) :
    (planMin π / ε) * ‖vecTangentProjCLM K u‖ ≤ ‖planSensitivityOfPlanCLM π ε u‖ ∧
      ‖planSensitivityOfPlanCLM π ε u‖ ≤ (planMax π / ε) * ‖vecTangentProjCLM K u‖ := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [Subsingleton.elim (vecTangentProjCLM 0 u) 0,
      Subsingleton.elim (planSensitivityOfPlanCLM π ε u) 0]; simp
  have : NeZero K := ⟨hK⟩; let B := tangentBasisIsometry K
  have hnorm : ‖planSensitivityOfPlanCLM π ε u‖ =
      ‖(restrictedHessian B π ε)⁻¹.toEuclideanLin (B.toContinuousLinearMap.adjoint u)‖ := by
    rw [planSensitivityOfPlanCLM_def, dite_eq_right_of_eq_false (eq_false hK)]
    simp only [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
      LinearIsometry.coe_toContinuousLinearMap]; exact B.norm_map _
  rw [hnorm, ← norm_adjoint_eq_norm_vecTangentProjCLM B range_tangentBasisIsometry u]
  exact norm_restrictedHessian_inv_sandwich B π ε hε hπ _
/-- Spectral norm sandwich for the exact Sinkhorn plan sensitivity operator. -/
theorem norm_planSensitivityCLM_sandwich (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (δc : VecMat K) :
    (planMin (sinkhornPlan C a b ε) / ε) * ‖vecTangentProjCLM K δc‖ ≤
        ‖-planSensitivityCLM a b C ε δc‖ ∧
      ‖-planSensitivityCLM a b C ε δc‖ ≤
        (planMax (sinkhornPlan C a b ε) / ε) * ‖vecTangentProjCLM K δc‖ :=
  norm_neg (planSensitivityCLM a b C ε δc) ▸
    norm_planSensitivityOfPlanCLM_sandwich hε (sinkhornPlan_pos C hab hε) δc
theorem planSensitivityCLM_eq_zero_iff (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (u : VecMat K) : planSensitivityCLM a b C ε u = 0 ↔ vecTangentProjCLM K u = 0 := by
  obtain ⟨hlo, hhi⟩ := norm_planSensitivityOfPlanCLM_sandwich hε (sinkhornPlan_pos C hab hε) u
  have hp : 0 < planMin (sinkhornPlan C a b ε) / ε := div_pos (planMin_sinkhornPlan_pos C hab hε) hε
  refine ⟨fun h0 ↦ norm_eq_zero.mp ?_, fun h0 ↦ norm_eq_zero.mp ?_⟩
  · rw [planSensitivityCLM_def] at h0; rw [h0, norm_zero] at hlo
    exact le_antisymm (nonpos_of_mul_nonpos_right hlo hp) (norm_nonneg _)
  · rw [planSensitivityCLM_def]; rw [h0, norm_zero, mul_zero] at hhi
    exact le_antisymm hhi (norm_nonneg _)

/-- Reduced weighted marginal Gram matrix `A D_π Aᵀ` in the Schur-complement linearization. -/
def schurGramMat (π : Mat K) : Matrix (ReducedMargIdx K) (ReducedMargIdx K) ℝ :=
  reducedConstraintMat K * diagonal (fun p : Fin K × Fin K ↦ π p.1 p.2) * (reducedConstraintMat K)ᵀ
theorem schurGramMat_def (π : Mat K) : schurGramMat π =
    reducedConstraintMat K * diagonal (fun p : Fin K × Fin K ↦ π p.1 p.2) *
      (reducedConstraintMat K)ᵀ := by rfl
theorem schurGramMat_posDef [NeZero K] (hπ : ∀ i j, 0 < π i j) : (schurGramMat π).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hs : (schurGramMat π).IsSymm := by
    rw [IsSymm, schurGramMat_def, transpose_mul, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hs, fun v hv0 ↦ ?_⟩
  let w := (reducedConstraintMat K)ᵀ *ᵥ v
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 (injective_reducedConstraintMat_transpose_mulVecLin
    (by rw [mulVecLin_apply, mulVecLin_apply, mulVec_zero]; exact h0))
  have hdot : star v ⬝ᵥ schurGramMat π *ᵥ v = ∑ p, π p.1 p.2 * (w p) ^ 2 := by
    rw [schurGramMat_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      star_trivial, ← mulVec_transpose]
    change w ⬝ᵥ (diagonal (fun p : Fin K × Fin K ↦ π p.1 p.2) *ᵥ w) = _
    simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot]; by_contra hle; push Not at hle
  have h0 := le_antisymm hle (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hπ p.1 p.2).le (sq_nonneg _))
  refine hw0 ?_; ext p
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    mul_nonneg (hπ q.1 q.2).le (sq_nonneg (w q))).mp h0 p (Finset.mem_univ p)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left (hπ p.1 p.2).ne')
/-- Schur-complement continuous linear operator `(1/ε)(D_π - D_π Aᵀ (A D_π Aᵀ)⁻¹ A D_π)`. -/
noncomputable def schurComplementCLM (π : Mat K) (ε : ℝ) : VecMat K →L[ℝ] VecMat K :=
  (1 / ε) • (planDiagCLM π - (planDiagCLM π).comp
    ((LinearMap.toContinuousLinearMap (reducedConstraintMat K)ᵀ.toEuclideanLin).comp
      ((Matrix.toEuclideanCLM (n := ReducedMargIdx K) (𝕜 := ℝ) (schurGramMat π)⁻¹).comp
        ((LinearMap.toContinuousLinearMap (reducedConstraintMat K).toEuclideanLin).comp
          (planDiagCLM π)))))
theorem schurComplementCLM_def (π : Mat K) (ε : ℝ) : schurComplementCLM π ε =
    (1 / ε) • (planDiagCLM π - (planDiagCLM π).comp
      ((LinearMap.toContinuousLinearMap (reducedConstraintMat K)ᵀ.toEuclideanLin).comp
        ((Matrix.toEuclideanCLM (n := ReducedMargIdx K) (𝕜 := ℝ) (schurGramMat π)⁻¹).comp
          ((LinearMap.toContinuousLinearMap (reducedConstraintMat K).toEuclideanLin).comp
            (planDiagCLM π))))) := by rfl
theorem planSensitivityOfPlanCLM_eq_schurComplement [NeZero K] (hε : 0 < ε)
    (hπ : ∀ i j, 0 < π i j) : planSensitivityOfPlanCLM π ε = schurComplementCLM π ε :=
  ContinuousLinearMap.ext fun δc ↦ by
    let z := (schurGramMat π)⁻¹.toEuclideanLin
      ((reducedConstraintMat K).toEuclideanLin (planDiagCLM π δc))
    have hsc : schurComplementCLM π ε δc =
        (1 / ε) • (planDiagCLM π δc - planDiagCLM π ((reducedConstraintMat K)ᵀ.toEuclideanLin z)) :=
      by simp [schurComplementCLM_def, z, Matrix.toEuclideanCLM_apply]
    have hd_lp (y : VecMat K) : (planDiagCLM π y).ofLp =
        diagonal (fun p : Fin K × Fin K ↦ π p.1 p.2) *ᵥ y.ofLp := by ext p; simp [mulVec_diagonal]
    have hdet : IsUnit (schurGramMat π).det :=
      isUnit_iff_ne_zero.mpr (schurGramMat_posDef hπ).det_pos.ne'
    have hx_tan : schurComplementCLM π ε δc ∈ vecTangentSubspace K := by
      rw [hsc]; refine Submodule.smul_mem _ _ ?_
      rw [← ker_reducedConstraintMat_toEuclideanLin, LinearMap.mem_ker, map_sub, sub_eq_zero]
      ext r; simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hd_lp, z]
      have hm : reducedConstraintMat K *ᵥ (diagonal (fun p : Fin K × Fin K ↦ π p.1 p.2) *ᵥ
          ((reducedConstraintMat K)ᵀ *ᵥ ((schurGramMat π)⁻¹ *ᵥ
            (reducedConstraintMat K *ᵥ (diagonal (fun p ↦ π p.1 p.2) *ᵥ δc.ofLp))))) =
          reducedConstraintMat K *ᵥ (diagonal (fun p ↦ π p.1 p.2) *ᵥ δc.ofLp) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← schurGramMat_def, mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hdet, one_mulVec]
      exact (congr_fun hm r).symm
    have hsub : ε • invPlanDiagCLM π (schurComplementCLM π ε δc) - δc =
        -(reducedConstraintMat K)ᵀ.toEuclideanLin z := by
      rw [hsc, map_smul, smul_smul, mul_one_div_cancel hε.ne', one_smul, map_sub,
        invPlanDiagCLM_planDiagCLM hπ, invPlanDiagCLM_planDiagCLM hπ, sub_sub_cancel_left]
    have hx_kkt :
        vecTangentProjCLM K (ε • invPlanDiagCLM π (schurComplementCLM π ε δc) - δc) = 0 := by
      rw [hsub, map_neg, neg_eq_zero, vecTangentProjCLM_eq_zero_iff,
        ← range_reducedConstraintMat_transpose_toEuclideanLin]; exact LinearMap.mem_range_self _ z
    exact (eq_planSensitivityOfPlanCLM_of_kkt hε hπ hx_tan hx_kkt).symm
/-- Schur-complement representation of the exact Sinkhorn cost linearization. -/
theorem neg_planSensitivityCLM_eq_schurComplement (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (δc : VecMat K) : -planSensitivityCLM a b C ε δc = -schurComplementCLM
      (sinkhornPlan C a b ε) ε δc := by
  have := hab.neZero_K; rw [planSensitivityCLM_def,
    planSensitivityOfPlanCLM_eq_schurComplement hε (sinkhornPlan_pos C hab hε)]

end Papers.arxiv_2608_13201
