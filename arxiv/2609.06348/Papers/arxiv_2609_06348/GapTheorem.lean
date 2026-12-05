module

public import PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary
public import Papers.arxiv_2609_06348.OrthogonalGrassmannian

import Mathlib.Data.Matrix.Basis
import Papers.arxiv_2609_06348.DimensionEstimate
import Papers.arxiv_2609_06348.FixedSubspace
import Papers.arxiv_2609_06348.LeviIntertwining
import Papers.arxiv_2609_06348.PolarizedFactorization
import Papers.arxiv_2609_06348.PositiveImage
import Papers.arxiv_2609_06348.ShilovLevi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# High-Rank Gap Theorem for Type-I Bounded Symmetric Domains

Section 1 and Section 6 (`\section{Proof of the gap theorem}`) of Yun Gao, *A High-Rank Gap
Theorem for Type-I Bounded Symmetric Domains* (`arXiv:2609.06348`):

1. **Main block-decomposition gap theorem (`\label{thm:main}`, `\eqref{eq:gap}`,
   `\eqref{eq:main-block}`)**: for `r < s`, `1 ≤ k`, `k * (s - r) ≤ s' - r' < (k + 1) * (s - r)`,
   and `k * r < r'`, any holomorphic map `F : U → Matrix (Fin r') (Fin s') ℂ` on a connected open
   neighborhood `U` of `closure (Matrix.typeIDomain r s)` carrying `Matrix.shilovBoundary r s` into
   `Matrix.shilovBoundary r' s'` decomposes after target unitary changes `P, Q` as a block diagonal
   matrix `diag(I_{r' - k * r}, F₀(Z))`, where `F₀` is holomorphic on `U`, maps
   `Matrix.shilovBoundary r s` into `Matrix.shilovBoundary (k * r) (k * r + (s' - r'))`, and maps
   `Matrix.typeIDomain r s` into `closure (Matrix.typeIDomain (k * r) (k * r + (s' - r')))`.
   (As noted in the paper after `\eqref{eq:gap}`, the same proof applies for `r = 1` as well as
   `r ≥ 2`, so we only require `r < s`.)
2. **Non-existence of interior maps**: under the same numerical gap and `k * r < r'`, no such map
   can send `Matrix.typeIDomain r s` into `Matrix.typeIDomain r' s'`.
3. **Sharpness example**: the explicit block-diagonal embedding
   `sharpnessMap r s k d ℓ Z = diag(I_d, Z, ..., Z, 0_{k * r × ℓ})` maps `Matrix.shilovBoundary r s`
   into `Matrix.shilovBoundary (d + k * r) (d + k * s + ℓ)` and
   `closure (Matrix.typeIDomain r s)` into
   `closure (Matrix.typeIDomain (d + k * r) (d + k * s + ℓ))`, with common interior graph
   intersection `⨅ Z ∈ Matrix.typeIDomain r s, rowGraphSubspace (sharpnessMap r s k d ℓ Z)` of
   exact dimension `d`, plus a concrete `r = 2, s = 4, r' = 3, s' = 5, k = 1` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2609_06348.gap_block_decomposition`: main high-rank gap theorem.
* `Papers.arxiv_2609_06348.not_mapsTo_typeIDomain_of_gap`: interior non-existence corollary
  after Theorem 1.1.
* `Papers.arxiv_2609_06348.sharpnessMap`: explicit sharpness example `F_k`.
* `Papers.arxiv_2609_06348.differentiable_sharpnessMap`,
  `Papers.arxiv_2609_06348.mapsTo_shilovBoundary_sharpnessMap`,
  `Papers.arxiv_2609_06348.mapsTo_closure_typeIDomain_sharpnessMap`,
  `Papers.arxiv_2609_06348.iInf_rowGraphSubspace_sharpnessMap_eq`,
  `Papers.arxiv_2609_06348.finrank_iInf_rowGraphSubspace_sharpnessMap`: optimality properties of
  `sharpnessMap`.
* `Papers.arxiv_2609_06348.gap_block_decomposition_nonvacuous_witness`: joint intended-domain
  witness verifying non-vacuity of `gap_block_decomposition` for `r = 2, s = 4, r' = 3, s' = 5`.

## Source correspondence

* Section 1, Theorem, `\eqref{eq:gap}`, `\eqref{eq:main-block}`, and Section 6,
  Proof of Theorem: `gap_block_decomposition`.
* Section 1 & Section 6, unnumbered Corollary after `\label{thm:main}`:
  `not_mapsTo_typeIDomain_of_gap`.
* Section 1, Remark: `sharpnessMap`, `sharpnessFixedSubspace`,
  `differentiable_sharpnessMap`, `mapsTo_shilovBoundary_sharpnessMap`,
  `mapsTo_closure_typeIDomain_sharpnessMap`, `iInf_rowGraphSubspace_sharpnessMap_eq`,
  `finrank_iInf_rowGraphSubspace_sharpnessMap`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius MatrixOrder
  Topology

namespace Papers.arxiv_2609_06348

section GapTheorem

private lemma gap_target_lt {r s r' s' k : ℕ}
    (hrs : r < s) (hk_pos : 1 ≤ k) (hk_lo : k * (s - r) ≤ s' - r') :
    r' < s' :=
  Nat.lt_of_sub_pos (lt_of_lt_of_le (Nat.mul_pos hk_pos (Nat.sub_pos_of_lt hrs)) hk_lo)

private noncomputable def evalEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private noncomputable def mulRightCLM {m n p : ℕ} (B : Matrix (Fin n) (Fin p) ℂ) :
    Matrix (Fin m) (Fin n) ℂ →L[ℂ] Matrix (Fin m) (Fin p) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * B
      map_add' := fun A₁ A₂ ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun c A ↦ Matrix.smul_mul c A B }

private noncomputable def mulLeftRightCLM {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin n) (Fin p) ℂ →L[ℂ] Matrix (Fin m) (Fin q) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ A * M * B
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

private noncomputable def submatrixBlockCLM {m n m' n' : Type*}
    [Fintype m] [Fintype n] (f : m' → m) (g : n' → n) :
    Matrix m n ℂ →L[ℂ] Matrix m' n' ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.submatrix f g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma differentiableOn_matrix_of_entries {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {m n : ℕ} {s : Set X} {G : X → Matrix (Fin m) (Fin n) ℂ}
    (hG : ∀ i j, DifferentiableOn ℂ (fun x ↦ G x i j) s) :
    DifferentiableOn ℂ G s := by
  classical
  have hsum : G = ∑ idx : Fin m × Fin n,
      fun x ↦ (G x idx.1 idx.2) • Matrix.single idx.1 idx.2 (1 : ℂ) := by
    ext x i j
    simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i, j)]
    · simp [Matrix.single]
    · rintro ⟨a, b⟩ _ hab
      have hne : ¬(a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
      simp [Matrix.single, hne]
    · simp
  rw [hsum]
  exact DifferentiableOn.sum fun (idx : Fin m × Fin n) _ ↦
    (hG idx.1 idx.2).smul_const (Matrix.single idx.1 idx.2 (1 : ℂ))

private lemma splitColsEquiv_unitary_block {r' s' : ℕ} (hr's' : r' ≤ s')
    (P₀ : Matrix (Fin r') (Fin r') ℂ) (hP₀ : P₀ * P₀ᴴ = 1) :
    let e_split : Fin r' ⊕ Fin (s' - r') ≃ Fin s' :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr's'))
    let Q₂_mat : Matrix (Fin s') (Fin s') ℂ :=
      (Matrix.fromBlocks P₀ᴴ 0 0 (1 : Matrix (Fin (s' - r')) (Fin (s' - r')) ℂ)).submatrix
        e_split.symm e_split.symm
    Q₂_mat ∈ Matrix.unitaryGroup (Fin s') ℂ ∧
      P₀ * shilovBasepoint r' s' hr's' * Q₂_mat = shilovBasepoint r' s' hr's' := by
  intro e_split Q₂_mat
  have hP₀_unit : P₀ᴴ * P₀ = 1 := mul_eq_one_comm.mp hP₀
  have hblk_mem : Matrix.fromBlocks P₀ᴴ 0 0 (1 : Matrix (Fin (s' - r')) (Fin (s' - r')) ℂ) ∈
      unitary (Matrix (Fin r' ⊕ Fin (s' - r')) (Fin r' ⊕ Fin (s' - r')) ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
    constructor
    · rw [Matrix.fromBlocks_multiply]
      simp [hP₀, Matrix.fromBlocks_one]
    · rw [Matrix.fromBlocks_multiply]
      simp [hP₀_unit, Matrix.fromBlocks_one]
  have hQ₂_mem : Q₂_mat ∈ Matrix.unitaryGroup (Fin s') ℂ :=
    Matrix.submatrix_equiv_mem_unitary.mpr hblk_mem
  refine ⟨hQ₂_mem, ?_⟩
  ext i k'
  have hbase_mul : ∀ a : Fin r',
      (shilovBasepoint r' s' hr's' * Q₂_mat) a k' = Q₂_mat (Fin.castLE hr's' a) k' := by
    intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr's' a)]
    · simp [shilovBasepoint_apply]
    · intro j _ hj
      have hne : (a : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by simpa using h.symm))
      simp [shilovBasepoint_apply, hne]
    · simp
  have he_cast : ∀ a : Fin r', e_split (Sum.inl a) = Fin.castLE hr's' a := fun a ↦
    Fin.ext (by simp [e_split])
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hbase_mul, ← he_cast]
  rcases hk : e_split.symm k' with b | l
  · have hk_eq : k' = e_split (Sum.inl b) := e_split.symm_apply_eq.mp hk
    subst hk_eq
    have hsum : (∑ a : Fin r', P₀ i a * Q₂_mat (e_split (Sum.inl a)) (e_split (Sum.inl b))) =
        (P₀ * P₀ᴴ) i b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Q₂_mat]
    rw [hsum, hP₀, Matrix.one_apply, shilovBasepoint_apply]
    have hval : (e_split (Sum.inl b) : ℕ) = (b : ℕ) := by simp [e_split]
    rw [hval]
    simp [Fin.ext_iff]
  · have hk_eq : k' = e_split (Sum.inr l) := e_split.symm_apply_eq.mp hk
    subst hk_eq
    have hzero : (∑ a : Fin r', P₀ i a * Q₂_mat (e_split (Sum.inl a)) (e_split (Sum.inr l))) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [Q₂_mat]
    rw [hzero, shilovBasepoint_apply]
    have hval : (e_split (Sum.inr l) : ℕ) = r' + (l : ℕ) := by simp [e_split]
    have hne : (i : ℕ) ≠ (e_split (Sum.inr l) : ℕ) := by
      rw [hval]
      exact (i.isLt.trans_le (Nat.le_add_right r' l)).ne
    simp [hne]

/-- Dimension identity `(r' - k * r) + (k * r + (s' - r')) = s'` under the gap assumptions. -/
theorem gap_col_dim_eq {r s r' s' k : ℕ}
    (hrs : r < s) (hk_pos : 1 ≤ k) (hk_lo : k * (s - r) ≤ s' - r') (hr'k : k * r < r') :
    (r' - k * r) + (k * r + (s' - r')) = s' := by
  have hr's' : r' ≤ s' := (gap_target_lt hrs hk_pos hk_lo).le
  rw [← add_assoc, Nat.sub_add_cancel hr'k.le, Nat.add_sub_cancel' hr's']

/-- **Main high-rank gap theorem.**
Let `r < s`, `1 ≤ k`, `k * (s - r) ≤ s' - r' < (k + 1) * (s - r)`, and `k * r < r'`. Suppose
`F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ` is holomorphic on a connected open
neighborhood `U` of `closure (Matrix.typeIDomain r s)` and carries `Matrix.shilovBoundary r s` into
`Matrix.shilovBoundary r' s'`. Then there exist unitary matrices
`P : Matrix.unitaryGroup (Fin r') ℂ`, `Q : Matrix.unitaryGroup (Fin s') ℂ` and a holomorphic map
`F₀ : U → Matrix (Fin (k * r)) (Fin (k * r + (s' - r'))) ℂ` such that:
1. in target block coordinates `(r' - k * r) ⊕ (k * r)` and `(r' - k * r) ⊕ (k * r + (s' - r'))`,
   `P * F Z * Q = diag(I_{r' - k * r}, F₀ Z)` for every `Z ∈ U`;
2. `F₀` maps `Matrix.shilovBoundary r s` into `Matrix.shilovBoundary (k * r) (k * r + (s' - r'))`
   and `Matrix.typeIDomain r s` into `closure (typeIDomain (k * r) (k * r + (s' - r')))`. -/
theorem gap_block_decomposition {r s r' s' k : ℕ}
    (hrs : r < s) (hk_pos : 1 ≤ k)
    (hk_lo : k * (s - r) ≤ s' - r') (hk_hi : s' - r' < (k + 1) * (s - r))
    (hr'k : k * r < r')
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_cl : closure (typeIDomain r s) ⊆ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : Set.MapsTo F (shilovBoundary r s) (shilovBoundary r' s')) :
    ∃ (P : Matrix.unitaryGroup (Fin r') ℂ) (Q : Matrix.unitaryGroup (Fin s') ℂ)
      (F₀ : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin (k * r)) (Fin (k * r + (s' - r'))) ℂ),
      DifferentiableOn ℂ F₀ U ∧
      Set.MapsTo F₀ (shilovBoundary r s) (shilovBoundary (k * r) (k * r + (s' - r'))) ∧
      Set.MapsTo F₀ (typeIDomain r s) (closure (typeIDomain (k * r) (k * r + (s' - r')))) ∧
      ∀ Z ∈ U,
        ((P : Matrix (Fin r') (Fin r') ℂ) * F Z * (Q : Matrix (Fin s') (Fin s') ℂ)).submatrix
          (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr'k.le)))
          (finSumFinEquiv.trans (finCongr (gap_col_dim_eq hrs hk_pos hk_lo hr'k))) =
        Matrix.fromBlocks (1 : Matrix (Fin (r' - k * r)) (Fin (r' - k * r)) ℂ) 0 0 (F₀ Z) := by
  classical
  have hr's' : r' < s' := gap_target_lt hrs hk_pos hk_lo
  let Z₀ : Matrix (Fin r) (Fin s) ℂ := shilovBasepoint r s hrs.le
  have hZ₀_mem : Z₀ ∈ shilovBoundary r s := shilovBasepoint_mem_shilovBoundary hrs.le
  have hZ₀_U : Z₀ ∈ U := hU_cl (shilovBoundary_subset_closure_typeIDomain r s hZ₀_mem)
  obtain ⟨Q₁, hQ₁⟩ := exists_mul_unitary_eq_shilovBasepoint hr's'.le (hS hZ₀_mem)
  let F₁ : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ :=
    fun Z ↦ F Z * (Q₁ : Matrix (Fin s') (Fin s') ℂ)
  have hF₁_diff : DifferentiableOn ℂ F₁ U :=
    (mulRightCLM (Q₁ : Matrix (Fin s') (Fin s') ℂ)).differentiable.comp_differentiableOn hF
  have hF₁_Z₀ : F₁ Z₀ = shilovBasepoint r' s' hr's'.le := hQ₁
  have hF₁_S : Set.MapsTo F₁ (shilovBoundary r s) (shilovBoundary r' s') := fun Z hZ ↦
    (mul_unitary_mem_shilovBoundary_iff Q₁).mpr (hS hZ)
  obtain ⟨U₀, ℳ, hU₀_open, _, hZ₀U₀, hU₀_sub, hℳ_eq, _, hℳ_cont⟩ :=
    exists_polarized_factorization hZ₀_mem hU_open hZ₀_U hF₁_diff (fun Z hZ _ ↦ hF₁_S hZ)
  let M₀ := ℳ Z₀ Z₀
  obtain ⟨L, hL⟩ := exists_complexTangentDiff hrs.le hr's'.le hU_open hZ₀_U hF₁_diff hF₁_Z₀
    (fun Z hZ _ ↦ hF₁_S hZ)
  have hInter : ∀ X Y : Matrix (Fin r) (Fin (s - r)) ℂ, L X * (L Y)ᴴ = M₀ (X * Yᴴ) :=
    levi_intertwining hrs.le hr's'.le hU_open hU₀_open hZ₀U₀ hU₀_sub hF₁_diff hF₁_Z₀
      (fun Z hZ ↦ hℳ_eq Z hZ Z hZ) hℳ_cont hL
  obtain ⟨-, ⟨A, hFac⟩, hcap⟩ := exists_levi_factorization_and_capacity hrs hInter
  have hg_lt : (leviBlockGram M₀).rank < k + 1 :=
    Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hcap hk_hi)
  have hg_le : (leviBlockGram M₀).rank ≤ k := Nat.lt_succ_iff.mp hg_lt
  have hK := null_kernel_subspace (hF₁_S hZ₀_mem) hFac
  let d := r' - k * r
  have hd_le_N : d ≤ Module.finrank ℂ (leftKernel M₀) := by
    calc d = r' - k * r := rfl
      _ ≤ r' - (leviBlockGram M₀).rank * r :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_right r hg_le) r'
      _ ≤ Module.finrank ℂ (fixedNullSubspace M₀ (F₁ Z₀)) := hK.2.2.2.1
      _ = Module.finrank ℂ (leftKernel M₀) := hK.2.1
  have hfixed_le : ∀ Z ∈ U, fixedNullSubspace M₀ (F₁ Z₀) ≤ rowGraphSubspace (F₁ Z) :=
    fun Z hZ ↦ fixedNullSubspace_le_rowGraphSubspace hU_open hU_conn.isPreconnected hU_cl hU₀_open
      hZ₀_mem hZ₀U₀ hF₁_diff hF₁_S (fun W hW ↦ hℳ_eq W hW W hW) hℳ_cont hFac hZ
  have hconst_N : ∀ v ∈ leftKernel M₀, ∀ Z ∈ U, v ᵥ* F₁ Z = v ᵥ* F₁ Z₀ := by
    intro v hv Z hZ
    have hmem_K : graphVec (F₁ Z₀) v ∈ fixedNullSubspace M₀ (F₁ Z₀) :=
      mem_fixedNullSubspace_iff.mpr ⟨v, hv, rfl⟩
    have hmem_V := mem_rowGraphSubspace_iff.mp (hfixed_le Z hZ hmem_K)
    simpa [graphVec_apply] using hmem_V
  let N_eucl : Submodule ℂ (EuclideanSpace ℂ (Fin r')) :=
    (leftKernel M₀).map (EuclideanSpace.equiv (Fin r') ℂ).symm.toLinearMap
  have hN_finrank : Module.finrank ℂ N_eucl = Module.finrank ℂ (leftKernel M₀) :=
    LinearEquiv.finrank_eq
      ((EuclideanSpace.equiv (Fin r') ℂ).symm.toLinearEquiv.submoduleMap (leftKernel M₀)).symm
  have hd_le_eucl : d ≤ Module.finrank ℂ N_eucl := hd_le_N.trans_eq hN_finrank.symm
  let b_N := stdOrthonormalBasis ℂ N_eucl
  let v_eucl : Fin d → EuclideanSpace ℂ (Fin r') :=
    fun i ↦ ((b_N (Fin.castLE hd_le_eucl i) : N_eucl) : EuclideanSpace ℂ (Fin r'))
  let V_mat : Matrix (Fin d) (Fin r') ℂ := Matrix.of fun i j ↦ (v_eucl i).ofLp j
  have hv_mem : ∀ i : Fin d, V_mat i ∈ leftKernel M₀ := fun i ↦ by
    have hmem : v_eucl i ∈ N_eucl := (b_N (Fin.castLE hd_le_eucl i)).2
    rcases hmem with ⟨v, hv, hveq⟩
    have hof : (v_eucl i).ofLp = v := congrArg WithLp.ofLp hveq.symm
    have hrow : V_mat i = v := by ext j; simp [V_mat, hof]
    rwa [hrow]
  have hV_mat : V_mat * V_matᴴ = 1 := by
    ext i₁ i₂
    have hinner : inner ℂ (v_eucl i₂) (v_eucl i₁) =
        inner ℂ (b_N (Fin.castLE hd_le_eucl i₂)) (b_N (Fin.castLE hd_le_eucl i₁)) := rfl
    rw [(orthonormal_iff_ite (𝕜 := ℂ)).mp b_N.orthonormal] at hinner
    have hinj : Fin.castLE hd_le_eucl i₂ = Fin.castLE hd_le_eucl i₁ ↔ i₁ = i₂ :=
      ⟨fun h ↦ (Fin.castLE_injective hd_le_eucl h).symm, fun h ↦ congrArg _ h.symm⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, V_mat, Matrix.of_apply, Matrix.one_apply]
    have hdot : (∑ x : Fin r', (v_eucl i₁).ofLp x * star ((v_eucl i₂).ofLp x)) =
        inner ℂ (v_eucl i₂) (v_eucl i₁) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [hdot, hinner]
    simp [hinj]
  let e_row : Fin d ⊕ Fin (k * r) ≃ Fin r' :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr'k.le))
  let e_col : Fin d ⊕ Fin (k * r + (s' - r')) ≃ Fin s' :=
    finSumFinEquiv.trans (finCongr (gap_col_dim_eq hrs hk_pos hk_lo hr'k))
  obtain ⟨P₀, hP₀, hP₀_sub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq V_mat
    (e_row.injective.comp Sum.inl_injective) hV_mat
  let P : Matrix.unitaryGroup (Fin r') ℂ :=
    ⟨P₀, Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hP₀)⟩
  let e_split : Fin r' ⊕ Fin (s' - r') ≃ Fin s' :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr's'.le))
  let Q₂_mat : Matrix (Fin s') (Fin s') ℂ :=
    (Matrix.fromBlocks P₀ᴴ 0 0 (1 : Matrix (Fin (s' - r')) (Fin (s' - r')) ℂ)).submatrix
      e_split.symm e_split.symm
  obtain ⟨hQ₂_mem, hPQ_base⟩ := splitColsEquiv_unitary_block hr's'.le P₀ hP₀
  let Q₂ : Matrix.unitaryGroup (Fin s') ℂ := ⟨Q₂_mat, hQ₂_mem⟩
  let Q : Matrix.unitaryGroup (Fin s') ℂ := Q₁ * Q₂
  let H_mat : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ :=
    fun Z ↦ P₀ * F₁ Z * Q₂_mat
  have hH_eq : ∀ Z : Matrix (Fin r) (Fin s) ℂ,
      (P : Matrix (Fin r') (Fin r') ℂ) * F Z * (Q : Matrix (Fin s') (Fin s') ℂ) = H_mat Z :=
    fun Z ↦ by simp [H_mat, P, Q, Q₂, F₁, Matrix.mul_assoc]
  have hH_top_row : ∀ Z ∈ U, ∀ (i : Fin d) (k' : Fin s'),
      H_mat Z (e_row (Sum.inl i)) k' = shilovBasepoint r' s' hr's'.le (e_row (Sum.inl i)) k' := by
    intro Z hZ i k'
    have hP₀_row : P₀ (e_row (Sum.inl i)) = V_mat i := by
      ext j
      exact congrFun (congrFun hP₀_sub i) j
    have hLHS : H_mat Z (e_row (Sum.inl i)) k' = ((V_mat i ᵥ* F₁ Z) ᵥ* Q₂_mat) k' := by
      change (P₀ * F₁ Z * Q₂_mat) (e_row (Sum.inl i)) k' = _
      simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, hP₀_row]
    have hRHS : shilovBasepoint r' s' hr's'.le (e_row (Sum.inl i)) k' =
        ((V_mat i ᵥ* F₁ Z₀) ᵥ* Q₂_mat) k' := by
      rw [← hPQ_base, hF₁_Z₀]
      change (P₀ * shilovBasepoint r' s' hr's'.le * Q₂_mat) (e_row (Sum.inl i)) k' = _
      simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, hP₀_row]
    rw [hLHS, hRHS, hconst_N (V_mat i) (hv_mem i) Z hZ]
  let B_mat : Matrix (Fin r) (Fin s) ℂ →
      Matrix (Fin d ⊕ Fin (k * r)) (Fin d ⊕ Fin (k * r + (s' - r'))) ℂ :=
    fun Z ↦ (H_mat Z).submatrix e_row e_col
  have hB_inl_inl : ∀ Z ∈ U, ∀ i j : Fin d,
      B_mat Z (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    intro Z hZ i j
    change H_mat Z (e_row (Sum.inl i)) (e_col (Sum.inl j)) = _
    rw [hH_top_row Z hZ i (e_col (Sum.inl j)), shilovBasepoint_apply, Matrix.one_apply]
    have hi : (e_row (Sum.inl i) : ℕ) = (i : ℕ) := by simp [e_row]
    have hj : (e_col (Sum.inl j) : ℕ) = (j : ℕ) := by simp [e_col]
    rw [hi, hj]
    simp [Fin.ext_iff]
  have hB_inl_inr : ∀ Z ∈ U, ∀ (i : Fin d) (c : Fin (k * r + (s' - r'))),
      B_mat Z (Sum.inl i) (Sum.inr c) = 0 := by
    intro Z hZ i c
    change H_mat Z (e_row (Sum.inl i)) (e_col (Sum.inr c)) = 0
    rw [hH_top_row Z hZ i (e_col (Sum.inr c)), shilovBasepoint_apply]
    have hi : (e_row (Sum.inl i) : ℕ) = (i : ℕ) := by simp [e_row]
    have hc : (e_col (Sum.inr c) : ℕ) = d + (c : ℕ) := by simp [e_col]
    have hne : (e_row (Sum.inl i) : ℕ) ≠ (e_col (Sum.inr c) : ℕ) := by
      rw [hi, hc]
      exact (i.isLt.trans_le (Nat.le_add_right d c)).ne
    simp [hne]
  let A_blk : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin (k * r)) (Fin d) ℂ :=
    fun Z ↦ Matrix.of fun i j ↦ B_mat Z (Sum.inr i) (Sum.inl j)
  let F₀ : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin (k * r)) (Fin (k * r + (s' - r'))) ℂ :=
    fun Z ↦ Matrix.of fun i c ↦ B_mat Z (Sum.inr i) (Sum.inr c)
  have hB_blocks : ∀ Z ∈ U,
      B_mat Z = Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 (A_blk Z) (F₀ Z) := by
    intro Z hZ
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => exact hB_inl_inl Z hZ i j
      | inr c => exact hB_inl_inr Z hZ i c
    | inr i =>
      cases y with
      | inl j => rfl
      | inr c => rfl
  have hH_diff : DifferentiableOn ℂ H_mat U :=
    (mulLeftRightCLM P₀ Q₂_mat).differentiable.comp_differentiableOn hF₁_diff
  have hB_diff : DifferentiableOn ℂ B_mat U :=
    (submatrixBlockCLM e_row e_col).differentiable.comp_differentiableOn hH_diff
  have hA_diff : DifferentiableOn ℂ A_blk U :=
    differentiableOn_matrix_of_entries fun i j ↦
      (evalEntryCLM (m := Fin d ⊕ Fin (k * r)) (n := Fin d ⊕ Fin (k * r + (s' - r')))
        (Sum.inr i) (Sum.inl j)).differentiable.comp_differentiableOn hB_diff
  have hF₀_diff : DifferentiableOn ℂ F₀ U :=
    differentiableOn_matrix_of_entries fun i c ↦
      (evalEntryCLM (m := Fin d ⊕ Fin (k * r)) (n := Fin d ⊕ Fin (k * r + (s' - r')))
        (Sum.inr i) (Sum.inr c)).differentiable.comp_differentiableOn hB_diff
  have hB_psd : ∀ Z ∈ typeIDomain r s, (1 - B_mat Z * (B_mat Z)ᴴ).PosSemidef := by
    intro Z hZ
    have hFZ_cl : F Z ∈ closure (typeIDomain r' s') :=
      mapsTo_typeIDomain_closure_of_mapsTo_shilovBoundary hrs.le hU_cl hF hS hZ
    have hHZ_cl : H_mat Z ∈ closure (typeIDomain r' s') := by
      rw [← hH_eq Z, mul_unitary_mem_closure_typeIDomain_iff,
        unitary_mul_mem_closure_typeIDomain_iff]
      exact hFZ_cl
    have hHZ_psd : (1 - H_mat Z * (H_mat Z)ᴴ).PosSemidef :=
      mem_closure_typeIDomain_iff.mp hHZ_cl
    have hsub_eq : 1 - B_mat Z * (B_mat Z)ᴴ =
        (1 - H_mat Z * (H_mat Z)ᴴ).submatrix e_row e_row := by
      ext x₁ x₂
      simp only [Matrix.sub_apply, Matrix.one_apply, e_row.apply_eq_iff_eq, Matrix.submatrix_apply,
        Matrix.mul_apply, conjTranspose_apply, B_mat]
      congr 1
      exact e_col.sum_comp fun y ↦ H_mat Z (e_row x₁) y * star (H_mat Z (e_row x₂) y)
    rw [hsub_eq]
    exact hHZ_psd.submatrix e_row
  have hA_dom : ∀ Z ∈ typeIDomain r s, A_blk Z = 0 := by
    intro Z hZ
    have hZU : Z ∈ U := hU_cl (subset_closure hZ)
    have hpsd := hB_psd Z hZ
    rw [hB_blocks Z hZU] at hpsd
    have hdef : 1 - Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 (A_blk Z) (F₀ Z) *
          (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 (A_blk Z) (F₀ Z))ᴴ =
        Matrix.fromBlocks 0 (-(A_blk Z)ᴴ) (-(A_blk Z))
          (1 - A_blk Z * (A_blk Z)ᴴ - F₀ Z * (F₀ Z)ᴴ) := by
      ext x y
      rcases x with i | i <;> rcases y with j | j <;>
        simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
          sub_sub]
    rw [hdef] at hpsd
    let M_swap := (Matrix.fromBlocks 0 (-(A_blk Z)ᴴ) (-(A_blk Z))
      (1 - A_blk Z * (A_blk Z)ᴴ - F₀ Z * (F₀ Z)ᴴ)).submatrix Sum.swap Sum.swap
    have hM_psd : M_swap.PosSemidef := hpsd.submatrix Sum.swap
    have hM_22 : M_swap.toBlocks₂₂ = 0 := by
      ext i j
      simp [M_swap, Matrix.toBlocks₂₂]
    have hM_21 := hM_psd.toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero hM_22
    ext i j
    have hneg_star : -(star (A_blk Z i j)) = 0 := by
      have h := congrFun (congrFun hM_21 j) i
      simpa [M_swap, Matrix.toBlocks₂₁, conjTranspose_apply] using h
    exact star_eq_zero.mp (neg_eq_zero.mp hneg_star)
  have hA_U : ∀ Z ∈ U, A_blk Z = 0 := by
    have hA_an : AnalyticOnNhd ℂ A_blk U := hA_diff.analyticOnNhd_of_finiteDimensional hU_open
    have h0_U : (0 : Matrix (Fin r) (Fin s) ℂ) ∈ U :=
      hU_cl (subset_closure (zero_mem_typeIDomain r s))
    have hA_ev0 : A_blk =ᶠ[𝓝 (0 : Matrix (Fin r) (Fin s) ℂ)] 0 := by
      filter_upwards [(isOpen_typeIDomain r s).mem_nhds (zero_mem_typeIDomain r s)] with Z hZ
      exact hA_dom Z hZ
    exact fun Z hZ ↦ hA_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hU_conn.isPreconnected h0_U hA_ev0 hZ
  refine ⟨P, Q, F₀, hF₀_diff, ?_, ?_, ?_⟩
  · intro Z hZ
    have hZU : Z ∈ U := hU_cl (shilovBoundary_subset_closure_typeIDomain r s hZ)
    have hHZ_S : H_mat Z ∈ shilovBoundary r' s' := by
      rw [← hH_eq Z, mul_unitary_mem_shilovBoundary_iff, unitary_mul_mem_shilovBoundary_iff]
      exact hS hZ
    have hB_mul : B_mat Z * (B_mat Z)ᴴ = 1 := by
      ext x₁ x₂
      have h1 : (H_mat Z * (H_mat Z)ᴴ) (e_row x₁) (e_row x₂) =
          (1 : Matrix (Fin r') (Fin r') ℂ) (e_row x₁) (e_row x₂) :=
        congrFun (congrFun (mem_shilovBoundary_iff.mp hHZ_S) (e_row x₁)) (e_row x₂)
      simp only [Matrix.mul_apply, conjTranspose_apply, B_mat, Matrix.submatrix_apply,
        Matrix.one_apply, e_row.apply_eq_iff_eq] at h1 ⊢
      rwa [e_col.sum_comp fun y ↦ H_mat Z (e_row x₁) y * star (H_mat Z (e_row x₂) y)]
    rw [hB_blocks Z hZU, hA_U Z hZU, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] at hB_mul
    rw [mem_shilovBoundary_iff]
    ext i j
    have h22 := congrFun (congrFun hB_mul (Sum.inr i)) (Sum.inr j)
    simpa using h22
  · intro Z hZ
    have hZU : Z ∈ U := hU_cl (subset_closure hZ)
    have hpsd := hB_psd Z hZ
    rw [hB_blocks Z hZU, hA_U Z hZU] at hpsd
    rw [mem_closure_typeIDomain_iff]
    have h22 : (1 - F₀ Z * (F₀ Z)ᴴ) =
        (1 - Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (F₀ Z) *
          (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (F₀ Z))ᴴ).toBlocks₂₂ := by
      ext i j
      simp [Matrix.toBlocks₂₂, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        ← Matrix.fromBlocks_one]
    rw [h22]
    exact hpsd.toBlocks₂₂
  · intro Z hZ
    rw [hH_eq Z]
    change B_mat Z = _
    rw [hB_blocks Z hZ, hA_U Z hZ]

/-- **Interior non-existence under the gap condition.**
Under the numerical assumptions of `gap_block_decomposition`, no holomorphic map `F` on `U` sending
`Matrix.shilovBoundary r s` into `Matrix.shilovBoundary r' s'` can map `Matrix.typeIDomain r s` into
`Matrix.typeIDomain r' s'`. -/
theorem not_mapsTo_typeIDomain_of_gap {r s r' s' k : ℕ}
    (hrs : r < s) (hk_pos : 1 ≤ k)
    (hk_lo : k * (s - r) ≤ s' - r') (hk_hi : s' - r' < (k + 1) * (s - r))
    (hr'k : k * r < r')
    {U : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_cl : closure (typeIDomain r s) ⊆ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : Set.MapsTo F (shilovBoundary r s) (shilovBoundary r' s')) :
    ¬ Set.MapsTo F (typeIDomain r s) (typeIDomain r' s') := by
  intro hDom
  obtain ⟨P, Q, F₀, _, _, _, hblock⟩ :=
    gap_block_decomposition hrs hk_pos hk_lo hk_hi hr'k hU_open hU_conn hU_cl hF hS
  have h0_dom : (0 : Matrix (Fin r) (Fin s) ℂ) ∈ typeIDomain r s := zero_mem_typeIDomain r s
  have h0_U : (0 : Matrix (Fin r) (Fin s) ℂ) ∈ U := hU_cl (subset_closure h0_dom)
  have hF0_pos : IsPositiveSubspace (rowGraphSubspace (F 0)) :=
    isPositiveSubspace_rowGraphSubspace_iff.mpr (hDom h0_dom)
  let e_row : Fin (r' - k * r) ⊕ Fin (k * r) ≃ Fin r' :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr'k.le))
  let e_col : Fin (r' - k * r) ⊕ Fin (k * r + (s' - r')) ≃ Fin s' :=
    finSumFinEquiv.trans (finCongr (gap_col_dim_eq hrs hk_pos hk_lo hr'k))
  let i₀ : Fin (r' - k * r) := ⟨0, Nat.sub_pos_of_lt hr'k⟩
  let u : Fin r' → ℂ := (P : Matrix (Fin r') (Fin r') ℂ) (e_row (Sum.inl i₀))
  let w : Fin s' → ℂ := (Q : Matrix (Fin s') (Fin s') ℂ)ᴴ (e_col (Sum.inl i₀))
  have hPFQ : ((P : Matrix (Fin r') (Fin r') ℂ) * F 0 * (Q : Matrix (Fin s') (Fin s') ℂ)) =
      (Matrix.fromBlocks (1 : Matrix (Fin (r' - k * r)) (Fin (r' - k * r)) ℂ) 0 0
        (F₀ 0)).submatrix e_row.symm e_col.symm := by
    ext a b
    have h := congrFun (congrFun (hblock 0 h0_U) (e_row.symm a)) (e_col.symm b)
    change ((P : Matrix (Fin r') (Fin r') ℂ) * F 0 * (Q : Matrix (Fin s') (Fin s') ℂ)).submatrix
      e_row e_col (e_row.symm a) (e_col.symm b) = _ at h
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using h
  have hPFQ_row : (u ᵥ* F 0) ᵥ* (Q : Matrix (Fin s') (Fin s') ℂ) =
      Pi.single (e_col (Sum.inl i₀)) (1 : ℂ) := by
    ext b
    have hu_eq : u = Pi.single (e_row (Sum.inl i₀)) (1 : ℂ) ᵥ*
        (P : Matrix (Fin r') (Fin r') ℂ) := by
      ext j
      simp [u, Matrix.vecMul, dotProduct, Pi.single_apply]
    have h1 : ((u ᵥ* F 0) ᵥ* (Q : Matrix (Fin s') (Fin s') ℂ)) b =
        ((P : Matrix (Fin r') (Fin r') ℂ) * F 0 * (Q : Matrix (Fin s') (Fin s') ℂ))
          (e_row (Sum.inl i₀)) b := by
      rw [hu_eq, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [h1, hPFQ, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases hb_col : e_col.symm b with j | c
    · have hb_eq : b = e_col (Sum.inl j) := e_col.symm_apply_eq.mp hb_col
      subst hb_eq
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Pi.single_apply,
        e_col.apply_eq_iff_eq, Sum.inl.injEq]
      by_cases hij : i₀ = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · have hb_eq : b = e_col (Sum.inr c) := e_col.symm_apply_eq.mp hb_col
      subst hb_eq
      have hne : e_col (Sum.inl i₀) ≠ e_col (Sum.inr c) := fun h ↦ by cases e_col.injective h
      simp [hne.symm]
  have hu_F0 : u ᵥ* F 0 = w := by
    have hQQ : (Q : Matrix (Fin s') (Fin s') ℂ) * (Q : Matrix (Fin s') (Fin s') ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
    calc u ᵥ* F 0 = ((u ᵥ* F 0) ᵥ* (Q : Matrix (Fin s') (Fin s') ℂ)) ᵥ*
            (Q : Matrix (Fin s') (Fin s') ℂ)ᴴ := by
          rw [Matrix.vecMul_vecMul, hQQ, Matrix.vecMul_one]
      _ = Pi.single (e_col (Sum.inl i₀)) (1 : ℂ) ᵥ* (Q : Matrix (Fin s') (Fin s') ℂ)ᴴ := by
          rw [hPFQ_row]
      _ = w := by
          ext b
          simp [w, Matrix.vecMul, dotProduct, Pi.single_apply]
  have hu_dot : u ⬝ᵥ star u = 1 := by
    have hPP : (P : Matrix (Fin r') (Fin r') ℂ) * (P : Matrix (Fin r') (Fin r') ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self P
    have h1 : u ⬝ᵥ star u = ((P : Matrix (Fin r') (Fin r') ℂ) *
        (P : Matrix (Fin r') (Fin r') ℂ)ᴴ) (e_row (Sum.inl i₀)) (e_row (Sum.inl i₀)) := by
      simp [u, Matrix.mul_apply, dotProduct, conjTranspose_apply]
    rw [h1, hPP, Matrix.one_apply_eq]
  have hw_dot : w ⬝ᵥ star w = 1 := by
    have hQQ : (Q : Matrix (Fin s') (Fin s') ℂ)ᴴ * (Q : Matrix (Fin s') (Fin s') ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
    have h1 : w ⬝ᵥ star w = ((Q : Matrix (Fin s') (Fin s') ℂ)ᴴ *
        (Q : Matrix (Fin s') (Fin s') ℂ)) (e_col (Sum.inl i₀)) (e_col (Sum.inl i₀)) := by
      simp [w, Matrix.mul_apply, dotProduct, conjTranspose_apply]
    rw [h1, hQQ, Matrix.one_apply_eq]
  let ξ := graphVec (F 0) u
  have hξ_mem : ξ ∈ rowGraphSubspace (F 0) := graphVec_mem_rowGraphSubspace (F 0) u
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := by
      ext j
      simpa [ξ, graphVec_apply] using congrFun h0 (Sum.inl j)
    rw [hu0, zero_dotProduct] at hu_dot
    exact zero_ne_one hu_dot
  have hξ_null : (indefinitePairing r' s' ξ ξ).re ≤ 0 := by
    have hpair : indefinitePairing r' s' ξ ξ = u ⬝ᵥ star u - (u ᵥ* F 0) ⬝ᵥ star (u ᵥ* F 0) := by
      dsimp only [ξ]
      rw [graphVec_apply, indefinitePairing_sum_elim]
    rw [hpair, hu_F0, hu_dot, hw_dot, sub_self, Complex.zero_re]
  exact hξ_null.not_gt ((isPositiveSubspace_def _).mp hF0_pos ξ hξ_mem hξ_ne)

end GapTheorem

section SharpnessAndNonVacuity

/-- Row block equivalence `Fin d ⊕ (Fin k × Fin r) ≃ Fin (d + k * r)` for `sharpnessMap`. -/
def sharpRowEquiv (r k d : ℕ) : Fin d ⊕ (Fin k × Fin r) ≃ Fin (d + k * r) :=
  (Equiv.sumCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finSumFinEquiv

/-- Column block equivalence `Fin d ⊕ ((Fin k × Fin s) ⊕ Fin ℓ) ≃ Fin (d + k * s + ℓ)`
for `sharpnessMap`. -/
def sharpColEquiv (s k d ℓ : ℕ) :
    Fin d ⊕ ((Fin k × Fin s) ⊕ Fin ℓ) ≃ Fin (d + k * s + ℓ) :=
  ((Equiv.sumAssoc (Fin d) (Fin k × Fin s) (Fin ℓ)).symm).trans
    ((Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finSumFinEquiv)
      (Equiv.refl (Fin ℓ))).trans finSumFinEquiv)

/-- Block-matrix form `diag(I_d, Z, ..., Z, 0)` on `Fin d ⊕ (Fin k × Fin r)` by
`Fin d ⊕ ((Fin k × Fin s) ⊕ Fin ℓ)`. -/
def sharpnessBlockMatrix (r s k d ℓ : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin d ⊕ (Fin k × Fin r)) (Fin d ⊕ ((Fin k × Fin s) ⊕ Fin ℓ)) ℂ :=
  Matrix.of fun x y ↦ match x, y with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inr (α, i'), Sum.inr (Sum.inl (β, j')) => if α = β then Z i' j' else 0
    | _, _ => 0

/-- Explicit sharpness block embedding `F_k(Z) = diag(I_d, Z, ..., Z, 0_{k * r × ℓ})` mapping
`Matrix (Fin r) (Fin s) ℂ` into `Matrix (Fin (d + k * r)) (Fin (d + k * s + ℓ)) ℂ`. -/
def sharpnessMap (r s k d ℓ : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin (d + k * r)) (Fin (d + k * s + ℓ)) ℂ :=
  (sharpnessBlockMatrix r s k d ℓ Z).submatrix
    (sharpRowEquiv r k d).symm (sharpColEquiv s k d ℓ).symm

/-- Definitional unfolding of `sharpnessMap`. -/
theorem sharpnessMap_def (r s k d ℓ : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ) :
    sharpnessMap r s k d ℓ Z =
      (sharpnessBlockMatrix r s k d ℓ Z).submatrix
        (sharpRowEquiv r k d).symm (sharpColEquiv s k d ℓ).symm := by
  rfl

private lemma sharpnessBlockMatrix_mul_conjTranspose (r s k d ℓ : ℕ)
    (Z : Matrix (Fin r) (Fin s) ℂ) :
    sharpnessBlockMatrix r s k d ℓ Z * (sharpnessBlockMatrix r s k d ℓ Z)ᴴ =
      Matrix.of fun x₁ x₂ ↦ match x₁, x₂ with
        | Sum.inl i₁, Sum.inl i₂ => if i₁ = i₂ then 1 else 0
        | Sum.inr (α₁, i₁), Sum.inr (α₂, i₂) => if α₁ = α₂ then (Z * Zᴴ) i₁ i₂ else 0
        | _, _ => 0 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  cases x₁ with
  | inl i₁ =>
    cases x₂ with
    | inl i₂ =>
      simp only [sharpnessBlockMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i₁]
      · by_cases hi : i₁ = i₂
        · simp [hi]
        · simp [hi, Ne.symm hi]
      · intro j _ hj; simp [hj.symm]
      · simp
    | inr p₂ =>
      rcases p₂ with ⟨α₂, i₂⟩
      simp [sharpnessBlockMatrix]
  | inr p₁ =>
    rcases p₁ with ⟨α₁, i₁⟩
    cases x₂ with
    | inl i₂ =>
      simp [sharpnessBlockMatrix]
    | inr p₂ =>
      rcases p₂ with ⟨α₂, i₂⟩
      simp only [sharpnessBlockMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
        zero_add, add_zero]
      rw [Finset.sum_eq_single α₁]
      · by_cases hα : α₁ = α₂
        · subst hα
          simp
        · simp [hα, Ne.symm hα]
      · intro β _ hβ
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hβ.symm]
      · simp

/-- `sharpnessMap r s k d ℓ` is everywhere complex differentiable on `Matrix (Fin r) (Fin s) ℂ`. -/
theorem differentiable_sharpnessMap (r s k d ℓ : ℕ) :
    Differentiable ℂ (sharpnessMap r s k d ℓ) := by
  rw [← differentiableOn_univ]
  refine differentiableOn_matrix_of_entries fun a b ↦ ?_
  change DifferentiableOn ℂ (fun Z ↦ sharpnessBlockMatrix r s k d ℓ Z
    ((sharpRowEquiv r k d).symm a) ((sharpColEquiv s k d ℓ).symm b)) Set.univ
  rcases hrow : (sharpRowEquiv r k d).symm a with i | ⟨α, i'⟩ <;>
    rcases hcol : (sharpColEquiv s k d ℓ).symm b with j | p
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · rcases p with ⟨β, j'⟩ | l
    · by_cases hαβ : α = β
      · simp only [sharpnessBlockMatrix, Matrix.of_apply, hαβ, ↓reduceIte]
        exact (evalEntryCLM i' j').differentiable.differentiableOn
      · simp only [sharpnessBlockMatrix, Matrix.of_apply, hαβ, ↓reduceIte]
        exact differentiableOn_const _
    · exact differentiableOn_const _

/-- `sharpnessMap r s k d ℓ` sends `Matrix.shilovBoundary r s` into
`Matrix.shilovBoundary (d + k * r) (d + k * s + ℓ)`. -/
theorem mapsTo_shilovBoundary_sharpnessMap (r s k d ℓ : ℕ) :
    Set.MapsTo (sharpnessMap r s k d ℓ)
      (shilovBoundary r s) (shilovBoundary (d + k * r) (d + k * s + ℓ)) := by
  intro Z hZ
  rw [mem_shilovBoundary_iff] at hZ ⊢
  let eR := sharpRowEquiv r k d
  let eC := sharpColEquiv s k d ℓ
  have hblk : sharpnessBlockMatrix r s k d ℓ Z * (sharpnessBlockMatrix r s k d ℓ Z)ᴴ = 1 := by
    rw [sharpnessBlockMatrix_mul_conjTranspose]
    ext x₁ x₂
    cases x₁ with
    | inl i₁ =>
      cases x₂ with
      | inl i₂ => simp [Matrix.one_apply]
      | inr p₂ => simp
    | inr p₁ =>
      rcases p₁ with ⟨α₁, i₁⟩
      cases x₂ with
      | inl i₂ => simp
      | inr p₂ =>
        rcases p₂ with ⟨α₂, i₂⟩
        by_cases hα : α₁ = α₂
        · subst hα
          simp [hZ, Matrix.one_apply, Prod.ext_iff]
        · simp [hα, Prod.ext_iff]
  ext a b
  have h1 := congrFun (congrFun hblk (eR.symm a)) (eR.symm b)
  simp only [sharpnessMap_def, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq] at h1 ⊢
  rwa [← eC.symm.sum_comp fun y ↦
    sharpnessBlockMatrix r s k d ℓ Z (eR.symm a) y *
      star (sharpnessBlockMatrix r s k d ℓ Z (eR.symm b) y)] at h1

/-- `sharpnessMap r s k d ℓ` sends `closure (Matrix.typeIDomain r s)` into
`closure (Matrix.typeIDomain (d + k * r) (d + k * s + ℓ))`. -/
theorem mapsTo_closure_typeIDomain_sharpnessMap (r s k d ℓ : ℕ) :
    Set.MapsTo (sharpnessMap r s k d ℓ)
      (closure (typeIDomain r s)) (closure (typeIDomain (d + k * r) (d + k * s + ℓ))) := by
  intro Z hZ
  rw [mem_closure_typeIDomain_iff] at hZ ⊢
  let eR := sharpRowEquiv r k d
  let eC := sharpColEquiv s k d ℓ
  let D := (1 - Z * Zᴴ : Matrix (Fin r) (Fin r) ℂ)
  let M_blk : Matrix (Fin d ⊕ (Fin k × Fin r)) (Fin d ⊕ (Fin k × Fin r)) ℂ :=
    Matrix.of fun x₁ x₂ ↦ match x₁, x₂ with
      | Sum.inr (α₁, i₁), Sum.inr (α₂, i₂) => if α₁ = α₂ then D i₁ i₂ else 0
      | _, _ => 0
  have heq : 1 - sharpnessBlockMatrix r s k d ℓ Z * (sharpnessBlockMatrix r s k d ℓ Z)ᴴ =
      M_blk := by
    rw [sharpnessBlockMatrix_mul_conjTranspose]
    ext x₁ x₂
    cases x₁ with
    | inl i₁ =>
      cases x₂ with
      | inl i₂ => by_cases hi : i₁ = i₂ <;> simp [M_blk, hi]
      | inr p₂ => simp [M_blk]
    | inr p₁ =>
      rcases p₁ with ⟨α₁, i₁⟩
      cases x₂ with
      | inl i₂ => simp [M_blk]
      | inr p₂ =>
        rcases p₂ with ⟨α₂, i₂⟩
        by_cases hα : α₁ = α₂
        · subst hα
          by_cases hi : i₁ = i₂ <;> simp [M_blk, D, hi]
        · simp [M_blk, hα, Prod.ext_iff]
  have hblk_psd : (1 - sharpnessBlockMatrix r s k d ℓ Z *
      (sharpnessBlockMatrix r s k d ℓ Z)ᴴ).PosSemidef := by
    rw [heq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext x₁ x₂
      cases x₁ with
      | inl i₁ => cases x₂ with | inl i₂ => simp [M_blk] | inr p₂ => simp [M_blk]
      | inr p₁ =>
        rcases p₁ with ⟨α₁, i₁⟩
        cases x₂ with
        | inl i₂ => simp [M_blk]
        | inr p₂ =>
          rcases p₂ with ⟨α₂, i₂⟩
          by_cases hα : α₁ = α₂
          · subst hα
            have hherm := hZ.isHermitian
            simpa [M_blk, D, conjTranspose_apply] using congrFun (congrFun hherm i₁) i₂
          · simp [M_blk, hα, Ne.symm hα]
    · have hsum_eq : star w ⬝ᵥ (M_blk *ᵥ w) =
          ∑ α : Fin k, star (fun i ↦ w (Sum.inr (α, i))) ⬝ᵥ
            (D *ᵥ fun i ↦ w (Sum.inr (α, i))) := by
        simp only [M_blk, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add,
          mul_zero]
        refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single α₁]
        · simp
        · intro α₂ _ hα; simp [Ne.symm hα]
        · simp
      rw [hsum_eq]
      exact Finset.sum_nonneg fun α _ ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hZ).2 fun i ↦ w (Sum.inr (α, i))
  have hsub_eq : 1 - sharpnessMap r s k d ℓ Z * (sharpnessMap r s k d ℓ Z)ᴴ =
      (1 - sharpnessBlockMatrix r s k d ℓ Z * (sharpnessBlockMatrix r s k d ℓ Z)ᴴ).submatrix
        eR.symm eR.symm := by
    ext a b
    simp only [sharpnessMap_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      conjTranspose_apply, Matrix.submatrix_apply, eR.symm.apply_eq_iff_eq]
    congr 1
    exact eC.symm.sum_comp fun y ↦
      sharpnessBlockMatrix r s k d ℓ Z (eR.symm a) y *
        star (sharpnessBlockMatrix r s k d ℓ Z (eR.symm b) y)
  rw [hsub_eq]
  exact hblk_psd.submatrix eR.symm

/-- Linear embedding `ℂ^d → ℂ^{d + k*r + d + k*s + ℓ}` identifying the fixed null subspace
of `sharpnessMap r s k d ℓ`. -/
def sharpFixedEmbed (r s k d ℓ : ℕ) :
    (Fin d → ℂ) →ₗ[ℂ] (Fin (d + k * r) ⊕ Fin (d + k * s + ℓ) → ℂ) where
  toFun x := Sum.elim
    (Sum.elim x (0 : Fin k × Fin r → ℂ) ∘ (sharpRowEquiv r k d).symm)
    (Sum.elim x (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ∘ (sharpColEquiv s k d ℓ).symm)
  map_add' x y := by
    ext p
    rcases p with a | b
    · change Sum.elim (x + y) (0 : Fin k × Fin r → ℂ) ((sharpRowEquiv r k d).symm a) =
        Sum.elim x (0 : Fin k × Fin r → ℂ) ((sharpRowEquiv r k d).symm a) +
        Sum.elim y (0 : Fin k × Fin r → ℂ) ((sharpRowEquiv r k d).symm a)
      cases (sharpRowEquiv r k d).symm a <;> simp
    · change Sum.elim (x + y) (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ)
          ((sharpColEquiv s k d ℓ).symm b) =
        Sum.elim x (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ((sharpColEquiv s k d ℓ).symm b) +
        Sum.elim y (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ((sharpColEquiv s k d ℓ).symm b)
      cases (sharpColEquiv s k d ℓ).symm b <;> simp
  map_smul' c x := by
    ext p
    rcases p with a | b
    · change Sum.elim (c • x) (0 : Fin k × Fin r → ℂ) ((sharpRowEquiv r k d).symm a) =
        c * Sum.elim x (0 : Fin k × Fin r → ℂ) ((sharpRowEquiv r k d).symm a)
      cases (sharpRowEquiv r k d).symm a <;> simp
    · change Sum.elim (c • x) (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ)
          ((sharpColEquiv s k d ℓ).symm b) =
        c * Sum.elim x (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ((sharpColEquiv s k d ℓ).symm b)
      cases (sharpColEquiv s k d ℓ).symm b <;> simp

/-- Fixed `d`-dimensional null subspace `K_d = {[(x₀, 0), (x₀, 0, 0)] : x₀ ∈ ℂ^d}` determined by
the identity block of `sharpnessMap r s k d ℓ`. -/
def sharpnessFixedSubspace (r s k d ℓ : ℕ) :
    Submodule ℂ (Fin (d + k * r) ⊕ Fin (d + k * s + ℓ) → ℂ) :=
  LinearMap.range (sharpFixedEmbed r s k d ℓ)

/-- Definitional unfolding of `sharpnessFixedSubspace`. -/
theorem sharpnessFixedSubspace_def (r s k d ℓ : ℕ) :
    sharpnessFixedSubspace r s k d ℓ = LinearMap.range (sharpFixedEmbed r s k d ℓ) := by
  rfl

private lemma injective_sharpFixedEmbed (r s k d ℓ : ℕ) :
    Function.Injective (sharpFixedEmbed r s k d ℓ) := by
  intro x y hxy
  ext i
  have h := congrFun hxy (Sum.inl (sharpRowEquiv r k d (Sum.inl i)))
  simpa [sharpFixedEmbed] using h

/-- `sharpnessFixedSubspace r s k d ℓ` is a null subspace of complex dimension `d`. -/
theorem isNullSubspace_and_finrank_sharpnessFixedSubspace (r s k d ℓ : ℕ) :
    IsNullSubspace (sharpnessFixedSubspace r s k d ℓ) ∧
      Module.finrank ℂ (sharpnessFixedSubspace r s k d ℓ) = d := by
  constructor
  · rw [isNullSubspace_def]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [sharpFixedEmbed, LinearMap.coe_mk, AddHom.coe_mk, indefinitePairing_sum_elim]
    have hdot1 : (Sum.elim x (0 : Fin k × Fin r → ℂ) ∘ (sharpRowEquiv r k d).symm) ⬝ᵥ
        star (Sum.elim y (0 : Fin k × Fin r → ℂ) ∘ (sharpRowEquiv r k d).symm) = x ⬝ᵥ star y := by
      simp only [dotProduct, Pi.star_apply, Function.comp_apply]
      rw [(sharpRowEquiv r k d).symm.sum_comp
        (fun z ↦ Sum.elim x (0 : Fin k × Fin r → ℂ) z *
          star (Sum.elim y (0 : Fin k × Fin r → ℂ) z)),
        Fintype.sum_sum_type]
      simp
    have hdot2 : (Sum.elim x (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ∘ (sharpColEquiv s k d ℓ).symm) ⬝ᵥ
        star (Sum.elim y (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ∘ (sharpColEquiv s k d ℓ).symm) =
        x ⬝ᵥ star y := by
      simp only [dotProduct, Pi.star_apply, Function.comp_apply]
      rw [(sharpColEquiv s k d ℓ).symm.sum_comp
        (fun z ↦ Sum.elim x (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) z *
          star (Sum.elim y (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) z)),
        Fintype.sum_sum_type]
      simp
    rw [hdot1, hdot2, sub_self]
  · rw [sharpnessFixedSubspace_def,
      LinearMap.finrank_range_of_inj (injective_sharpFixedEmbed r s k d ℓ), Module.finrank_pi,
      Fintype.card_fin]

private lemma vecMul_sharpnessMap_sharpFixed (r s k d ℓ : ℕ) (Z : Matrix (Fin r) (Fin s) ℂ)
    (x : Fin d → ℂ) :
    (Sum.elim x (0 : Fin k × Fin r → ℂ) ∘ (sharpRowEquiv r k d).symm) ᵥ* sharpnessMap r s k d ℓ Z =
      Sum.elim x (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ∘ (sharpColEquiv s k d ℓ).symm := by
  ext b
  simp only [sharpnessMap_def, Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [(sharpRowEquiv r k d).symm.sum_comp (fun y ↦
    Sum.elim x (0 : Fin k × Fin r → ℂ) y *
      sharpnessBlockMatrix r s k d ℓ Z y ((sharpColEquiv s k d ℓ).symm b)),
    Fintype.sum_sum_type]
  rcases hcol : (sharpColEquiv s k d ℓ).symm b with j | q
  · simp [sharpnessBlockMatrix]
  · simp [sharpnessBlockMatrix]

/-- For `1 ≤ s`, the intersection `⨅ Z ∈ Matrix.typeIDomain r s, rowGraphSubspace (F_k Z)`
equals the fixed `d`-dimensional null subspace `sharpnessFixedSubspace r s k d ℓ`. -/
theorem iInf_rowGraphSubspace_sharpnessMap_eq {r s : ℕ} (hs : 1 ≤ s) (k d ℓ : ℕ) :
    (⨅ Z ∈ typeIDomain r s, rowGraphSubspace (sharpnessMap r s k d ℓ Z)) =
      sharpnessFixedSubspace r s k d ℓ := by
  refine le_antisymm ?_ ?_
  · intro ξ hξ
    rw [Submodule.mem_iInf] at hξ
    have hZ : ∀ Z ∈ typeIDomain r s, (ξ ∘ Sum.inl) ᵥ* sharpnessMap r s k d ℓ Z = ξ ∘ Sum.inr := by
      intro Z hZ
      have h1 := hξ Z
      rw [Submodule.mem_iInf] at h1
      exact mem_rowGraphSubspace_iff.mp (h1 hZ)
    let u := ξ ∘ Sum.inl
    let x₀ : Fin d → ℂ := fun i ↦ u (sharpRowEquiv r k d (Sum.inl i))
    have h0 := hZ 0 (zero_mem_typeIDomain r s)
    have hrhs_eq : ξ ∘ Sum.inr =
        Sum.elim x₀ (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ∘ (sharpColEquiv s k d ℓ).symm := by
      ext b
      rw [← h0]
      simp only [sharpnessMap_def, Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
        Function.comp_apply]
      trans ∑ y : Fin d ⊕ (Fin k × Fin r),
          u (sharpRowEquiv r k d y) *
            sharpnessBlockMatrix r s k d ℓ 0 y ((sharpColEquiv s k d ℓ).symm b)
      · exact Fintype.sum_equiv (sharpRowEquiv r k d).symm _ _ fun a ↦ by simp [u]
      · rw [Fintype.sum_sum_type]
        rcases hcol : (sharpColEquiv s k d ℓ).symm b with j | q
        · simp [sharpnessBlockMatrix, x₀, u]
        · rcases q with ⟨β, j'⟩ | l <;> simp [sharpnessBlockMatrix]
    have hu_inr : ∀ (α : Fin k) (i' : Fin r), u (sharpRowEquiv r k d (Sum.inr (α, i'))) = 0 := by
      intro α i'
      let j₀ : Fin s := ⟨0, hs⟩
      let Z₁ : Matrix (Fin r) (Fin s) ℂ := (1 / 2 : ℂ) • Matrix.single i' j₀ 1
      have hsingle : Matrix.single i' j₀ (1 : ℂ) * (Matrix.single i' j₀ (1 : ℂ))ᴴ =
          Matrix.single i' i' (1 : ℂ) := by
        ext a b
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
        by_cases ha : i' = a <;> by_cases hb : i' = b
        · subst ha hb
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro c _ hc; simp [hc.symm]
          · simp
        · simp [hb]
        · simp [ha]
        · simp [ha]
      have hZ₁_mem : Z₁ ∈ typeIDomain r s := by
        rw [mem_typeIDomain_iff]
        have hmul : Z₁ * Z₁ᴴ = (1 / 4 : ℂ) • Matrix.single i' i' (1 : ℂ) := by
          simp only [Z₁, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsingle]
          norm_num
        have hdiag : 1 - Z₁ * Z₁ᴴ =
            Matrix.diagonal (fun a : Fin r ↦ if a = i' then (3 / 4 : ℂ) else 1) := by
          rw [hmul]
          ext a b
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.single_apply, Matrix.diagonal_apply]
          by_cases hab : a = b
          · subst hab
            by_cases hai : i' = a
            · subst hai; simp; norm_num
            · have hai' : a ≠ i' := Ne.symm hai
              simp [hai, hai']
          · by_cases hai : i' = a
            · subst hai
              simp [hab]
            · simp [hab, hai]
        rw [hdiag]
        refine Matrix.PosDef.diagonal fun a ↦ ?_
        by_cases ha : a = i' <;> simp only [ha, ↓reduceIte] <;> norm_num
      have hev := congrFun (hZ Z₁ hZ₁_mem) (sharpColEquiv s k d ℓ (Sum.inr (Sum.inl (α, j₀))))
      rw [hrhs_eq] at hev
      have hLHS : (u ᵥ* sharpnessMap r s k d ℓ Z₁)
          (sharpColEquiv s k d ℓ (Sum.inr (Sum.inl (α, j₀)))) =
          (1 / 2 : ℂ) * u (sharpRowEquiv r k d (Sum.inr (α, i'))) := by
        simp only [sharpnessMap_def, Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
        trans ∑ y : Fin d ⊕ (Fin k × Fin r),
            u (sharpRowEquiv r k d y) *
              sharpnessBlockMatrix r s k d ℓ Z₁ y (Sum.inr (Sum.inl (α, j₀)))
        · exact Fintype.sum_equiv (sharpRowEquiv r k d).symm _ _ fun a ↦ by simp
        · rw [Fintype.sum_sum_type]
          simp only [sharpnessBlockMatrix, Matrix.of_apply, mul_zero,
            Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single α]
          · rw [Finset.sum_eq_single i']
            · simp [Z₁, mul_comm]
            · intro a _ ha; simp [Z₁, ha.symm]
            · simp
          · intro β _ hβ
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            simp [hβ]
          · simp
      have hRHS : (Sum.elim x₀ (0 : (Fin k × Fin s) ⊕ Fin ℓ → ℂ) ∘
          (sharpColEquiv s k d ℓ).symm)
          (sharpColEquiv s k d ℓ (Sum.inr (Sum.inl (α, j₀)))) = 0 := by
        simp
      rw [hLHS, hRHS] at hev
      exact (mul_eq_zero.mp hev).resolve_left (by norm_num)
    refine ⟨x₀, ?_⟩
    ext p
    rcases p with a | b
    · change (Sum.elim x₀ (0 : Fin k × Fin r → ℂ) ((sharpRowEquiv r k d).symm a)) = u a
      rcases ha : (sharpRowEquiv r k d).symm a with i | ⟨α, i'⟩
      · have ha_eq : a = sharpRowEquiv r k d (Sum.inl i) :=
          (sharpRowEquiv r k d).symm_apply_eq.mp ha
        simp [ha_eq, x₀]
      · have ha_eq : a = sharpRowEquiv r k d (Sum.inr (α, i')) :=
          (sharpRowEquiv r k d).symm_apply_eq.mp ha
        simp [ha_eq, hu_inr α i']
    · exact (congrFun hrhs_eq b).symm
  · rw [le_iInf₂_iff]
    rintro Z _ _ ⟨x, rfl⟩
    rw [mem_rowGraphSubspace_iff]
    exact vecMul_sharpnessMap_sharpFixed r s k d ℓ Z x

/-- Optimal fixed-subspace dimension: for `1 ≤ s`,
`Module.finrank ℂ (⨅ Z ∈ Matrix.typeIDomain r s, rowGraphSubspace (sharpnessMap r s k d ℓ Z))`
equals `d`. -/
theorem finrank_iInf_rowGraphSubspace_sharpnessMap {r s : ℕ} (hs : 1 ≤ s) (k d ℓ : ℕ) :
    Module.finrank ℂ
      ((⨅ Z ∈ typeIDomain r s, rowGraphSubspace (sharpnessMap r s k d ℓ Z)) :
        Submodule ℂ (Fin (d + k * r) ⊕ Fin (d + k * s + ℓ) → ℂ)) = d := by
  rw [iInf_rowGraphSubspace_sharpnessMap_eq hs k d ℓ]
  exact (isNullSubspace_and_finrank_sharpnessFixedSubspace r s k d ℓ).2

/-- Joint intended-domain non-vacuity witness for `gap_block_decomposition`: the rank-`2` sharp
embedding `sharpnessMap 2 4 1 1 0` on `U = Set.univ` with `(r, s, r', s', k) = (2, 4, 3, 5, 1)`
satisfies every hypothesis and conclusion of `gap_block_decomposition` simultaneously. -/
theorem gap_block_decomposition_nonvacuous_witness :
    ∃ (r s r' s' k : ℕ) (U : Set (Matrix (Fin r) (Fin s) ℂ))
      (F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ),
      2 ≤ r ∧ r < s ∧ 1 ≤ k ∧ k * (s - r) ≤ s' - r' ∧ s' - r' < (k + 1) * (s - r) ∧
      k * r < r' ∧ IsOpen U ∧ IsConnected U ∧ closure (typeIDomain r s) ⊆ U ∧
      DifferentiableOn ℂ F U ∧ Set.MapsTo F (shilovBoundary r s) (shilovBoundary r' s') ∧
      Module.finrank ℂ
        ((⨅ Z ∈ typeIDomain r s, rowGraphSubspace (F Z)) :
          Submodule ℂ (Fin r' ⊕ Fin s' → ℂ)) = r' - k * r := by
  refine ⟨2, 4, 3, 5, 1, Set.univ, sharpnessMap 2 4 1 1 0,
    by decide, by decide, by decide, by decide, by decide, by decide,
    isOpen_univ, (convex_univ : Convex ℝ _).isConnected Set.univ_nonempty, subset_univ _,
    (differentiable_sharpnessMap 2 4 1 1 0).differentiableOn,
    mapsTo_shilovBoundary_sharpnessMap 2 4 1 1 0, ?_⟩
  simpa using finrank_iInf_rowGraphSubspace_sharpnessMap (r := 2) (s := 4) (by decide) 1 1 0

end SharpnessAndNonVacuity

end Papers.arxiv_2609_06348
