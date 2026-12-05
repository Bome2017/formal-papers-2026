module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Chen, Xiang Jiang, "Moonshine: An
   Autonomous Mathematical Research Agent Centered on Conjecture Generation", arXiv:2606.10806
   (v1), https://arxiv.org/abs/2606.10806v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10806.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Neural Jacobian Conjecture for `N = n + 1`: Algebraic Proof via Kernel Monotonicity

This module formalizes the second algebraic proof of global injectivity for one-hidden-layer
affine-ridge sigmoid networks of width `N = n + 1` from Section 3.2.2 of Xiaoyang Chen and
Xiang Jiang, *Moonshine: An Autonomous Mathematical Research Agent Centered on Conjecture
Generation* (`arXiv:2606.10806v1`).

## Main declarations

* `det_add_vecMulVec_eq_add_dotProduct_adjugate`: rank-one determinant perturbation identity
  `det (M + u vᵀ) = det M + vᵀ adj(M) u`.
* `det_add_mulVec_mul_row_of_rank_sub_one`: rank-one perturbation formula
  `det (C + u vᵀ) = γ (vᵀ k̂) (v₀ᵀ u)` for an `n × n` matrix `C` of rank `n - 1` with
  `ker C = span {k̂}`, `ker Cᵀ = span {v₀}`, and `adj(C) = γ k̂ v₀ᵀ` (`γ ≠ 0`).
* `AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₂`: global injectivity of any
  `net ∈ 𝓝_{n, n + 1}^+` proved via one-dimensional monotonicity along the output kernel
  direction.

## Source correspondence

* Section 3.2.2 (`arXiv:2606.10806v1`, Theorem 3.2, second algebraic proof) ->
  `det_add_vecMulVec_eq_add_dotProduct_adjugate`,
  `det_add_mulVec_mul_row_of_rank_sub_one`,
  `AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₂`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10806

open scoped Matrix

/-! ### Rank-one perturbation determinant formula for a rank `n - 1` matrix -/

private lemma trace_adjugate_mul_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    (M.adjugate * Matrix.vecMulVec u v).trace = dotProduct v (M.adjugate *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Rank-one determinant perturbation identity:
`det (M + u vᵀ) = det M + vᵀ adj(M) u`. -/
theorem det_add_vecMulVec_eq_add_dotProduct_adjugate {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (M + Matrix.vecMulVec u v).det = M.det + dotProduct v (M.adjugate *ᵥ u) := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u v
  let g : ℝ → ℝ := fun t ↦ (M + t • B).det
  have hg_lin : ∀ t : ℝ, g t = M.det + t * ((M + B).det - M.det) := fun t ↦
    Matrix.det_add_smul_vecMulVec M u v t
  have hderiv1 : HasDerivAt g ((M + B).det - M.det) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ M.det + t * ((M + B).det - M.det))
        (0 + 1 * ((M + B).det - M.det)) 0 :=
      (hasDerivAt_const (0 : ℝ) M.det).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
    rw [zero_add, one_mul] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hg_lin)
  have hterm : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      HasDerivAt (fun t : ℝ ↦ M (σ i) i + t * B (σ i) i) (B (σ i) i) 0 := by
    intro σ i
    have h1 := (hasDerivAt_const (0 : ℝ) (M (σ i) i)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (B (σ i) i))
    rwa [zero_add, one_mul] at h1
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t : ℝ ↦ ∏ i : Fin n, (M (σ i) i + t * B (σ i) i))
        (∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, M (σ i) i) * B (σ j) j) 0 := by
    intro σ
    have h1 := HasDerivAt.finsetProd (u := Finset.univ) fun i _ ↦ hterm σ i
    simp only [zero_mul, add_zero, smul_eq_mul] at h1
    convert h1 using 1
    ext t
    simp
  have hderiv2 : HasDerivAt g
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, M (σ i) i) * B (σ j) j) 0 := by
    have hg_eq : g = fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (M (σ i) i + t * B (σ i) i) := by
      ext t
      simp [g, Matrix.det_apply']
    rw [hg_eq]
    have h1 := HasDerivAt.sum fun σ (_ : σ ∈ Finset.univ) ↦
      (hprod σ).const_mul (Equiv.Perm.sign σ : ℝ)
    convert h1 using 1
    ext t
    simp
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin n, (∏ i ∈ Finset.univ.erase j, M (σ i) i) * B (σ j) j) =
      dotProduct v (M.adjugate *ᵥ u) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin n,
        (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ((∏ i ∈ Finset.univ.erase j, M (σ i) i) * B (σ j) j)) =
        (M.updateCol j (fun i ↦ B i j)).det := by
      intro j
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Matrix.updateCol_self]
      have herase : ∀ i ∈ Finset.univ.erase j,
          M.updateCol j (fun r ↦ B r j) (σ i) i = M (σ i) i := fun i hi ↦
        Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)
      rw [Finset.prod_congr rfl herase, mul_comm]
    simp_rw [hcol]
    rw [Matrix.sum_det_updateCol_eq_trace_adjugate_mul]
    exact trace_adjugate_mul_vecMulVec M u v
  have hdiff : (M + B).det - M.det = dotProduct v (M.adjugate *ᵥ u) := by
    rw [HasDerivAt.unique hderiv1 hderiv2, hsum_eq]
  linarith

private lemma det_eq_zero_of_rank_lt {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hr : C.rank < n) :
    C.det = 0 := by
  by_contra hdet
  have hrange : LinearMap.range C.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨C⁻¹ *ᵥ y, ?_⟩
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C (IsUnit.mk0 _ hdet)]
  have hrank : C.rank = n := by
    rw [Matrix.rank, hrange, finrank_top, Module.finrank_fin_fun]
  omega

private lemma exists_mulVec_eq_zero_of_rank_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hr : M.rank < n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ M *ᵥ v = 0 := by
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
    change M.rank + _ = n at hnull
    omega
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨v, hv0, LinearMap.mem_ker.mp hv_mem⟩

private lemma eq_smul_of_mulVec_eq_zero_of_rank_add_one {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hr : C.rank + 1 = n)
    {k : Fin n → ℝ} (hk0 : k ≠ 0) (hk : C *ᵥ k = 0)
    {x : Fin n → ℝ} (hx : C *ᵥ x = 0) :
    ∃ c : ℝ, x = c • k := by
  have hnull := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  have hker_dim : Module.finrank ℝ (LinearMap.ker C.mulVecLin) = 1 := by
    change C.rank + _ = n at hnull
    omega
  have hle : Submodule.span ℝ ({k} : Set (Fin n → ℝ)) ≤ LinearMap.ker C.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hk)
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ ({k} : Set (Fin n → ℝ))) = 1 :=
    finrank_span_singleton hk0
  have heq : Submodule.span ℝ ({k} : Set (Fin n → ℝ)) = LinearMap.ker C.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (hspan_dim.trans hker_dim.symm)
  have hx_span : x ∈ Submodule.span ℝ ({k} : Set (Fin n → ℝ)) := by
    rw [heq]
    exact LinearMap.mem_ker.mpr hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
  exact ⟨c, rfl⟩

private lemma exists_inj_cols_of_le_rank {r c k : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (hk : k ≤ A.rank) :
    ∃ colIdx : Fin k → Fin c,
      Function.Injective colIdx ∧ LinearIndependent ℝ (fun i ↦ A.col (colIdx i)) := by
  rw [Matrix.rank_eq_finrank_span_cols] at hk
  obtain ⟨v, hv_li, hv_mem⟩ :=
    (Submodule.le_finrank_span_iff_exists_linearIndependent).mp hk
  choose colIdx hcolIdx using hv_mem
  have hli : LinearIndependent ℝ (fun i ↦ A.col (colIdx i)) := by
    convert hv_li using 1
    ext i
    exact congrFun (hcolIdx i) _
  exact ⟨colIdx, Function.Injective.of_comp (f := A.col) hli.injective, hli⟩

private lemma submatrix_det_ne_zero_of_linearIndependent_cols {k c : ℕ}
    (A : Matrix (Fin k) (Fin c) ℝ) (colIdx : Fin k → Fin c)
    (hli : LinearIndependent ℝ (fun i ↦ A.col (colIdx i))) :
    (A.submatrix id colIdx).det ≠ 0 := by
  cases k with
  | zero => simp
  | succ k' =>
    let M : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ := A.submatrix id colIdx
    have hli_M : LinearIndependent ℝ M.col := hli
    have hspan : Submodule.span ℝ (Set.range M.col) = ⊤ :=
      hli_M.span_eq_top_of_card_eq_finrank (by simp)
    have hrank : M.rank = k' + 1 := by
      rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]
    have hrange : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrank.trans (Module.finrank_fin_fun ℝ).symm)
    have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp hrange
    have hbij : Function.Bijective M.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    by_contra hdet
    let e := LinearEquiv.ofBijective M.mulVecLin hbij
    let N : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hN : ∀ v : Fin (k' + 1) → ℝ, N *ᵥ v = e.symm v := fun v ↦ by simp [N]
    have hNM : N * M = 1 := by
      ext i j
      have h1 : N *ᵥ (M *ᵥ Pi.single j 1) = Pi.single j 1 := by
        rw [hN]
        exact e.symm_apply_apply (Pi.single j 1)
      have h2 := congrFun h1 i
      change (N *ᵥ M.col j) i = (1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ) i j
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
    have hdet1 : (N * M).det = 1 := by rw [hNM, Matrix.det_one]
    rw [Matrix.det_mul, hdet, mul_zero] at hdet1
    exact zero_ne_one hdet1

private lemma exists_succAbove_equiv {m : ℕ} (f : Fin m → Fin (m + 1))
    (hf : Function.Injective f) :
    ∃ (x₀ : Fin (m + 1)) (e : Equiv.Perm (Fin m)), f = x₀.succAbove ∘ e := by
  let S : Finset (Fin (m + 1)) := Finset.univ.image f
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hcompl_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS_card]
    omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcompl_card
  have hmem_iff : ∀ y : Fin (m + 1), y ∈ Set.range f ↔ y ≠ x₀ := by
    intro y
    have hy : y ∈ Finset.univ \ S ↔ y = x₀ := by rw [hx₀, Finset.mem_singleton]
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and] at hy
    tauto
  have hmap : ∀ i : Fin m, ∃ j : Fin m, x₀.succAbove j = f i := by
    intro i
    have hne : f i ≠ x₀ := (hmem_iff (f i)).mp ⟨i, rfl⟩
    rw [← Set.mem_range, Fin.range_succAbove]
    exact hne
  choose g hg using hmap
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h
    apply hf
    rw [← hg i₁, ← hg i₂, h]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  refine ⟨x₀, Equiv.ofBijective g hg_bij, ?_⟩
  funext i
  exact (hg i).symm

private lemma exists_submatrix_succAbove_det_ne_zero {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hr : C.rank = m) :
    ∃ r₀ c₀ : Fin (m + 1), (C.submatrix r₀.succAbove c₀.succAbove).det ≠ 0 := by
  obtain ⟨colIdx, hcol_inj, hcol_li⟩ := exists_inj_cols_of_le_rank C (by omega : m ≤ C.rank)
  let C₁ : Matrix (Fin (m + 1)) (Fin m) ℝ := C.submatrix id colIdx
  have hC₁_rank : C₁.rank = m := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hli : LinearIndependent ℝ C₁.col := hcol_li
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hC₁T_rank : C₁ᵀ.rank = m := by
    rw [Matrix.rank_transpose, hC₁_rank]
  obtain ⟨rowIdx, hrow_inj, hrow_li⟩ :=
    exists_inj_cols_of_le_rank C₁ᵀ (by omega : m ≤ C₁ᵀ.rank)
  have hsub_det : (C₁ᵀ.submatrix id rowIdx).det ≠ 0 :=
    submatrix_det_ne_zero_of_linearIndependent_cols C₁ᵀ rowIdx hrow_li
  have hsub_det' : (C.submatrix rowIdx colIdx).det ≠ 0 := by
    have hT : (C₁ᵀ.submatrix id rowIdx)ᵀ = C.submatrix rowIdx colIdx := by
      ext i j
      rfl
    rw [← hT, Matrix.det_transpose]
    exact hsub_det
  obtain ⟨r₀, er, hrow_eq⟩ := exists_succAbove_equiv rowIdx hrow_inj
  obtain ⟨c₀, ec, hcol_eq⟩ := exists_succAbove_equiv colIdx hcol_inj
  refine ⟨r₀, c₀, fun hzero ↦ hsub_det' ?_⟩
  have hsub_eq : C.submatrix rowIdx colIdx =
      ((C.submatrix r₀.succAbove c₀.succAbove).submatrix er id).submatrix id ec := by
    ext i j
    simp [hrow_eq, hcol_eq]
  rw [hsub_eq, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Matrix.det_permute, hzero]
  simp

private lemma adjugate_ne_zero_of_rank_add_one {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hr : C.rank + 1 = n) :
    C.adjugate ≠ 0 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨r₀, c₀, hsub⟩ := exists_submatrix_succAbove_det_ne_zero C (by omega)
    intro hadj
    have hEntry : C.adjugate c₀ r₀ = 0 := by simp [hadj]
    rw [Matrix.adjugate_apply, Matrix.det_succ_row _ r₀] at hEntry
    have hsum :
        (∑ j : Fin (m + 1), (-1 : ℝ) ^ ((r₀ : ℕ) + (j : ℕ)) *
          (C.updateRow r₀ (Pi.single c₀ 1)) r₀ j *
          ((C.updateRow r₀ (Pi.single c₀ 1)).submatrix r₀.succAbove j.succAbove).det) =
        (-1 : ℝ) ^ ((r₀ : ℕ) + (c₀ : ℕ)) * (C.submatrix r₀.succAbove c₀.succAbove).det := by
      rw [Finset.sum_eq_single c₀]
      · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
        congr 2
        ext i j
        simp
      · intro j _ hjc
        simp [Matrix.updateRow_self, Pi.single_eq_of_ne hjc]
      · intro hmem
        exact absurd (Finset.mem_univ c₀) hmem
    rw [hsum] at hEntry
    have hsign : ((-1 : ℝ) ^ ((r₀ : ℕ) + (c₀ : ℕ))) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero hsign hsub hEntry

/-- Rank-one perturbation determinant formula for a rank `n - 1` matrix (`arXiv:2606.10806v1`,
Section 3.2.2): if `C ∈ ℝ^{n × n}` has `rank C = n - 1`, `C k̂ = 0` (`k̂ ≠ 0`), and `Cᵀ v₀ = 0`
(`v₀ ≠ 0`), then `adj(C) = γ k̂ v₀ᵀ` for some `γ ≠ 0` and
`det (C + u vᵀ) = vᵀ adj(C) u = γ (vᵀ k̂) (v₀ᵀ u)`. -/
theorem det_add_mulVec_mul_row_of_rank_sub_one {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hr : C.rank + 1 = n)
    {kHat : Fin n → ℝ} (hkHat0 : kHat ≠ 0) (hkHat : C *ᵥ kHat = 0)
    {v₀ : Fin n → ℝ} (hv₀0 : v₀ ≠ 0) (hv₀ : Cᵀ *ᵥ v₀ = 0) :
    ∃ γ : ℝ, γ ≠ 0 ∧
      C.adjugate = γ • (Matrix.replicateCol (Fin 1) kHat * Matrix.replicateRow (Fin 1) v₀) ∧
      ∀ u v : Fin n → ℝ,
        (C + Matrix.vecMulVec u v).det = dotProduct v (C.adjugate *ᵥ u) ∧
        (C + Matrix.vecMulVec u v).det = γ * dotProduct v kHat * dotProduct v₀ u := by
  have hdetC : C.det = 0 := det_eq_zero_of_rank_lt C (by omega)
  have hC_adj : C * C.adjugate = 0 := by
    rw [Matrix.mul_adjugate, hdetC, zero_smul]
  have hadj_C : C.adjugate * C = 0 := by
    rw [Matrix.adjugate_mul, hdetC, zero_smul]
  have hcol_ker : ∀ j : Fin n, ∃ α : ℝ, C.adjugate.col j = α • kHat := by
    intro j
    refine eq_smul_of_mulVec_eq_zero_of_rank_add_one C hr hkHat0 hkHat ?_
    ext i
    have h0 : (C * C.adjugate) i j = 0 := by simp [hC_adj]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h0
  choose α hα using hcol_ker
  have hrT : Cᵀ.rank + 1 = n := by
    rw [Matrix.rank_transpose]
    exact hr
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hkHat0
  have hrow_ker : ∃ c₀ : ℝ, C.adjugate.row i₀ = c₀ • v₀ := by
    refine eq_smul_of_mulVec_eq_zero_of_rank_add_one Cᵀ hrT hv₀0 hv₀ ?_
    ext j
    have h0 : (C.adjugate * C) i₀ j = 0 := by simp [hadj_C]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h0
  obtain ⟨c₀, hc₀⟩ := hrow_ker
  let γ : ℝ := c₀ / kHat i₀
  have hadj_eq : C.adjugate = γ • Matrix.vecMulVec kHat v₀ := by
    ext i j
    have hcol_ij : C.adjugate i j = α j * kHat i := by
      have := congrFun (hα j) i
      simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this
    have hrow_j : α j * kHat i₀ = c₀ * v₀ j := by
      have h1 := congrFun hc₀ j
      have h2 : C.adjugate i₀ j = α j * kHat i₀ := by
        have := congrFun (hα j) i₀
        simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this
      simpa [Matrix.row_apply, Pi.smul_apply, smul_eq_mul, h2] using h1
    have hα_j : α j = γ * v₀ j := by
      dsimp [γ]
      rw [div_mul_eq_mul_div, eq_div_iff hi₀]
      linarith
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hcol_ij, hα_j]
    ring
  have hadj_ne : C.adjugate ≠ 0 := adjugate_ne_zero_of_rank_add_one C hr
  have hγ : γ ≠ 0 := by
    intro h0
    apply hadj_ne
    rw [hadj_eq, h0, zero_smul]
  have hrep : Matrix.replicateCol (Fin 1) kHat * Matrix.replicateRow (Fin 1) v₀ =
      Matrix.vecMulVec kHat v₀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine ⟨γ, hγ, ?_, fun u v ↦ ?_⟩
  · rw [hadj_eq, hrep]
  · have h1 := det_add_vecMulVec_eq_add_dotProduct_adjugate C u v
    rw [hdetC, zero_add] at h1
    refine ⟨h1, ?_⟩
    rw [h1, hadj_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    calc (∑ i : Fin n, v i * ∑ j : Fin n, γ * (kHat i * v₀ j) * u j)
        = ∑ i : Fin n, ∑ j : Fin n, γ * (v i * kHat i) * (v₀ j * u j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ i : Fin n, γ * (v i * kHat i) * ∑ j : Fin n, v₀ j * u j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = γ * (∑ i : Fin n, v i * kHat i) * ∑ j : Fin n, v₀ j * u j := by
          rw [← Finset.sum_mul]
          refine congrArg (· * ∑ j : Fin n, v₀ j * u j) ?_
          rw [Finset.mul_sum]

/-! ### Normalized network and monotonicity along the kernel direction -/

private noncomputable def sigmoidDeriv (z : ℝ) : ℝ :=
  Real.sigmoid z * (1 - Real.sigmoid z)

private lemma sigmoidDeriv_pos (z : ℝ) : 0 < sigmoidDeriv z :=
  mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z))

private lemma sigmoidDeriv_log_div_one_sub {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    sigmoidDeriv (Real.log (s / (1 - s))) = s * (1 - s) := by
  simp only [sigmoidDeriv, Real.sigmoid_log_div_one_sub hs.1 hs.2]

private lemma hasDerivAt_log_div_one_sub {u0 k0 t : ℝ}
    (ht : u0 + t * k0 ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((u0 + s * k0) / (1 - (u0 + s * k0))))
      (k0 / sigmoidDeriv (Real.log ((u0 + t * k0) / (1 - (u0 + t * k0))))) t := by
  let y : ℝ → ℝ := fun s ↦ u0 + s * k0
  have hy : HasDerivAt y k0 t := by
    have h1 := (hasDerivAt_const t u0).add ((hasDerivAt_id t).mul_const k0)
    rwa [zero_add, one_mul] at h1
  have h1y : HasDerivAt (fun s : ℝ ↦ 1 - y s) (-k0) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hy using 1
    ring
  have h1yt_ne : 1 - y t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have hyt_ne : y t ≠ 0 := ht.1.ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ y s / (1 - y s))
      ((k0 * (1 - y t) - y t * (-k0)) / (1 - y t) ^ 2) t :=
    hy.div h1y h1yt_ne
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (y s / (1 - y s)))
      (((k0 * (1 - y t) - y t * (-k0)) / (1 - y t) ^ 2) / (y t / (1 - y t))) t :=
    hdiv.log (div_ne_zero hyt_ne h1yt_ne)
  rw [sigmoidDeriv_log_div_one_sub ht]
  convert hlog using 1
  dsimp [y]
  field_simp
  ring

private noncomputable def normalizedNet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (w a : Fin n → ℝ) (β : ℝ) (b₂ : Fin n → ℝ) : AffineRidgeSigmoidNet n (n + 1) where
  inputWeights := Matrix.of (Fin.lastCases a (fun i ↦ Pi.single i 1))
  outputWeights := Matrix.of (fun i ↦ Fin.lastCases (w i) (fun j ↦ C i j))
  hiddenBias := Fin.lastCases β (fun _ ↦ 0)
  outputBias := b₂

private lemma normalizedNet_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (w a : Fin n → ℝ) (β : ℝ) (b₂ x : Fin n → ℝ) :
    normalizedNet C w a β b₂ x =
      C *ᵥ vecSigmoid x + Real.sigmoid (dotProduct a x + β) • w + b₂ := by
  ext i
  simp only [AffineRidgeSigmoidNet.eval_apply, normalizedNet, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.lastCases_last,
    Fin.lastCases_castSucc, Matrix.of_apply, vecSigmoid_apply, smul_eq_mul, Pi.single_apply,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
  ring

private lemma normalizedNet_preact {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (w a : Fin n → ℝ) (β : ℝ) (b₂ x : Fin n → ℝ) :
    (normalizedNet C w a β b₂).inputWeights *ᵥ x + (normalizedNet C w a β b₂).hiddenBias =
      Fin.lastCases (dotProduct a x + β) x := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
    simp [normalizedNet, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma jacobianMatrix_normalizedNet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (w a : Fin n → ℝ) (β : ℝ) (b₂ x : Fin n → ℝ) :
    jacobianMatrix (normalizedNet C w a β b₂) x =
      C * Matrix.diagonal (fun i ↦ sigmoidDeriv (x i)) +
        sigmoidDeriv (dotProduct a x + β) • Matrix.vecMulVec w a := by
  rw [AffineRidgeSigmoidNet.jacobianMatrix_eval]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, AffineRidgeSigmoidNet.sigmoidDerivDiag_apply,
    normalizedNet_preact]
  simp [normalizedNet, sigmoidDeriv, Matrix.vecMulVec_apply, Pi.single_apply,
    (Fin.castSucc_ne_last j).symm, mul_ite]
  ring

private noncomputable def kernelProfile {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (u kHat : Fin n → ℝ) (kLast : ℝ) (t : ℝ) : ℝ :=
  Real.sigmoid (dotProduct a (vecLogit (u + t • kHat)) + β) -
    Real.sigmoid (dotProduct a (vecLogit u) + β) - t * kLast

private noncomputable def kernelProfileDeriv {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (u kHat : Fin n → ℝ) (kLast : ℝ) (t : ℝ) : ℝ :=
  let xt := vecLogit (u + t • kHat)
  sigmoidDeriv (dotProduct a xt + β) *
    (∑ i : Fin n, a i * (kHat i / sigmoidDeriv (xt i))) - kLast

private lemma hasDerivAt_kernelProfile {n : ℕ} (a : Fin n → ℝ) (β : ℝ)
    (u kHat : Fin n → ℝ) (kLast : ℝ) (t : ℝ)
    (ht : ∀ i : Fin n, (u + t • kHat) i ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (kernelProfile a β u kHat kLast)
      (kernelProfileDeriv a β u kHat kLast t) t := by
  have hcoord : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ ↦ vecLogit (u + s • kHat) i)
        (kHat i / sigmoidDeriv (vecLogit (u + t • kHat) i)) t := by
    intro i
    have hti : u i + t * kHat i ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht i
    simpa [vecLogit_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hasDerivAt_log_div_one_sub hti
  have hdot : HasDerivAt (fun s : ℝ ↦ dotProduct a (vecLogit (u + s • kHat)) + β)
      (∑ i : Fin n, a i * (kHat i / sigmoidDeriv (vecLogit (u + t • kHat) i))) t := by
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hcoord i).const_mul (a i)
    have hadd := hsum.add_const β
    convert hadd using 1
    ext s
    simp [dotProduct]
  have hsig : HasDerivAt (fun s : ℝ ↦ Real.sigmoid (dotProduct a (vecLogit (u + s • kHat)) + β))
      (sigmoidDeriv (dotProduct a (vecLogit (u + t • kHat)) + β) *
        (∑ i : Fin n, a i * (kHat i / sigmoidDeriv (vecLogit (u + t • kHat) i)))) t := by
    have hcomp :=
      HasDerivAt.scomp t (Real.hasDerivAt_sigmoid (dotProduct a (vecLogit (u + t • kHat)) + β)) hdot
    simpa [Function.comp_def, sigmoidDeriv, smul_eq_mul, mul_comm] using hcomp
  have hlin : HasDerivAt (fun s : ℝ ↦
      Real.sigmoid (dotProduct a (vecLogit u) + β) + s * kLast) kLast t := by
    have h1 := (hasDerivAt_const t (Real.sigmoid (dotProduct a (vecLogit u) + β))).add
      ((hasDerivAt_id t).mul_const kLast)
    rwa [zero_add, one_mul] at h1
  have hsub := hsig.sub hlin
  convert hsub using 1
  · ext s
    simp [kernelProfile, sub_sub]
  · dsimp only [kernelProfileDeriv]

private lemma normalizedNet_injective_of_det_jacobian_ne_zero {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (w a : Fin (m + 1) → ℝ) (β : ℝ) (b₂ : Fin (m + 1) → ℝ)
    (hdet : ∀ x : Fin (m + 1) → ℝ, (jacobianMatrix (normalizedNet C w a β b₂) x).det ≠ 0) :
    Function.Injective (normalizedNet C w a β b₂) := by
  by_contra hinj
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨p, q, hpq_eq, hpq_ne⟩ := hinj
  let u : Fin (m + 1) → ℝ := vecSigmoid p
  let v : Fin (m + 1) → ℝ := vecSigmoid q
  let kHat : Fin (m + 1) → ℝ := v - u
  let kLast : ℝ :=
    Real.sigmoid (dotProduct a q + β) - Real.sigmoid (dotProduct a p + β)
  have hkHat_ne : kHat ≠ 0 := by
    intro h0
    apply hpq_ne
    apply vecSigmoid_injective
    exact (sub_eq_zero.mp h0).symm
  have hker_eq : C *ᵥ kHat + kLast • w = 0 := by
    have hp := normalizedNet_apply C w a β b₂ p
    have hq := normalizedNet_apply C w a β b₂ q
    rw [hp, hq] at hpq_eq
    have hcancel := add_right_cancel hpq_eq
    ext i
    have hi := congrFun hcancel i
    simp only [kHat, kLast, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  let f : ℝ → ℝ := kernelProfile a β u kHat kLast
  let f' : ℝ → ℝ := kernelProfileDeriv a β u kHat kLast
  have hf0 : f 0 = 0 := by
    simp [f, kernelProfile]
  have hf1 : f 1 = 0 := by
    have huv : u + (1 : ℝ) • kHat = v := by
      ext i
      simp [kHat]
    rw [show f 1 = kernelProfile a β u kHat kLast 1 from rfl, kernelProfile, huv]
    simp [u, v, kLast, vecLogit_vecSigmoid]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (m + 1),
      (u + t • kHat) i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t ht i
    have hui := vecSigmoid_mem_Ioo p i
    have hvi := vecSigmoid_mem_Ioo q i
    have hcomb : (u + t • kHat) i = (1 - t) * u i + t * v i := by
      simp only [u, v, kHat, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcomb]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [u] using hui
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [v] using hvi
      · refine ⟨?_, ?_⟩
        · nlinarith [hui.1, hvi.1]
        · nlinarith [hui.2, hvi.2]
  have hderiv_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦
    hasDerivAt_kernelProfile a β u kHat kLast t (hseg t ht)
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun t ht ↦
    (hderiv_Icc t ht).continuousAt.continuousWithinAt
  have hf'_ne : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f' t ≠ 0 := by
    intro t ht
    let xt : Fin (m + 1) → ℝ := vecLogit (u + t • kHat)
    let d : Fin (m + 1) → ℝ := fun i ↦ sigmoidDeriv (xt i)
    let sLast : ℝ := sigmoidDeriv (dotProduct a xt + β)
    let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal d
    have hd_pos : ∀ i : Fin (m + 1), 0 < d i := fun i ↦ sigmoidDeriv_pos (xt i)
    have hd_ne : ∀ i : Fin (m + 1), d i ≠ 0 := fun i ↦ (hd_pos i).ne'
    have hS_det : S.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i
    have hjac_det : (C * S + sLast • Matrix.vecMulVec w a).det ≠ 0 := by
      rw [← jacobianMatrix_normalizedNet C w a β b₂ xt]
      exact hdet xt
    by_cases hkLast : kLast = 0
    · have hC_kHat : C *ᵥ kHat = 0 := by
        simpa [hkLast] using hker_eq
      have hC_rank_lt : C.rank < m + 1 := by
        by_contra hge
        have hfull : C.rank = m + 1 := le_antisymm (by
          have := Submodule.finrank_le (LinearMap.range C.mulVecLin)
          simpa [Matrix.rank, Module.finrank_fin_fun] using this) (by omega)
        have hnull := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
        rw [Module.finrank_fin_fun] at hnull
        have hker0 : LinearMap.ker C.mulVecLin = ⊥ := by
          rw [← Submodule.finrank_eq_zero]
          change C.rank + _ = m + 1 at hnull
          omega
        apply hkHat_ne
        rw [← Submodule.mem_bot (R := ℝ), ← hker0, LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact hC_kHat
      have hA_surj : Function.Surjective (normalizedNet C w a β b₂).outputWeights.mulVecLin := by
        have h0 := hdet 0
        rw [AffineRidgeSigmoidNet.jacobianMatrix_eval] at h0
        intro y
        let M0 := (normalizedNet C w a β b₂).outputWeights *
          (normalizedNet C w a β b₂).sigmoidDerivDiag 0 *
          (normalizedNet C w a β b₂).inputWeights
        have hM0_det : M0.det ≠ 0 := h0
        refine ⟨((normalizedNet C w a β b₂).sigmoidDerivDiag 0 *
          (normalizedNet C w a β b₂).inputWeights) *ᵥ (M0⁻¹ *ᵥ y), ?_⟩
        have hmul : (normalizedNet C w a β b₂).outputWeights *ᵥ
            (((normalizedNet C w a β b₂).sigmoidDerivDiag 0 *
              (normalizedNet C w a β b₂).inputWeights) *ᵥ (M0⁻¹ *ᵥ y)) =
            M0 *ᵥ (M0⁻¹ *ᵥ y) := by
          simp [M0, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        rw [Matrix.mulVecLin_apply, hmul, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv M0 (IsUnit.mk0 _ hM0_det), Matrix.one_mulVec]
      have hA_range_le :
          LinearMap.range (normalizedNet C w a β b₂).outputWeights.mulVecLin ≤
            LinearMap.range C.mulVecLin ⊔ Submodule.span ℝ ({w} : Set (Fin (m + 1) → ℝ)) := by
        rintro _ ⟨z, rfl⟩
        have hdecomp : (normalizedNet C w a β b₂).outputWeights *ᵥ z =
            C *ᵥ (fun i ↦ z (Fin.castSucc i)) + z (Fin.last (m + 1)) • w := by
          ext i
          simp [normalizedNet, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
        rw [Matrix.mulVecLin_apply, hdecomp]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
          (Submodule.mem_span_singleton.mpr ⟨z (Fin.last (m + 1)), rfl⟩)
      have hrank_ge : m + 1 ≤ C.rank + 1 := by
        have h1 : Module.finrank ℝ (LinearMap.range
            (normalizedNet C w a β b₂).outputWeights.mulVecLin) = m + 1 := by
          rw [LinearMap.range_eq_top.mpr hA_surj, finrank_top, Module.finrank_fin_fun]
        have h2 := Submodule.finrank_mono hA_range_le
        have h3 := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range C.mulVecLin) (Submodule.span ℝ ({w} : Set (Fin (m + 1) → ℝ)))
        have h4 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set (Fin (m + 1) → ℝ))) ≤ 1 := by
          by_cases hw0 : w = 0
          · subst hw0
            rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
            exact zero_le_one
          · exact (finrank_span_singleton hw0).le
        have hC_rank_eq : Module.finrank ℝ (LinearMap.range C.mulVecLin) = C.rank := rfl
        omega
      have hC_rank : C.rank + 1 = m + 1 := by omega
      have hCT_rank : Cᵀ.rank < m + 1 := by
        rw [Matrix.rank_transpose]
        exact hC_rank_lt
      obtain ⟨v₀, hv₀0, hv₀⟩ := exists_mulVec_eq_zero_of_rank_lt Cᵀ hCT_rank
      obtain ⟨γ, hγ, _, hrank1⟩ :=
        det_add_mulVec_mul_row_of_rank_sub_one C hC_rank hkHat_ne hC_kHat hv₀0 hv₀
      let vPert : Fin (m + 1) → ℝ := fun j ↦ sLast * (a j / d j)
      have hfactor : C * S + sLast • Matrix.vecMulVec w a =
          (C + Matrix.vecMulVec w vPert) * S := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, vPert, S, smul_eq_mul]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          have hdj : d j ≠ 0 := hd_ne j
          field_simp
        · intro k _ hkj
          simp [hkj]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
        · intro k _ hkj
          simp [hkj]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      rw [hfactor, Matrix.det_mul, (hrank1 w vPert).2] at hjac_det
      have hdot_eq : dotProduct vPert kHat = f' t := by
        simp only [f', kernelProfileDeriv, xt, d, sLast, vPert, dotProduct, hkLast, sub_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hdot_eq] at hjac_det
      intro hf'0
      simp [hf'0] at hjac_det
    · let kHat₁ : Fin (m + 1) → ℝ := (-kLast⁻¹) • kHat
      have hw_eq : w = C *ᵥ kHat₁ := by
        have h1 : (-kLast⁻¹) • (C *ᵥ kHat + kLast • w) = 0 := by rw [hker_eq, smul_zero]
        rw [smul_add, smul_smul, ← Matrix.mulVec_smul] at h1
        have hcoeff : -kLast⁻¹ * kLast = -1 := by
          rw [neg_mul, inv_mul_cancel₀ hkLast]
        rw [hcoeff, neg_one_smul] at h1
        exact (add_neg_eq_zero.mp h1).symm
      let uPert : Fin (m + 1) → ℝ := fun i ↦ kHat₁ i / d i
      have hfactor : C * S + sLast • Matrix.vecMulVec w a =
          C * (S * (1 + Matrix.vecMulVec uPert (sLast • a))) := by
        rw [hw_eq]
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Matrix.one_apply, Pi.smul_apply, uPert, S, smul_eq_mul]
        have hR : ∀ l : Fin (m + 1),
            (∑ r : Fin (m + 1), (if l = r then d l else 0) *
              ((if r = j then (1 : ℝ) else 0) + (kHat₁ r / d r) * (sLast * a j))) =
            (if l = j then d l else 0) + sLast * kHat₁ l * a j := by
          intro l
          rw [Finset.sum_eq_single l]
          · simp only [↓reduceIte]
            have hdl : d l ≠ 0 := hd_ne l
            by_cases hlj : l = j
            · subst hlj
              simp only [↓reduceIte]
              field_simp
            · simp only [hlj, ↓reduceIte, zero_add]
              field_simp
          · intro r _ hrl
            simp [hrl.symm]
          · intro hmem
            exact absurd (Finset.mem_univ l) hmem
        have hsum_R :
            (∑ l : Fin (m + 1), C i l *
              ∑ r : Fin (m + 1), (if l = r then d l else 0) *
                ((if r = j then (1 : ℝ) else 0) + (kHat₁ r / d r) * (sLast * a j))) =
            ∑ l : Fin (m + 1), C i l * ((if l = j then d l else 0) + sLast * kHat₁ l * a j) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [hR l]
        rw [hsum_R]
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [hfactor, Matrix.det_mul, Matrix.det_mul,
        det_add_vecMulVec_eq_add_dotProduct_adjugate, Matrix.det_one, Matrix.adjugate_one,
        Matrix.one_mulVec] at hjac_det
      have hlin_eq : 1 + dotProduct (sLast • a) uPert = (-kLast⁻¹) * f' t := by
        simp only [f', kernelProfileDeriv, xt, d, sLast, uPert, kHat₁, dotProduct,
          Pi.smul_apply, smul_eq_mul]
        have hsum :
            (∑ i : Fin (m + 1), (sLast * a i) * ((-kLast⁻¹ * kHat i) / sigmoidDeriv (xt i))) =
            (-kLast⁻¹) * (sLast * ∑ i : Fin (m + 1), a i * (kHat i / sigmoidDeriv (xt i))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        simp only [xt, sLast, dotProduct] at hsum
        rw [hsum]
        have hinv : -kLast⁻¹ * kLast = -1 := by
          rw [neg_mul, inv_mul_cancel₀ hkLast]
        linarith
      rw [hlin_eq] at hjac_det
      intro hf'0
      simp [hf'0] at hjac_det
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_hasDerivAt_eq_zero zero_lt_one hcont (hf0.trans hf1.symm)
    fun t ht ↦ hderiv_Icc t ⟨ht.1.le, ht.2.le⟩
  exact hf'_ne c hc_mem hc_zero

/-! ### Main theorem for `N = n + 1` (Section 3.2.2, Theorem 3.2) -/

/-- **Theorem 3.2 (`arXiv:2606.10806v1`, Section 3.2.2, second algebraic proof)**:
Every one-hidden-layer affine-ridge sigmoid network `net : ℝ^n → ℝ^n` of width `N = n + 1`
with everywhere positive Jacobian determinant (`det DF(x) > 0` for all `x ∈ ℝ^n`) is globally
injective, proved via one-dimensional monotonicity of the residual along the output kernel
direction. -/
theorem AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₂ {n : ℕ}
    {net : AffineRidgeSigmoidNet n (n + 1)} (hpos : net.IsPositiveJacobian) :
    Function.Injective net := by
  cases n with
  | zero =>
    intro x y _
    exact Subsingleton.elim x y
  | succ m =>
    let N : ℕ := m + 1
    have hdet0 : (jacobianMatrix net 0).det ≠ 0 := (hpos 0).ne'
    rw [AffineRidgeSigmoidNet.jacobianMatrix_eval] at hdet0
    have hB_inj : Function.Injective net.inputWeights.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hBv : net.inputWeights *ᵥ v = 0 := LinearMap.mem_ker.mp hv
      have hMv : (net.outputWeights * net.sigmoidDerivDiag 0 * net.inputWeights) *ᵥ v = 0 := by
        rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
      by_contra hv0
      let M0 := net.outputWeights * net.sigmoidDerivDiag 0 * net.inputWeights
      have hM0_inv : M0⁻¹ *ᵥ (M0 *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M0 (IsUnit.mk0 _ hdet0),
          Matrix.one_mulVec]
      rw [hMv, Matrix.mulVec_zero] at hM0_inv
      exact hv0 hM0_inv.symm
    have hB_rank : net.inputWeights.rank = N := by
      have hnull := LinearMap.finrank_range_add_finrank_ker net.inputWeights.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hB_inj, finrank_bot, add_zero,
        Module.finrank_fin_fun] at hnull
      exact hnull
    have hBT_rank : net.inputWeightsᵀ.rank = N := by
      rw [Matrix.rank_transpose, hB_rank]
    obtain ⟨rowIdx, hrow_inj, hrow_li⟩ :=
      exists_inj_cols_of_le_rank net.inputWeightsᵀ hBT_rank.symm.le
    obtain ⟨j₀, er, hrow_eq⟩ := exists_succAbove_equiv rowIdx hrow_inj
    let σFun : Fin (N + 1) → Fin (N + 1) := Fin.lastCases j₀ rowIdx
    have hσ_inj : Function.Injective σFun := by
      refine Fin.lastCases ?_ ?_
      · refine Fin.lastCases (fun _ ↦ rfl) (fun i h ↦ ?_)
        simp only [σFun, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have hmem : j₀ ∈ Set.range j₀.succAbove := ⟨er i, ((congrFun hrow_eq i).symm).trans h.symm⟩
        rw [Fin.range_succAbove] at hmem
        exact absurd rfl hmem
      · intro i₁
        refine Fin.lastCases (fun h ↦ ?_) (fun i₂ h ↦ ?_)
        · simp only [σFun, Fin.lastCases_last, Fin.lastCases_castSucc] at h
          have hmem : j₀ ∈ Set.range j₀.succAbove := ⟨er i₁, ((congrFun hrow_eq i₁).symm).trans h⟩
          rw [Fin.range_succAbove] at hmem
          exact absurd rfl hmem
        · simp only [σFun, Fin.lastCases_castSucc] at h
          exact congrArg Fin.castSucc (hrow_inj h)
    let σ : Equiv.Perm (Fin (N + 1)) :=
      Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
    let B' : Matrix (Fin (N + 1)) (Fin N) ℝ := net.inputWeights.submatrix σ id
    let A' : Matrix (Fin N) (Fin (N + 1)) ℝ := net.outputWeights.submatrix id σ
    let c' : Fin (N + 1) → ℝ := net.hiddenBias ∘ σ
    let B₀ : Matrix (Fin N) (Fin N) ℝ := B'.submatrix Fin.castSucc id
    have hB₀T_eq : B₀ᵀ = net.inputWeightsᵀ.submatrix id rowIdx := by
      ext i j
      simp [B₀, B', σ, σFun]
    have hB₀_det : B₀.det ≠ 0 := by
      rw [← Matrix.det_transpose, hB₀T_eq]
      exact submatrix_det_ne_zero_of_linearIndependent_cols net.inputWeightsᵀ rowIdx hrow_li
    let c₀ : Fin N → ℝ := fun i ↦ c' (Fin.castSucc i)
    let φ : (Fin N → ℝ) → (Fin N → ℝ) := fun x ↦ B₀⁻¹ *ᵥ (x - c₀)
    let ψ : (Fin N → ℝ) → (Fin N → ℝ) := fun y ↦ B₀ *ᵥ y + c₀
    have hφψ : ∀ y : Fin N → ℝ, φ (ψ y) = y := by
      intro y
      dsimp only [φ, ψ]
      rw [add_sub_cancel_right, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul B₀ (IsUnit.mk0 _ hB₀_det), Matrix.one_mulVec]
    have hψφ : ∀ x : Fin N → ℝ, ψ (φ x) = x := by
      intro x
      dsimp only [φ, ψ]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B₀ (IsUnit.mk0 _ hB₀_det),
        Matrix.one_mulVec, sub_add_cancel]
    let C : Matrix (Fin N) (Fin N) ℝ := A'.submatrix id Fin.castSucc
    let w : Fin N → ℝ := A'.col (Fin.last N)
    let a : Fin N → ℝ := B₀⁻¹ᵀ *ᵥ B'.row (Fin.last N)
    let β : ℝ := c' (Fin.last N) - dotProduct (B'.row (Fin.last N)) (B₀⁻¹ *ᵥ c₀)
    let normNet := normalizedNet C w a β net.outputBias
    have hcomp_eval : ∀ x : Fin N → ℝ, net (φ x) = normNet x := by
      intro x
      rw [normalizedNet_apply]
      ext i
      simp only [AffineRidgeSigmoidNet.eval_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec,
        dotProduct, vecSigmoid_apply, smul_eq_mul]
      rw [← Equiv.sum_comp σ]
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin N,
          net.outputWeights i (σ (Fin.castSucc j)) *
            Real.sigmoid ((∑ k : Fin N, net.inputWeights (σ (Fin.castSucc j)) k * φ x k) +
              net.hiddenBias (σ (Fin.castSucc j))) =
          C i j * Real.sigmoid (x j) := by
        intro j
        have hrow_j : (∑ k : Fin N, net.inputWeights (σ (Fin.castSucc j)) k * φ x k) +
            net.hiddenBias (σ (Fin.castSucc j)) = x j := by
          have h1 : (B₀ *ᵥ φ x + c₀) j = x j := congrFun (hψφ x) j
          simpa [B₀, B', c₀, c', Matrix.mulVec, dotProduct] using h1
        rw [hrow_j]
        rfl
      have hlast :
          net.outputWeights i (σ (Fin.last N)) *
            Real.sigmoid ((∑ k : Fin N, net.inputWeights (σ (Fin.last N)) k * φ x k) +
              net.hiddenBias (σ (Fin.last N))) =
          Real.sigmoid ((∑ j : Fin N, a j * x j) + β) * w i := by
        have harg : (∑ k : Fin N, net.inputWeights (σ (Fin.last N)) k * φ x k) +
            net.hiddenBias (σ (Fin.last N)) = (∑ j : Fin N, a j * x j) + β := by
          have hsub_vec : φ x = B₀⁻¹ *ᵥ x - B₀⁻¹ *ᵥ c₀ := Matrix.mulVec_sub B₀⁻¹ x c₀
          have h1 : (∑ k : Fin N, net.inputWeights (σ (Fin.last N)) k * (B₀⁻¹ *ᵥ x) k) =
              ∑ j : Fin N, a j * x j := by
            simp only [a, B', Matrix.submatrix_apply, id_eq, Matrix.row_apply, Matrix.mulVec,
              dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          simp only [B', c', Matrix.submatrix_apply, id_eq, Function.comp_apply, hsub_vec,
            Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, β, Matrix.row_apply, dotProduct]
          ring
        rw [harg, mul_comm]
        rfl
      have hsum_cast :
          (∑ j : Fin N, net.outputWeights i (σ (Fin.castSucc j)) *
            Real.sigmoid ((∑ k : Fin N, net.inputWeights (σ (Fin.castSucc j)) k * φ x k) +
              net.hiddenBias (σ (Fin.castSucc j)))) =
          ∑ j : Fin N, C i j * Real.sigmoid (x j) :=
        Finset.sum_congr rfl fun j _ ↦ hcast j
      rw [hsum_cast, hlast]
    have hnorm_det : ∀ x : Fin N → ℝ, (jacobianMatrix normNet x).det ≠ 0 := by
      intro x
      have heq_fn : (normNet : (Fin N → ℝ) → (Fin N → ℝ)) =
          (net : (Fin N → ℝ) → (Fin N → ℝ)) ∘ φ := by
        funext y
        exact (hcomp_eval y).symm
      have hφ_eq : φ = fun y : Fin N → ℝ ↦ B₀⁻¹ *ᵥ y + (-(B₀⁻¹ *ᵥ c₀)) := by
        funext y
        dsimp only [φ]
        rw [Matrix.mulVec_sub, sub_eq_add_neg]
      have hφ_diff : DifferentiableAt ℝ φ x := by
        rw [hφ_eq]
        exact (B₀⁻¹.mulVecLin.toContinuousLinearMap.differentiableAt).add_const _
      have hjac_φ : jacobianMatrix φ x = B₀⁻¹ := by
        rw [hφ_eq]
        exact jacobianMatrix_mulVec_add B₀⁻¹ (-(B₀⁻¹ *ᵥ c₀)) x
      rw [heq_fn, jacobianMatrix_comp (net.differentiable_eval (φ x)) hφ_diff, hjac_φ,
        Matrix.det_mul]
      have hB₀inv_det : B₀⁻¹.det ≠ 0 := by
        intro h0
        have h1 : (B₀ * B₀⁻¹).det = 1 := by
          rw [Matrix.mul_nonsing_inv B₀ (IsUnit.mk0 _ hB₀_det), Matrix.det_one]
        rw [Matrix.det_mul, h0, mul_zero] at h1
        exact zero_ne_one h1
      exact mul_ne_zero (hpos (φ x)).ne' hB₀inv_det
    have hnorm_inj : Function.Injective normNet :=
      normalizedNet_injective_of_det_jacobian_ne_zero C w a β net.outputBias hnorm_det
    intro y₁ y₂ hy
    have h1 : normNet (ψ y₁) = normNet (ψ y₂) := by
      rw [← hcomp_eval (ψ y₁), ← hcomp_eval (ψ y₂), hφψ, hφψ, hy]
    have h2 : ψ y₁ = ψ y₂ := hnorm_inj h1
    rw [← hφψ y₁, ← hφψ y₂, h2]

end Papers.arxiv_2606_10806
