module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Bipartite

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Unitary Building Blocks on Finite-Dimensional Hilbert Spaces

This module provides reusable unitary linear isometry equivalences (`≃ₗᵢ[ℂ]`) on
`EuclideanSpace ℂ ι` used across the quantum algorithms and lower bounds of `arXiv:2608.00741`:

- `prodState_add_right`, `prodState_smul_right`, `prodState_sum_left`, `prodState_sum_right`,
  `ofLp_sum`, `ofLp_smul`: bilinearity and coordinate helpers for `Cslib.Quantum.prodState` and
  `EuclideanSpace ℂ ι`.
- `reindexUnitary`, `ctrlUnitary`, `tensorUnitary`: register permutation, controlled, and tensor
  product unitaries.
- `householderRefl`, `swapOrId`, `exists_unitary_map_unit`, `planarRotation`: Householder
  reflections, unit-vector swaps, state-preparation existence, and planar 2D rotations with
  explicit operator-norm displacement bound `‖R φ - φ‖ ≤ ‖u - v‖ * ‖φ‖`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum

/-! ### Bilinearity Helpers for `prodState` -/

/-- Right additivity of `Cslib.Quantum.prodState`. -/
theorem prodState_add_right {ι κ : Type*} (ψ : EuclideanSpace ℂ ι)
    (φ φ' : EuclideanSpace ℂ κ) :
    prodState ψ (φ + φ') = prodState ψ φ + prodState ψ φ' := by
  ext p
  simp only [prodState_apply, PiLp.add_apply, mul_add]

/-- Right scalar homogeneity of `Cslib.Quantum.prodState`. -/
theorem prodState_smul_right {ι κ : Type*} (c : ℂ) (ψ : EuclideanSpace ℂ ι)
    (φ : EuclideanSpace ℂ κ) :
    prodState ψ (c • φ) = c • prodState ψ φ := by
  ext p
  simp only [prodState_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Left `Finset.sum` linearity of `Cslib.Quantum.prodState`. -/
theorem prodState_sum_left {α ι κ : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ ι)
    (φ : EuclideanSpace ℂ κ) :
    prodState (∑ a ∈ s, f a) φ = ∑ a ∈ s, prodState (f a) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p
    simp [prodState_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, prodState_add_left, ih, Finset.sum_insert ha]

/-- Right `Finset.sum` linearity of `Cslib.Quantum.prodState`. -/
theorem prodState_sum_right {α ι κ : Type*} (s : Finset α) (ψ : EuclideanSpace ℂ ι)
    (f : α → EuclideanSpace ℂ κ) :
    prodState ψ (∑ a ∈ s, f a) = ∑ a ∈ s, prodState ψ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p
    simp [prodState_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, prodState_add_right, ih, Finset.sum_insert ha]

/-- Coordinate evaluation of a finite sum of states in `EuclideanSpace ℂ ι`. -/
theorem ofLp_sum {α ι : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ ι) (i : ι) :
    (∑ a ∈ s, f a).ofLp i = ∑ a ∈ s, (f a).ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Coordinate evaluation of a scalar multiple in `EuclideanSpace ℂ ι`. -/
theorem ofLp_smul {ι : Type*} (c : ℂ) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (c • ψ).ofLp i = c * ψ.ofLp i := rfl

/-! ### Register Reindexing, Controlled, and Tensor-Product Unitaries -/

/-- Reindexing unitary induced by a bijection `e : ι ≃ κ`. -/
noncomputable def reindexUnitary {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toFun ψ := WithLp.toLp 2 (fun k ↦ ψ.ofLp (e.symm k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := WithLp.toLp 2 (fun i ↦ φ.ofLp (e i))
  left_inv ψ := by ext i; simp
  right_inv φ := by ext k; simp
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)

/-- Coordinate formula for `reindexUnitary`. -/
@[simp]
theorem reindexUnitary_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ψ : EuclideanSpace ℂ ι) (k : κ) :
    (reindexUnitary e ψ).ofLp k = ψ.ofLp (e.symm k) := by
  rfl

/-- Action of `reindexUnitary` on a computational basis state `ket i`. -/
theorem reindexUnitary_ket {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (i : ι) :
    reindexUnitary e (ket i) = ket (e i) := by
  ext k
  simp [reindexUnitary_apply, ket_apply, e.symm_apply_eq]

/-- Block-diagonal controlled unitary: applies `V c` on the `ι` register controlled on `c : C`. -/
noncomputable def ctrlUnitary {C ι : Type*} [Fintype C] [Fintype ι]
    (V : C → (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)) :
    EuclideanSpace ℂ (C × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (C × ι) where
  toFun ψ := WithLp.toLp 2 fun p ↦ (V p.1 (condState p.1 ψ)).ofLp p.2
  map_add' ψ φ := by
    ext ⟨c, i⟩
    change (V c (condState c (ψ + φ))).ofLp i =
      (V c (condState c ψ)).ofLp i + (V c (condState c φ)).ofLp i
    rw [map_add, map_add]; rfl
  map_smul' a ψ := by
    ext ⟨c, i⟩
    change (V c (condState c (a • ψ))).ofLp i = a * (V c (condState c ψ)).ofLp i
    rw [map_smul, map_smul]; rfl
  invFun ψ := WithLp.toLp 2 fun p ↦ ((V p.1).symm (condState p.1 ψ)).ofLp p.2
  left_inv ψ := by
    ext ⟨c, i⟩
    have hcond : condState c
        (WithLp.toLp 2 fun p : C × ι ↦ (V p.1 (condState p.1 ψ)).ofLp p.2) =
        V c (condState c ψ) := by
      ext j
      rw [condState_apply]
    change ((V c).symm (condState c _)).ofLp i = ψ.ofLp (c, i)
    rw [hcond, LinearIsometryEquiv.symm_apply_apply, condState_apply]
  right_inv ψ := by
    ext ⟨c, i⟩
    have hcond : condState c
        (WithLp.toLp 2 fun p : C × ι ↦ ((V p.1).symm (condState p.1 ψ)).ofLp p.2) =
        (V c).symm (condState c ψ) := by
      ext j
      rw [condState_apply]
    change (V c (condState c _)).ofLp i = ψ.ofLp (c, i)
    rw [hcond, LinearIsometryEquiv.apply_symm_apply, condState_apply]
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hnorm : ‖V c (condState c ψ)‖ ^ 2 = ‖condState c ψ‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
    simpa [condState_apply] using hnorm

/-- Action of `ctrlUnitary` on a product state `|c⟩ ⊗ φ`. -/
theorem ctrlUnitary_prodState_ket {C ι : Type*} [Fintype C] [Fintype ι] [DecidableEq C]
    (V : C → (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)) (c : C)
    (φ : EuclideanSpace ℂ ι) :
    ctrlUnitary V (prodState (ket c) φ) = prodState (ket c) (V c φ) := by
  ext ⟨c', i⟩
  change (V c' (condState c' (prodState (ket c) φ))).ofLp i =
    (prodState (ket c) (V c φ)).ofLp (c', i)
  rw [condState_prodState, prodState_apply, ket_apply]
  by_cases h : c' = c
  · subst h
    simp
  · simp [h]

/-- Action of `ctrlUnitary` on `condState c`. -/
theorem condState_ctrlUnitary {C ι : Type*} [Fintype C] [Fintype ι]
    (V : C → (EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)) (c : C)
    (ψ : EuclideanSpace ℂ (C × ι)) :
    condState c (ctrlUnitary V ψ) = V c (condState c ψ) := by
  ext i
  rw [condState_apply]
  rfl

/-- Tensor product `U ⊗ V` of two unitaries on `EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def tensorUnitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (V : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  (ctrlUnitary (fun _ : ι ↦ V)).trans
    ((reindexUnitary (Equiv.prodComm ι κ)).trans
      ((ctrlUnitary (fun _ : κ ↦ U)).trans (reindexUnitary (Equiv.prodComm κ ι))))

/-- Action of `tensorUnitary U V` on a product state `ψ ⊗ φ`. -/
theorem tensorUnitary_prodState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (V : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    tensorUnitary U V (prodState ψ φ) = prodState (U ψ) (V φ) := by
  have h1 : ctrlUnitary (fun _ : ι ↦ V) (prodState ψ φ) = prodState ψ (V φ) := by
    ext ⟨i, k⟩
    rw [prodState_apply]
    change (V (condState i (prodState ψ φ))).ofLp k = ψ.ofLp i * (V φ).ofLp k
    rw [condState_prodState, map_smul]; rfl
  have h2 : reindexUnitary (Equiv.prodComm ι κ) (prodState ψ (V φ)) = prodState (V φ) ψ := by
    ext ⟨k, i⟩
    simp [reindexUnitary_apply, prodState_apply, mul_comm]
  have h3 : ctrlUnitary (fun _ : κ ↦ U) (prodState (V φ) ψ) = prodState (V φ) (U ψ) := by
    ext ⟨k, i⟩
    rw [prodState_apply]
    change (U (condState k (prodState (V φ) ψ))).ofLp i = (V φ).ofLp k * (U ψ).ofLp i
    rw [condState_prodState, map_smul]; rfl
  have h4 : reindexUnitary (Equiv.prodComm κ ι) (prodState (V φ) (U ψ)) =
      prodState (U ψ) (V φ) := by
    ext ⟨i, k⟩
    simp [reindexUnitary_apply, prodState_apply, mul_comm]
  simp only [tensorUnitary, LinearIsometryEquiv.trans_apply, h1, h2, h3, h4]

/-! ### Householder Reflections, Swaps, and Planar 2D Rotations -/

private lemma inner_self_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma inner_self_eq_one_of_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : E} (hu : ‖u‖ = 1) : inner ℂ u u = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]; simp

/-- Householder reflection $R_u = I - 2 |u\rangle\langle u|$ across a unit vector `u`. -/
noncomputable def householderRefl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) (hu : ‖u‖ = 1) : E ≃ₗᵢ[ℂ] E where
  toFun v := v - (2 * inner ℂ u v) • u
  map_add' v w := by
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c v := by
    simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring
  invFun v := v - (2 * inner ℂ u v) • u
  left_inv v := by
    have huu : inner ℂ u u = 1 := inner_self_eq_one_of_norm hu
    simp only [inner_sub_right, inner_smul_right, huu, mul_one]
    have h1 : 2 * (inner ℂ u v - 2 * inner ℂ u v) = -(2 * inner ℂ u v) := by ring
    rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv v := by
    have huu : inner ℂ u u = 1 := inner_self_eq_one_of_norm hu
    simp only [inner_sub_right, inner_smul_right, huu, mul_one]
    have h1 : 2 * (inner ℂ u v - 2 * inner ℂ u v) = -(2 * inner ℂ u v) := by ring
    rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' v := by
    have hsq : ‖v - (2 * inner ℂ u v) • u‖ ^ 2 = ‖v‖ ^ 2 := by
      have huu : inner ℂ u u = 1 := inner_self_eq_one_of_norm hu
      rw [← inner_self_re, ← inner_self_re]
      congr 1
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, huu, mul_one]
      have hconj : starRingEnd ℂ (inner ℂ u v) = inner ℂ v u := inner_conj_symm v u
      simp only [map_mul, map_ofNat, hconj]
      ring
    change ‖v - (2 * inner ℂ u v) • u‖ = ‖v‖
    nlinarith [norm_nonneg (v - (2 * inner ℂ u v) • u), norm_nonneg v]

/-- Action of `householderRefl u hu` on any vector `v`. -/
theorem householderRefl_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) (hu : ‖u‖ = 1) (v : E) :
    householderRefl u hu v = v - (2 * inner ℂ u v) • u := by
  rfl

/-- `householderRefl` is self-adjoint (involutive). -/
theorem householderRefl_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) (hu : ‖u‖ = 1) :
    (householderRefl u hu).symm = householderRefl u hu := by
  ext v; rfl

/-- `householderRefl u hu` negates `u`. -/
theorem householderRefl_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) (hu : ‖u‖ = 1) :
    householderRefl u hu u = -u := by
  rw [householderRefl_apply, inner_self_eq_one_of_norm hu, mul_one, two_smul]
  abel

/-- `householderRefl u hu` fixes any vector orthogonal to `u`. -/
theorem householderRefl_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) (hu : ‖u‖ = 1) {v : E} (huv : inner ℂ u v = 0) :
    householderRefl u hu v = v := by
  rw [householderRefl_apply, huv, mul_zero, zero_smul, sub_zero]

/-- Householder swap unitary mapping two unit vectors `u` and `v` with real inner product into
each other (`u ↦ v` and `v ↦ u`), fixing `{u, v}⊥`. If `u = v`, this is the identity. -/
noncomputable def swapOrId {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (_hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (_hreal : (inner ℂ u v).im = 0) : E ≃ₗᵢ[ℂ] E := by
  classical
  exact if h : u = v then
    LinearIsometryEquiv.refl ℂ E
  else
    let w : E := ((‖u - v‖⁻¹ : ℝ) : ℂ) • (u - v)
    have hne : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hw : ‖w‖ = 1 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ hne
    householderRefl w hw

/-- `swapOrId` maps `u` to `v`. -/
theorem swapOrId_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hreal : (inner ℂ u v).im = 0) :
    swapOrId u v hu hv hreal u = v := by
  classical
  unfold swapOrId
  split_ifs with h
  · simpa using h
  · have hne : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have huv_eq : inner ℂ u v = inner ℂ v u := by
      rw [← inner_conj_symm v u]
      exact (Complex.conj_eq_iff_im.mpr hreal).symm
    have hnorm_sq : ((‖u - v‖ ^ 2 : ℝ) : ℂ) = 2 - 2 * inner ℂ u v := by
      have h1 : inner ℂ (u - v) (u - v) = ((‖u - v‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [← h1, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv, huv_eq]
      simp; ring
    have hinner : inner ℂ (u - v) u = ((‖u - v‖ ^ 2 : ℝ) : ℂ) / 2 := by
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu, ← huv_eq, hnorm_sq]
      simp; ring
    rw [householderRefl_apply]
    simp only [inner_smul_left, Complex.conj_ofReal, smul_smul, hinner]
    rw [Complex.ofReal_inv]
    have hcoeff : 2 * ((‖u - v‖ : ℂ)⁻¹ * (↑(‖u - v‖ ^ 2) / 2)) * (‖u - v‖ : ℂ)⁻¹ = 1 := by
      have hc : (‖u - v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      push_cast
      field_simp [hc]
    rw [hcoeff, one_smul, sub_sub_cancel]

/-- `swapOrId` is self-adjoint (involutive). -/
theorem swapOrId_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hreal : (inner ℂ u v).im = 0) :
    (swapOrId u v hu hv hreal).symm = swapOrId u v hu hv hreal := by
  classical
  unfold swapOrId
  split_ifs with h
  · rfl
  · exact householderRefl_symm _ _

/-- `swapOrId` maps `v` to `u`. -/
theorem swapOrId_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hreal : (inner ℂ u v).im = 0) :
    swapOrId u v hu hv hreal v = u := by
  have h1 := swapOrId_left u v hu hv hreal
  have h2 := congrArg (swapOrId u v hu hv hreal).symm h1
  rw [LinearIsometryEquiv.symm_apply_apply, swapOrId_symm] at h2
  exact h2.symm

/-- `swapOrId` fixes any vector orthogonal to both `u` and `v`. -/
theorem swapOrId_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hreal : (inner ℂ u v).im = 0)
    {x : E} (hux : inner ℂ u x = 0) (hvx : inner ℂ v x = 0) :
    swapOrId u v hu hv hreal x = x := by
  classical
  unfold swapOrId
  split_ifs with h
  · rfl
  · apply householderRefl_of_inner_eq_zero
    simp [inner_smul_left, inner_sub_left, hux, hvx]

/-- Global phase unitary `x ↦ α • x` for a unit-modulus scalar `‖α‖ = 1`. -/
noncomputable def phaseUnitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (α : ℂ) (hα : ‖α‖ = 1) : E ≃ₗᵢ[ℂ] E where
  toFun x := α • x
  map_add' x y := smul_add α x y
  map_smul' c x := by simp [smul_smul, mul_comm]
  invFun x := star α • x
  left_inv x := by
    dsimp only
    rw [smul_smul, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]
    simp
  right_inv x := by
    dsimp only
    rw [smul_smul, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]
    simp
  norm_map' x := by
    change ‖α • x‖ = ‖x‖
    rw [norm_smul, hα, one_mul]

/-- Existence of a unitary mapping any unit vector `u` to any unit vector `v`. -/
theorem exists_unitary_map_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U u = v := by
  by_cases h0 : inner ℂ u v = 0
  · refine ⟨swapOrId u v hu hv (by simp [h0]), swapOrId_left u v hu hv _⟩
  · let α : ℂ := inner ℂ u v / (‖inner ℂ u v‖ : ℂ)
    have hα_norm : ‖α‖ = 1 := by
      simp only [α, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h0)
    let v' : E := star α • v
    have hv' : ‖v'‖ = 1 := by
      simp [v', norm_smul, hα_norm, hv]
    have hreal : (inner ℂ u v').im = 0 := by
      have hinner : inner ℂ u v' = (‖inner ℂ u v‖ : ℂ) := by
        simp only [v', inner_smul_right, α, RCLike.star_def, map_div₀, Complex.conj_ofReal]
        have hmul : starRingEnd ℂ (inner ℂ u v) * inner ℂ u v =
            ((‖inner ℂ u v‖ : ℝ) : ℂ) ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        have hne : (‖inner ℂ u v‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        calc (starRingEnd ℂ (inner ℂ u v) / ↑‖inner ℂ u v‖) * inner ℂ u v
            = (starRingEnd ℂ (inner ℂ u v) * inner ℂ u v) / ↑‖inner ℂ u v‖ := by ring
          _ = (↑‖inner ℂ u v‖) ^ 2 / ↑‖inner ℂ u v‖ := by rw [hmul]
          _ = ↑‖inner ℂ u v‖ := by field_simp [hne]
      rw [hinner]; simp
    refine ⟨(swapOrId u v' hu hv' hreal).trans (phaseUnitary α hα_norm), ?_⟩
    rw [LinearIsometryEquiv.trans_apply, swapOrId_left]
    change α • (star α • v) = v
    rw [smul_smul, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]
    simp

/-- Planar 2D rotation unitary mapping a unit vector `u` to a unit vector `v` with real nonnegative
inner product `⟨u, v⟩ ∈ [0, 1]`, with operator norm distance `‖R φ - φ‖ ≤ ‖u - v‖ * ‖φ‖` for all
`φ`. Constructed as the product of two Householder reflections (`householderRefl v ∘ householderRefl
m` where `m = (u + v) / ‖u + v‖`). -/
noncomputable def planarRotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (_hreal : (inner ℂ u v).im = 0) (hnn : 0 ≤ (inner ℂ u v).re) : E ≃ₗᵢ[ℂ] E := by
  classical
  exact if h : u = v then
    LinearIsometryEquiv.refl ℂ E
  else
    let m : E := ((‖u + v‖⁻¹ : ℝ) : ℂ) • (u + v)
    have hadd_sq : ‖u + v‖ ^ 2 = 2 + 2 * (inner ℂ u v).re := by
      have h1 : (inner ℂ (u + v) (u + v)).re = ‖u + v‖ ^ 2 := inner_self_re (u + v)
      have h2 : (inner ℂ (u + v) (u + v)).re = 2 + 2 * (inner ℂ u v).re := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_self_eq_one_of_norm hu, inner_self_eq_one_of_norm hv]
        simp only [Complex.add_re, Complex.one_re, ← inner_conj_symm v u, Complex.conj_re]
        ring
      linarith
    have hm_pos : 0 < ‖u + v‖ := by
      have h2 : 0 < ‖u + v‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (u + v)]
    have hm_norm : ‖m‖ = 1 := by
      simp only [m, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ hm_pos.ne'
    (householderRefl m hm_norm).trans (householderRefl v hv)

/-- `planarRotation u v` maps `u` to `v`. -/
theorem planarRotation_apply_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hreal : (inner ℂ u v).im = 0) (hnn : 0 ≤ (inner ℂ u v).re) :
    planarRotation u v hu hv hreal hnn u = v := by
  classical
  unfold planarRotation
  split_ifs with h
  · simpa using h
  · rw [LinearIsometryEquiv.trans_apply]
    have huv_eq : inner ℂ u v = inner ℂ v u := by
      rw [← inner_conj_symm v u]
      exact (Complex.conj_eq_iff_im.mpr hreal).symm
    have hadd_sq : ((‖u + v‖ ^ 2 : ℝ) : ℂ) = 2 + 2 * inner ℂ u v := by
      have h1 : inner ℂ (u + v) (u + v) = ((‖u + v‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [← h1, inner_add_left, inner_add_right, inner_add_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv, huv_eq]
      simp; ring
    have hm_pos : 0 < ‖u + v‖ := by
      have hre := congrArg Complex.re hadd_sq
      simp only [Complex.ofReal_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
        Complex.im_ofNat, zero_mul, sub_zero] at hre
      nlinarith [norm_nonneg (u + v)]
    have hinner : inner ℂ (u + v) u = ((‖u + v‖ ^ 2 : ℝ) : ℂ) / 2 := by
      rw [inner_add_left, inner_self_eq_norm_sq_to_K, hu, ← huv_eq, hadd_sq]
      simp; ring
    have hstep1 : u - (2 * inner ℂ (((‖u + v‖⁻¹ : ℝ) : ℂ) • (u + v)) u) •
        (((‖u + v‖⁻¹ : ℝ) : ℂ) • (u + v)) = -v := by
      simp only [inner_smul_left, Complex.conj_ofReal, smul_smul, hinner]
      rw [Complex.ofReal_inv]
      have hc : (‖u + v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
      have hcoeff : 2 * ((‖u + v‖ : ℂ)⁻¹ * (↑(‖u + v‖ ^ 2) / 2)) * (‖u + v‖ : ℂ)⁻¹ = 1 := by
        push_cast; field_simp [hc]
      rw [hcoeff, one_smul]
      abel
    have hinner_refl : ∀ hm : ‖((‖u + v‖⁻¹ : ℝ) : ℂ) • (u + v)‖ = 1,
        householderRefl (((‖u + v‖⁻¹ : ℝ) : ℂ) • (u + v)) hm u = -v := fun _ ↦ by
      rw [householderRefl_apply, hstep1]
    rw [hinner_refl, map_neg, householderRefl_self, neg_neg]

/-- `planarRotation u v` has operator-norm displacement at most `‖u - v‖` on every vector `φ`. -/
theorem norm_planarRotation_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hreal : (inner ℂ u v).im = 0) (hnn : 0 ≤ (inner ℂ u v).re) (φ : E) :
    ‖planarRotation u v hu hv hreal hnn φ - φ‖ ≤ ‖u - v‖ * ‖φ‖ := by
  classical
  unfold planarRotation
  split_ifs with h
  · simp [h]
  · set m : E := ((‖u + v‖⁻¹ : ℝ) : ℂ) • (u + v)
    have hne : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have huv_eq : inner ℂ u v = inner ℂ v u := by
      rw [← inner_conj_symm v u]
      exact (Complex.conj_eq_iff_im.mpr hreal).symm
    have hadd_sq : ‖u + v‖ ^ 2 = 2 + 2 * (inner ℂ u v).re := by
      have h1 : (inner ℂ (u + v) (u + v)).re = ‖u + v‖ ^ 2 := inner_self_re (u + v)
      have h2 : (inner ℂ (u + v) (u + v)).re = 2 + 2 * (inner ℂ u v).re := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_self_eq_one_of_norm hu, inner_self_eq_one_of_norm hv, ← huv_eq]
        simp only [Complex.add_re, Complex.one_re]
        ring
      linarith
    have hsub_sq : ‖u - v‖ ^ 2 = 2 - 2 * (inner ℂ u v).re := by
      have h1 : (inner ℂ (u - v) (u - v)).re = ‖u - v‖ ^ 2 := inner_self_re (u - v)
      have h2 : (inner ℂ (u - v) (u - v)).re = 2 - 2 * (inner ℂ u v).re := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_self_eq_one_of_norm hu, inner_self_eq_one_of_norm hv, ← huv_eq]
        simp only [Complex.sub_re, Complex.one_re]
        ring
      linarith
    have hm_pos : 0 < ‖u + v‖ := by nlinarith [norm_nonneg (u + v)]
    have hm_norm : ‖m‖ = 1 := by
      simp only [m, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ hm_pos.ne'
    let d : E := ((‖u - v‖⁻¹ : ℝ) : ℂ) • (u - v)
    have hd_norm : ‖d‖ = 1 := by
      simp only [d, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ hne
    have hmd : inner ℂ m d = 0 := by
      simp only [m, d, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
        inner_self_eq_norm_sq_to_K, hu, hv, huv_eq]
      ring
    set c : ℝ := ‖u + v‖ / 2
    set s : ℝ := ‖u - v‖ / 2
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      simp only [c, s]; nlinarith [hadd_sq, hsub_sq]
    have hv_eq : v = (c : ℂ) • m - (s : ℂ) • d := by
      simp only [c, s, m, d, smul_smul]
      have h1 : (↑(‖u + v‖ / 2) : ℂ) * ↑‖u + v‖⁻¹ = (2 : ℂ)⁻¹ := by
        have hc : (‖u + v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
        push_cast; field_simp [hc]
      have h2 : (↑(‖u - v‖ / 2) : ℂ) * ↑‖u - v‖⁻¹ = (2 : ℂ)⁻¹ := by
        have hc : (‖u - v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
        push_cast; field_simp [hc]
      rw [h1, h2, smul_add, smul_sub]
      module
    let α : ℂ := inner ℂ m φ
    let β : ℂ := inner ℂ d φ
    have hmm : inner ℂ m m = 1 := by rw [inner_self_eq_norm_sq_to_K, hm_norm]; simp
    have hdd : inner ℂ d d = 1 := by rw [inner_self_eq_norm_sq_to_K, hd_norm]; simp
    have hdm : inner ℂ d m = 0 := by rw [← inner_conj_symm, hmd, map_zero]
    have hmv : inner ℂ v m = (c : ℂ) := by
      rw [hv_eq, inner_sub_left]
      have h1 : inner ℂ ((c : ℂ) • m) m = (c : ℂ) := by
        rw [inner_smul_left, hmm]; simp
      have h2 : inner ℂ ((s : ℂ) • d) m = 0 := by
        rw [inner_smul_left, hdm, mul_zero]
      rw [h1, h2, sub_zero]
    have hvφ : inner ℂ v φ = (c : ℂ) * α - (s : ℂ) * β := by
      rw [hv_eq, inner_sub_left]
      have h1 : inner ℂ ((c : ℂ) • m) φ = (c : ℂ) * α := by
        rw [inner_smul_left]; simp [α]
      have h2 : inner ℂ ((s : ℂ) • d) φ = (s : ℂ) * β := by
        rw [inner_smul_left]; simp [β]
      rw [h1, h2]
    have hdiff : ((householderRefl m hm_norm).trans (householderRefl v hv)) φ - φ =
        ((-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β) • m +
        ((-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β) • d := by
      rw [LinearIsometryEquiv.trans_apply, householderRefl_apply, householderRefl_apply,
        inner_sub_right, inner_smul_right, hmv, hvφ, hv_eq]
      have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
      have hc2 : (2 : ℂ) * (c : ℂ) ^ 2 - 2 = -(2 * (s : ℂ) ^ 2) := by
        linear_combination 2 * hcsC
      simp only [α, β, smul_sub, smul_smul]
      rw [sub_eq_iff_eq_add]
      calc φ - (2 * inner ℂ m φ) • m -
            ((2 * ((c : ℂ) * inner ℂ m φ - (s : ℂ) * inner ℂ d φ -
              2 * inner ℂ m φ * (c : ℂ)) * (c : ℂ)) • m -
             (2 * ((c : ℂ) * inner ℂ m φ - (s : ℂ) * inner ℂ d φ -
              2 * inner ℂ m φ * (c : ℂ)) * (s : ℂ)) • d)
          = ((2 * (c : ℂ) ^ 2 - 2) * inner ℂ m φ + 2 * (c : ℂ) * (s : ℂ) * inner ℂ d φ) • m +
            (-(2 * (c : ℂ) * (s : ℂ)) * inner ℂ m φ - 2 * (s : ℂ) ^ 2 * inner ℂ d φ) • d + φ := by
            module
        _ = ((-(2 * (s : ℂ) ^ 2)) * inner ℂ m φ + (2 * (c : ℂ) * (s : ℂ)) * inner ℂ d φ) • m +
            ((-(2 * (c : ℂ) * (s : ℂ))) * inner ℂ m φ +
              (-(2 * (s : ℂ) ^ 2)) * inner ℂ d φ) • d + φ := by
            rw [hc2]; module
    have hnorm_diff_sq : ‖((householderRefl m hm_norm).trans (householderRefl v hv)) φ - φ‖ ^ 2 =
        ‖u - v‖ ^ 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
      rw [hdiff]
      have horth : inner ℂ
          (((-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β) • m)
          (((-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β) • d) = 0 := by
        rw [inner_smul_left, inner_smul_right, hmd, mul_zero, mul_zero]
      have hpyth : ‖((-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β) • m +
            ((-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β) • d‖ ^ 2 =
          ‖((-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β) • m‖ ^ 2 +
          ‖((-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β) • d‖ ^ 2 := by
        simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      have hnm : ‖((-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β) • m‖ =
          ‖(-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β‖ := by
        rw [norm_smul, hm_norm, mul_one]
      have hnd : ‖((-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β) • d‖ =
          ‖(-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β‖ := by
        rw [norm_smul, hd_norm, mul_one]
      rw [hpyth, hnm, hnd]
      have h1 : ‖(-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β‖ ^ 2 +
          ‖(-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β‖ ^ 2 =
          4 * s ^ 2 * (c ^ 2 + s ^ 2) * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq]
        have hre : ∀ z : ℂ, Complex.normSq z = (z * starRingEnd ℂ z).re := fun z ↦ by
          rw [Complex.mul_conj]; simp
        simp only [hre, map_add, map_mul, map_neg, map_ofNat, map_pow, Complex.conj_ofReal]
        have heq : ((-(2 * (s : ℂ) ^ 2)) * α + (2 * (c : ℂ) * (s : ℂ)) * β) *
            ((-(2 * (s : ℂ) ^ 2)) * starRingEnd ℂ α + (2 * (c : ℂ) * (s : ℂ)) * starRingEnd ℂ β) +
            ((-(2 * (c : ℂ) * (s : ℂ))) * α + (-(2 * (s : ℂ) ^ 2)) * β) *
            ((-(2 * (c : ℂ) * (s : ℂ))) * starRingEnd ℂ α +
              (-(2 * (s : ℂ) ^ 2)) * starRingEnd ℂ β) =
            (4 * (s : ℂ) ^ 2 * ((c : ℂ) ^ 2 + (s : ℂ) ^ 2)) *
              (α * starRingEnd ℂ α + β * starRingEnd ℂ β) := by ring
        rw [← Complex.add_re, heq]
        have hmul : α * starRingEnd ℂ α + β * starRingEnd ℂ β =
            (((α * starRingEnd ℂ α).re + (β * starRingEnd ℂ β).re : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.mul_conj]; simp
        rw [hmul]
        norm_cast
      rw [h1, hcs, mul_one]
      simp only [s]; ring
    have hbessel : ‖α‖ ^ 2 + ‖β‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
      have horth_res : inner ℂ (φ - (α • m + β • d)) (α • m + β • d) = 0 := by
        simp only [inner_sub_left, inner_add_right, inner_add_left, inner_smul_left,
          inner_smul_right, hmm, hdd, hmd, hdm]
        have hφm : inner ℂ φ m = starRingEnd ℂ α := (inner_conj_symm φ m).symm
        have hφd : inner ℂ φ d = starRingEnd ℂ β := (inner_conj_symm φ d).symm
        rw [hφm, hφd]; ring
      have hpyth1 : ‖φ‖ ^ 2 = ‖φ - (α • m + β • d)‖ ^ 2 + ‖α • m + β • d‖ ^ 2 := by
        have hsum : (φ - (α • m + β • d)) + (α • m + β • d) = φ := sub_add_cancel _ _
        have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_res
        rw [hsum] at hp
        simpa [sq] using hp
      have horth_md : inner ℂ (α • m) (β • d) = 0 := by
        rw [inner_smul_left, inner_smul_right, hmd, mul_zero, mul_zero]
      have hpyth2 : ‖α • m + β • d‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
        have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_md
        simpa [sq, norm_smul, hm_norm, hd_norm] using hp
      nlinarith [sq_nonneg ‖φ - (α • m + β • d)‖]
    have hsq_le : ‖((householderRefl m hm_norm).trans (householderRefl v hv)) φ - φ‖ ^ 2 ≤
        (‖u - v‖ * ‖φ‖) ^ 2 := by
      rw [hnorm_diff_sq, mul_pow]
      exact mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
    nlinarith [norm_nonneg (((householderRefl m hm_norm).trans (householderRefl v hv)) φ - φ),
      mul_nonneg (norm_nonneg (u - v)) (norm_nonneg φ)]

end Papers.arxiv_2608_00741
