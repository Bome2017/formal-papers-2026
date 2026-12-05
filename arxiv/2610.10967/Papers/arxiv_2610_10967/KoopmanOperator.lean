module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2610_10967.Basic
public import Papers.arxiv_2610_10967.TransitionNetwork
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring

/-!
# Koopman Operator, Delta Basis, and Characteristic Polynomial Factorization

Formalizes Section 2.3 (first half) of Zhu and Richard (`arXiv:2610.10967`): the
`2^n`-dimensional complex Hilbert space `ℋ_n = EuclideanSpace ℂ (State n)`, the Koopman operator
`[K_{R_n} f](u) = f(R_n u)`, the orthonormal Kronecker delta basis `{δ_u}`, the matrix
representation `⟨δ_v, K_T δ_u⟩ = 1_{T v = u}`, and the exact characteristic polynomial
factorization `charpoly (K_T) = X^{|V \ Per(T)|} * ∏_{m ∈ Γ_T} (X^m - 1)`.

## Main declarations

- `Papers.«arxiv-2610.10967».KoopmanSpace`, `Papers.«arxiv-2610.10967».finrank_koopmanSpace`:
  Hilbert space `ℋ_n` and its dimension `2^n`.
- `Papers.«arxiv-2610.10967».koopmanOp`, `Papers.«arxiv-2610.10967».koopmanCLM`,
  `Papers.«arxiv-2610.10967».koopmanRealization`: Linear and bounded Koopman operators.
- `Papers.«arxiv-2610.10967».deltaBasis`, `Papers.«arxiv-2610.10967».orthonormal_deltaBasis`,
  `Papers.«arxiv-2610.10967».inner_deltaBasis_koopmanOp`,
  `Papers.«arxiv-2610.10967».koopmanMatrix`, `Papers.«arxiv-2610.10967».toMatrix_koopmanOp`:
  Kronecker delta orthonormal basis and matrix representation.
- `Papers.«arxiv-2610.10967».charpoly_koopmanOp`: Exact characteristic polynomial factorization
  into nilpotent and cyclic parts.

## Source correspondence

- `ECA.tex`, Section 2.3 (definition of `ℋ_n`, `K_{R_n}`, delta
  basis matrix elements, and graph-based eigenvalue structure).
-/

public section

namespace Papers.arxiv_2610_10967

open Function Dynamics Polynomial

/-! ### Hilbert Space and Koopman Operator -/

/-- The `2^n`-dimensional complex Hilbert space `ℋ_n = ℓ²(𝒜^𝒩)` of complex-valued observables on
finite periodic configurations of length `n`. -/
abbrev KoopmanSpace (n : ℕ) := EuclideanSpace ℂ (State n)

theorem finrank_koopmanSpace (n : ℕ) : Module.finrank ℂ (KoopmanSpace n) = 2 ^ n := by
  rw [finrank_euclideanSpace, card_state]

/-- The linear Koopman operator `(K_T f)(u) = f(T u)` on `EuclideanSpace ℂ α`. -/
@[expose] def koopmanOp {α : Type*} (T : α → α) :
    EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α where
  toFun f := WithLp.toLp 2 fun u ↦ f.ofLp (T u)
  map_add' f g := by ext u; rfl
  map_smul' c f := by ext u; rfl

lemma koopmanOp_def {α : Type*} (T : α → α) :
    koopmanOp T =
      { toFun := fun f ↦ WithLp.toLp 2 fun u ↦ f.ofLp (T u)
        map_add' := fun f g ↦ by ext u; rfl
        map_smul' := fun c f ↦ by ext u; rfl } :=
  rfl

@[simp]
lemma koopmanOp_apply {α : Type*} (T : α → α) (f : EuclideanSpace ℂ α) (u : α) :
    (koopmanOp T f).ofLp u = f.ofLp (T u) :=
  rfl

/-- The bounded linear Koopman operator `K_T : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α`. -/
@[expose] noncomputable def koopmanCLM {α : Type*} [Fintype α] (T : α → α) :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
  (koopmanOp T).toContinuousLinearMap

lemma koopmanCLM_def {α : Type*} [Fintype α] (T : α → α) :
    koopmanCLM T = (koopmanOp T).toContinuousLinearMap :=
  rfl

@[simp]
lemma koopmanCLM_apply {α : Type*} [Fintype α] (T : α → α) (f : EuclideanSpace ℂ α) :
    koopmanCLM T f = koopmanOp T f :=
  rfl

theorem toLinearMap_koopmanCLM {α : Type*} [Fintype α] (T : α → α) :
    (koopmanCLM T).toLinearMap = koopmanOp T :=
  rfl

/-- The Koopman operator `K_{R_n}` associated with the finite periodic realization `R_n` of a
local rule `R` on `n` cells. -/
@[expose] noncomputable def koopmanRealization {n : ℕ} [NeZero n] (R : LocalRule) :
    KoopmanSpace n →L[ℂ] KoopmanSpace n :=
  koopmanCLM (globalRule (n := n) R)

lemma koopmanRealization_def {n : ℕ} [NeZero n] (R : LocalRule) :
    koopmanRealization R = koopmanCLM (globalRule (n := n) R) :=
  rfl

@[simp]
lemma koopmanRealization_apply {n : ℕ} [NeZero n] (R : LocalRule) (f : KoopmanSpace n) :
    koopmanRealization R f = koopmanOp (globalRule (n := n) R) f :=
  rfl

/-! ### Kronecker Delta Basis and Matrix Representation -/

/-- Kronecker delta basis vector `δ_u` in `EuclideanSpace ℂ α`. -/
noncomputable abbrev deltaBasis {α : Type*} [DecidableEq α] (u : α) :
    EuclideanSpace ℂ α :=
  EuclideanSpace.single u 1

lemma deltaBasis_def {α : Type*} [DecidableEq α] (u : α) :
    deltaBasis u = EuclideanSpace.single u 1 :=
  rfl

/-- The Kronecker delta family `{δ_u}_{u ∈ α}` is an orthonormal family in `EuclideanSpace ℂ α`.
-/
theorem orthonormal_deltaBasis {α : Type*} [Fintype α] [DecidableEq α] :
    Orthonormal ℂ (deltaBasis (α := α)) := by
  have hfun : (deltaBasis (α := α)) = ⇑(EuclideanSpace.basisFun α ℂ) := by
    ext u i
    simp [deltaBasis, EuclideanSpace.basisFun_apply]
  rw [hfun]
  exact (EuclideanSpace.basisFun α ℂ).orthonormal

/-- Matrix elements of `K_T` in the Kronecker delta orthonormal basis:
`⟨δ_v, K_T δ_u⟩ = 1` if `T v = u` and `0` otherwise. -/
theorem inner_deltaBasis_koopmanOp {α : Type*} [Fintype α] [DecidableEq α] (T : α → α)
    (v u : α) :
    inner ℂ (deltaBasis v) (koopmanOp T (deltaBasis u)) = if T v = u then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [deltaBasis, eq_comm]

/-- Matrix representation `(K_T)_{v, u} = 1_{T v = u}` in the standard delta basis. -/
@[expose] def koopmanMatrix {α : Type*} [DecidableEq α] (T : α → α) :
    Matrix α α ℂ :=
  fun v u ↦ if T v = u then 1 else 0

lemma koopmanMatrix_def {α : Type*} [DecidableEq α] (T : α → α) :
    koopmanMatrix T = fun v u ↦ if T v = u then 1 else 0 :=
  rfl

@[simp]
lemma koopmanMatrix_apply {α : Type*} [DecidableEq α] (T : α → α) (v u : α) :
    koopmanMatrix T v u = if T v = u then 1 else 0 :=
  rfl

/-- `LinearMap.toMatrix` of `koopmanOp T` in the standard orthonormal basis
`EuclideanSpace.basisFun` coincides with `koopmanMatrix T`. -/
theorem toMatrix_koopmanOp {α : Type*} [Fintype α] [DecidableEq α] (T : α → α) :
    LinearMap.toMatrix (EuclideanSpace.basisFun α ℂ).toBasis
      (EuclideanSpace.basisFun α ℂ).toBasis (koopmanOp T) = koopmanMatrix T := by
  ext v u
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    eq_comm]

/-! ### Exact Characteristic Polynomial Factorization -/

private lemma zero_matrix_charpoly (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (0 : Matrix ι ι ℂ).charpoly = Polynomial.X ^ Fintype.card ι := by
  rw [Matrix.charpoly, Matrix.charmatrix, map_zero, sub_zero]
  change (Matrix.diagonal fun _ : ι ↦ (Polynomial.X : ℂ[X])).det = Polynomial.X ^ Fintype.card ι
  rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]

private def cyclicShiftMatrix (m : ℕ) [NeZero m] : Matrix (Fin m) (Fin m) ℂ :=
  fun i j ↦ if (i + 1 : Fin m) = j then 1 else 0

private lemma cyclicShiftMatrix_charpoly {m : ℕ} [NeZero m] :
    (cyclicShiftMatrix m).charpoly = Polynomial.X ^ m - 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  cases k with
  | zero =>
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix, cyclicShiftMatrix]
  | succ r =>
    let M : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ[X] :=
      Matrix.charmatrix (cyclicShiftMatrix (r + 2))
    have hM_entry : ∀ i j : Fin (r + 2),
        M i j = (if i = j then Polynomial.X else 0) -
          if (i + 1 : Fin (r + 2)) = j then 1 else 0 := by
      intro i j
      simp [M, Matrix.charmatrix, cyclicShiftMatrix, Matrix.diagonal_apply]
    have hM00 : M 0 0 = Polynomial.X := by
      rw [hM_entry]
      have hne : ((0 : Fin (r + 2)) + 1) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      by_cases h1 : (0 : Fin (r + 2)) = 0 <;> by_cases h2 : ((0 : Fin (r + 2)) + 1) = 0 <;>
        simp_all
    have hM01 : M 0 (Fin.succ 0) = -1 := by
      rw [hM_entry]
      have heq : ((0 : Fin (r + 2)) + 1) = Fin.succ 0 := by ext; simp
      have hne : (0 : Fin (r + 2)) ≠ Fin.succ 0 := (Fin.succ_ne_zero 0).symm
      by_cases h1 : (0 : Fin (r + 2)) = Fin.succ 0 <;>
        by_cases h2 : ((0 : Fin (r + 2)) + 1) = Fin.succ 0 <;> simp_all
    have hM0rest : ∀ j : Fin r, M 0 j.succ.succ = 0 := by
      intro j; rw [hM_entry]
      have hne1 : (0 : Fin (r + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
      have hne2 : ((0 : Fin (r + 2)) + 1) ≠ j.succ.succ := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      by_cases h1 : (0 : Fin (r + 2)) = j.succ.succ <;>
        by_cases h2 : ((0 : Fin (r + 2)) + 1) = j.succ.succ <;> simp_all
    have hsucc_add : ∀ i : Fin (r + 1),
        ((i.succ + 1 : Fin (r + 2))).val = (i.val + 2) % (r + 2) := by
      intro i; simp [Fin.val_add]
    have hU : (M.submatrix Fin.succ Fin.succ).det = Polynomial.X ^ (r + 1) := by
      have htri : (M.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
        intro i j hij; rw [Matrix.submatrix_apply, hM_entry]
        have hij' : j.val < i.val := hij
        have hne1 : i.succ ≠ j.succ := (Fin.succ_injective _).ne (ne_of_gt hij')
        have hne2 : (i.succ + 1 : Fin (r + 2)) ≠ j.succ := by
          intro h; have hv := congrArg Fin.val h; rw [hsucc_add, Fin.val_succ] at hv
          have := i.isLt; have := j.isLt
          by_cases hir : i.val = r
          · rw [hir, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        by_cases h1 : i.succ = j.succ <;>
          by_cases h2 : (i.succ + 1 : Fin (r + 2)) = j.succ <;> simp_all
      rw [Matrix.det_of_isUpperTriangular htri]
      have hdiag : ∀ i : Fin (r + 1), (M.submatrix Fin.succ Fin.succ) i i = Polynomial.X := by
        intro i; rw [Matrix.submatrix_apply, hM_entry]
        have hne : (i.succ + 1 : Fin (r + 2)) ≠ i.succ := by
          intro h; have hv := congrArg Fin.val h; rw [hsucc_add, Fin.val_succ] at hv
          have := i.isLt
          by_cases hir : i.val = r
          · rw [hir, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        by_cases h1 : i.succ = i.succ <;>
          by_cases h2 : (i.succ + 1 : Fin (r + 2)) = i.succ <;> simp_all
      simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hV : (M.submatrix Fin.succ (Fin.succ (0 : Fin (r + 1))).succAbove).det = -1 := by
      let V := M.submatrix Fin.succ (Fin.succ (0 : Fin (r + 1))).succAbove
      let σ : Equiv.Perm (Fin (r + 1)) := finRotate (r + 1)
      let W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ[X] := V.submatrix id σ
      have hcol : ∀ j : Fin (r + 1),
          ((Fin.succ (0 : Fin (r + 1))).succAbove (σ j)).val = (j.val + 2) % (r + 2) := by
        intro j; have hj := j.isLt; dsimp [σ]
        by_cases hjr : j.val = r
        · rw [show j = Fin.last r from Fin.ext hjr, finRotate_last]; simp [Fin.succAbove]
        · have hrot : (finRotate (r + 1) j).val = j.val + 1 := by
            rw [coe_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hjr]
          simp only [Fin.succAbove]
          split_ifs with hlt
          · exfalso
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_one', hrot] at hlt
            rw [Nat.mod_eq_of_lt (by omega : 1 < r + 1 + 1)] at hlt
            omega
          · simp only [Fin.val_succ, hrot]
            exact (Nat.mod_eq_of_lt (by omega)).symm
      have htriWt : (Matrix.transpose W).IsUpperTriangular := by
        intro i j hij
        change M j.succ ((Fin.succ 0).succAbove (σ i)) = 0; rw [hM_entry]
        have hij' : j.val < i.val := hij
        have hi := i.isLt; have hj := j.isLt; have hcoli := hcol i
        have hne1 : j.succ ≠ (Fin.succ 0).succAbove (σ i) := by
          intro h; have hv := congrArg Fin.val h; rw [Fin.val_succ, hcoli] at hv
          by_cases hir : i.val = r
          · rw [hir, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hne2 : (j.succ + 1 : Fin (r + 2)) ≠ (Fin.succ 0).succAbove (σ i) := by
          intro h; have hv := congrArg Fin.val h; rw [hsucc_add, hcoli] at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          by_cases hir : i.val = r
          · rw [hir, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        by_cases h1 : j.succ = (Fin.succ 0).succAbove (σ i) <;>
          by_cases h2 : (j.succ + 1 : Fin (r + 2)) = (Fin.succ 0).succAbove (σ i) <;> simp_all
      have hdiagW : ∀ i : Fin (r + 1), W i i = -1 := by
        intro i; change M i.succ ((Fin.succ 0).succAbove (σ i)) = -1; rw [hM_entry]
        have hi := i.isLt; have hcoli := hcol i
        have hne1 : i.succ ≠ (Fin.succ 0).succAbove (σ i) := by
          intro h; have hv := congrArg Fin.val h; rw [Fin.val_succ, hcoli] at hv
          by_cases hir : i.val = r
          · rw [hir, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        have heq2 : (i.succ + 1 : Fin (r + 2)) = (Fin.succ 0).succAbove (σ i) := by
          ext; rw [hsucc_add, hcoli]
        by_cases h1 : i.succ = (Fin.succ 0).succAbove (σ i) <;>
          by_cases h2 : (i.succ + 1 : Fin (r + 2)) = (Fin.succ 0).succAbove (σ i) <;> simp_all
      have hdetW : W.det = (-1 : ℂ[X]) ^ (r + 1) := by
        rw [← Matrix.det_transpose W, Matrix.det_of_isUpperTriangular htriWt]
        simp only [Matrix.transpose_apply, hdiagW, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hperm : W.det = (Equiv.Perm.sign σ : ℂ[X]) * V.det := by
        rw [← Matrix.det_transpose W, ← Matrix.det_transpose V]
        exact Matrix.det_permute σ (Matrix.transpose V)
      have hsign : (Equiv.Perm.sign σ : ℂ[X]) = (-1 : ℂ[X]) ^ r := by
        simp [σ, sign_finRotate]
      have hsign_sq : (Equiv.Perm.sign σ : ℂ[X]) * (Equiv.Perm.sign σ : ℂ[X]) = 1 := by
        rw [hsign, ← pow_add, ← two_mul]; simp [pow_mul]
      calc V.det = (Equiv.Perm.sign σ : ℂ[X]) * ((Equiv.Perm.sign σ : ℂ[X]) * V.det) := by
            rw [← mul_assoc, hsign_sq, one_mul]
        _ = (Equiv.Perm.sign σ : ℂ[X]) * W.det := by rw [← hperm]
        _ = (-1 : ℂ[X]) ^ r * (-1 : ℂ[X]) ^ (r + 1) := by rw [hsign, hdetW]
        _ = -1 := by
            rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_add, pow_mul]; norm_num
    rw [Matrix.charpoly]
    change M.det = Polynomial.X ^ (r + 2) - 1
    rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM00, hU,
      Fin.val_succ, hM01, hV, hM0rest, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    ring

private noncomputable def hitTime {α : Type*} [Fintype α] (T : α → α) (u : α) : ℕ := by
  classical
  exact Nat.find (p := fun k ↦ (T^[k]) u ∈ Function.periodicPts T)
    (let ⟨k, _, hk⟩ := exists_iterate_mem_periodicPts T u; ⟨k, hk⟩)

private lemma hitTime_spec {α : Type*} [Fintype α] (T : α → α) (u : α) :
    (T^[hitTime T u]) u ∈ Function.periodicPts T := by
  classical
  exact Nat.find_spec (p := fun k ↦ (T^[k]) u ∈ Function.periodicPts T)
    (let ⟨k, _, hk⟩ := exists_iterate_mem_periodicPts T u; ⟨k, hk⟩)

private lemma hitTime_le {α : Type*} [Fintype α] (T : α → α) {u : α} {k : ℕ}
    (hk : (T^[k]) u ∈ Function.periodicPts T) : hitTime T u ≤ k := by
  classical
  exact Nat.find_le (p := fun j ↦ (T^[j]) u ∈ Function.periodicPts T) hk

private lemma hitTime_eq_zero_iff {α : Type*} [Fintype α] (T : α → α) (u : α) :
    hitTime T u = 0 ↔ u ∈ Function.periodicPts T := by
  constructor
  · intro h; have hs := hitTime_spec T u; rwa [h, Function.iterate_zero_apply] at hs
  · intro hu; exact Nat.eq_zero_of_le_zero (hitTime_le T (k := 0) hu)

private lemma hitTime_apply_lt {α : Type*} [Fintype α] (T : α → α) {u : α}
    (hu : u ∉ Function.periodicPts T) : hitTime T (T u) < hitTime T u := by
  have hne : hitTime T u ≠ 0 := fun h ↦ hu ((hitTime_eq_zero_iff T u).mp h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hs := hitTime_spec T u
  rw [hk, Function.iterate_succ_apply] at hs
  have hle : hitTime T (T u) ≤ k := hitTime_le T hs
  omega

private lemma hitTime_apply_le {α : Type*} [Fintype α] (T : α → α) (u : α) :
    hitTime T (T u) ≤ hitTime T u := by
  by_cases hu : u ∈ Function.periodicPts T
  · rw [(hitTime_eq_zero_iff T (T u)).mpr (apply_mem_periodicPts hu)]; exact Nat.zero_le _
  · exact le_of_lt (hitTime_apply_lt T hu)

private lemma charpoly_koopmanMatrix_periodicRestrict {α : Type*} [Finite α] [DecidableEq α]
    (T : α → α) [Fintype {x : α // x ∈ Function.periodicPts T}] :
    (koopmanMatrix (periodicRestrict T)).charpoly =
      ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let P := {x : α // x ∈ Function.periodicPts T}
  let Q := Quotient (funcGraphSetoid (periodicRestrict T))
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let π : P → Fin (Fintype.card Q) :=
    fun u ↦ eQ (Quotient.mk (funcGraphSetoid (periodicRestrict T)) u)
  have hbt : (koopmanMatrix (periodicRestrict T)).BlockTriangular π := by
    intro u v huv
    simp only [koopmanMatrix_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro hTv
    have hq : π u = π v := by
      dsimp [π]; rw [← hTv]; exact congrArg eQ (Quotient.sound ⟨1, 0, rfl⟩)
    exact (ne_of_lt huv) hq.symm
  have himg : Finset.univ.image π = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨u, hu⟩ := Quotient.exists_rep (eQ.symm k)
    exact ⟨u, by simp [π, hu]⟩
  rw [hbt.charpoly, himg]
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  have hprod_q :
      (∏ k : Fin (Fintype.card Q),
        ((koopmanMatrix (periodicRestrict T)).toSquareBlock π k).charpoly) =
      ∏ q : Quotient (funcGraphSetoid T),
        ((Polynomial.X : Polynomial ℂ) ^ (componentCycleLength T q) - 1) := by
    let φ : Q → Quotient (funcGraphSetoid T) :=
      Quotient.lift (fun u : P ↦ Quotient.mk (funcGraphSetoid T) u.1)
        (fun a b ⟨m, n, hmn⟩ ↦ Quotient.sound ⟨m, n, by
          have hv := congrArg Subtype.val hmn
          simpa [periodicRestrict_iterate_val] using hv⟩)
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ hq
        obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
        obtain ⟨m, n, hmn⟩ := Quotient.exact hq
        refine Quotient.sound ⟨m, n, Subtype.ext ?_⟩
        rw [periodicRestrict_iterate_val, periodicRestrict_iterate_val]
        exact hmn
      · intro q
        obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
        exact ⟨Quotient.mk _ ⟨u, hu⟩, rfl⟩
    let eφ : Q ≃ Quotient (funcGraphSetoid T) := Equiv.ofBijective φ hφ_bij
    rw [← Equiv.prod_comp eQ, ← Equiv.prod_comp eφ]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    obtain ⟨u₀, rfl⟩ := Quotient.exists_rep q
    let m := minimalPeriod T u₀.1
    have hm_pos : 0 < m := minimalPeriod_pos_of_mem_periodicPts u₀.2
    have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
    have hcl : componentCycleLength T (eφ (Quotient.mk _ u₀)) = m :=
      componentCycleLength_eq_minimalPeriod T u₀.2
    rw [hcl]
    let B := {u : P // π u = eQ (Quotient.mk _ u₀)}
    let f : Fin m → B := fun r ↦
      ⟨(periodicRestrict T)^[r.val] u₀, by
        dsimp [π]; congr 1; exact Quotient.sound ⟨0, r.val, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ hr
      have hval : (T^[r₁.val]) u₀.1 = (T^[r₂.val]) u₀.1 := by
        have := congrArg (fun x : B ↦ x.1.1) hr
        simpa [f, periodicRestrict_iterate_val] using this
      ext; exact (iterate_eq_iterate_iff_of_lt_minimalPeriod r₁.isLt r₂.isLt).mp hval
    have hf_surj : Function.Surjective f := by
      intro ⟨u, hu⟩
      have hrelP : FuncGraphRel (periodicRestrict T) u₀ u :=
        (equivalence_funcGraphRel _).symm (Quotient.exact (eQ.injective hu))
      have hrel : FuncGraphRel T u₀.1 u.1 := by
        obtain ⟨a, b, hab⟩ := hrelP
        refine ⟨a, b, ?_⟩
        rw [← periodicRestrict_iterate_val, ← periodicRestrict_iterate_val, hab]
      obtain ⟨k, hk⟩ := iterate_eq_of_funcGraphRel_of_mem_periodicPts u.2 hrel
      refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, Subtype.ext (Subtype.ext ?_)⟩
      dsimp [f]; rw [periodicRestrict_iterate_val, iterate_mod_minimalPeriod_eq, hk]
    let ef : Fin m ≃ B := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hreidx :
        Matrix.reindex ef.symm ef.symm
          ((koopmanMatrix (periodicRestrict T)).toSquareBlock π (eQ (Quotient.mk _ u₀))) =
        cyclicShiftMatrix m := by
      ext r s
      change (if periodicRestrict T (ef r).1 = (ef s).1 then (1 : ℂ) else 0) =
        cyclicShiftMatrix m r s
      have hstep : periodicRestrict T (ef r).1 = (ef (r + 1)).1 := by
        apply Subtype.ext
        change (periodicRestrict T ((periodicRestrict T)^[r.val] u₀)).1 =
          ((periodicRestrict T)^[(r + 1).val] u₀).1
        rw [← Function.iterate_succ_apply' (periodicRestrict T) r.val u₀,
          periodicRestrict_iterate_val, periodicRestrict_iterate_val]
        by_cases hlast : r.val + 1 = m
        · have hr1 : (r + 1 : Fin m).val = 0 := by
            rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hlast, Nat.mod_self]
          rw [hr1, Function.iterate_zero_apply, Nat.succ_eq_add_one, hlast]
          exact isPeriodicPt_minimalPeriod T u₀.1
        · have hr1 : (r + 1 : Fin m).val = r.val + 1 := by
            rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
            exact Nat.mod_eq_of_lt (lt_of_le_of_ne r.isLt hlast)
          rw [hr1]
      have heq_iff : (periodicRestrict T (ef r).1 = (ef s).1) ↔ (r + 1 = s) := by
        rw [hstep]; exact ⟨fun h ↦ ef.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
      simp [cyclicShiftMatrix, heq_iff]
    rw [← Matrix.charpoly_reindex ef.symm, hreidx, cyclicShiftMatrix_charpoly]
  rw [hprod_q, cycleLengthSpectrum_def]
  simp

/-- Exact characteristic polynomial of the Koopman operator `K_T` on `EuclideanSpace ℂ α`:
`X^{|α \ Per(T)|} * ∏_{m ∈ Γ_T} (X^m - 1)`. -/
theorem charpoly_koopmanOp {α : Type*} [Fintype α] (T : α → α) :
    (koopmanOp T).charpoly =
      Polynomial.X ^ (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
        (Classical.decPred _) Finset.univ).card *
        ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod := by
  classical
  by_cases hne : Nonempty α
  · rw [← LinearMap.charpoly_toMatrix (koopmanOp T) (EuclideanSpace.basisFun α ℂ).toBasis,
      toMatrix_koopmanOp]
    obtain ⟨x₀⟩ := hne
    obtain ⟨k₀, _, hk₀⟩ := exists_iterate_mem_periodicPts T x₀
    let b : α → ℕᵒᵈ := fun u ↦ OrderDual.toDual (hitTime T u)
    have hbt : (koopmanMatrix T).BlockTriangular b := by
      intro v u huv
      simp only [b, OrderDual.toDual_lt_toDual] at huv
      simp only [koopmanMatrix_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      intro hTv
      have hle := hitTime_apply_le T v
      rw [hTv] at hle
      exact not_lt_of_ge hle huv
    rw [hbt.charpoly]
    have h0mem : OrderDual.toDual (0 : ℕ) ∈ Finset.univ.image b := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, b, OrderDual.toDual_inj]
      exact ⟨(T^[k₀]) x₀, (hitTime_eq_zero_iff T _).mpr hk₀⟩
    rw [← Finset.mul_prod_erase _ _ h0mem]
    have h0block : ((koopmanMatrix T).toSquareBlock b (OrderDual.toDual 0)).charpoly =
        ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod := by
      let P := {u : α // u ∈ Function.periodicPts T}
      let e0 : P ≃ {u : α // b u = OrderDual.toDual 0} :=
        Equiv.subtypeEquivRight fun u ↦ (hitTime_eq_zero_iff T u).symm
      have hreidx :
          Matrix.reindex e0.symm e0.symm ((koopmanMatrix T).toSquareBlock b (OrderDual.toDual 0)) =
          koopmanMatrix (periodicRestrict T) := by
        ext u v
        change (if T u.1 = v.1 then (1 : ℂ) else 0) =
          if periodicRestrict T u = v then 1 else 0
        simp [periodicRestrict_coe, Subtype.ext_iff]
      rw [← Matrix.charpoly_reindex e0.symm, hreidx,
        charpoly_koopmanMatrix_periodicRestrict T]
    have hpos_blocks :
        (∏ a ∈ (Finset.univ.image b).erase (OrderDual.toDual 0),
          ((koopmanMatrix T).toSquareBlock b a).charpoly) =
        Polynomial.X ^ (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
          (Classical.decPred _) Finset.univ).card := by
      have hzero_block : ∀ a ∈ (Finset.univ.image b).erase (OrderDual.toDual 0),
          ((koopmanMatrix T).toSquareBlock b a).charpoly =
          Polynomial.X ^ Fintype.card {u : α // b u = a} := by
        intro a ha
        have ha0 : a ≠ OrderDual.toDual 0 := (Finset.mem_erase.mp ha).1
        have hmat0 : (koopmanMatrix T).toSquareBlock b a = 0 := by
          ext u v
          change (if T u.1 = v.1 then (1 : ℂ) else 0) = 0
          rw [ite_eq_right_iff]
          intro hTv
          exfalso
          have hu_notper : u.1 ∉ Function.periodicPts T := fun hper ↦
            ha0 (u.2.symm.trans (congrArg OrderDual.toDual ((hitTime_eq_zero_iff T u.1).mpr hper)))
          have hlt := hitTime_apply_lt T hu_notper
          rw [hTv] at hlt
          have hbu : hitTime T u.1 = OrderDual.ofDual a := congrArg OrderDual.ofDual u.2
          have hbv : hitTime T v.1 = OrderDual.ofDual a := congrArg OrderDual.ofDual v.2
          rw [hbu, hbv] at hlt
          exact lt_irrefl _ hlt
        rw [hmat0, zero_matrix_charpoly]
      rw [Finset.prod_congr rfl hzero_block, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum :
          (∑ a ∈ (Finset.univ.image b).erase (OrderDual.toDual 0),
            Fintype.card {u : α // b u = a}) =
          (Finset.univ.filter fun u : α ↦ b u ≠ OrderDual.toDual 0).card := by
        have hfib : ∀ a : ℕᵒᵈ,
            Fintype.card {u : α // b u = a} = (Finset.univ.filter fun u : α ↦ b u = a).card :=
          fun a ↦ Fintype.card_subtype _
        simp_rw [hfib]
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter]
          constructor
          · rintro ⟨a, ⟨ha0, _⟩, ha⟩
            rwa [← ha] at ha0
          · intro hbu
            refine ⟨b u, ⟨hbu, u, ?_⟩, ?_⟩ <;> rfl
        · intro a _ c _ hac
          exact Finset.disjoint_filter.mpr fun u _ hua huc ↦ hac (hua.symm.trans huc)
      rw [hsum]; congr 1; ext u; simp [b, hitTime_eq_zero_iff]
    rw [h0block, hpos_blocks, mul_comm]
  · rw [not_nonempty_iff] at hne
    rw [← LinearMap.charpoly_toMatrix (koopmanOp T) (EuclideanSpace.basisFun α ℂ).toBasis,
      toMatrix_koopmanOp]
    have hcard0 : (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
        (Classical.decPred _) Finset.univ).card = 0 := by simp [Finset.univ_eq_empty]
    have hspec0 : cycleLengthSpectrum T = 0 := by
      ext m
      have hnotmem : m ∉ cycleLengthSpectrum T := by
        rw [cycleLengthSpectrum_def]
        let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
        intro q; exact Quotient.inductionOn q fun x ↦ isEmptyElim x
      simp [hnotmem]
    rw [hcard0, hspec0, pow_zero, Multiset.map_zero, Multiset.prod_zero, mul_one,
      Matrix.charpoly, Matrix.det_isEmpty]

end Papers.arxiv_2610_10967
