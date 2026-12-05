module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kremer, Nicolas Dupuis, "Efficient
   Classical Simulation of Heuristic Peaked Quantum Circuits", arXiv:2604.21908,
   https://arxiv.org/abs/2604.21908. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21908.TensorNetwork

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Basic

/-!
# Swap Locality, Parallel Batch Independence, and Permutation Bond Dimension

This module formalizes the cut-locality, parallel-batch, and permutation-rank foundations of
Kremer and Dupuis, *"Efficient Classical Simulation of Heuristic Peaked Quantum Circuits"*
(`arXiv:2604.21908`, Section 1, Section 2.2.2, Algorithm 1 lines 135–143, Appendix A.1):

- **Cut-preserving permutations and local unitary invariance**: cut-preserving permutations and
  left/right-supported unitaries preserve `cutSingVal`, `opSchmidtRank`, and `epsBondDim`
  identically (`cutSingVal_permOp_mul_permOp`, `cutSingVal_liftLeftOp_mul`,
  `cutSingVal_mul_liftRightOp`).
- **Swap sides and Swap Locality**: `SwapSide`, `applySwapSide`, Klein four-group closure on a
  single bond (`applySwapSide_applySwapSide_same`), and Swap Locality
  (`cutSingVal_applySwapSide_ne`, `opSchmidtRank_applySwapSide_ne`, `epsBondDim_applySwapSide_ne`).
- **Appendix A.1 parallel batch independence**: even/odd bond partition (`evenBonds`, `oddBonds`,
  `IsNonOverlapping`), order-independent involutive `batchSwapPerm`, and exact independence of
  simultaneous non-overlapping swaps (`cutSingVal_applyBatchChoice`, `epsBondDim_applyBatchChoice`).
- **Exact permutation operator Schmidt rank**: `opSchmidtRank (permOp π) i = 4 ^ crossingCount π i`
  (`opSchmidtRank_permOp`), characterization of rank-1 permutations
  (`opSchmidtRank_permOp_eq_one_iff`), and exponential artificial bond-dimension inflation `4 ^ k`
  on `2 * k` qubits (`opSchmidtRank_halfShift`).
-/

public section

namespace Papers.arxiv_2604_21908

open Cslib.Quantum Matrix Finset

/-! ### Matrix-Level Permutation Helpers and Cut-Preserving Permutations -/

/-- Matrix-level form of `permOp_one`. -/
theorem permOp_matrix_one {N : ℕ} :
    (permOp (1 : Equiv.Perm (Fin N)) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = 1 := by
  rw [permOp_one]; rfl

/-- Matrix-level form of `permOp_mul`. -/
theorem permOp_matrix_mul {N : ℕ} (π σ : Equiv.Perm (Fin N)) :
    (permOp π : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      (permOp σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (permOp (π * σ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  rw [permOp_mul]; rfl

/-- A qubit permutation `π` preserves cut `i` if it maps `{0, ..., i}` onto `{0, ..., i}`
(and hence `{i + 1, ..., N - 1}` onto itself). -/
@[expose] def IsCutPreserving {N : ℕ} (i : Fin (N - 1)) (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ q : Fin N, q.val ≤ i.val ↔ (π q).val ≤ i.val

/-- The identity permutation preserves every cut. -/
theorem isCutPreserving_one {N : ℕ} (i : Fin (N - 1)) :
    IsCutPreserving i (1 : Equiv.Perm (Fin N)) := fun _ ↦ Iff.rfl

/-- Cut-preserving permutations are closed under composition. -/
theorem isCutPreserving_mul {N : ℕ} {i : Fin (N - 1)} {π σ : Equiv.Perm (Fin N)}
    (hπ : IsCutPreserving i π) (hσ : IsCutPreserving i σ) :
    IsCutPreserving i (π * σ) := fun q ↦ (hσ q).trans (hπ (σ q))

/-- Cut-preserving permutations are closed under inversion. -/
theorem isCutPreserving_inv {N : ℕ} {i : Fin (N - 1)} {π : Equiv.Perm (Fin N)}
    (hπ : IsCutPreserving i π) :
    IsCutPreserving i π⁻¹ := fun q ↦ by
  have h := hπ (π⁻¹ q)
  simpa using h.symm

/-- An adjacent swap on bond `j ≠ i` preserves cut `i`. -/
theorem isCutPreserving_swap_ne {N : ℕ} {i j : Fin (N - 1)} (hne : j ≠ i) :
    IsCutPreserving i (Equiv.swap (leftSite j) (rightSite j)) := by
  have hv : j.val ≠ i.val := fun h ↦ hne (Fin.ext h)
  intro q
  by_cases hq1 : q = leftSite j
  · subst hq1
    simp only [Equiv.swap_apply_left, leftSite_val, rightSite_val]
    omega
  · by_cases hq2 : q = rightSite j
    · subst hq2
      simp only [Equiv.swap_apply_right, leftSite_val, rightSite_val]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hq1 hq2]

private noncomputable def permLinearIsometryEquiv {α : Type*} [Fintype α] (e : α ≃ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toFun v := WithLp.toLp 2 (fun a ↦ v.ofLp (e a))
  invFun v := WithLp.toLp 2 (fun a ↦ v.ofLp (e.symm a))
  left_inv v := by ext a; simp
  right_inv v := by ext a; simp
  map_add' _ _ := by ext a; rfl
  map_smul' _ _ := by ext a; rfl
  norm_map' v := by
    change ‖WithLp.toLp 2 (fun a ↦ v.ofLp (e a))‖ = ‖v‖
    have hsq : ‖WithLp.toLp 2 (fun a ↦ v.ofLp (e a))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun a ↦ v.ofLp (e a))), norm_nonneg v]

private theorem singularValues_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (B : Matrix α β ℂ) (eRow : α ≃ α) (eCol : β ≃ β) :
    (B.submatrix eRow eCol).toEuclideanLin.singularValues = B.toEuclideanLin.singularValues := by
  have hcomp : (B.submatrix eRow eCol).toEuclideanLin =
      (permLinearIsometryEquiv eRow).toLinearMap ∘ₗ B.toEuclideanLin ∘ₗ
        (permLinearIsometryEquiv eCol.symm).toLinearMap := by
    ext v r
    change ∑ c, B (eRow r) (eCol c) * v.ofLp c =
      ∑ c', B (eRow r) c' * v.ofLp (eCol.symm c')
    exact Fintype.sum_equiv eCol _ _ fun c ↦ by simp
  rw [hcomp]
  exact singularValues_isometry_comp_isometry (permLinearIsometryEquiv eRow) B.toEuclideanLin
    (permLinearIsometryEquiv eCol.symm)

private def cutLeftPerm {N : ℕ} {i : Fin (N - 1)} {π : Equiv.Perm (Fin N)}
    (hπ : IsCutPreserving i π) : Equiv.Perm (Fin (i.val + 1)) where
  toFun q := ⟨(π ⟨q.val, by omega⟩).val, by
    have hq : (⟨q.val, by omega⟩ : Fin N).val ≤ i.val := by dsimp; omega
    have h := (hπ ⟨q.val, by omega⟩).mp hq
    omega⟩
  invFun q := ⟨(π.symm ⟨q.val, by omega⟩).val, by
    have hq : (⟨q.val, by omega⟩ : Fin N).val ≤ i.val := by dsimp; omega
    have h : (π.symm ⟨q.val, by omega⟩).val ≤ i.val :=
      (isCutPreserving_inv hπ ⟨q.val, by omega⟩).mp hq
    omega⟩
  left_inv q := by
    apply Fin.ext
    change (π.symm (π ⟨q.val, by omega⟩)).val = q.val
    simp
  right_inv q := by
    apply Fin.ext
    change (π (π.symm ⟨q.val, by omega⟩)).val = q.val
    simp

private def cutRightPerm {N : ℕ} {i : Fin (N - 1)} {π : Equiv.Perm (Fin N)}
    (hπ : IsCutPreserving i π) : Equiv.Perm (Fin (N - i.val - 1)) where
  toFun q := ⟨(π ⟨i.val + 1 + q.val, by omega⟩).val - (i.val + 1), by
    have hlt := (π ⟨i.val + 1 + q.val, by omega⟩).isLt
    omega⟩
  invFun q := ⟨(π.symm ⟨i.val + 1 + q.val, by omega⟩).val - (i.val + 1), by
    have hlt := (π.symm ⟨i.val + 1 + q.val, by omega⟩).isLt
    omega⟩
  left_inv q := by
    apply Fin.ext
    have hgt : ¬(π ⟨i.val + 1 + q.val, by omega⟩).val ≤ i.val := by
      intro hle
      have h := (hπ ⟨i.val + 1 + q.val, by omega⟩).mpr hle
      dsimp at h
      omega
    have hmk : (⟨i.val + 1 + ((π ⟨i.val + 1 + q.val, by omega⟩).val - (i.val + 1)),
        by have := (π ⟨i.val + 1 + q.val, by omega⟩).isLt; omega⟩ : Fin N) =
        π ⟨i.val + 1 + q.val, by omega⟩ := Fin.ext (by dsimp; omega)
    change (π.symm ⟨i.val + 1 + ((π ⟨i.val + 1 + q.val, by omega⟩).val - (i.val + 1)), _⟩).val -
      (i.val + 1) = q.val
    rw [hmk, Equiv.symm_apply_apply]
    dsimp
    omega
  right_inv q := by
    apply Fin.ext
    have hgt : ¬(π.symm ⟨i.val + 1 + q.val, by omega⟩).val ≤ i.val := by
      intro hle
      have h : (⟨i.val + 1 + q.val, by omega⟩ : Fin N).val ≤ i.val :=
        (isCutPreserving_inv hπ ⟨i.val + 1 + q.val, by omega⟩).mpr hle
      dsimp at h
      omega
    have hmk : (⟨i.val + 1 + ((π.symm ⟨i.val + 1 + q.val, by omega⟩).val - (i.val + 1)),
        by have := (π.symm ⟨i.val + 1 + q.val, by omega⟩).isLt; omega⟩ : Fin N) =
        π.symm ⟨i.val + 1 + q.val, by omega⟩ := Fin.ext (by dsimp; omega)
    change (π ⟨i.val + 1 + ((π.symm ⟨i.val + 1 + q.val, by omega⟩).val - (i.val + 1)), _⟩).val -
      (i.val + 1) = q.val
    rw [hmk, Equiv.apply_symm_apply]
    dsimp
    omega

private theorem cutBitEquiv_comp_cutPreserving {N : ℕ} {i : Fin (N - 1)}
    {π : Equiv.Perm (Fin N)} (hπ : IsCutPreserving i π)
    (xL : Fin (i.val + 1) → Bool) (xR : Fin (N - i.val - 1) → Bool) :
    (cutBitEquiv i).symm (xL, xR) ∘ π =
      (cutBitEquiv i).symm (xL ∘ cutLeftPerm hπ, xR ∘ cutRightPerm hπ) := by
  funext q
  simp only [Function.comp_apply, cutBitEquiv_symm_apply]
  by_cases hq : q.val ≤ i.val
  · have hπq : (π q).val ≤ i.val := (hπ q).mp hq
    simp only [hq, hπq, ↓reduceDIte]
    rfl
  · have hπq : ¬(π q).val ≤ i.val := fun h ↦ hq ((hπ q).mpr h)
    simp only [hq, hπq, ↓reduceDIte]
    have hmk : (⟨i.val + 1 + (q.val - (i.val + 1)), by omega⟩ : Fin N) = q :=
      Fin.ext (by dsimp; omega)
    refine congrArg xR (Fin.ext ?_)
    change (π q).val - (i.val + 1) =
      (π ⟨i.val + 1 + (q.val - (i.val + 1)), by omega⟩).val - (i.val + 1)
    rw [hmk]

/-- Entrywise formula for left- and right-multiplying an operator `A` by permutation operators. -/
theorem permOp_mul_mul_permOp_apply {N : ℕ} (πL πR : Equiv.Perm (Fin N))
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    ((permOp πL : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * A *
      (permOp πR : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x =
      A (y ∘ πL) (x ∘ πR.symm) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, permOp_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  have hL : ∀ z : Fin N → Bool, (y = z ∘ πL.symm) ↔ z = y ∘ πL := by
    intro z
    constructor
    · intro h
      funext q
      have := congrFun h (πL q)
      simpa [Function.comp] using this.symm
    · intro h
      funext q
      have := congrFun h (πL.symm q)
      simpa [Function.comp] using this.symm
  simp only [hL, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Left- and right-multiplying by any cut-`i`-preserving permutations leaves the cut-`i` singular
values identically unchanged. -/
theorem cutSingVal_permOp_mul_permOp {N : ℕ} {i : Fin (N - 1)}
    {πL πR : Equiv.Perm (Fin N)} (hL : IsCutPreserving i πL) (hR : IsCutPreserving i πR)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    cutSingVal ((permOp πL : Matrix _ _ ℂ) * A * (permOp πR : Matrix _ _ ℂ)) i =
      cutSingVal A i := by
  let eRow : ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) ≃
      ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) :=
    Equiv.prodCongr
      (Equiv.arrowCongr (cutLeftPerm hL).symm (Equiv.refl Bool))
      (Equiv.arrowCongr (cutLeftPerm (isCutPreserving_inv hR)).symm (Equiv.refl Bool))
  let eCol : ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ≃
      ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) :=
    Equiv.prodCongr
      (Equiv.arrowCongr (cutRightPerm hL).symm (Equiv.refl Bool))
      (Equiv.arrowCongr (cutRightPerm (isCutPreserving_inv hR)).symm (Equiv.refl Bool))
  have hsub : bipartiteMatricize i ((permOp πL : Matrix _ _ ℂ) * A * (permOp πR : Matrix _ _ ℂ)) =
      (bipartiteMatricize i A).submatrix eRow eCol := by
    ext pL pR
    simp only [bipartiteMatricize_apply, Matrix.submatrix_apply, permOp_mul_mul_permOp_apply]
    rw [cutBitEquiv_comp_cutPreserving hL pL.1 pR.1,
      show πR.symm = (πR⁻¹ : Equiv.Perm (Fin N)) from rfl,
      cutBitEquiv_comp_cutPreserving (isCutPreserving_inv hR) pL.2 pR.2]
    rfl
  rw [cutSingVal_eq_singularValues, cutSingVal_eq_singularValues, hsub]
  exact singularValues_submatrix_equiv (bipartiteMatricize i A) eRow eCol

/-- Cut-`i`-preserving permutations leave the exact operator Schmidt rank at cut `i` unchanged. -/
theorem opSchmidtRank_permOp_mul_permOp {N : ℕ} {i : Fin (N - 1)}
    {πL πR : Equiv.Perm (Fin N)} (hL : IsCutPreserving i πL) (hR : IsCutPreserving i πR)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    opSchmidtRank ((permOp πL : Matrix _ _ ℂ) * A * (permOp πR : Matrix _ _ ℂ)) i =
      opSchmidtRank A i := by
  have h1 := support_cutSingVal ((permOp πL : Matrix _ _ ℂ) * A * (permOp πR : Matrix _ _ ℂ)) i
  have h2 := support_cutSingVal A i
  rw [cutSingVal_permOp_mul_permOp hL hR A] at h1
  have hcard := congrArg Finset.card (h1.symm.trans h2)
  simpa [Finset.card_range] using hcard

/-- Cut-`i`-preserving permutations leave the `ε`-cutoff bond dimension at cut `i` unchanged. -/
theorem epsBondDim_permOp_mul_permOp {N : ℕ} {i : Fin (N - 1)}
    {πL πR : Equiv.Perm (Fin N)} (hL : IsCutPreserving i πL) (hR : IsCutPreserving i πR)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) :
    epsBondDim ((permOp πL : Matrix _ _ ℂ) * A * (permOp πR : Matrix _ _ ℂ)) ε i =
      epsBondDim A ε i :=
  epsBondDim_eq_of_cutSingVal_eq (cutSingVal_permOp_mul_permOp hL hR A) ε

/-- Lift an operator acting solely on the left qubits `{0, ..., i}` to all `N` qubits. -/
@[expose] def liftLeftOp {N : ℕ} (i : Fin (N - 1))
    (U : Matrix (Fin (i.val + 1) → Bool) (Fin (i.val + 1) → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x ↦
    if (cutBitEquiv i y).2 = (cutBitEquiv i x).2 then
      U (cutBitEquiv i y).1 (cutBitEquiv i x).1
    else 0

/-- Lift an operator acting solely on the right qubits `{i + 1, ..., N - 1}` to all `N` qubits. -/
@[expose] def liftRightOp {N : ℕ} (i : Fin (N - 1))
    (V : Matrix (Fin (N - i.val - 1) → Bool) (Fin (N - i.val - 1) → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x ↦
    if (cutBitEquiv i y).1 = (cutBitEquiv i x).1 then
      V (cutBitEquiv i y).2 (cutBitEquiv i x).2
    else 0

private noncomputable def unitaryMatrixIso {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix.unitaryGroup α ℂ) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toLinearEquiv :=
    { toFun := W.1.toEuclideanLin
      invFun := (W⁻¹).1.toEuclideanLin
      left_inv := fun v ↦ by
        ext a
        change ((W⁻¹).1 *ᵥ (W.1 *ᵥ v.ofLp)) a = v.ofLp a
        rw [Matrix.mulVec_mulVec]
        have hmul : (W⁻¹).1 * W.1 = 1 := congrArg Subtype.val (inv_mul_cancel W)
        rw [hmul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        ext a
        change (W.1 *ᵥ ((W⁻¹).1 *ᵥ v.ofLp)) a = v.ofLp a
        rw [Matrix.mulVec_mulVec]
        have hmul : W.1 * (W⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel W)
        rw [hmul, Matrix.one_mulVec]
      map_add' := W.1.toEuclideanLin.map_add'
      map_smul' := W.1.toEuclideanLin.map_smul' }
  norm_map' v := by
    change ‖W.1.toEuclideanLin v‖ = ‖v‖
    have hinner : inner ℂ (W.1.toEuclideanLin v) (W.1.toEuclideanLin v) = inner ℂ v v := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm, dotProduct_comm v.ofLp]
      change star (W.1 *ᵥ v.ofLp) ⬝ᵥ (W.1 *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ v.ofLp
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hunit : W.1ᴴ * W.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp W.2
      rw [hunit, Matrix.one_mulVec]
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    nlinarith [norm_nonneg (W.1.toEuclideanLin v), norm_nonneg v]

private theorem toEuclideanLin_mul {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v a
  change ((A * B) *ᵥ v.ofLp) a = (A *ᵥ (B *ᵥ v.ofLp)) a
  rw [Matrix.mulVec_mulVec]

/-- Left-multiplying `A` by any unitary supported on qubits `{0, ..., i}` preserves all cut-`i`
singular values identically. -/
theorem cutSingVal_liftLeftOp_mul {N : ℕ} (i : Fin (N - 1))
    (U : Matrix.unitaryGroup (Fin (i.val + 1) → Bool) ℂ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    cutSingVal (liftLeftOp i U.1 * A) i = cutSingVal A i := by
  let UM : Matrix (Fin (i.val + 1) → Bool) (Fin (i.val + 1) → Bool) ℂ := U.1
  let W : Matrix ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool))
      ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) ℂ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then UM p.1 q.1 else 0
  have hW : W ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [W, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (i.val + 1) → Bool,
        ∑ b : Fin (i.val + 1) → Bool,
          (if p.2 = b then UM p.1 a else 0) * star (if q.2 = b then UM q.1 a else 0) =
        if p.2 = q.2 then UM p.1 a * star (UM q.1 a) else 0 := by
      intro a
      simp only [apply_ite star, star_zero, mul_ite, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    by_cases hpq : p.2 = q.2
    · simp only [hpq, ↓reduceIte]
      have hU : (UM * star UM) p.1 q.1 = (1 : Matrix _ _ ℂ) p.1 q.1 := by
        exact congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) p.1) q.1
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hU
      rw [hU]
      by_cases h1 : p.1 = q.1
      · simp [Prod.ext h1 hpq]
      · have hne : p ≠ q := fun heq ↦ h1 (congrArg Prod.fst heq)
        simp [h1, hne]
    · have hne : p ≠ q := fun heq ↦ hpq (congrArg Prod.snd heq)
      simp [hpq, hne]
  have hfac : bipartiteMatricize i (liftLeftOp i UM * A) = W * bipartiteMatricize i A := by
    ext pL pR
    simp only [bipartiteMatricize_apply, Matrix.mul_apply, liftLeftOp, W, Matrix.of_apply]
    have hL : ∑ z : Fin N → Bool,
        (if ((cutBitEquiv i) ((cutBitEquiv i).symm (pL.1, pR.1))).2 = ((cutBitEquiv i) z).2 then
          UM ((cutBitEquiv i) ((cutBitEquiv i).symm (pL.1, pR.1))).1 ((cutBitEquiv i) z).1
        else 0) * A z ((cutBitEquiv i).symm (pL.2, pR.2)) =
        ∑ q : (Fin (i.val + 1) → Bool) × (Fin (N - i.val - 1) → Bool),
          (if pR.1 = q.2 then UM pL.1 q.1 else 0) *
            A ((cutBitEquiv i).symm q) ((cutBitEquiv i).symm (pL.2, pR.2)) := by
      refine Fintype.sum_equiv (cutBitEquiv i) _ _ fun z ↦ ?_
      simp
    rw [hL, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun zL _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [cutSingVal_eq_singularValues, cutSingVal_eq_singularValues]
  change (bipartiteMatricize i (liftLeftOp i UM * A)).toEuclideanLin.singularValues = _
  rw [hfac, toEuclideanLin_mul]
  have hiso : (unitaryMatrixIso ⟨W, hW⟩).toLinearMap = W.toEuclideanLin := rfl
  have hres := singularValues_isometry_comp_isometry (unitaryMatrixIso ⟨W, hW⟩)
    (bipartiteMatricize i A).toEuclideanLin (LinearIsometryEquiv.refl ℂ _)
  simpa [hiso] using hres

/-- Right-multiplying `A` by any unitary supported on qubits `{i + 1, ..., N - 1}` preserves all
cut-`i` singular values identically. -/
theorem cutSingVal_mul_liftRightOp {N : ℕ} (i : Fin (N - 1))
    (V : Matrix.unitaryGroup (Fin (N - i.val - 1) → Bool) ℂ)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    cutSingVal (A * liftRightOp i V.1) i = cutSingVal A i := by
  let VM : Matrix (Fin (N - i.val - 1) → Bool) (Fin (N - i.val - 1) → Bool) ℂ := V.1
  let W : Matrix ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool))
      ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then VM p.2 q.2 else 0
  have hW : W ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [W, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (N - i.val - 1) → Bool,
        ∑ b : Fin (N - i.val - 1) → Bool,
          (if p.1 = a then VM p.2 b else 0) * star (if q.1 = a then VM q.2 b else 0) =
        if p.1 = a ∧ q.1 = a then ∑ b, VM p.2 b * star (VM q.2 b) else 0 := by
      intro a
      by_cases h1 : p.1 = a <;> by_cases h2 : q.1 = a <;> simp [h1, h2]
    simp_rw [hinner]
    by_cases hpq : p.1 = q.1
    · have hcond : ∀ a, (p.1 = a ∧ q.1 = a) ↔ a = p.1 := fun a ↦ by
        constructor
        · rintro ⟨h1, _⟩; exact h1.symm
        · rintro rfl; exact ⟨rfl, hpq.symm⟩
      simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hV : (VM * star VM) p.2 q.2 = (1 : Matrix _ _ ℂ) p.2 q.2 := by
        exact congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) p.2) q.2
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hV
      rw [hV]
      by_cases h2 : p.2 = q.2
      · simp [Prod.ext hpq h2]
      · have hne : p ≠ q := fun heq ↦ h2 (congrArg Prod.snd heq)
        simp [h2, hne]
    · have hcond : ∀ a, ¬(p.1 = a ∧ q.1 = a) := fun a ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)
      have hne : p ≠ q := fun heq ↦ hpq (congrArg Prod.fst heq)
      simp [hcond, hne]
  have hfac : bipartiteMatricize i (A * liftRightOp i VM) = bipartiteMatricize i A * W := by
    ext pL pR
    simp only [bipartiteMatricize_apply, Matrix.mul_apply, liftRightOp, W, Matrix.of_apply]
    have hL0 : ∑ z : Fin N → Bool,
        A ((cutBitEquiv i).symm (pL.1, pR.1)) z *
          (if ((cutBitEquiv i) z).1 = ((cutBitEquiv i) ((cutBitEquiv i).symm (pL.2, pR.2))).1 then
            VM ((cutBitEquiv i) z).2 ((cutBitEquiv i) ((cutBitEquiv i).symm (pL.2, pR.2))).2
          else 0) =
        ∑ q : (Fin (i.val + 1) → Bool) × (Fin (N - i.val - 1) → Bool),
          A ((cutBitEquiv i).symm (pL.1, pR.1)) ((cutBitEquiv i).symm q) *
            (if q.1 = pL.2 then VM q.2 pR.2 else 0) := by
      refine Fintype.sum_equiv (cutBitEquiv i) _ _ fun z ↦ ?_
      simp
    rw [hL0, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : ∑ zL : Fin (i.val + 1) → Bool, ∑ zR : Fin (N - i.val - 1) → Bool,
        A ((cutBitEquiv i).symm (pL.1, pR.1)) ((cutBitEquiv i).symm (zL, zR)) *
          (if zL = pL.2 then VM zR pR.2 else 0) =
        ∑ zR : Fin (N - i.val - 1) → Bool,
          A ((cutBitEquiv i).symm (pL.1, pR.1)) ((cutBitEquiv i).symm (pL.2, zR)) *
            VM zR pR.2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zR _ ↦ ?_
      simp [mul_ite, mul_zero]
    have hR : ∑ zR1 : Fin (N - i.val - 1) → Bool, ∑ zR2 : Fin (N - i.val - 1) → Bool,
        A ((cutBitEquiv i).symm (pL.1, zR1)) ((cutBitEquiv i).symm (pL.2, zR2)) *
          (if zR1 = pR.1 then VM zR2 pR.2 else 0) =
        ∑ zR2 : Fin (N - i.val - 1) → Bool,
          A ((cutBitEquiv i).symm (pL.1, pR.1)) ((cutBitEquiv i).symm (pL.2, zR2)) *
            VM zR2 pR.2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zR2 _ ↦ ?_
      simp [mul_ite, mul_zero]
    exact hL.trans hR.symm
  rw [cutSingVal_eq_singularValues, cutSingVal_eq_singularValues]
  change (bipartiteMatricize i (A * liftRightOp i VM)).toEuclideanLin.singularValues = _
  rw [hfac, toEuclideanLin_mul]
  have hiso : (unitaryMatrixIso ⟨W, hW⟩).toLinearMap = W.toEuclideanLin := rfl
  have hres := singularValues_isometry_comp_isometry (LinearIsometryEquiv.refl ℂ _)
    (bipartiteMatricize i A).toEuclideanLin (unitaryMatrixIso ⟨W, hW⟩)
  simpa [hiso] using hres

/-! ### Swap Sides, Swap Locality, and Appendix A.1 Parallel Batch Independence -/

/-- Candidate swap placement options tested at bond `(i, i + 1)` during unswapping
(Algorithm 1 line 135, Appendix A.1). -/
inductive SwapSide : Type
  | none
  | left
  | right
  | both
  deriving DecidableEq, Repr

/-- Left permutation applied by `SwapSide` at bond `i`. -/
@[expose] def swapSideLeftPerm {N : ℕ} (i : Fin (N - 1)) : SwapSide → Equiv.Perm (Fin N)
  | .none => 1
  | .left => Equiv.swap (leftSite i) (rightSite i)
  | .right => 1
  | .both => Equiv.swap (leftSite i) (rightSite i)

/-- Left swap permutation for `.none` is the identity. -/
theorem swapSideLeftPerm_none {N : ℕ} (i : Fin (N - 1)) :
    swapSideLeftPerm i .none = 1 := by rfl

/-- Left swap permutation for `.left` is the adjacent transposition on bond `i`. -/
theorem swapSideLeftPerm_left {N : ℕ} (i : Fin (N - 1)) :
    swapSideLeftPerm i .left = Equiv.swap (leftSite i) (rightSite i) := by rfl

/-- Left swap permutation for `.right` is the identity. -/
theorem swapSideLeftPerm_right {N : ℕ} (i : Fin (N - 1)) :
    swapSideLeftPerm i .right = 1 := by rfl

/-- Left swap permutation for `.both` is the adjacent transposition on bond `i`. -/
theorem swapSideLeftPerm_both {N : ℕ} (i : Fin (N - 1)) :
    swapSideLeftPerm i .both = Equiv.swap (leftSite i) (rightSite i) := by rfl

/-- Right permutation applied by `SwapSide` at bond `i`. -/
@[expose] def swapSideRightPerm {N : ℕ} (i : Fin (N - 1)) : SwapSide → Equiv.Perm (Fin N)
  | .none => 1
  | .left => 1
  | .right => Equiv.swap (leftSite i) (rightSite i)
  | .both => Equiv.swap (leftSite i) (rightSite i)

/-- Right swap permutation for `.none` is the identity. -/
theorem swapSideRightPerm_none {N : ℕ} (i : Fin (N - 1)) :
    swapSideRightPerm i .none = 1 := by rfl

/-- Right swap permutation for `.left` is the identity. -/
theorem swapSideRightPerm_left {N : ℕ} (i : Fin (N - 1)) :
    swapSideRightPerm i .left = 1 := by rfl

/-- Right swap permutation for `.right` is the adjacent transposition on bond `i`. -/
theorem swapSideRightPerm_right {N : ℕ} (i : Fin (N - 1)) :
    swapSideRightPerm i .right = Equiv.swap (leftSite i) (rightSite i) := by rfl

/-- Right swap permutation for `.both` is the adjacent transposition on bond `i`. -/
theorem swapSideRightPerm_both {N : ℕ} (i : Fin (N - 1)) :
    swapSideRightPerm i .both = Equiv.swap (leftSite i) (rightSite i) := by rfl

/-- Apply a nearest-neighbor SWAP at bond `i` on the chosen `side` (`ApplySwap` in Algorithm 1
line 136). -/
@[expose] noncomputable def applySwapSide {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (s : SwapSide) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ) * M *
    (permOp (swapSideRightPerm i s) : Matrix _ _ ℂ)

/-- Matrix product formula for `applySwapSide`. -/
theorem applySwapSide_eq {N : ℕ} (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (i : Fin (N - 1)) (s : SwapSide) :
    applySwapSide M i s =
      (permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ) * M *
        (permOp (swapSideRightPerm i s) : Matrix _ _ ℂ) := by rfl

/-- Group composition on `SwapSide` (`ℤ/2 × ℤ/2`). -/
@[expose] def SwapSide.xor : SwapSide → SwapSide → SwapSide
  | .none, t => t
  | t, .none => t
  | .left, .left => .none
  | .right, .right => .none
  | .both, .both => .none
  | .left, .right => .both
  | .right, .left => .both
  | .left, .both => .right
  | .both, .left => .right
  | .right, .both => .left
  | .both, .right => .left

/-- `applySwapSide` is self-inverting: recovering `M` from `applySwapSide M i s` multiplies by
the same left and right swap permutations (Eq. (1)). -/
theorem applySwapSide_eq_decomp {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (s : SwapSide) :
    M = (permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ) * applySwapSide M i s *
      (permOp (swapSideRightPerm i s) : Matrix _ _ ℂ) := by
  have hL : swapSideLeftPerm i s * swapSideLeftPerm i s = 1 := by
    cases s <;> simp [swapSideLeftPerm]
  have hR : swapSideRightPerm i s * swapSideRightPerm i s = 1 := by
    cases s <;> simp [swapSideRightPerm]
  unfold applySwapSide
  calc
    M = 1 * M * 1 := by simp
    _ = (permOp (swapSideLeftPerm i s * swapSideLeftPerm i s) : Matrix _ _ ℂ) * M *
          (permOp (swapSideRightPerm i s * swapSideRightPerm i s) : Matrix _ _ ℂ) := by
          rw [hL, hR, permOp_matrix_one]
    _ = _ := by
          rw [← permOp_matrix_mul, ← permOp_matrix_mul]
          simp [Matrix.mul_assoc]

/-- Composing two `applySwapSide` actions at the same bond `i` follows the Klein four-group
`SwapSide.xor`. -/
theorem applySwapSide_applySwapSide_same {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (s t : SwapSide) :
    applySwapSide (applySwapSide M i s) i t = applySwapSide M i (s.xor t) := by
  have hL : swapSideLeftPerm i t * swapSideLeftPerm i s = swapSideLeftPerm i (s.xor t) := by
    cases s <;> cases t <;> simp [SwapSide.xor, swapSideLeftPerm]
  have hR : swapSideRightPerm i s * swapSideRightPerm i t = swapSideRightPerm i (s.xor t) := by
    cases s <;> cases t <;> simp [SwapSide.xor, swapSideRightPerm]
  unfold applySwapSide
  calc
    (permOp (swapSideLeftPerm i t) : Matrix _ _ ℂ) *
        ((permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ) * M *
          (permOp (swapSideRightPerm i s) : Matrix _ _ ℂ)) *
        (permOp (swapSideRightPerm i t) : Matrix _ _ ℂ)
      = ((permOp (swapSideLeftPerm i t) : Matrix _ _ ℂ) *
          (permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ)) * M *
        ((permOp (swapSideRightPerm i s) : Matrix _ _ ℂ) *
          (permOp (swapSideRightPerm i t) : Matrix _ _ ℂ)) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [permOp_matrix_mul, permOp_matrix_mul, hL, hR]

/-- **Swap Locality**: applying any SWAP variant at bond `j ≠ i` leaves the singular values
at cut `i` completely unchanged. -/
theorem cutSingVal_applySwapSide_ne {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) {i j : Fin (N - 1)} (hne : j ≠ i)
    (s : SwapSide) :
    cutSingVal (applySwapSide M j s) i = cutSingVal M i := by
  have hL : IsCutPreserving i (swapSideLeftPerm j s) := by
    cases s <;> first | exact isCutPreserving_one i | exact isCutPreserving_swap_ne hne
  have hR : IsCutPreserving i (swapSideRightPerm j s) := by
    cases s <;> first | exact isCutPreserving_one i | exact isCutPreserving_swap_ne hne
  exact cutSingVal_permOp_mul_permOp hL hR M

/-- Swap Locality for exact operator Schmidt rank. -/
theorem opSchmidtRank_applySwapSide_ne {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) {i j : Fin (N - 1)} (hne : j ≠ i)
    (s : SwapSide) :
    opSchmidtRank (applySwapSide M j s) i = opSchmidtRank M i := by
  have hL : IsCutPreserving i (swapSideLeftPerm j s) := by
    cases s <;> first | exact isCutPreserving_one i | exact isCutPreserving_swap_ne hne
  have hR : IsCutPreserving i (swapSideRightPerm j s) := by
    cases s <;> first | exact isCutPreserving_one i | exact isCutPreserving_swap_ne hne
  exact opSchmidtRank_permOp_mul_permOp hL hR M

/-- Swap Locality for `ε`-cutoff bond dimension. -/
theorem epsBondDim_applySwapSide_ne {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) {i j : Fin (N - 1)} (hne : j ≠ i)
    (s : SwapSide) :
    epsBondDim (applySwapSide M j s) ε i = epsBondDim M ε i :=
  epsBondDim_eq_of_cutSingVal_eq (cutSingVal_applySwapSide_ne M hne s) ε

/-- Two non-adjacent bonds (`|i - j| ≥ 2`) have commuting adjacent SWAP permutations. -/
theorem swap_comm_of_nonAdj {N : ℕ} {i j : Fin (N - 1)}
    (h : 2 ≤ Int.natAbs ((i.val : ℤ) - j.val)) :
    Equiv.swap (leftSite i) (rightSite i) * Equiv.swap (leftSite j) (rightSite j) =
      Equiv.swap (leftSite j) (rightSite j) * Equiv.swap (leftSite i) (rightSite i) := by
  apply Equiv.Perm.Disjoint.commute
  intro q
  by_cases h1 : q = leftSite i ∨ q = rightSite i
  · right
    have hne1 : q ≠ leftSite j := by
      rcases h1 with rfl | rfl <;> intro heq <;>
        have := congrArg Fin.val heq <;> simp only [leftSite_val, rightSite_val] at this <;> omega
    have hne2 : q ≠ rightSite j := by
      rcases h1 with rfl | rfl <;> intro heq <;>
        have := congrArg Fin.val heq <;> simp only [leftSite_val, rightSite_val] at this <;> omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  · left
    push Not at h1
    exact Equiv.swap_apply_of_ne_of_ne h1.1 h1.2

/-- Swaps on non-adjacent bonds (`|i - j| ≥ 2`) commute for any choice of sides. -/
theorem applySwapSide_comm_of_nonAdj {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) {i j : Fin (N - 1)}
    (h : 2 ≤ Int.natAbs ((i.val : ℤ) - j.val)) (s t : SwapSide) :
    applySwapSide (applySwapSide M i s) j t = applySwapSide (applySwapSide M j t) i s := by
  have hL : swapSideLeftPerm j t * swapSideLeftPerm i s =
      swapSideLeftPerm i s * swapSideLeftPerm j t := by
    cases s <;> cases t <;>
      simp only [swapSideLeftPerm, one_mul, mul_one] <;>
      exact (swap_comm_of_nonAdj h).symm
  have hR : swapSideRightPerm i s * swapSideRightPerm j t =
      swapSideRightPerm j t * swapSideRightPerm i s := by
    cases s <;> cases t <;>
      simp only [swapSideRightPerm, one_mul, mul_one] <;>
      exact swap_comm_of_nonAdj h
  unfold applySwapSide
  calc
    (permOp (swapSideLeftPerm j t) : Matrix _ _ ℂ) *
        ((permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ) * M *
          (permOp (swapSideRightPerm i s) : Matrix _ _ ℂ)) *
        (permOp (swapSideRightPerm j t) : Matrix _ _ ℂ)
      = ((permOp (swapSideLeftPerm j t) : Matrix _ _ ℂ) *
          (permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ)) * M *
        ((permOp (swapSideRightPerm i s) : Matrix _ _ ℂ) *
          (permOp (swapSideRightPerm j t) : Matrix _ _ ℂ)) := by simp [Matrix.mul_assoc]
    _ = ((permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ) *
          (permOp (swapSideLeftPerm j t) : Matrix _ _ ℂ)) * M *
        ((permOp (swapSideRightPerm j t) : Matrix _ _ ℂ) *
          (permOp (swapSideRightPerm i s) : Matrix _ _ ℂ)) := by
          rw [permOp_matrix_mul, permOp_matrix_mul, permOp_matrix_mul, permOp_matrix_mul, hL, hR]
    _ = _ := by simp [Matrix.mul_assoc]

/-- A set of bond indices is non-overlapping if distinct bonds have disjoint qubit endpoints
(`|i - j| ≥ 2`, Appendix A.1). -/
@[expose] def IsNonOverlapping {N : ℕ} (S : Finset (Fin (N - 1))) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ Int.natAbs ((i.val : ℤ) - j.val)

/-- Every subset of a non-overlapping bond set is non-overlapping. -/
theorem IsNonOverlapping.subset {N : ℕ} {S T : Finset (Fin (N - 1))}
    (hT : IsNonOverlapping T) (hST : S ⊆ T) : IsNonOverlapping S :=
  fun i hi j hj hne ↦ hT i (hST hi) j (hST hj) hne

/-- The even-parity bond set `{(0,1), (2,3), ...}` (Appendix A.1). -/
@[expose] def evenBonds (N : ℕ) : Finset (Fin (N - 1)) :=
  Finset.univ.filter fun i ↦ i.val % 2 = 0

/-- The odd-parity bond set `{(1,2), (3,4), ...}` (Appendix A.1). -/
@[expose] def oddBonds (N : ℕ) : Finset (Fin (N - 1)) :=
  Finset.univ.filter fun i ↦ i.val % 2 = 1

/-- Even bonds are pairwise non-overlapping (Appendix A.1). -/
theorem isNonOverlapping_evenBonds (N : ℕ) : IsNonOverlapping (evenBonds N) := by
  intro i hi j hj hne
  simp only [evenBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hv : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  omega

/-- Odd bonds are pairwise non-overlapping (Appendix A.1). -/
theorem isNonOverlapping_oddBonds (N : ℕ) : IsNonOverlapping (oddBonds N) := by
  intro i hi j hj hne
  simp only [oddBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hv : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  omega

/-- Even and odd bonds are disjoint. -/
theorem disjoint_evenBonds_oddBonds (N : ℕ) : Disjoint (evenBonds N) (oddBonds N) := by
  rw [Finset.disjoint_left]
  intro i hi ho
  simp only [evenBonds, oddBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hi ho
  omega

/-- Even and odd bonds partition all `N - 1` nearest-neighbor bonds (Appendix A.1). -/
theorem evenBonds_union_oddBonds (N : ℕ) : evenBonds N ∪ oddBonds N = Finset.univ := by
  ext i
  simp only [Finset.mem_union, evenBonds, oddBonds, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  omega

/-- The even bond batch has size at most `⌊N / 2⌋` (Appendix A.1 line 304). -/
theorem card_evenBonds_le (N : ℕ) : (evenBonds N).card ≤ N / 2 := by
  have hsub : (evenBonds N).image (fun i : Fin (N - 1) ↦ i.val / 2) ⊆ Finset.range (N / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    simp only [evenBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun i : Fin (N - 1) ↦ i.val / 2) (evenBonds N : Set (Fin (N - 1))) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, evenBonds, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    dsimp only at hab
    exact Fin.ext (by omega)
  calc
    (evenBonds N).card = ((evenBonds N).image fun i : Fin (N - 1) ↦ i.val / 2).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / 2)).card := Finset.card_le_card hsub
    _ = N / 2 := Finset.card_range _

/-- The odd bond batch also has size at most `⌊N / 2⌋` (Appendix A.1 line 304). -/
theorem card_oddBonds_le (N : ℕ) : (oddBonds N).card ≤ N / 2 := by
  have hsub : (oddBonds N).image (fun i : Fin (N - 1) ↦ i.val / 2) ⊆ Finset.range (N / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    simp only [oddBonds, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun i : Fin (N - 1) ↦ i.val / 2) (oddBonds N : Set (Fin (N - 1))) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, oddBonds, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    dsimp only at hab
    exact Fin.ext (by omega)
  calc
    (oddBonds N).card = ((oddBonds N).image fun i : Fin (N - 1) ↦ i.val / 2).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / 2)).card := Finset.card_le_card hsub
    _ = N / 2 := Finset.card_range _

/-- Product of adjacent SWAP permutations over a finite set of bonds `S`. -/
def batchSwapPerm {N : ℕ} (S : Finset (Fin (N - 1))) : Equiv.Perm (Fin N) :=
  ((S.sort (· ≤ ·)).map fun i ↦ Equiv.swap (leftSite i) (rightSite i)).prod

private theorem list_prod_swap_comm_mem {N : ℕ} (l : List (Fin (N - 1))) (i : Fin (N - 1))
    (h : ∀ j ∈ l, 2 ≤ Int.natAbs ((i.val : ℤ) - j.val)) :
    Equiv.swap (leftSite i) (rightSite i) *
      (l.map fun j ↦ Equiv.swap (leftSite j) (rightSite j)).prod =
    (l.map fun j ↦ Equiv.swap (leftSite j) (rightSite j)).prod *
      Equiv.swap (leftSite i) (rightSite i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := swap_comm_of_nonAdj (h a (List.mem_cons_self ..))
    have ht := ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    rw [← mul_assoc, ha, mul_assoc, ht, ← mul_assoc]

private theorem list_prod_perm_of_nonOverlapping {N : ℕ} {l₁ l₂ : List (Fin (N - 1))}
    (hperm : l₁.Perm l₂)
    (hno : ∀ i ∈ l₁, ∀ j ∈ l₁, i ≠ j → 2 ≤ Int.natAbs ((i.val : ℤ) - j.val)) :
    (l₁.map fun i ↦ Equiv.swap (leftSite i) (rightSite i)).prod =
      (l₂.map fun i ↦ Equiv.swap (leftSite i) (rightSite i)).prod := by
  induction hperm with
  | nil => rfl
  | cons a hp ih =>
    simp only [List.map_cons, List.prod_cons]
    congr 1
    exact ih fun i hi j hj hne ↦
      hno i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hne
  | swap a b t =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    by_cases hab : a = b
    · subst hab; rfl
    · have hcomm := swap_comm_of_nonAdj (hno b (List.mem_cons_self ..) a
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Ne.symm hab))
      rw [hcomm]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    refine (ih₁ hno).trans (ih₂ ?_)
    intro i hi j hj hne
    exact hno i (hp₁.mem_iff.mpr hi) j (hp₁.mem_iff.mpr hj) hne

/-- For any non-overlapping bond set `S` and `i ∈ S`, `batchSwapPerm S` factors out the swap at `i`
on the left. -/
theorem batchSwapPerm_eq_swap_mul_erase {N : ℕ} {S : Finset (Fin (N - 1))}
    (hS : IsNonOverlapping S) {i : Fin (N - 1)} (hi : i ∈ S) :
    batchSwapPerm S = Equiv.swap (leftSite i) (rightSite i) * batchSwapPerm (S.erase i) := by
  unfold batchSwapPerm
  have hperm : (S.sort (· ≤ ·)).Perm (i :: (S.erase i).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr ?_
    · rw [List.nodup_cons]
      exact ⟨by simp [Finset.mem_sort], Finset.sort_nodup _ _⟩
    · intro x
      simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · simp [hxi]
  have hno : ∀ a ∈ S.sort (· ≤ ·), ∀ b ∈ S.sort (· ≤ ·), a ≠ b →
      2 ≤ Int.natAbs ((a.val : ℤ) - b.val) := by
    intro a ha b hb hab
    exact hS a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb) hab
  rw [list_prod_perm_of_nonOverlapping hperm hno, List.map_cons, List.prod_cons]

/-- For any non-overlapping bond set `S` and `i ∈ S`, `batchSwapPerm S` also factors out the swap
at `i` on the right. -/
theorem batchSwapPerm_eq_erase_mul_swap {N : ℕ} {S : Finset (Fin (N - 1))}
    (hS : IsNonOverlapping S) {i : Fin (N - 1)} (hi : i ∈ S) :
    batchSwapPerm S = batchSwapPerm (S.erase i) * Equiv.swap (leftSite i) (rightSite i) := by
  rw [batchSwapPerm_eq_swap_mul_erase hS hi]
  exact list_prod_swap_comm_mem _ i fun j hj ↦ by
    have hj' := (Finset.mem_sort _).mp hj
    rw [Finset.mem_erase] at hj'
    exact hS i hi j hj'.2 hj'.1.symm

/-- `batchSwapPerm S` is self-inverse whenever `S` is non-overlapping. -/
theorem batchSwapPerm_mul_self {N : ℕ} {S : Finset (Fin (N - 1))} (hS : IsNonOverlapping S) :
    batchSwapPerm S * batchSwapPerm S = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [batchSwapPerm]
  | insert a s ha ih =>
    have hins : a ∈ insert a s := Finset.mem_insert_self a s
    have herase : (insert a s).erase a = s := Finset.erase_insert ha
    have hs : IsNonOverlapping s := hS.subset (Finset.subset_insert a s)
    rw [batchSwapPerm_eq_swap_mul_erase hS hins, herase]
    conv_rhs => rw [← ih hs]
    have hcomm : Equiv.swap (leftSite a) (rightSite a) * batchSwapPerm s =
        batchSwapPerm s * Equiv.swap (leftSite a) (rightSite a) :=
      list_prod_swap_comm_mem (s.sort (· ≤ ·)) a fun j hj ↦
        hS a hins j (Finset.mem_insert_of_mem ((Finset.mem_sort _).mp hj))
          (fun heq ↦ ha (heq ▸ (Finset.mem_sort _).mp hj))
    calc
      Equiv.swap (leftSite a) (rightSite a) * batchSwapPerm s *
          (Equiv.swap (leftSite a) (rightSite a) * batchSwapPerm s)
        = Equiv.swap (leftSite a) (rightSite a) *
            ((batchSwapPerm s * Equiv.swap (leftSite a) (rightSite a)) * batchSwapPerm s) := by
            simp [mul_assoc]
      _ = (Equiv.swap (leftSite a) (rightSite a) * Equiv.swap (leftSite a) (rightSite a)) *
            (batchSwapPerm s * batchSwapPerm s) := by
            rw [← hcomm]; simp [mul_assoc]
      _ = batchSwapPerm s * batchSwapPerm s := by rw [Equiv.swap_mul_self, one_mul]

/-- The empty bond set yields the identity permutation. -/
theorem batchSwapPerm_empty {N : ℕ} :
    batchSwapPerm (∅ : Finset (Fin (N - 1))) = 1 := by
  simp [batchSwapPerm]

/-- If `i ∉ S`, then `batchSwapPerm S` preserves cut `i`. -/
theorem isCutPreserving_batchSwapPerm_of_not_mem {N : ℕ} {S : Finset (Fin (N - 1))}
    {i : Fin (N - 1)} (hi : i ∉ S) :
    IsCutPreserving i (batchSwapPerm S) := by
  unfold batchSwapPerm
  have hmem : ∀ j ∈ S.sort (· ≤ ·), j ≠ i := fun j hj heq ↦
    hi (heq ▸ (Finset.mem_sort _).mp hj)
  generalize S.sort (· ≤ ·) = l at hmem
  induction l with
  | nil => exact isCutPreserving_one i
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact isCutPreserving_mul (isCutPreserving_swap_ne (hmem a (List.mem_cons_self ..)))
      (ih fun j hj ↦ hmem j (List.mem_cons_of_mem _ hj))

/-- Apply a parallel batch of per-bond swap choices `choice : Fin (N - 1) → SwapSide` across all
bonds in `S` simultaneously (Appendix A.1). -/
@[expose] noncomputable def applyBatchChoice {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (S : Finset (Fin (N - 1)))
    (choice : Fin (N - 1) → SwapSide) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let SL := S.filter fun j ↦ choice j = .left ∨ choice j = .both
  let SR := S.filter fun j ↦ choice j = .right ∨ choice j = .both
  (permOp (batchSwapPerm SL) : Matrix _ _ ℂ) * M * (permOp (batchSwapPerm SR) : Matrix _ _ ℂ)

/-- Matrix product formula for `applyBatchChoice`. -/
theorem applyBatchChoice_eq {N : ℕ} (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (S : Finset (Fin (N - 1))) (choice : Fin (N - 1) → SwapSide) :
    applyBatchChoice M S choice =
      (permOp (batchSwapPerm (S.filter fun j ↦ choice j = .left ∨ choice j = .both)) :
        Matrix _ _ ℂ) * M *
      (permOp (batchSwapPerm (S.filter fun j ↦ choice j = .right ∨ choice j = .both)) :
        Matrix _ _ ℂ) := by rfl

/-- **Appendix A.1 Parallel Batch Independence Theorem**: for any non-overlapping bond set `S`
(in particular `evenBonds N` or `oddBonds N`) and any per-bond swap choices `choice`, applying all
swaps in `S` simultaneously produces at every bond `i ∈ S` the **exact same** singular values as
applying only the individual swap at `i`, and leaves every bond `k ∉ S` unchanged. -/
theorem cutSingVal_applyBatchChoice {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) {S : Finset (Fin (N - 1))}
    (hS : IsNonOverlapping S) (choice : Fin (N - 1) → SwapSide) (i : Fin (N - 1)) :
    cutSingVal (applyBatchChoice M S choice) i =
      if i ∈ S then cutSingVal (applySwapSide M i (choice i)) i else cutSingVal M i := by
  let SL := S.filter fun j ↦ choice j = .left ∨ choice j = .both
  let SR := S.filter fun j ↦ choice j = .right ∨ choice j = .both
  have hSL : IsNonOverlapping SL := hS.subset (Finset.filter_subset _ S)
  have hSR : IsNonOverlapping SR := hS.subset (Finset.filter_subset _ S)
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hLfac :
        batchSwapPerm SL = batchSwapPerm (SL.erase i) * swapSideLeftPerm i (choice i) := by
      cases hc : choice i
      · have hnot : i ∉ SL := by simp [SL, hc]
        rw [Finset.erase_eq_of_notMem hnot, swapSideLeftPerm, mul_one]
      · have hmem : i ∈ SL := by simp [SL, hi, hc]
        exact batchSwapPerm_eq_erase_mul_swap hSL hmem
      · have hnot : i ∉ SL := by simp [SL, hc]
        rw [Finset.erase_eq_of_notMem hnot, swapSideLeftPerm, mul_one]
      · have hmem : i ∈ SL := by simp [SL, hi, hc]
        exact batchSwapPerm_eq_erase_mul_swap hSL hmem
    have hRfac :
        batchSwapPerm SR = swapSideRightPerm i (choice i) * batchSwapPerm (SR.erase i) := by
      cases hc : choice i
      · have hnot : i ∉ SR := by simp [SR, hc]
        rw [Finset.erase_eq_of_notMem hnot, swapSideRightPerm, one_mul]
      · have hnot : i ∉ SR := by simp [SR, hc]
        rw [Finset.erase_eq_of_notMem hnot, swapSideRightPerm, one_mul]
      · have hmem : i ∈ SR := by simp [SR, hi, hc]
        exact batchSwapPerm_eq_swap_mul_erase hSR hmem
      · have hmem : i ∈ SR := by simp [SR, hi, hc]
        exact batchSwapPerm_eq_swap_mul_erase hSR hmem
    have heq : applyBatchChoice M S choice =
        (permOp (batchSwapPerm (SL.erase i)) : Matrix _ _ ℂ) *
          applySwapSide M i (choice i) *
          (permOp (batchSwapPerm (SR.erase i)) : Matrix _ _ ℂ) := by
      unfold applyBatchChoice applySwapSide
      change (permOp (batchSwapPerm SL) : Matrix _ _ ℂ) * M *
          (permOp (batchSwapPerm SR) : Matrix _ _ ℂ) = _
      rw [hLfac, hRfac, ← permOp_matrix_mul, ← permOp_matrix_mul]
      simp [Matrix.mul_assoc]
    rw [heq]
    exact cutSingVal_permOp_mul_permOp
      (isCutPreserving_batchSwapPerm_of_not_mem (Finset.notMem_erase i SL))
      (isCutPreserving_batchSwapPerm_of_not_mem (Finset.notMem_erase i SR)) _
  · simp only [hi, ↓reduceIte]
    have hnotL : i ∉ SL := fun h ↦ hi (Finset.filter_subset _ S h)
    have hnotR : i ∉ SR := fun h ↦ hi (Finset.filter_subset _ S h)
    exact cutSingVal_permOp_mul_permOp
      (isCutPreserving_batchSwapPerm_of_not_mem hnotL)
      (isCutPreserving_batchSwapPerm_of_not_mem hnotR) M

/-- Parallel batch independence for `ε`-cutoff bond dimensions (Appendix A.1). -/
theorem epsBondDim_applyBatchChoice {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) {S : Finset (Fin (N - 1))}
    (hS : IsNonOverlapping S) (choice : Fin (N - 1) → SwapSide) (i : Fin (N - 1)) :
    epsBondDim (applyBatchChoice M S choice) ε i =
      if i ∈ S then epsBondDim (applySwapSide M i (choice i)) ε i else epsBondDim M ε i := by
  have h := cutSingVal_applyBatchChoice M hS choice i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte] at h ⊢
    exact epsBondDim_eq_of_cutSingVal_eq h ε
  · simp only [hi, ↓reduceIte] at h ⊢
    exact epsBondDim_eq_of_cutSingVal_eq h ε

/-! ### Exact Operator Schmidt Rank of Permutation Operators -/

/-- Qubits starting at or left of cut `i` (`q ≤ i`) and sent strictly right of cut `i`
(`π q > i`). -/
@[expose] def crossingLeft {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) : Finset (Fin N) :=
  Finset.univ.filter fun q ↦ q.val ≤ i.val ∧ i.val < (π q).val

/-- Membership characterization for `crossingLeft`. -/
theorem mem_crossingLeft_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) (q : Fin N) :
    q ∈ crossingLeft π i ↔ q.val ≤ i.val ∧ i.val < (π q).val := by
  simp [crossingLeft]

/-- Qubits starting strictly right of cut `i` (`q > i`) and sent at or left of cut `i`
(`π q ≤ i`). -/
@[expose] def crossingRight {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) : Finset (Fin N) :=
  Finset.univ.filter fun q ↦ i.val < q.val ∧ (π q).val ≤ i.val

/-- Number of qubit wires crossing cut `(i, i + 1)` from left to right under permutation `π`. -/
@[expose] def crossingCount {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) : ℕ :=
  (crossingLeft π i).card

/-- `crossingCount π i` is the cardinality of `crossingLeft π i`. -/
theorem crossingCount_eq_card {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) :
    crossingCount π i = (crossingLeft π i).card := by rfl

/-- Left-to-right and right-to-left crossing counts across any cut are equal. -/
theorem card_crossingRight_eq_crossingLeft {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) :
    (crossingRight π i).card = (crossingLeft π i).card := by
  let stay : Finset (Fin N) := Finset.univ.filter fun q ↦ q.val ≤ i.val ∧ (π q).val ≤ i.val
  have hL : (Finset.univ.filter fun q : Fin N ↦ q.val ≤ i.val) = stay ∪ crossingLeft π i := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, stay, crossingLeft]
    omega
  have hR : (Finset.univ.filter fun q : Fin N ↦ (π q).val ≤ i.val) =
      stay ∪ crossingRight π i := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, stay, crossingRight]
    omega
  have hdL : Disjoint stay (crossingLeft π i) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stay, crossingLeft] at h1 h2
    omega
  have hdR : Disjoint stay (crossingRight π i) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stay, crossingRight] at h1 h2
    omega
  have hbij : (Finset.univ.filter fun q : Fin N ↦ (π q).val ≤ i.val).card =
      (Finset.univ.filter fun q : Fin N ↦ q.val ≤ i.val).card := by
    refine Finset.card_bij (fun q _ ↦ π q) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro a _ b _ h
      exact π.injective h
    · intro q hq
      exact ⟨π.symm q, by simpa using hq, by simp⟩
  rw [hL, hR, Finset.card_union_of_disjoint hdL, Finset.card_union_of_disjoint hdR] at hbij
  omega

/-- **Exact Operator Schmidt Rank of Permutation Operators**: for every qubit permutation `π` and
cut `i`, `opSchmidtRank (permOp π) i = 4 ^ crossingCount π i`. -/
theorem opSchmidtRank_permOp {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) :
    opSchmidtRank (permOp π : Matrix _ _ ℂ) i = 4 ^ crossingCount π i := by
  let Iface := (crossingLeft π i → Bool) × (crossingRight π i → Bool)
  have hcard : Fintype.card Iface = 4 ^ crossingCount π i := by
    simp only [Iface, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      card_crossingRight_eq_crossingLeft, crossingCount]
    rw [← mul_pow]
    norm_num
  let rowValid (pL : (Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) : Prop :=
    ∀ q : Fin N, (hq : q.val ≤ i.val) → (hπq : (π q).val ≤ i.val) →
      pL.1 ⟨(π q).val, by omega⟩ = pL.2 ⟨q.val, by omega⟩
  let colValid (pR : (Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) : Prop :=
    ∀ q : Fin N, (hq : i.val < q.val) → (hπq : i.val < (π q).val) →
      pR.1 ⟨(π q).val - (i.val + 1), by have := (π q).isLt; omega⟩ =
        pR.2 ⟨q.val - (i.val + 1), by have := q.isLt; omega⟩
  let rowIface (pL : (Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) : Iface :=
    (fun ⟨q, hq⟩ ↦ pL.2 ⟨q.val, by
        simp only [crossingLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hq; omega⟩,
     fun ⟨q, hq⟩ ↦ pL.1 ⟨(π q).val, by
        simp only [crossingRight, Finset.mem_filter, Finset.mem_univ, true_and] at hq; omega⟩)
  let colIface (pR : (Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) : Iface :=
    (fun ⟨q, hq⟩ ↦ pR.1 ⟨(π q).val - (i.val + 1), by have := (π q).isLt; omega⟩,
     fun ⟨q, hq⟩ ↦ pR.2 ⟨q.val - (i.val + 1), by have := q.isLt; omega⟩)
  have hB : ∀ pL pR,
      bipartiteMatricize i (permOp π : Matrix _ _ ℂ) pL pR =
        if rowValid pL ∧ colValid pR ∧ rowIface pL = colIface pR then 1 else 0 := by
    intro pL pR
    simp only [bipartiteMatricize_apply, permOp_apply]
    have hiff : ((cutBitEquiv i).symm (pL.1, pR.1) = (cutBitEquiv i).symm (pL.2, pR.2) ∘ π.symm) ↔
        (rowValid pL ∧ colValid pR ∧ rowIface pL = colIface pR) := by
      have hpoint : ((cutBitEquiv i).symm (pL.1, pR.1) =
          (cutBitEquiv i).symm (pL.2, pR.2) ∘ π.symm) ↔
          ∀ q : Fin N, (cutBitEquiv i).symm (pL.1, pR.1) (π q) =
            (cutBitEquiv i).symm (pL.2, pR.2) q := by
        constructor
        · intro h q
          have := congrFun h (π q)
          simpa [Function.comp] using this
        · intro h
          funext r
          simpa [Function.comp] using h (π.symm r)
      rw [hpoint]
      constructor
      · intro h
        refine ⟨?_, ?_, Prod.ext ?_ ?_⟩
        · intro q hq hπq
          have := h q
          simpa [cutBitEquiv_symm_apply_le i _ hq, cutBitEquiv_symm_apply_le i _ hπq] using this
        · intro q hq hπq
          have := h q
          simpa [cutBitEquiv_symm_apply_gt i _ hq, cutBitEquiv_symm_apply_gt i _ hπq] using this
        · funext ⟨q, hq⟩
          have hmem := (Finset.mem_filter.mp hq).2
          have := h q
          simpa [cutBitEquiv_symm_apply_le i _ hmem.1,
            cutBitEquiv_symm_apply_gt i _ hmem.2, rowIface, colIface] using this.symm
        · funext ⟨q, hq⟩
          have hmem := (Finset.mem_filter.mp hq).2
          have := h q
          simpa [cutBitEquiv_symm_apply_gt i _ hmem.1,
            cutBitEquiv_symm_apply_le i _ hmem.2, rowIface, colIface] using this
      · rintro ⟨hrow, hcol, hif⟩ q
        simp only [cutBitEquiv_symm_apply]
        by_cases hq : q.val ≤ i.val <;> by_cases hπq : (π q).val ≤ i.val
        · simp only [hq, hπq, ↓reduceDIte]
          exact hrow q hq hπq
        · simp only [hq, hπq, ↓reduceDIte]
          have hmem : q ∈ crossingLeft π i := by
            simp only [crossingLeft, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hq, by omega⟩
          have h1 := congrFun (congrArg Prod.fst hif) ⟨q, hmem⟩
          exact h1.symm
        · simp only [hq, hπq, ↓reduceDIte]
          have hmem : q ∈ crossingRight π i := by
            simp only [crossingRight, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, hπq⟩
          exact congrFun (congrArg Prod.snd hif) ⟨q, hmem⟩
        · simp only [hq, hπq, ↓reduceDIte]
          exact hcol q (by omega) (by omega)
    split_ifs <;> first | rfl | exfalso; grind
  let L : Matrix ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) Iface ℂ :=
    Matrix.of fun pL t ↦ if rowValid pL ∧ rowIface pL = t then 1 else 0
  let R : Matrix Iface ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ :=
    Matrix.of fun t pR ↦ if colValid pR ∧ colIface pR = t then 1 else 0
  have hupper : opSchmidtRank (permOp π : Matrix _ _ ℂ) i ≤ 4 ^ crossingCount π i := by
    have hfac : bipartiteMatricize i (permOp π : Matrix _ _ ℂ) = L * R := by
      ext pL pR
      rw [hB, Matrix.mul_apply]
      simp only [L, R, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      by_cases hrv : rowValid pL
      · have hfilt : ∀ t : Iface,
            (if rowValid pL ∧ rowIface pL = t then
              if colValid pR ∧ colIface pR = t then (1 : ℂ) else 0 else 0) =
            if t = rowIface pL then
              if colValid pR ∧ colIface pR = rowIface pL then 1 else 0 else 0 := by
          intro t
          by_cases ht : t = rowIface pL
          · subst ht; simp [hrv]
          · simp [ht, Ne.symm ht]
        simp_rw [hfilt]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        by_cases hcv : colValid pR <;> by_cases heq : rowIface pL = colIface pR <;>
          simp [hrv, hcv, heq, eq_comm]
      · simp [hrv]
    rw [opSchmidtRank_eq_rank, hfac, ← hcard]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  have hlower : 4 ^ crossingCount π i ≤ opSchmidtRank (permOp π : Matrix _ _ ℂ) i := by
    let mkRow (t : Iface) : (Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool) :=
      (fun r ↦
        if hr : π.symm ⟨r.val, by omega⟩ ∈ crossingRight π i then
          t.2 ⟨π.symm ⟨r.val, by omega⟩, hr⟩
        else false,
       fun q ↦
        if hq : ⟨q.val, by omega⟩ ∈ crossingLeft π i then
          t.1 ⟨⟨q.val, by omega⟩, hq⟩
        else false)
    let mkCol (t : Iface) : (Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool) :=
      (fun r ↦
        if hr : π.symm ⟨i.val + 1 + r.val, by omega⟩ ∈ crossingLeft π i then
          t.1 ⟨π.symm ⟨i.val + 1 + r.val, by omega⟩, hr⟩
        else false,
       fun q ↦
        if hq : ⟨i.val + 1 + q.val, by omega⟩ ∈ crossingRight π i then
          t.2 ⟨⟨i.val + 1 + q.val, by omega⟩, hq⟩
        else false)
    have hmkRow_valid : ∀ t, rowValid (mkRow t) := by
      intro t q hq hπq
      have hnotL : q ∉ crossingLeft π i := by
        simp only [crossingLeft, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hnotR : π.symm (π q) ∉ crossingRight π i := by
        simp only [Equiv.symm_apply_apply, crossingRight, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      have heq1 : (⟨(π q).val, by omega⟩ : Fin N) = π q := Fin.ext rfl
      have heq2 : (⟨q.val, by omega⟩ : Fin N) = q := Fin.ext rfl
      dsimp only [mkRow]
      rw [heq1, heq2]
      simp only [hnotR, hnotL, ↓reduceDIte]
    have hmkCol_valid : ∀ t, colValid (mkCol t) := by
      intro t q hq hπq
      have hnotR : q ∉ crossingRight π i := by
        simp only [crossingRight, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hnotL : π.symm (π q) ∉ crossingLeft π i := by
        simp only [Equiv.symm_apply_apply, crossingLeft, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      have heq1 : (⟨i.val + 1 + ((π q).val - (i.val + 1)), by have := (π q).isLt; omega⟩ : Fin N) =
          π q := Fin.ext (by dsimp; omega)
      have heq2 : (⟨i.val + 1 + (q.val - (i.val + 1)), by have := q.isLt; omega⟩ : Fin N) = q :=
        Fin.ext (by dsimp; omega)
      dsimp only [mkCol]
      rw [heq1, heq2]
      simp only [hnotL, hnotR, ↓reduceDIte]
    have hmkRow_iface : ∀ t, rowIface (mkRow t) = t := by
      intro t
      apply Prod.ext
      · funext ⟨q, hq⟩
        have heq : (⟨q.val, by omega⟩ : Fin N) = q := Fin.ext rfl
        dsimp only [rowIface, mkRow]
        rw [heq]
        simp only [hq, ↓reduceDIte]
      · funext ⟨q, hq⟩
        have heq : (⟨(π q).val, by omega⟩ : Fin N) = π q := Fin.ext rfl
        dsimp only [rowIface, mkRow]
        rw [heq, Equiv.symm_apply_apply]
        simp only [hq, ↓reduceDIte]
    have hmkCol_iface : ∀ t, colIface (mkCol t) = t := by
      intro t
      apply Prod.ext
      · funext ⟨q, hq⟩
        have hmem := (Finset.mem_filter.mp hq).2
        have heq : (⟨i.val + 1 + ((π q).val - (i.val + 1)),
            by have := (π q).isLt; omega⟩ : Fin N) = π q :=
          Fin.ext (by dsimp; have := hmem.2; omega)
        dsimp only [colIface, mkCol]
        rw [heq, Equiv.symm_apply_apply]
        simp only [hq, ↓reduceDIte]
      · funext ⟨q, hq⟩
        have hmem := (Finset.mem_filter.mp hq).2
        have heq : (⟨i.val + 1 + (q.val - (i.val + 1)), by have := q.isLt; omega⟩ : Fin N) = q :=
          Fin.ext (by dsimp; have := hmem.1; omega)
        dsimp only [colIface, mkCol]
        rw [heq]
        simp only [hq, ↓reduceDIte]
    let SL : Matrix Iface ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) ℂ :=
      Matrix.of fun t pL ↦ if pL = mkRow t then 1 else 0
    let SR : Matrix ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) Iface ℂ :=
      Matrix.of fun pR t ↦ if pR = mkCol t then 1 else 0
    have hid : SL * bipartiteMatricize i (permOp π : Matrix _ _ ℂ) * SR =
        (1 : Matrix Iface Iface ℂ) := by
      ext t₁ t₂
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, SL, SR, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.one_apply]
      rw [hB, hmkRow_iface, hmkCol_iface]
      simp [hmkRow_valid t₁, hmkCol_valid t₂]
    rw [opSchmidtRank_eq_rank, ← hcard, ← Matrix.rank_one (n := Iface) (R := ℂ), ← hid]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hupper hlower

/-- A qubit permutation operator has operator Schmidt rank `1` across every cut if and only if
`π = 1`. -/
theorem opSchmidtRank_permOp_eq_one_iff {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (∀ i : Fin (N - 1), opSchmidtRank (permOp π : Matrix _ _ ℂ) i = 1) ↔ π = 1 := by
  constructor
  · intro h
    have hle : ∀ q : Fin N, (π q).val ≤ q.val := by
      intro q
      by_contra hlt
      push Not at hlt
      have hq : q.val < N - 1 := by have := (π q).isLt; omega
      let i : Fin (N - 1) := ⟨q.val, hq⟩
      have hmem : q ∈ crossingLeft π i := by
        simp only [crossingLeft, Finset.mem_filter, Finset.mem_univ, true_and, i]
        exact ⟨le_rfl, hlt⟩
      have hpos : 0 < crossingCount π i := Finset.card_pos.mpr ⟨q, hmem⟩
      have hi := h i
      rw [opSchmidtRank_permOp] at hi
      have h4 : 4 ≤ 4 ^ crossingCount π i := by
        calc
          4 = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ crossingCount π i := Nat.pow_le_pow_right (by omega) hpos
      omega
    have hsum : ∑ q : Fin N, (π q).val = ∑ q : Fin N, q.val :=
      Fintype.sum_equiv π _ _ fun _ ↦ rfl
    have heq : ∀ q : Fin N, (π q).val = q.val := by
      intro q
      by_contra hne
      have hlt : (π q).val < q.val := lt_of_le_of_ne (hle q) hne
      have hlt_sum : ∑ r : Fin N, (π r).val < ∑ r : Fin N, r.val :=
        Finset.sum_lt_sum (fun r _ ↦ hle r) ⟨q, Finset.mem_univ q, hlt⟩
      omega
    ext q
    exact heq q
  · rintro rfl i
    rw [opSchmidtRank_permOp]
    have h0 : crossingCount (1 : Equiv.Perm (Fin N)) i = 0 := by
      unfold crossingCount crossingLeft
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _
      simp only [Equiv.Perm.coe_one, id_eq]
      omega
    simp [h0]

/-- The half-shift qubit permutation `q ↦ (q + k) mod (2 * k)` on `2 * k` qubits. -/
@[expose] def halfShift (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun q := ⟨if q.val < k then q.val + k else q.val - k, by
    have := q.isLt; split_ifs <;> omega⟩
  invFun q := ⟨if q.val < k then q.val + k else q.val - k, by
    have := q.isLt; split_ifs <;> omega⟩
  left_inv q := by
    apply Fin.ext
    dsimp
    have := q.isLt
    split_ifs <;> omega
  right_inv q := by
    apply Fin.ext
    dsimp
    have := q.isLt
    split_ifs <;> omega

/-- **Exponential artificial bond-dimension inflation (Section 1)**: on `2 * k` qubits (`k ≥ 1`),
the pure qubit permutation `halfShift k` has exact operator Schmidt rank `4 ^ k` at the midpoint
cut `k - 1`, despite introducing zero genuine entanglement (`permOp (halfShift k) |0⟩ = |0⟩`). -/
theorem opSchmidtRank_halfShift {k : ℕ} (hk : 1 ≤ k) :
    opSchmidtRank (permOp (halfShift k) : Matrix _ _ ℂ) (⟨k - 1, by omega⟩ : Fin (2 * k - 1)) =
      4 ^ k := by
  rw [opSchmidtRank_permOp]
  congr 1
  unfold crossingCount crossingLeft
  have hfilt : (Finset.univ.filter fun q : Fin (2 * k) ↦
      q.val ≤ k - 1 ∧ k - 1 < (halfShift k q).val) =
      Finset.univ.filter fun q : Fin (2 * k) ↦ q.val < k := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [halfShift, Equiv.coe_fn_mk]
    have := q.isLt
    split_ifs <;> omega
  rw [hfilt]
  have hcard : (Finset.univ.filter fun q : Fin (2 * k) ↦ q.val < k).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun q _ ↦ q.val) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.mem_range.mpr hq
    · intro a _ b _ h
      exact Fin.ext h
    · intro n hn
      have hnk : n < k := Finset.mem_range.mp hn
      exact ⟨⟨n, by omega⟩, by simp [hnk], rfl⟩
  rw [hcard, Finset.card_range]

end Papers.arxiv_2604_21908
