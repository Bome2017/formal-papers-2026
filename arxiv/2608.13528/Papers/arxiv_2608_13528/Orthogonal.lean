module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.Circuits
public import Papers.arxiv_2608_13528.MainTheorems
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Orthogonal Group (Section 3.2, Corollary 2 of `arXiv:2608.13528`)

This module formalizes the orthogonal-group half of Section 3.2 and **Corollary 2**
(`cor:orthogonal-symplectic`) of Maxwell West, M. Cerezo, and Martin Larocca, *"Ambient unitaries
don't enable shallow group designs"* (`arXiv:2608.13528`).

## Main definitions

* `Papers.arxiv_2608_13528.orthogonalSubgroup`: the real orthogonal subgroup
  `O(2^n) = {W ∈ U(2^n) : Wᵀ W = I}` (`main.tex:958–960`).

## Main results

* `Papers.arxiv_2608_13528.isClosed_orthogonalSubgroup`,
  `Papers.arxiv_2608_13528.orthogonal_bell_invariant`: compactness and Bell-state invariance
  of `O(2^n)`.
* `Papers.arxiv_2608_13528.orthogonal_pauliZ_otoc`: **Eq. (19)** —
  `E_{W ~ μ_{O(2^n)}} F_{\bar L}(Ad_W(Z_1)) = (d_L^2 + d_L - 2) / ((d + 2)(d - 1))`.
* `Papers.arxiv_2608_13528.orthogonal_shallow_design_lower_bound`: **Corollary 2 (orthogonal
  case, `cor:orthogonal-symplectic`)** — for `n ≥ 2` and `L + 2 ≤ n`,
  `‖Φ_{μE}^(2) - Φ_{μ_{O(2^n)}}^(2)‖_◇ ≥ d(3d + 2) / (4(d + 2)(d - 1))`.
* `Papers.arxiv_2608_13528.orthogonal_shallow_design_witness`: concrete non-vacuity witness at
  `n = 2, L = 0`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix MeasureTheory Cslib.Quantum Finset
open scoped Kronecker BigOperators

/-! ### The orthogonal subgroup `O(2^n)` and Bell-state invariance -/

/-- **The real orthogonal subgroup `O(2^n) = {W ∈ U(2^n) : Wᵀ W = I}`** (`main.tex:958–960`). -/
def orthogonalSubgroup (n : ℕ) : Subgroup (unitaryGroup (Fin n → Bool) ℂ) where
  carrier := {W | (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ *
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1}
  one_mem' := by simp
  mul_mem' {W₁ W₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, Submonoid.coe_mul, transpose_mul]
    let M₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W₁
    let M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W₂
    have h1 : M₁ᵀ * M₁ = 1 := h₁
    have h2 : M₂ᵀ * M₂ = 1 := h₂
    calc
      M₂ᵀ * M₁ᵀ * (M₁ * M₂) = M₂ᵀ * (M₁ᵀ * M₁) * M₂ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, h2]
  inv_mem' {W} hW := by
    let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W
    have hinv : ((W⁻¹ : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = Mᴴ := rfl
    have hWW' : M * Mᴴ = 1 := (mem_unitaryGroup_iff).mp W.prop
    have hWT : Mᵀ * M = 1 := hW
    have hTW : Mᵀ = Mᴴ := by
      calc
        Mᵀ = Mᵀ * (M * Mᴴ) := by rw [hWW', Matrix.mul_one]
        _ = (Mᵀ * M) * Mᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = Mᴴ := by rw [hWT, Matrix.one_mul]
    change ((W⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ *
        ((W⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1
    rw [hinv, ← hTW, transpose_transpose, hTW, hWW']

theorem orthogonalSubgroup_conjTranspose_eq_transpose {n : ℕ} (W : orthogonalSubgroup n) :
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ := by
  have hWW' : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := (mem_unitaryGroup_iff).mp W.1.prop
  have hWT : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ *
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := W.prop
  calc
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ
      = ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
        rw [hWT, Matrix.one_mul]
    _ = (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ *
          ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) := Matrix.mul_assoc _ _ _
    _ = (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ := by rw [hWW', Matrix.mul_one]

theorem orthogonalSubgroup_mul_transpose {n : ℕ} (W : orthogonalSubgroup n) :
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ = 1 := by
  rw [← orthogonalSubgroup_conjTranspose_eq_transpose W]
  exact (mem_unitaryGroup_iff).mp W.1.prop

theorem orthogonalSubgroup_star_entry {n : ℕ} (W : orthogonalSubgroup n) (i j : Fin n → Bool) :
    star ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j) =
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j := by
  have h := congr_fun (congr_fun (orthogonalSubgroup_conjTranspose_eq_transpose W) j) i
  simpa only [conjTranspose_apply, transpose_apply] using h

theorem isClosed_orthogonalSubgroup (n : ℕ) :
    IsClosed (orthogonalSubgroup n : Set (unitaryGroup (Fin n → Bool) ℂ)) := by
  have hval : ∀ i j, Continuous fun W : unitaryGroup (Fin n → Bool) ℂ ↦
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j := fun i j ↦
    ((continuous_apply j).comp
      ((continuous_apply i : Continuous fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦ M i).comp
        continuous_subtype_val))
  have heq : (orthogonalSubgroup n : Set (unitaryGroup (Fin n → Bool) ℂ)) =
      ⋂ i, ⋂ j, {W : unitaryGroup (Fin n → Bool) ℂ |
        ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) i j =
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j} := by
    ext W
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i j ↦ congr_fun (congr_fun h i) j, fun h ↦ by ext i j; exact h i j⟩
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
  simp only [Matrix.mul_apply, transpose_apply]
  exact continuous_finsetSum _ fun k _ ↦ (hval k i).mul (hval k j)

instance compactSpace_orthogonalSubgroup (n : ℕ) : CompactSpace (orthogonalSubgroup n) :=
  isCompact_iff_compactSpace.mp (isClosed_orthogonalSubgroup n).isCompact

/-- The Bell state `|Φ_d⟩` is invariant under `W ⊗ W` for every `W ∈ O(2^n)` (`main.tex:966`). -/
theorem orthogonal_bell_invariant (n : ℕ) (W : orthogonalSubgroup n) :
    adMatrix ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      (pureState (maxEntangled (Fin n → Bool))) =
      pureState (maxEntangled (Fin n → Bool)) := by
  have hvec : ((W : Matrix _ _ ℂ) ⊗ₖ (W : Matrix _ _ ℂ)) *ᵥ
      (maxEntangled (Fin n → Bool)).ofLp = (maxEntangled (Fin n → Bool)).ofLp := by
    rw [kronecker_mulVec_maxEntangled, orthogonalSubgroup_mul_transpose W, one_kronecker_one,
      Matrix.one_mulVec]
  rw [adMatrix_apply, ← densityConj_apply, densityConj_pureState]
  congr 1
  ext p
  exact congr_fun hvec p

/-! ### Explicit elements of `O(2^n)` and invariant bilinear form -/

private def orthPerm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : orthogonalSubgroup n :=
  let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hPT : Pᵀ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [σ.injective.eq_iff]
  have hPH : Pᴴ = Pᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    simp only [P, Matrix.of_apply]
    split_ifs <;> simp
  ⟨⟨P, by rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hPH]; exact hPT⟩, hPT⟩

private noncomputable def orthRot45 {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    orthogonalSubgroup n :=
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  let R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun i j ↦
    if j = x then (if i = x then c else if i = y then c else 0)
    else if j = y then (if i = x then -c else if i = y then c else 0)
    else if i = j then 1 else 0
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hRT : Rᵀ * R = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply]
    by_cases hi : i = x
    · subst hi
      rw [Finset.sum_eq_add i y hxy (fun k _ hk ↦ by simp [R, Matrix.of_apply, hk.1, hk.2])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      by_cases hj : j = i
      · subst hj; simp only [R, Matrix.of_apply, hxy.symm, ↓reduceIte]; rw [hc2]; ring
      · by_cases hjy : j = y
        · subst hjy; simp only [R, Matrix.of_apply, hxy, hxy.symm, ↓reduceIte]; ring
        · simp [R, Matrix.of_apply, hj, Ne.symm hj, hjy, Ne.symm hjy, hxy.symm]
    · by_cases hiy : i = y
      · subst hiy
        rw [Finset.sum_eq_add x i hxy (fun k _ hk ↦ by
            simp [R, Matrix.of_apply, hxy.symm, hk.1, hk.2])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hj : j = x
        · subst hj; simp only [R, Matrix.of_apply, hxy.symm, ↓reduceIte]; ring
        · by_cases hjy : j = i
          · subst hjy; simp only [R, Matrix.of_apply, hxy.symm, ↓reduceIte]
            rw [mul_neg, neg_mul, neg_neg, hc2]; ring
          · simp [R, Matrix.of_apply, hj, Ne.symm hj, hjy, Ne.symm hjy, hxy.symm]
      · rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [R, Matrix.of_apply, hi, hiy, hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        by_cases hjx : j = x
        · subst hjx; simp [R, Matrix.of_apply, hi, hiy]
        · by_cases hjy : j = y
          · subst hjy; simp [R, Matrix.of_apply, hi, hiy]
          · by_cases hij : i = j
            · subst hij; simp [R, Matrix.of_apply, hi, hiy]
            · simp [R, Matrix.of_apply, hi, hiy, hjx, hjy, hij]
  have hRH : Rᴴ = Rᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    simp only [R, Matrix.of_apply]
    split_ifs <;> simp [c]
  ⟨⟨R, by rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hRH]; exact hRT⟩, hRT⟩

private theorem adMatrix_orthPerm_matrixUnit {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (x y : Fin n → Bool) :
    adMatrix ((orthPerm σ : orthogonalSubgroup n) : Matrix _ _ ℂ) (matrixUnit x y) =
      matrixUnit (σ x) (σ y) := by
  let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (orthPerm σ : Matrix _ _ ℂ)
  have hP_app : ∀ i j, P i j = if i = σ j then 1 else 0 := fun i j ↦ rfl
  change adMatrix P (matrixUnit x y) = matrixUnit (σ x) (σ y)
  ext i j
  rw [adMatrix_apply, orthogonalSubgroup_conjTranspose_eq_transpose, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, matrixUnit_apply]
  rw [Finset.sum_eq_single y (fun b _ hb ↦ by
    have : ∑ a : Fin n → Bool, P i a * (if x = a ∧ y = b then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hb]
    rw [this, zero_mul]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [Ne.symm ha])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [and_self, ↓reduceIte, mul_one]
  change P i x * P j y = if σ x = i ∧ σ y = j then 1 else 0
  rw [hP_app, hP_app]
  by_cases hi : i = σ x <;> by_cases hj : j = σ y <;>
    simp [hi, hj, Ne.symm]

private theorem adMatrix_orthRot45_sub {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    adMatrix ((orthRot45 hxy : orthogonalSubgroup n) : Matrix _ _ ℂ)
        (matrixUnit x x - matrixUnit y y) =
      matrixUnit x y + matrixUnit y x := by
  let R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (orthRot45 hxy : Matrix _ _ ℂ)
  have hc2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hent : ∀ i j, adMatrix R (matrixUnit x x - matrixUnit y y) i j =
      R i x * R j x - R i y * R j y := by
    intro i j
    rw [adMatrix_apply, orthogonalSubgroup_conjTranspose_eq_transpose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.sub_apply]
    have hmu : ∀ z : Fin n → Bool, (R * matrixUnit z z * Rᵀ) i j = R i z * R j z := fun z ↦ by
      simp only [Matrix.mul_apply, transpose_apply, matrixUnit_apply]
      rw [Finset.sum_eq_single z (fun b _ hb ↦ by
        have : ∑ a : Fin n → Bool, R i a * (if z = a ∧ z = b then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hb]
        rw [this, zero_mul]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single z (fun a _ ha ↦ by simp [Ne.symm ha])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    rw [hmu x, hmu y]
  ext i j
  rw [hent i j]
  simp only [Matrix.add_apply, matrixUnit_apply, R, orthRot45, Matrix.of_apply, hxy.symm,
    ↓reduceIte]
  by_cases hix : i = x
  · subst hix
    by_cases hjx : j = i
    · subst hjx; simp only [hxy.symm, ↓reduceIte, and_false, false_and]; ring
    · by_cases hjy : j = y
      · subst hjy; simp only [hxy, hxy.symm, ↓reduceIte, and_self, add_zero]
        rw [neg_mul, sub_neg_eq_add, hc2]; ring
      · simp [hjx, Ne.symm hjx, hjy, Ne.symm hjy, hxy.symm]
  · by_cases hiy : i = y
    · subst hiy
      by_cases hjx : j = x
      · subst hjx; simp only [hxy, hxy.symm, ↓reduceIte, and_self, zero_add]
        rw [mul_neg, sub_neg_eq_add, hc2]; ring
      · by_cases hjy : j = i
        · subst hjy; simp only [hxy, hxy.symm, ↓reduceIte, and_false, false_and]; ring
        · simp [hjx, Ne.symm hjx, hjy, Ne.symm hjy, hxy, hxy.symm]
    · simp [hix, Ne.symm hix, hiy, Ne.symm hiy]

/-! ### Exact orthogonal OTOC (Eq. (19)) and Corollary 2 (`cor:orthogonal-symplectic`) -/

private noncomputable def hsProjSplit {m n : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
    (M.submatrix (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm)).submatrix
    (splitQubitsEquiv m n hm) (splitQubitsEquiv m n hm)

private theorem trace_conjTranspose_mul_hsProjSplit {m n : ℕ} (hm : m ≤ n)
    (X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (Xᴴ * hsProjSplit hm Y).trace =
      ((X.submatrix (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm)ᴴ *
        hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
          (Y.submatrix (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm)).trace := by
  let e := splitQubitsEquiv m n hm
  have h1 : Xᴴ * hsProjSplit hm Y =
      ((X.submatrix e.symm e.symm)ᴴ *
        hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool) (Y.submatrix e.symm e.symm)).submatrix
        e e := by
    unfold hsProjSplit
    change Xᴴ * (hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
        (Y.submatrix e.symm e.symm)).submatrix e e =
      ((X.submatrix e.symm e.symm)ᴴ *
        hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool) (Y.submatrix e.symm e.symm)).submatrix e e
    rw [← submatrix_mul_equiv _ _ e e e, conjTranspose_submatrix]
    congr 1
    ext i j; simp
  rw [h1]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private theorem hsProjSplit_apply {m n : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (i j : Fin n → Bool) :
    hsProjSplit hm M i j =
      if ((splitQubitsEquiv m n hm) i).2 = ((splitQubitsEquiv m n hm) j).2 then
        ((2 ^ (n - m) : ℂ)⁻¹) * ∑ r : Fin (n - m) → Bool,
          M ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) i).1, r))
            ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) j).1, r))
      else 0 := by
  unfold hsProjSplit
  rw [submatrix_apply, hsProjLeft_apply, Matrix.smul_apply, kroneckerMap_apply,
    partialTraceRight_apply, Matrix.one_apply, smul_eq_mul]
  have hcard : (Fintype.card (Fin (n - m) → Bool) : ℂ) = (2 ^ (n - m) : ℂ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard]
  split_ifs with h
  · simp only [mul_one, submatrix_apply]
  · simp

/-- **Eq. (19) (`main.tex:973`)**: For `1 ≤ m ≤ n`, the orthogonal Haar-averaged Pauli OTOC of
`Z_1` on the complement of the first `m` qubits equals `(d_L^2 + d_L - 2) / ((d + 2)(d - 1))`,
where `d = 2^n` and `d_L = 2^m`. -/
theorem orthogonal_pauliZ_otoc {m n : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) :
    let e := splitQubitsEquiv m n hm
    let Z1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      pauliZPow (fun k : Fin n ↦ decide (k = ⟨0, by omega⟩))
    let d : ℝ := (2 : ℝ) ^ n
    let dL : ℝ := (2 : ℝ) ^ m
    ∫ W : orthogonalSubgroup n, pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm)
        ∂(TauCeti.haarProb (orthogonalSubgroup n)) =
      (dL ^ 2 + dL - 2) / ((d + 2) * (d - 1)) := by
  intro e Z1 d dL
  let ι := Fin n → Bool
  let g : orthogonalSubgroup n → Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ := fun W X Y ↦
    ((2 ^ n : ℝ)⁻¹) * ((adMatrix (W : Matrix _ _ ℂ) X)ᴴ *
      hsProjSplit hm (adMatrix (W : Matrix _ _ ℂ) Y)).trace.re
  let B : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ := fun X Y ↦
    ∫ W : orthogonalSubgroup n, g W X Y ∂(TauCeti.haarProb (orthogonalSubgroup n))
  have hint_g : ∀ X Y : Matrix ι ι ℂ,
      Integrable (fun W : orthogonalSubgroup n ↦ g W X Y)
        (TauCeti.haarProb (orthogonalSubgroup n)) := by
    intro X Y
    have hval : Continuous fun W : orthogonalSubgroup n ↦ (W : Matrix ι ι ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hAd_cont : ∀ (M : Matrix ι ι ℂ) i j,
        Continuous fun W : orthogonalSubgroup n ↦ adMatrix (W : Matrix _ _ ℂ) M i j := by
      intro M i j
      simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
      refine continuous_finsetSum _ fun a _ ↦ ?_
      refine (continuous_finsetSum _ fun b _ ↦ ?_).mul ?_
      · exact (((continuous_apply b).comp
          ((continuous_apply i : Continuous fun A : Matrix ι ι ℂ ↦ A i).comp hval))).mul
          continuous_const
      · exact continuous_star.comp ((continuous_apply a).comp
          ((continuous_apply j : Continuous fun A : Matrix ι ι ℂ ↦ A j).comp hval))
    have hcont : Continuous fun W : orthogonalSubgroup n ↦ g W X Y := by
      refine continuous_const.mul ?_
      simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        Complex.continuous_re.comp ((continuous_star.comp (hAd_cont X j i)).mul ?_)
      simp_rw [hsProjSplit_apply hm]
      by_cases h : ((splitQubitsEquiv m n hm) j).2 = ((splitQubitsEquiv m n hm) i).2
      · simp only [h, ↓reduceIte]
        exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦ hAd_cont Y _ _)
      · simp only [h, ↓reduceIte]
        exact continuous_const
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB_inv : ∀ (U : orthogonalSubgroup n) (X Y : Matrix ι ι ℂ),
      B (adMatrix (U : Matrix _ _ ℂ) X) (adMatrix (U : Matrix _ _ ℂ) Y) = B X Y := by
    intro U X Y
    dsimp only [B, g]
    symm
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb (orthogonalSubgroup n))
      _ U]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    have hmul : ((W * U : orthogonalSubgroup n) : Matrix ι ι ℂ) =
        (W : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) := rfl
    rw [hmul, adMatrix_mul, adMatrix_mul]
  have hB_add_left : ∀ X₁ X₂ Y, B (X₁ + X₂) Y = B X₁ Y + B X₂ Y := by
    intro X₁ X₂ Y
    dsimp only [B]
    have hpt : ∀ W : orthogonalSubgroup n, g W (X₁ + X₂) Y = g W X₁ Y + g W X₂ Y := fun W ↦ by
      dsimp only [g]
      rw [map_add, conjTranspose_add, Matrix.add_mul, trace_add, Complex.add_re, mul_add]
    simp_rw [hpt]
    exact integral_add (hint_g X₁ Y) (hint_g X₂ Y)
  have hB_add_right : ∀ X Y₁ Y₂, B X (Y₁ + Y₂) = B X Y₁ + B X Y₂ := by
    intro X Y₁ Y₂
    dsimp only [B]
    have hpt : ∀ W : orthogonalSubgroup n, g W X (Y₁ + Y₂) = g W X Y₁ + g W X Y₂ := fun W ↦ by
      dsimp only [g]
      have hhs_add : ∀ A B : Matrix ι ι ℂ, hsProjSplit hm (A + B) =
          hsProjSplit hm A + hsProjSplit hm B := fun A B ↦ by
        unfold hsProjSplit
        have hsub : (A + B).submatrix e.symm e.symm =
            A.submatrix e.symm e.symm + B.submatrix e.symm e.symm := rfl
        rw [hsub, map_add]; rfl
      rw [map_add, hhs_add, Matrix.mul_add, trace_add, Complex.add_re, mul_add]
    simp_rw [hpt]
    exact integral_add (hint_g X Y₁) (hint_g X Y₂)
  have hB_smul_left : ∀ (r : ℝ) (X Y : Matrix ι ι ℂ), B ((r : ℂ) • X) Y = r * B X Y := by
    intro r X Y
    dsimp only [B]
    have hpt : ∀ W : orthogonalSubgroup n, g W ((r : ℂ) • X) Y = r * g W X Y := fun W ↦ by
      dsimp only [g]
      rw [map_smul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      ring
    simp_rw [hpt]
    exact integral_const_mul r _
  have hB_smul_right : ∀ (r : ℝ) (X Y : Matrix ι ι ℂ), B X ((r : ℂ) • Y) = r * B X Y := by
    intro r X Y
    dsimp only [B]
    have hpt : ∀ W : orthogonalSubgroup n, g W X ((r : ℂ) • Y) = r * g W X Y := fun W ↦ by
      dsimp only [g]
      have hhs_smul : ∀ (c : ℂ) (A : Matrix ι ι ℂ), hsProjSplit hm (c • A) =
          c • hsProjSplit hm A := fun c A ↦ by
        unfold hsProjSplit
        have hsub : (c • A).submatrix e.symm e.symm = c • A.submatrix e.symm e.symm := rfl
        rw [hsub, map_smul]; rfl
      rw [map_smul, hhs_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    simp_rw [hpt]
    exact integral_const_mul r _
  have hB_sum_left : ∀ (s : Finset ι) (f : ι → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ),
      B (∑ a ∈ s, f a) Y = ∑ a ∈ s, B (f a) Y := by
    intro s f Y
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      dsimp only [B, g]
      simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, hB_add_left, ih, Finset.sum_insert has]
  have hB_sum_right : ∀ (s : Finset ι) (X : Matrix ι ι ℂ) (f : ι → Matrix ι ι ℂ),
      B X (∑ a ∈ s, f a) = ∑ a ∈ s, B X (f a) := by
    intro s X f
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      dsimp only [B, g]
      have h0 : hsProjSplit hm (0 : Matrix ι ι ℂ) = 0 := by
        unfold hsProjSplit
        have hsub0 : (0 : Matrix ι ι ℂ).submatrix e.symm e.symm = 0 := rfl
        rw [hsub0, map_zero]; rfl
      simp [h0]
    | insert a s has ih =>
      rw [Finset.sum_insert has, hB_add_right, ih, Finset.sum_insert has]
  -- Pick two distinct basis bitstrings x₀ ≠ y₀ (possible since n ≥ 1)
  let x₀ : ι := fun _ ↦ false
  let y₀ : ι := fun k ↦ decide (k = ⟨0, by omega⟩)
  have hx₀y₀ : x₀ ≠ y₀ := by
    intro h
    have := congr_fun h ⟨0, by omega⟩
    simp [x₀, y₀] at this
  let α := B (matrixUnit x₀ x₀) (matrixUnit x₀ x₀)
  let β := B (matrixUnit x₀ x₀) (matrixUnit y₀ y₀)
  have hB_diag : ∀ x : ι, B (matrixUnit x x) (matrixUnit x x) = α := by
    intro x
    let σ := Equiv.swap x₀ x
    have h := hB_inv (orthPerm σ) (matrixUnit x₀ x₀) (matrixUnit x₀ x₀)
    rw [adMatrix_orthPerm_matrixUnit, Equiv.swap_apply_left] at h
    exact h
  have hB_diag_off : ∀ x y : ι, x ≠ y → B (matrixUnit x x) (matrixUnit y y) = β := by
    intro x y hxy
    -- Construct a permutation σ mapping x₀ ↦ x and y₀ ↦ y
    let σ₁ := Equiv.swap x₀ x
    let y₁ := σ₁ y₀
    have hxy₁ : x ≠ y₁ := fun h ↦ hx₀y₀ (σ₁.injective (by simpa [σ₁, y₁] using h))
    let σ₂ := Equiv.swap y₁ y
    let σ := σ₂ * σ₁
    have hσx : σ x₀ = x := by
      simp only [σ, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hxy₁ hxy
    have hσy : σ y₀ = y := by
      simp only [σ, Equiv.Perm.mul_apply, σ₂, y₁, Equiv.swap_apply_left]
    have h := hB_inv (orthPerm σ) (matrixUnit x₀ x₀) (matrixUnit y₀ y₀)
    rw [adMatrix_orthPerm_matrixUnit, adMatrix_orthPerm_matrixUnit, hσx, hσy] at h
    exact h
  have hB_sym_off : ∀ x y : ι, x ≠ y →
      B (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) = 2 * (α - β) := by
    intro x y hxy
    have h := hB_inv (orthRot45 hxy) (matrixUnit x x - matrixUnit y y)
      (matrixUnit x x - matrixUnit y y)
    rw [adMatrix_orthRot45_sub hxy] at h
    rw [h]
    have hsub : matrixUnit x x - matrixUnit y y =
        matrixUnit x x + ((-1 : ℝ) : ℂ) • matrixUnit y y := by
      simp [sub_eq_add_neg]
    rw [hsub, hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
      hB_smul_right, hB_smul_left, hB_diag x, hB_diag y, hB_diag_off x y hxy,
      hB_diag_off y x hxy.symm]
    ring
  -- B(1, 1) = 1 gives d * α + d * (d - 1) * β = 1
  have hB_one : B 1 1 = 1 := by
    have hpt : ∀ W : orthogonalSubgroup n, g W 1 1 = 1 := fun W ↦ by
      dsimp only [g]
      have hWW' : (W : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ)ᴴ = 1 := (mem_unitaryGroup_iff).mp W.1.prop
      have hW1 : adMatrix (W : Matrix ι ι ℂ) 1 = 1 := by
        rw [adMatrix_apply, Matrix.mul_one, hWW']
      have hhs1 : hsProjSplit hm (1 : Matrix ι ι ℂ) = 1 := by
        unfold hsProjSplit
        have h1 : (1 : Matrix ι ι ℂ).submatrix e.symm e.symm =
            (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ
              (1 : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ) := by
          rw [submatrix_one_equiv, one_kronecker_one]
        rw [h1, hsProjLeft_kronecker_one, one_kronecker_one, submatrix_one_equiv]
      rw [hW1, hhs1, conjTranspose_one, Matrix.one_mul, trace_one, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2 : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Nat.cast_pow, Nat.cast_ofNat, h2, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    dsimp only [B]
    simp_rw [hpt]
    simp
  have hone_eq : (1 : Matrix ι ι ℂ) = ∑ x : ι, matrixUnit x x := by
    ext i j
    simp only [Matrix.one_apply, Matrix.sum_apply, matrixUnit_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]]
      simp [hij]
  have hcard_ι : (Fintype.card ι : ℝ) = d := by
    simp [ι, d, Fintype.card_pi, Fintype.card_bool]
  have hαβ_one : d * α + d * (d - 1) * β = 1 := by
    have h := hB_one
    rw [hone_eq] at h
    rw [hB_sum_left (Finset.univ : Finset ι) (fun x ↦ matrixUnit x x)] at h
    have hrow : ∀ x : ι, B (matrixUnit x x) (∑ y : ι, matrixUnit y y) = α + (d - 1) * β := by
      intro x
      rw [hB_sum_right (Finset.univ : Finset ι) (matrixUnit x x) (fun y ↦ matrixUnit y y),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hB_diag x]
      have hoff : ∑ y ∈ Finset.univ.erase x, B (matrixUnit x x) (matrixUnit y y) =
          (d - 1) * β := by
        rw [Finset.sum_congr rfl fun y hy ↦
          hB_diag_off x y (Finset.ne_of_mem_erase hy).symm, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          Nat.cast_sub (Fintype.card_pos (α := ι)), Nat.cast_one, hcard_ι]
      rw [hoff]
    simp_rw [hrow] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ι] at h
    linarith
  -- Pointwise W-invariance of the symmetric-subspace trace sum
  have htrace_inv : ∀ W : orthogonalSubgroup n,
      (∑ x : ι, g W (matrixUnit x x) (matrixUnit x x)) +
        (1 / 4 : ℝ) * ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
          g W (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) =
      (dL * (dL + 1)) / (2 * d) := by
    intro W
    let Wm : Matrix ι ι ℂ := (W : Matrix ι ι ℂ)
    have hW_orth : ∀ i k : ι, ∑ x : ι, Wm i x * Wm k x = if i = k then 1 else 0 := by
      intro i k
      have h := congr_fun (congr_fun (orthogonalSubgroup_mul_transpose W) i) k
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using h
    have hAd_mu : ∀ x y i j : ι, adMatrix Wm (matrixUnit x y) i j = Wm i x * Wm j y := by
      intro x y i j
      rw [adMatrix_apply, orthogonalSubgroup_conjTranspose_eq_transpose]
      simp only [Matrix.mul_apply, transpose_apply, matrixUnit_apply]
      rw [Finset.sum_eq_single y (fun b _ hb ↦ by
        have : ∑ a : ι, Wm i a * (if x = a ∧ y = b then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hb]
        rw [this, zero_mul]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [Ne.symm ha])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [Wm]
    have hquad : ∀ i j k l : ι,
        (∑ x : ι, (Wm i x * Wm j x) * (Wm k x * Wm l x)) +
          (1 / 4 : ℂ) * ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
            (Wm i x * Wm j y + Wm i y * Wm j x) * (Wm k x * Wm l y + Wm k y * Wm l x) =
        (1 / 2 : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
      intro i j k l
      have hfull : ∑ x : ι, ∑ y : ι,
            (Wm i x * Wm j y + Wm i y * Wm j x) * (Wm k x * Wm l y + Wm k y * Wm l x) =
          (∑ x : ι, (4 : ℂ) * ((Wm i x * Wm j x) * (Wm k x * Wm l x))) +
            ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
              (Wm i x * Wm j y + Wm i y * Wm j x) * (Wm k x * Wm l y + Wm k y * Wm l x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        congr 1
        ring
      have hcalc : ∑ x : ι, ∑ y : ι,
            (Wm i x * Wm j y + Wm i y * Wm j x) * (Wm k x * Wm l y + Wm k y * Wm l x) =
          (2 : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
            (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
        have hexp : ∀ x y : ι,
            (Wm i x * Wm j y + Wm i y * Wm j x) * (Wm k x * Wm l y + Wm k y * Wm l x) =
            (Wm i x * Wm k x) * (Wm j y * Wm l y) + (Wm i x * Wm l x) * (Wm j y * Wm k y) +
            (Wm j x * Wm k x) * (Wm i y * Wm l y) + (Wm j x * Wm l x) * (Wm i y * Wm k y) :=
          fun x y ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hW_orth]
        have hsym1 : (if j = k then (1 : ℂ) else 0) * (if i = l then 1 else 0) =
            (if i = l then 1 else 0) * (if j = k then 1 else 0) := mul_comm _ _
        have hsym2 : (if j = l then (1 : ℂ) else 0) * (if i = k then 1 else 0) =
            (if i = k then 1 else 0) * (if j = l then 1 else 0) := mul_comm _ _
        rw [hsym1, hsym2]
        ring
      rw [← Finset.mul_sum] at hfull
      linear_combination (1 / 4 : ℂ) * hcalc - (1 / 4 : ℂ) * hfull
    -- Express g W M M for any real symmetric M explicitly
    have hg_eval : ∀ M : Matrix ι ι ℂ, (∀ i j, star (adMatrix Wm M j i) = adMatrix Wm M i j) →
        g W M M = (((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹) *
          ∑ i : ι, ∑ j : ι, if (e i).2 = (e j).2 then
            ∑ r : Fin (n - m) → Bool,
              adMatrix Wm M i j * adMatrix Wm M (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
          else 0).re := by
      intro M hM
      dsimp only [g]
      have hcast : ((2 ^ n : ℝ)⁻¹) *
          ((adMatrix Wm M)ᴴ * hsProjSplit hm (adMatrix Wm M)).trace.re =
          (((2 ^ n : ℂ)⁻¹) * ((adMatrix Wm M)ᴴ * hsProjSplit hm (adMatrix Wm M)).trace).re := by
        have h2 : ((2 ^ n : ℂ)⁻¹) = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hcast]
      congr 1
      rw [mul_assoc]
      congr 1
      simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, hM,
        hsProjSplit_apply hm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : ((splitQubitsEquiv m n hm) i).2 = ((splitQubitsEquiv m n hm) j).2
      · have h' : ((splitQubitsEquiv m n hm) j).2 = ((splitQubitsEquiv m n hm) i).2 := h.symm
        have hLHS : adMatrix Wm M i j * (if ((splitQubitsEquiv m n hm) j).2 =
            ((splitQubitsEquiv m n hm) i).2 then
              ((2 ^ (n - m) : ℂ)⁻¹) * ∑ r : Fin (n - m) → Bool,
                adMatrix Wm M ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) j).1, r))
                  ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) i).1, r))
            else 0) =
            ((2 ^ (n - m) : ℂ)⁻¹) * ∑ r : Fin (n - m) → Bool,
              adMatrix Wm M i j *
                adMatrix Wm M ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) j).1, r))
                  ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) i).1, r)) := by
          simp only [h', ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hLHS]
        change _ = ((2 ^ (n - m) : ℂ)⁻¹) *
          if ((splitQubitsEquiv m n hm) i).2 = ((splitQubitsEquiv m n hm) j).2 then _ else 0
        simp only [h, ↓reduceIte]
        rfl
      · have h' : ((splitQubitsEquiv m n hm) j).2 ≠ ((splitQubitsEquiv m n hm) i).2 := Ne.symm h
        change adMatrix Wm M i j *
            (if ((splitQubitsEquiv m n hm) j).2 = ((splitQubitsEquiv m n hm) i).2 then _ else 0) =
          ((2 ^ (n - m) : ℂ)⁻¹) *
            if ((splitQubitsEquiv m n hm) i).2 = ((splitQubitsEquiv m n hm) j).2 then _ else 0
        simp only [h, h', ↓reduceIte, mul_zero]
    have hHerm_mu : ∀ x : ι, ∀ i j : ι,
        star (adMatrix Wm (matrixUnit x x) j i) = adMatrix Wm (matrixUnit x x) i j := by
      intro x i j
      rw [hAd_mu, hAd_mu, star_mul', orthogonalSubgroup_star_entry, orthogonalSubgroup_star_entry,
        mul_comm]
    have hHerm_sym : ∀ x y : ι, ∀ i j : ι,
        star (adMatrix Wm (matrixUnit x y + matrixUnit y x) j i) =
          adMatrix Wm (matrixUnit x y + matrixUnit y x) i j := by
      intro x y i j
      simp only [map_add, Matrix.add_apply, hAd_mu, star_add, star_mul']
      dsimp only [Wm]
      rw [orthogonalSubgroup_star_entry, orthogonalSubgroup_star_entry,
        orthogonalSubgroup_star_entry, orthogonalSubgroup_star_entry]
      ring
    have hLHS_re : (∑ x : ι, g W (matrixUnit x x) (matrixUnit x x)) +
        (1 / 4 : ℝ) * ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
          g W (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) =
        (((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹) *
          ∑ i : ι, ∑ j : ι, if (e i).2 = (e j).2 then
            ∑ r : Fin (n - m) → Bool,
              (1 / 2 : ℂ) *
                ((if i = e.symm ((e j).1, r) then 1 else 0) *
                  (if j = e.symm ((e i).1, r) then 1 else 0) +
                (if i = e.symm ((e i).1, r) then 1 else 0) *
                  (if j = e.symm ((e j).1, r) then 1 else 0))
          else 0).re := by
      simp_rw [fun x ↦ hg_eval (matrixUnit x x) (hHerm_mu x),
        fun x y ↦ hg_eval (matrixUnit x y + matrixUnit y x) (hHerm_sym x y)]
      have h14 : (1 / 4 : ℝ) = ((1 / 4 : ℂ)).re := by norm_num
      have him14 : ((1 / 4 : ℂ)).im = 0 := by norm_num
      have hmul14 : ∀ z : ℂ, (1 / 4 : ℝ) * z.re = ((1 / 4 : ℂ) * z).re := fun z ↦ by
        rw [Complex.mul_re, ← h14, him14, zero_mul, sub_zero]
      simp_rw [← Complex.re_sum]
      rw [hmul14]
      rw [← Complex.add_re]
      congr 1
      let coeff : ℂ := ((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹)
      have hLHS1 : (∑ x : ι, coeff * ∑ i : ι, ∑ j : ι,
            if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
              adMatrix Wm (matrixUnit x x) i j *
                adMatrix Wm (matrixUnit x x) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
            else 0) =
          coeff * ∑ x : ι, ∑ i : ι, ∑ j : ι,
            if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
              adMatrix Wm (matrixUnit x x) i j *
                adMatrix Wm (matrixUnit x x) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
            else 0 := (Finset.mul_sum _ _ _).symm
      have hLHS2 : (1 / 4 : ℂ) * (∑ x : ι, ∑ y ∈ Finset.univ.erase x, coeff * ∑ i : ι, ∑ j : ι,
            if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
              adMatrix Wm (matrixUnit x y + matrixUnit y x) i j *
                adMatrix Wm (matrixUnit x y + matrixUnit y x)
                  (e.symm ((e j).1, r)) (e.symm ((e i).1, r)) else 0) =
          coeff * ∑ x : ι, ∑ y ∈ Finset.univ.erase x, (1 / 4 : ℂ) * ∑ i : ι, ∑ j : ι,
            if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
              adMatrix Wm (matrixUnit x y + matrixUnit y x) i j *
                adMatrix Wm (matrixUnit x y + matrixUnit y x)
                  (e.symm ((e j).1, r)) (e.symm ((e i).1, r)) else 0 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      change (∑ x : ι, coeff * _) +
          (1 / 4 : ℂ) * (∑ x : ι, ∑ y ∈ Finset.univ.erase x, coeff * _) =
        coeff * _
      rw [hLHS1, hLHS2, ← mul_add]
      congr 1
      rw [Finset.sum_comm]
      have hsum_push : ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
            (1 / 4 : ℂ) * ∑ i : ι, ∑ j : ι,
              (if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
                adMatrix Wm (matrixUnit x y + matrixUnit y x) i j *
                  adMatrix Wm (matrixUnit x y + matrixUnit y x)
                    (e.symm ((e j).1, r)) (e.symm ((e i).1, r)) else 0) =
          ∑ i : ι, ∑ j : ι, (if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
            (1 / 4 : ℂ) * ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
              (Wm i x * Wm j y + Wm i y * Wm j x) *
                (Wm (e.symm ((e j).1, r)) x * Wm (e.symm ((e i).1, r)) y +
                 Wm (e.symm ((e j).1, r)) y * Wm (e.symm ((e i).1, r)) x) else 0) := by
        have hstep : ∀ x y : ι,
            (1 / 4 : ℂ) * ∑ i : ι, ∑ j : ι,
              (if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
                adMatrix Wm (matrixUnit x y + matrixUnit y x) i j *
                  adMatrix Wm (matrixUnit x y + matrixUnit y x)
                    (e.symm ((e j).1, r)) (e.symm ((e i).1, r)) else 0) =
            ∑ i : ι, ∑ j : ι, (if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
              (1 / 4 : ℂ) * ((Wm i x * Wm j y + Wm i y * Wm j x) *
                (Wm (e.symm ((e j).1, r)) x * Wm (e.symm ((e i).1, r)) y +
                 Wm (e.symm ((e j).1, r)) y * Wm (e.symm ((e i).1, r)) x)) else 0) := by
          intro x y
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : (e i).2 = (e j).2
          · simp only [h, ↓reduceIte, Finset.mul_sum, map_add, Matrix.add_apply, hAd_mu]
          · simp [h]
        simp_rw [hstep]
        have hpull_ij : ∀ x : ι,
            ∑ y ∈ Finset.univ.erase x, ∑ i : ι, ∑ j : ι,
              (if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
                (1 / 4 : ℂ) * ((Wm i x * Wm j y + Wm i y * Wm j x) *
                  (Wm (e.symm ((e j).1, r)) x * Wm (e.symm ((e i).1, r)) y +
                   Wm (e.symm ((e j).1, r)) y * Wm (e.symm ((e i).1, r)) x)) else 0) =
            ∑ i : ι, ∑ j : ι, ∑ y ∈ Finset.univ.erase x,
              (if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
                (1 / 4 : ℂ) * ((Wm i x * Wm j y + Wm i y * Wm j x) *
                  (Wm (e.symm ((e j).1, r)) x * Wm (e.symm ((e i).1, r)) y +
                   Wm (e.symm ((e j).1, r)) y * Wm (e.symm ((e i).1, r)) x)) else 0) := by
          intro x
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        simp_rw [hpull_ij]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : (e i).2 = (e j).2
        · simp only [h, ↓reduceIte]
          have hpull_r : ∀ x : ι,
              ∑ y ∈ Finset.univ.erase x, ∑ r : Fin (n - m) → Bool,
                (1 / 4 : ℂ) * ((Wm i x * Wm j y + Wm i y * Wm j x) *
                  (Wm (e.symm ((e j).1, r)) x * Wm (e.symm ((e i).1, r)) y +
                   Wm (e.symm ((e j).1, r)) y * Wm (e.symm ((e i).1, r)) x)) =
              ∑ r : Fin (n - m) → Bool, ∑ y ∈ Finset.univ.erase x,
                (1 / 4 : ℂ) * ((Wm i x * Wm j y + Wm i y * Wm j x) *
                  (Wm (e.symm ((e j).1, r)) x * Wm (e.symm ((e i).1, r)) y +
                   Wm (e.symm ((e j).1, r)) y * Wm (e.symm ((e i).1, r)) x)) :=
            fun _ ↦ Finset.sum_comm
          simp_rw [hpull_r]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
        · simp [h]
      rw [hsum_push]
      -- Now swap the diagonal sum too and combine with hquad
      have hdiag_push : ∑ i : ι, ∑ x : ι, ∑ j : ι,
            (if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
              adMatrix Wm (matrixUnit x x) i j *
                adMatrix Wm (matrixUnit x x) (e.symm ((e j).1, r)) (e.symm ((e i).1, r)) else 0) =
          ∑ i : ι, ∑ j : ι, if (e i).2 = (e j).2 then ∑ r : Fin (n - m) → Bool,
            ∑ x : ι, (Wm i x * Wm j x) *
              (Wm (e.symm ((e j).1, r)) x * Wm (e.symm ((e i).1, r)) x) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : (e i).2 = (e j).2
        · simp only [h, ↓reduceIte, hAd_mu]
          exact Finset.sum_comm
        · simp [h]
      rw [hdiag_push, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : (e i).2 = (e j).2
      · simp only [h, ↓reduceIte, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ hquad i j (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
      · simp [h]
    rw [hLHS_re]
    -- Count the explicit double sum over (i, j) = e.symm (a, s), e.symm (b, t) with s = t
    have hcount : ∑ i : ι, ∑ j : ι, (if (e i).2 = (e j).2 then
          ∑ r : Fin (n - m) → Bool,
            (1 / 2 : ℂ) *
              ((if i = e.symm ((e j).1, r) then 1 else 0) *
                (if j = e.symm ((e i).1, r) then 1 else 0) +
              (if i = e.symm ((e i).1, r) then 1 else 0) *
                (if j = e.symm ((e j).1, r) then 1 else 0)) else 0) =
        ((2 ^ (n - m) : ℂ) * ((2 ^ m : ℂ) * ((2 ^ m : ℂ) + 1)) / 2) := by
      have heq_sum := Fintype.sum_equiv e.symm
        (fun p : (Fin m → Bool) × (Fin (n - m) → Bool) ↦
          ∑ q : (Fin m → Bool) × (Fin (n - m) → Bool),
            if p.2 = q.2 then
              ∑ r : Fin (n - m) → Bool,
                (1 / 2 : ℂ) *
                  ((if p = (q.1, r) then 1 else 0) * (if q = (p.1, r) then 1 else 0) +
                   (if p = (p.1, r) then 1 else 0) * (if q = (q.1, r) then 1 else 0))
            else 0)
        (fun i : ι ↦ ∑ j : ι, if (e i).2 = (e j).2 then
          ∑ r : Fin (n - m) → Bool,
            (1 / 2 : ℂ) *
              ((if i = e.symm ((e j).1, r) then 1 else 0) *
                (if j = e.symm ((e i).1, r) then 1 else 0) +
              (if i = e.symm ((e i).1, r) then 1 else 0) *
                (if j = e.symm ((e j).1, r) then 1 else 0)) else 0)
        (fun p ↦ by
          refine Fintype.sum_equiv e.symm _ _ fun q ↦ ?_
          simp only [Equiv.apply_symm_apply]
          split_ifs with h
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [e.symm.injective.eq_iff]
          · rfl)
      rw [← heq_sum]
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ (a : Fin m → Bool) (s : Fin (n - m) → Bool),
          ∑ b : Fin m → Bool, ∑ t : Fin (n - m) → Bool,
            (if s = t then
              ∑ r : Fin (n - m) → Bool,
                (1 / 2 : ℂ) *
                  ((if (a, s) = (b, r) then 1 else 0) * (if (b, t) = (a, r) then 1 else 0) +
                   (if (a, s) = (a, r) then 1 else 0) * (if (b, t) = (b, r) then 1 else 0))
            else 0) = (1 / 2 : ℂ) * (1 + (2 ^ m : ℂ)) := by
        intro a s
        have hstep : ∀ b : Fin m → Bool,
            ∑ t : Fin (n - m) → Bool,
              (if s = t then
                ∑ r : Fin (n - m) → Bool,
                  (1 / 2 : ℂ) *
                    ((if (a, s) = (b, r) then 1 else 0) * (if (b, t) = (a, r) then 1 else 0) +
                     (if (a, s) = (a, r) then 1 else 0) * (if (b, t) = (b, r) then 1 else 0))
              else 0) = (1 / 2 : ℂ) * ((if a = b then 1 else 0) + 1) := by
          intro b
          rw [Finset.sum_eq_single s (fun t _ ht ↦ by simp [Ne.symm ht])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [Prod.mk.injEq, Ne.symm hr])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [Prod.mk.injEq, and_true, ↓reduceIte, mul_one]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, Ne.symm hab]
        simp_rw [hstep]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin]
        push_cast; rfl
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; ring
    rw [hcount]
    have h2R : ((2 : ℂ) ^ (n - m)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsimp : ((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹) *
        ((2 ^ (n - m) : ℂ) * ((2 ^ m : ℂ) * ((2 ^ m : ℂ) + 1)) / 2) =
        (((dL * (dL + 1)) / (2 * d) : ℝ) : ℂ) := by
      dsimp only [d, dL]
      push_cast
      field_simp [h2R, pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0)]
    rw [hsimp, Complex.ofReal_re]
  -- Integrate htrace_inv over W ~ μ_O to solve for α - β
  have hLHS_int : (∑ x : ι, B (matrixUnit x x) (matrixUnit x x)) +
      (1 / 4 : ℝ) * ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
        B (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) =
      (dL * (dL + 1)) / (2 * d) := by
    have h1 : (∑ x : ι, B (matrixUnit x x) (matrixUnit x x)) =
        ∫ W : orthogonalSubgroup n, ∑ x : ι, g W (matrixUnit x x) (matrixUnit x x)
          ∂(TauCeti.haarProb (orthogonalSubgroup n)) :=
      (integral_finsetSum _ fun x _ ↦ hint_g _ _).symm
    have h2 : ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
          B (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) =
        ∫ W : orthogonalSubgroup n, ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
          g W (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x)
          ∂(TauCeti.haarProb (orthogonalSubgroup n)) := by
      calc
        ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
            B (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x)
          = ∑ x : ι, ∫ W : orthogonalSubgroup n, ∑ y ∈ Finset.univ.erase x,
              g W (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x)
              ∂(TauCeti.haarProb (orthogonalSubgroup n)) :=
            Finset.sum_congr rfl fun x _ ↦ (integral_finsetSum _ fun y _ ↦ hint_g _ _).symm
        _ = _ := (integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint_g _ _).symm
    rw [h1, h2, ← integral_const_mul, ← integral_add (integrable_finsetSum _ fun x _ ↦ hint_g _ _)
      ((integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint_g _ _).const_mul _)]
    simp_rw [htrace_inv]
    simp
  have hLHS_eval : (∑ x : ι, B (matrixUnit x x) (matrixUnit x x)) +
      (1 / 4 : ℝ) * ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
        B (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) =
      d * α + d * (d - 1) / 2 * (α - β) := by
    have hdiag_sum : ∑ x : ι, B (matrixUnit x x) (matrixUnit x x) = d * α := by
      rw [Finset.sum_congr rfl fun x _ ↦ hB_diag x, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard_ι]
    have hoff_sum : ∑ x : ι, ∑ y ∈ Finset.univ.erase x,
        B (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) =
        d * (d - 1) * (2 * (α - β)) := by
      have hrow : ∀ x : ι, ∑ y ∈ Finset.univ.erase x,
          B (matrixUnit x y + matrixUnit y x) (matrixUnit x y + matrixUnit y x) =
          (d - 1) * (2 * (α - β)) := fun x ↦ by
        rw [Finset.sum_congr rfl fun y hy ↦ hB_sym_off x y (Finset.ne_of_mem_erase hy).symm,
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Nat.cast_sub (Fintype.card_pos (α := ι)), Nat.cast_one, hcard_ι]
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ι, mul_assoc]
    rw [hdiag_sum, hoff_sum]
    ring
  -- Express B(Z1, Z1) = d * (α - β)
  have hZ1_decomp : Z1 = ∑ x : ι, ((if x ⟨0, by omega⟩ then (-1 : ℝ) else 1 : ℝ) : ℂ) •
      matrixUnit x x := by
    ext i j
    simp only [Z1, pauliZPow_apply, Matrix.sum_apply, Matrix.smul_apply, matrixUnit_apply,
      smul_eq_mul]
    have hdot : (fun k : Fin n ↦ decide (k = ⟨0, by omega⟩)) ⬝ᵥ j = j ⟨0, by omega⟩ := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single ⟨0, by omega⟩
        (fun k _ hk ↦ by simp only [hk, decide_false]; cases j k <;> rfl)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [decide_true]
      cases j ⟨0, by omega⟩ <;> rfl
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, hdot, and_self, mul_one]
      cases i ⟨0, by omega⟩ <;> simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]]
      simp [hij]
  have hsum_sgn : ∑ x : ι, (if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) = 0 := by
    let flip : ι ≃ ι := Equiv.addRight (fun k : Fin n ↦ decide (k = ⟨0, by omega⟩))
    have hflip : ∀ x : ι, (if flip x ⟨0, by omega⟩ then (-1 : ℝ) else 1) =
        -(if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) := by
      intro x
      have hx : flip x ⟨0, by omega⟩ = !(x ⟨0, by omega⟩) := by
        change (x ⟨0, by omega⟩ ^^ true) = !(x ⟨0, by omega⟩)
        cases x ⟨0, by omega⟩ <;> rfl
      rw [hx]
      cases x ⟨0, by omega⟩ <;> norm_num
    have h1 := Fintype.sum_equiv flip (fun x ↦ if flip x ⟨0, by omega⟩ then (-1 : ℝ) else 1)
      (fun x ↦ if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) (fun _ ↦ rfl)
    simp_rw [hflip, Finset.sum_neg_distrib] at h1
    linarith
  have hBZ1 : B Z1 Z1 = d * (α - β) := by
    rw [hZ1_decomp, hB_sum_left]
    simp_rw [hB_smul_left, hB_sum_right, hB_smul_right]
    have hinner : ∀ x : ι, ∑ y : ι, (if y ⟨0, by omega⟩ then (-1 : ℝ) else 1) *
        B (matrixUnit x x) (matrixUnit y y) =
        (if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) * (α - β) := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hB_diag x]
      have hoff : ∑ y ∈ Finset.univ.erase x, (if y ⟨0, by omega⟩ then (-1 : ℝ) else 1) *
          B (matrixUnit x x) (matrixUnit y y) =
          -(if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) * β := by
        rw [Finset.sum_congr rfl fun y hy ↦ by
            rw [hB_diag_off x y (Finset.ne_of_mem_erase hy).symm], ← Finset.sum_mul]
        have hrest : ∑ y ∈ Finset.univ.erase x, (if y ⟨0, by omega⟩ then (-1 : ℝ) else 1) =
            -(if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) := by
          have := Finset.add_sum_erase Finset.univ
            (fun y : ι ↦ if y ⟨0, by omega⟩ then (-1 : ℝ) else 1) (Finset.mem_univ x)
          linarith
        rw [hrest]
      rw [hoff]; ring
    simp_rw [hinner]
    have hsq : ∀ x : ι, (if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) *
        ((if x ⟨0, by omega⟩ then (-1 : ℝ) else 1) * (α - β)) = α - β := fun x ↦ by
      split_ifs <;> ring
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ι]
  -- Identify integral of pauliOTOC with B Z1 Z1 and solve algebraically
  have hotoc_eq : ∫ W : orthogonalSubgroup n,
      pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm)
      ∂(TauCeti.haarProb (orthogonalSubgroup n)) = B Z1 Z1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only [g]
    rw [pauliOTOC_eq_hsProjLeft, ← trace_conjTranspose_mul_hsProjSplit hm]
    have hcard_prod : (Fintype.card ((Fin m → Bool) × (Fin (n - m) → Bool)) : ℝ) = (2 ^ n : ℝ) := by
      rw [Fintype.card_congr e.symm, hcard_ι]
    rw [hcard_prod]
  rw [hotoc_eq, hBZ1]
  have hd_ge2 : (2 : ℝ) ≤ d := by
    dsimp only [d]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hd_pos : 0 < d := by linarith
  have hden_pos : 0 < (d + 2) * (d - 1) := by nlinarith
  rw [hLHS_eval] at hLHS_int
  have hsolve : (d + 2) * (d - 1) * (d * (α - β)) = dL ^ 2 + dL - 2 := by
    have h1 : d * (d * α + d * (d - 1) / 2 * (α - β)) = dL * (dL + 1) / 2 := by
      rw [hLHS_int]; field_simp [hd_pos.ne']
    nlinarith [hαβ_one]
  exact (eq_div_iff hden_pos.ne').mpr (by linarith)

/-- **Corollary 2 (orthogonal case, `cor:orthogonal-symplectic`)**: Let `μE` be any probability
ensemble of `n`-qubit unitaries supported on depth-`L` nearest-neighbour 1D circuits. For `n ≥ 2`
and `L + 2 ≤ n`, with `d = 2^n`,
`‖Φ_{μE}^(2) - Φ_{μ_{O(d)}}^(2)‖_◇ ≥ d(3d + 2) / (4(d + 2)(d - 1))`. -/
theorem orthogonal_shallow_design_lower_bound {n L : ℕ} (hn : 2 ≤ n) (hL : L + 2 ≤ n)
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U) :
    let d : ℝ := (2 : ℝ) ^ n
    (d * (3 * d + 2)) / (4 * (d + 2) * (d - 1)) ≤
      diamondNorm (momentChannel μE 2 -
        momentChannel (haarMeasureOn (orthogonalSubgroup n)) 2) := by
  intro d
  let m := L + 1
  have hm : m ≤ n := by omega
  let e := splitQubitsEquiv m n hm
  let j₀ : Fin n := ⟨0, by omega⟩
  let Z1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliZPow (fun k ↦ decide (k = j₀))
  have hZ1_unit : Z1 ∈ unitaryGroup (Fin n → Bool) ℂ := pauliZPow_mem_unitaryGroup _
  have hZ1_supp : SupportedOn {j₀} Z1 := by
    have hfun : (fun k : Fin n ↦ decide (k = j₀)) = Pi.single j₀ true := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp
      · simp [hk]; rfl
    have hzero : (0 : Fin n → Bool) = Pi.single j₀ false := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp; rfl
      · simp [hk]
    have h1 : Z1 = pauliString (Pi.single j₀ false) (Pi.single j₀ true) := by
      rw [← hfun, ← hzero]
      simp [Z1, pauliString, pauliXPow_zero]
    rw [h1]
    exact supportedOn_pauliString_single j₀ false true
  have hsupp : ∀ U ∈ μE.support, ∃ U_L ∈ unitaryGroup (Fin m → Bool) ℂ,
      (adMatrix (U : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm =
        U_L ⊗ₖ (1 : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ) := by
    intro U hU
    have hcone : j₀.1 + L < m := by dsimp [j₀, m]; omega
    obtain ⟨U_L, hUL_eq⟩ :=
      exists_kronecker_one_adMatrix_depthLCircuit hm hcone (hdepth U hU) hZ1_supp
    have hAd_unit : (adMatrix (U : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm ∈
        unitaryGroup ((Fin m → Bool) × (Fin (n - m) → Bool)) ℂ := by
      have hAd : adMatrix (U : Matrix _ _ ℂ) Z1 ∈ unitaryGroup (Fin n → Bool) ℂ :=
        adMatrix_mem_unitaryGroup U.prop hZ1_unit
      have hU' := (unitaryGroupCongr e.symm ⟨_, hAd⟩).prop
      rwa [unitaryGroupCongr_apply] at hU'
    rw [hUL_eq] at hAd_unit
    exact ⟨U_L, mem_unitaryGroup_of_kronecker_one_mem hAd_unit, hUL_eq⟩
  have hbound := diamondNorm_momentChannel_two_ge_one_sub_otoc_of_equiv e (orthogonalSubgroup n)
    isMaximallyEntangled_maxEntangled (orthogonal_bell_invariant n) hZ1_unit μE hsupp
  rw [orthogonal_pauliZ_otoc hm (by omega)] at hbound
  let dL : ℝ := (2 : ℝ) ^ m
  have hd_ge4 : (4 : ℝ) ≤ d := by
    dsimp only [d]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hdL_le : 2 * dL ≤ d := by
    dsimp only [d, dL]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) := (pow_succ' (2 : ℝ) m).symm
    rw [hpow]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdL_pos : 0 ≤ dL := by positivity
  have hden_pos : 0 < (d + 2) * (d - 1) := by nlinarith
  have hnum_le : dL ^ 2 + dL - 2 ≤ (d ^ 2 + 2 * d - 8) / 4 := by nlinarith
  have hineq : (d * (3 * d + 2)) / (4 * (d + 2) * (d - 1)) ≤
      1 - (dL ^ 2 + dL - 2) / ((d + 2) * (d - 1)) := by
    have hrewrite : (d * (3 * d + 2)) / (4 * (d + 2) * (d - 1)) +
        (dL ^ 2 + dL - 2) / ((d + 2) * (d - 1)) =
        (d * (3 * d + 2) + 4 * (dL ^ 2 + dL - 2)) / (4 * ((d + 2) * (d - 1))) := by
      field_simp [hden_pos.ne']
    rw [le_sub_iff_add_le, hrewrite, div_le_one (by positivity)]
    nlinarith
  exact hineq.trans hbound

/-- Non-vacuity witness for Corollary 2 (orthogonal case, `n = 2`, `L = 0`): the identity Dirac
ensemble achieves diamond distance at least `7 / 9` from the 2-qubit orthogonal 2-design. -/
theorem orthogonal_shallow_design_witness :
    (7 / 9 : ℝ) ≤
      diamondNorm (momentChannel (Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ)) 2 -
        momentChannel (haarMeasureOn (orthogonalSubgroup 2)) 2) := by
  have hsupp : ∀ U ∈ (Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ)).support,
      IsDepthLCircuit 2 0 U := by
    intro U hU
    have h1 : U = 1 := by
      by_contra hne
      have hopen : IsOpen ({(1 : unitaryGroup (Fin 2 → Bool) ℂ)}ᶜ) := isOpen_compl_singleton
      have hnhds : ({(1 : unitaryGroup (Fin 2 → Bool) ℂ)}ᶜ) ∈ nhds U := hopen.mem_nhds hne
      have hzero : Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ) ({1}ᶜ) = 0 := by
        rw [Measure.dirac_apply' _ hopen.measurableSet]
        simp
      exact (Measure.notMem_support_iff_exists.mpr ⟨_, hnhds, hzero⟩) hU
    rw [h1]
    exact isDepthLCircuit_one 2 0
  have h := orthogonal_shallow_design_lower_bound (n := 2) (L := 0) (by decide) (by decide)
    (Measure.dirac 1) hsupp
  norm_num at h
  exact h

end Papers.arxiv_2608_13528
