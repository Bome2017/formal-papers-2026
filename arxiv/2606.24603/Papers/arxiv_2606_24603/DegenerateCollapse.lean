module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Erben, "Toeplitz Determinants and
   Admissible Correlation Intervals", arXiv:2606.24603, https://arxiv.org/abs/2606.24603.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24603.AdmissibleInterval

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Degenerate Collapse of Admissible Correlation Intervals

This module formalizes the degenerate regime where a leading principal Toeplitz correlation matrix
`A_m` becomes singular (`D_m = 0`), causing every subsequent admissible correlation interval to
collapse to a unique point and have width `Δ_n = 0`. Combining this collapse with the positive
definite case yields the full piecewise form of SH Equation (38):
`Δ_n = if 0 < D_{n-1} then 2 D_n / D_{n-1} else 0` for all `n ≥ 1` whenever `A_n` is positive
semidefinite.

## Main declarations

* `Papers.arxiv_2606_24603.head_ne_zero_of_mulVec_eq_zero`,
  `Papers.arxiv_2606_24603.exists_kernel_vec_head_ne_zero`
* `Papers.arxiv_2606_24603.kernel_recurrence_of_posSemidef`,
  `Papers.arxiv_2606_24603.eq_of_kernel_recurrence`
* `Papers.arxiv_2606_24603.admissibleCorrSet_eq_singleton_of_kernel`,
  `Papers.arxiv_2606_24603.admissibleCorrSet_eq_singleton_of_not_posDef`,
  `Papers.arxiv_2606_24603.admissibleCorrSet_eq_singleton_of_det_pred_eq_zero`
* `Papers.arxiv_2606_24603.corrDet_eq_zero_of_singular_le`,
  `Papers.arxiv_2606_24603.corrIntervalWidth_eq_zero_of_not_posDef`,
  `Papers.arxiv_2606_24603.corrIntervalWidth_eq_zero_of_det_pred_eq_zero`,
  `Papers.arxiv_2606_24603.corrMarginProd_eq_zero_of_not_posDef`
* `Papers.arxiv_2606_24603.corrIntervalWidth_eq_piecewise`,
  `Papers.arxiv_2606_24603.admissibleCorrSet_eq_Icc_bounds`,
  `Papers.arxiv_2606_24603.corrDet_succ_eq_mul_corrMarginProd`

## Source correspondence

* Section 4 (`SH_research_note.tex`, `arXiv:2606.24603`):
  - Null vector `A_m v = 0` with `v_0 ≠ 0`:
    `Papers.arxiv_2606_24603.head_ne_zero_of_mulVec_eq_zero`,
    `Papers.arxiv_2606_24603.exists_kernel_vec_head_ne_zero`
  - Linear recurrence `∑_{j=0}^{m-1} v_j r_{m+s-j} = 0` and unique determination of `r_{m+s}`:
    `Papers.arxiv_2606_24603.kernel_recurrence_of_posSemidef`,
    `Papers.arxiv_2606_24603.eq_of_kernel_recurrence`
  - Singleton collapse and zero width `Δ_n = 0`:
    `Papers.arxiv_2606_24603.admissibleCorrSet_eq_singleton_of_not_posDef`,
    `Papers.arxiv_2606_24603.admissibleCorrSet_eq_singleton_of_det_pred_eq_zero`,
    `Papers.arxiv_2606_24603.corrIntervalWidth_eq_zero_of_det_pred_eq_zero`
  - Full piecewise SH Equation (38) (`2 D_n / D_{n-1}` if `D_{n-1} > 0`, `0` if `D_{n-1} = 0`):
    `Papers.arxiv_2606_24603.corrIntervalWidth_eq_piecewise`
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2606_24603

/-! ### 1. Kernel vectors of the first singular Toeplitz matrix -/

section Kernel

/-- Any nonzero null vector `v` of `A_m` (`1 ≤ m`) whose trailing `(m - 1) × (m - 1)` Toeplitz
block `A_{m-1}` is positive definite must have nonzero leading coordinate `v 0`. -/
theorem head_ne_zero_of_mulVec_eq_zero {r : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hPrev : (corrMatrix r (m - 1)).PosDef) {v : Fin m → ℝ} (hv_ne : v ≠ 0)
    (hv : corrMatrix r m *ᵥ v = 0) : v ⟨0, hm⟩ ≠ 0 := by
  cases m with
  | zero => omega
  | succ k =>
    intro hv0
    have hv0' : v 0 = 0 := hv0
    have hPrev' : (corrMatrix r k).PosDef := Nat.add_sub_cancel k 1 ▸ hPrev
    have hw : corrMatrix r k *ᵥ (v ∘ Fin.succ) = 0 := by
      ext i
      have hrow := congrFun hv i.succ
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply] at hrow ⊢
      have h0 : corrMatrix r (k + 1) i.succ 0 * v 0 = 0 := by rw [hv0', mul_zero]
      rw [h0, zero_add] at hrow
      calc
        ∑ j : Fin k, corrMatrix r k i j * v j.succ
          = ∑ j : Fin k, (corrMatrix r (k + 1)).submatrix Fin.succ Fin.succ i j * v j.succ := by
            rw [corrMatrix_submatrix_succ]
        _ = 0 := hrow
    have hw0 : v ∘ Fin.succ = 0 := hPrev'.mulVec_injective (by rw [hw, mulVec_zero])
    apply hv_ne
    ext i
    refine Fin.cases hv0' (fun j ↦ congrFun hw0 j) i

/-- If `1 ≤ m`, `A_{m-1}` is positive definite, `A_m` is positive semidefinite, and `D_m = 0`,
then `A_m` has a null vector `v : Fin m → ℝ` with nonzero leading coordinate `v 0`. -/
theorem exists_kernel_vec_head_ne_zero {r : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hPrev : (corrMatrix r (m - 1)).PosDef) (hAm : (corrMatrix r m).PosSemidef)
    (hdet : corrDet r m = 0) :
    ∃ v : Fin m → ℝ, corrMatrix r m *ᵥ v = 0 ∧ v ⟨0, hm⟩ ≠ 0 := by
  have hnot_pd : ¬ (corrMatrix r m).PosDef := by
    rw [hAm.posDef_iff_det_ne_zero, not_not, ← corrDet_def]
    exact hdet
  rw [hAm.posDef_iff_mulVec_injective] at hnot_pd
  simp only [Function.Injective, not_forall] at hnot_pd
  rcases hnot_pd with ⟨x, y, hxy, hne⟩
  refine ⟨x - y, ?_, head_ne_zero_of_mulVec_eq_zero hm hPrev (sub_ne_zero.mpr hne) ?_⟩
  · rw [mulVec_sub, hxy, sub_self]
  · rw [mulVec_sub, hxy, sub_self]

/-- **Positive-semidefinite extension recurrence.** If `v` is a null vector of `A_m` and
`A_{m + s + 1}` is positive semidefinite, then `∑ j : Fin m, v j * r (m + s - j) = 0`. -/
theorem kernel_recurrence_of_posSemidef {r : ℕ → ℝ} {m s : ℕ} {v : Fin m → ℝ}
    (hv : corrMatrix r m *ᵥ v = 0) (hExt : (corrMatrix r (m + s + 1)).PosSemidef) :
    ∑ j : Fin m, v j * r (m + s - (j : ℕ)) = 0 := by
  let idx : Fin m ⊕ Fin 1 → Fin (m + s + 1) :=
    Sum.elim (Fin.castLE (by omega)) fun _ ↦ Fin.last (m + s)
  let S : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
    (corrMatrix r (m + s + 1)).submatrix idx idx
  have hS : S.PosSemidef := hExt.submatrix idx
  have hS11 : S.toBlocks₁₁ = corrMatrix r m := by
    rw [Matrix.toBlocks₁₁_eq_submatrix]
    ext i j
    simp only [S, submatrix_apply, idx, Sum.elim_inl]
    exact congrFun₂ (corrMatrix_submatrix_castLE r (k := m) (n := m + s + 1) (by omega)) i j
  have hblock := hS.toBlocks₂₁_mulVec_eq_zero (x := v) (by rw [hS11, hv])
  have hrow := congrFun hblock 0
  simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
  rw [Matrix.toBlocks₂₁_eq_submatrix] at hrow
  calc
    ∑ j : Fin m, v j * r (m + s - (j : ℕ))
      = ∑ j : Fin m, S (Sum.inr 0) (Sum.inl j) * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hle : (Fin.castLE (by omega) j : Fin (m + s + 1)) ≤ Fin.last (m + s) :=
          Fin.le_last _
        have hentry :
            S (Sum.inr 0) (Sum.inl j) = r (m + s - (j : ℕ)) := by
          simp only [S, submatrix_apply, idx, Sum.elim_inr, Sum.elim_inl]
          rw [corrMatrix_apply_of_ge r hle, Fin.val_last, Fin.val_castLE]
        rw [hentry, mul_comm]
    _ = 0 := by simpa only [submatrix_apply] using hrow

/-- Any linear recurrence `∑_{j=0}^{m-1} v_j r_{m+s-j} = 0` with `v_0 ≠ 0` determines `r_{m+s}`
uniquely from the preceding terms `r_k` (`k < m + s`). -/
theorem eq_of_kernel_recurrence {r₁ r₂ : ℕ → ℝ} {m s : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ}
    (hv0 : v ⟨0, hm⟩ ≠ 0) (hagree : ∀ k < m + s, r₁ k = r₂ k)
    (h1 : ∑ j : Fin m, v j * r₁ (m + s - (j : ℕ)) = 0)
    (h2 : ∑ j : Fin m, v j * r₂ (m + s - (j : ℕ)) = 0) :
    r₁ (m + s) = r₂ (m + s) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [Fin.sum_univ_succ] at h1 h2
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at h1 h2
    have htail :
        (∑ j : Fin k, v j.succ * r₁ (k + 1 + s - ((j : ℕ) + 1))) =
          (∑ j : Fin k, v j.succ * r₂ (k + 1 + s - ((j : ℕ) + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hagree (k + 1 + s - ((j : ℕ) + 1)) (by omega)]
    have hmul : v 0 * r₁ (k + 1 + s) = v 0 * r₂ (k + 1 + s) := by linarith
    exact mul_left_cancel₀ hv0 hmul

end Kernel

/-! ### 2. Singleton collapse and the piecewise width formula -/

section Collapse

private theorem posSemidef_of_kernel_head_ne_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hSymm : A.IsSymm) (hSub : (A.submatrix Fin.succ Fin.succ).PosSemidef)
    {w : Fin (n + 1) → ℝ} (hw : A *ᵥ w = 0) (hw0 : w 0 ≠ 0) :
    A.PosSemidef := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun u ↦ ?_⟩
  let c : ℝ := u 0 / w 0
  let u' : Fin (n + 1) → ℝ := u - c • w
  have hu'0 : u' 0 = 0 := by
    simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp
    ring
  have hlin : star u ⬝ᵥ A *ᵥ u = star u' ⬝ᵥ A *ᵥ u' := by
    have hu_eq : u = u' + c • w := by simp [u']
    have hwA : w ⬝ᵥ A *ᵥ u' = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, hw, zero_dotProduct]
    calc
      star u ⬝ᵥ A *ᵥ u
        = (u' + c • w) ⬝ᵥ (A *ᵥ u' + c • (A *ᵥ w)) := by
          rw [hu_eq, star_trivial, mulVec_add, mulVec_smul]
      _ = u' ⬝ᵥ A *ᵥ u' + c * (w ⬝ᵥ A *ᵥ u') := by
          simp [hw, add_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = star u' ⬝ᵥ A *ᵥ u' := by rw [hwA, mul_zero, add_zero, star_trivial]
  have hsub_qf :
      star u' ⬝ᵥ A *ᵥ u' = star (u' ∘ Fin.succ) ⬝ᵥ (A.submatrix Fin.succ Fin.succ) *ᵥ
        (u' ∘ Fin.succ) := by
    simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_succ, hu'0, zero_mul, zero_add,
      mul_zero, submatrix_apply, Function.comp_apply]
  rw [hlin, hsub_qf]
  exact hSub.dotProduct_mulVec_nonneg (u' ∘ Fin.succ)

/-- **Singleton collapse from a kernel vector.** Whenever `1 ≤ m ≤ n`, `A_n` is positive
semidefinite, and `A_m` has a null vector `v` with `v 0 ≠ 0`, the admissible set for `r_n` is a
singleton `{x₀}` determined by `∑_{j=0}^{m-1} v_j r_{n-j} = 0` (with `r_n` replaced by `x₀`). -/
theorem admissibleCorrSet_eq_singleton_of_kernel {r : ℕ → ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hAn : (corrMatrix r n).PosSemidef) {v : Fin m → ℝ} (hv : corrMatrix r m *ᵥ v = 0)
    (hv0 : v ⟨0, hm⟩ ≠ 0) :
    ∃ x₀ : ℝ, admissibleCorrSet r n = {x₀} := by
  cases m with
  | zero => omega
  | succ k =>
    let x₀ : ℝ := -(∑ j : Fin k, v j.succ * r (n - ((j : ℕ) + 1))) / v 0
    refine ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx ↦ ?_⟩⟩
    · rw [mem_admissibleCorrSet_iff]
      let r₀ : ℕ → ℝ := Function.update r n x₀
      let w : Fin (n + 1) → ℝ := fun i ↦ if h : (i : ℕ) < k + 1 then v ⟨i, h⟩ else 0
      let castF : Fin (k + 1) → Fin (n + 1) := Fin.castLE (by omega)
      have hw0 : w 0 = v 0 := by simp [w]
      have hsub : ((corrMatrix r₀ (n + 1)).submatrix Fin.succ Fin.succ).PosSemidef := by
        rw [corrMatrix_submatrix_succ, corrMatrix_update_of_le r le_rfl x₀]
        exact hAn
      have hw_mulVec : corrMatrix r₀ (n + 1) *ᵥ w = 0 := by
        ext i
        simp only [mulVec, dotProduct, Pi.zero_apply]
        have hsplit :
            (∑ j : Fin (n + 1), corrMatrix r₀ (n + 1) i j * w j) =
              ∑ j : Fin (k + 1), corrMatrix r₀ (n + 1) i (castF j) * v j := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image castF))]
          · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective _ h)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hlt : (castF j : ℕ) < k + 1 := j.isLt
            have hwk : w (castF j) = v j := by
              dsimp only [w]
              split_ifs
              rfl
            rw [hwk]
          · intro j _ hj
            have hnot : ¬ (j : ℕ) < k + 1 := fun hlt ↦ hj (Finset.mem_image.mpr
              ⟨⟨j, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
            have hwz : w j = 0 := by
              dsimp only [w]
              split_ifs
              rfl
            rw [hwz, mul_zero]
        rw [hsplit]
        by_cases hi_lt : (i : ℕ) < k + 1
        · have hrow := congrFun hv ⟨i, hi_lt⟩
          simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
          calc
            ∑ j : Fin (k + 1), corrMatrix r₀ (n + 1) i (castF j) * v j
              = ∑ j : Fin (k + 1), corrMatrix r (k + 1) ⟨i, hi_lt⟩ j * v j := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hne : ((j : ℤ) - (i : ℤ)).natAbs ≠ n := by omega
                simp only [corrMatrix_apply, castF, Fin.val_castLE, r₀,
                  Function.update_of_ne hne]
            _ = 0 := hrow
        · by_cases hi_n : (i : ℕ) < n
          · let s : ℕ := (i : ℕ) - (k + 1)
            have hrec := kernel_recurrence_of_posSemidef (s := s) hv
              (corrMatrix_posSemidef_of_le (k := (k + 1) + s + 1) (n := n) (by omega) hAn)
            calc
              ∑ j : Fin (k + 1), corrMatrix r₀ (n + 1) i (castF j) * v j
                = ∑ j : Fin (k + 1), v j * r (k + 1 + s - (j : ℕ)) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have hge : castF j ≤ i := by rw [Fin.le_def]; simp [castF]; omega
                  rw [corrMatrix_apply_of_ge r₀ hge]
                  have hne : (i : ℕ) - (j : ℕ) ≠ n := by omega
                  simp only [r₀, castF, Fin.val_castLE, Function.update_of_ne hne, s]
                  rw [mul_comm]
                  congr 2
                  omega
              _ = 0 := hrec
          · have hi_eq : (i : ℕ) = n := by omega
            rw [Fin.sum_univ_succ]
            have h0_le : castF 0 ≤ i := by rw [Fin.le_def]; simp [castF]
            have h0 :
                corrMatrix r₀ (n + 1) i (castF 0) * v 0 = x₀ * v 0 := by
              rw [corrMatrix_apply_of_ge r₀ h0_le]
              simp [r₀, castF, hi_eq]
            have htail :
                ∑ j : Fin k, corrMatrix r₀ (n + 1) i (castF j.succ) * v j.succ =
                  ∑ j : Fin k, v j.succ * r (n - ((j : ℕ) + 1)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj_le : castF j.succ ≤ i := by rw [Fin.le_def]; simp [castF]; omega
              rw [corrMatrix_apply_of_ge r₀ hj_le, Fin.val_castLE, hi_eq, Fin.val_succ]
              have hne : n - ((j : ℕ) + 1) ≠ n := by omega
              rw [show r₀ (n - ((j : ℕ) + 1)) = r (n - ((j : ℕ) + 1)) from
                Function.update_of_ne (f := r) hne x₀, mul_comm]
            rw [h0, htail]
            have hv0' : v 0 ≠ 0 := hv0
            simp only [x₀]
            field_simp
            ring
      exact posSemidef_of_kernel_head_ne_zero (corrMatrix_isSymm r₀ (n + 1)) hsub hw_mulVec
        (hw0.symm ▸ hv0)
    · rw [mem_admissibleCorrSet_iff] at hx
      let r' : ℕ → ℝ := Function.update r n x
      have hv' : corrMatrix r' (k + 1) *ᵥ v = 0 := by
        rw [corrMatrix_update_of_le r hmn x]
        exact hv
      have hrec := kernel_recurrence_of_posSemidef (s := n - (k + 1)) hv' (by
        have heq : (k + 1) + (n - (k + 1)) + 1 = n + 1 := by omega
        rw [heq]
        exact hx)
      rw [Fin.sum_univ_succ] at hrec
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at hrec
      have hhead : (k + 1) + (n - (k + 1)) = n := by omega
      rw [hhead] at hrec
      have hrx : r' n = x := Function.update_self n x r
      have htail :
          ∑ j : Fin k, v j.succ * r' (n - ((j : ℕ) + 1)) =
            ∑ j : Fin k, v j.succ * r (n - ((j : ℕ) + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : n - ((j : ℕ) + 1) ≠ n := by omega
        simp [r', Function.update_of_ne hne]
      rw [hrx, htail] at hrec
      have hv0' : v 0 ≠ 0 := hv0
      simp only [x₀]
      exact eq_div_of_mul_eq hv0' (by linarith)

/-- If `A_n` is positive semidefinite and not positive definite, there exists a minimal singular
index `m` with `1 ≤ m ≤ n`, `A_{m-1}.PosDef`, and `D_m = 0`. -/
theorem exists_first_singular_of_posSemidef_not_posDef {r : ℕ → ℝ} {n : ℕ}
    (hAn : (corrMatrix r n).PosSemidef) (hnot : ¬ (corrMatrix r n).PosDef) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ (corrMatrix r (m - 1)).PosDef ∧ corrDet r m = 0 := by
  classical
  have hex : ∃ m, m ≤ n ∧ corrDet r m = 0 := by
    refine ⟨n, le_rfl, ?_⟩
    by_contra hne
    exact hnot (hAn.posDef_iff_det_ne_zero.mpr (by simpa [corrDet_def] using hne))
  let m := Nat.find hex
  have hm_spec : m ≤ n ∧ corrDet r m = 0 := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    have h0 := hm_spec.2
    rw [hm0, corrDet_zero] at h0
    exact one_ne_zero h0
  have hPrev_pd : (corrMatrix r (m - 1)).PosDef := by
    have hPrev_psd : (corrMatrix r (m - 1)).PosSemidef :=
      corrMatrix_posSemidef_of_le (by omega) hAn
    rw [hPrev_psd.posDef_iff_det_ne_zero, ← corrDet_def]
    intro hzero
    have hmin : ¬ (m - 1 ≤ n ∧ corrDet r (m - 1) = 0) :=
      Nat.find_min hex (by omega : m - 1 < m)
    exact hmin ⟨by omega, hzero⟩
  exact ⟨m, hm_pos, hm_spec.1, hPrev_pd, hm_spec.2⟩

/-- **Singleton collapse whenever `A_n` fails to be positive definite.** If `(corrMatrix r n)` is
positive semidefinite and not positive definite, then `admissibleCorrSet r n` is a singleton. -/
theorem admissibleCorrSet_eq_singleton_of_not_posDef {r : ℕ → ℝ} {n : ℕ}
    (hAn : (corrMatrix r n).PosSemidef) (hnot : ¬ (corrMatrix r n).PosDef) :
    ∃ x₀ : ℝ, admissibleCorrSet r n = {x₀} := by
  obtain ⟨m, hm, hmn, hPrev, hdet⟩ := exists_first_singular_of_posSemidef_not_posDef hAn hnot
  have hAm : (corrMatrix r m).PosSemidef := corrMatrix_posSemidef_of_le hmn hAn
  obtain ⟨v, hv, hv0⟩ := exists_kernel_vec_head_ne_zero hm hPrev hAm hdet
  exact admissibleCorrSet_eq_singleton_of_kernel hm hmn hAn hv hv0

/-- **Singleton collapse when `D_{n-1} = 0`.** Whenever `1 ≤ n`, `A_n` is positive semidefinite,
and `D_{n-1} = 0`, `admissibleCorrSet r n` is a singleton `{x₀}`. -/
theorem admissibleCorrSet_eq_singleton_of_det_pred_eq_zero {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosSemidef) (hprev : corrDet r (n - 1) = 0) :
    ∃ x₀ : ℝ, admissibleCorrSet r n = {x₀} := by
  refine admissibleCorrSet_eq_singleton_of_not_posDef hAn fun hpd ↦ ?_
  have hpdPrev := corrMatrix_posDef_of_le (Nat.sub_lt hn zero_lt_one).le hpd
  have hpos := corrDet_pos_of_posDef hpdPrev
  linarith

/-- Once a leading principal determinant `D_m` vanishes, all larger positive semidefinite
determinants `D_k` (`m ≤ k`) also vanish. -/
theorem corrDet_eq_zero_of_singular_le {r : ℕ → ℝ} {m k : ℕ} (hmk : m ≤ k)
    (hAk : (corrMatrix r k).PosSemidef) (hdet : corrDet r m = 0) :
    corrDet r k = 0 := by
  by_contra hne
  have hpd : (corrMatrix r k).PosDef :=
    hAk.posDef_iff_det_ne_zero.mpr (by simpa [corrDet_def] using hne)
  have hpos := corrDet_pos_of_posDef (corrMatrix_posDef_of_le hmk hpd)
  linarith

/-- If `A_n` is positive semidefinite and not positive definite, then `Δ_n = 0`. -/
theorem corrIntervalWidth_eq_zero_of_not_posDef {r : ℕ → ℝ} {n : ℕ}
    (hAn : (corrMatrix r n).PosSemidef) (hnot : ¬ (corrMatrix r n).PosDef) :
    corrIntervalWidth r n = 0 := by
  obtain ⟨x₀, hset⟩ := admissibleCorrSet_eq_singleton_of_not_posDef hAn hnot
  rw [corrIntervalWidth_def, upperCorrBound_def, lowerCorrBound_def, hset, csSup_singleton,
    csInf_singleton, sub_self]

/-- **Degenerate zero-width collapse (`D_{n-1} = 0`).** Whenever `1 ≤ n`, `A_n` is positive
semidefinite, and `D_{n-1} = 0`, we have `Δ_n = 0`. -/
theorem corrIntervalWidth_eq_zero_of_det_pred_eq_zero {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosSemidef) (hprev : corrDet r (n - 1) = 0) :
    corrIntervalWidth r n = 0 := by
  obtain ⟨x₀, hset⟩ := admissibleCorrSet_eq_singleton_of_det_pred_eq_zero hn hAn hprev
  rw [corrIntervalWidth_def, upperCorrBound_def, lowerCorrBound_def, hset, csSup_singleton,
    csInf_singleton, sub_self]

/-- If `A_{n+1}` is positive semidefinite and `A_n` is not positive definite, then `F_n = 0`. -/
theorem corrMarginProd_eq_zero_of_not_posDef {r : ℕ → ℝ} {n : ℕ}
    (hNext : (corrMatrix r (n + 1)).PosSemidef) (hnot : ¬ (corrMatrix r n).PosDef) :
    corrMarginProd r n = 0 := by
  have hAn : (corrMatrix r n).PosSemidef := corrMatrix_posSemidef_of_le (Nat.le_succ n) hNext
  obtain ⟨x₀, hset⟩ := admissibleCorrSet_eq_singleton_of_not_posDef hAn hnot
  have hmem : r n ∈ admissibleCorrSet r n := (mem_admissibleCorrSet_self r n).mpr hNext
  rw [hset, Set.mem_singleton_iff] at hmem
  rw [corrMarginProd_def, upperCorrBound_def, lowerCorrBound_def, hset, csSup_singleton,
    csInf_singleton, hmem, sub_self, mul_zero]

/-- **Equation (38) of SH (full piecewise form).** For every `1 ≤ n` and positive semidefinite
`A_n`,
`Δ_n = if 0 < D_{n-1} then 2 D_n / D_{n-1} else 0`. -/
theorem corrIntervalWidth_eq_piecewise {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosSemidef) :
    corrIntervalWidth r n =
      if 0 < corrDet r (n - 1) then 2 * corrDet r n / corrDet r (n - 1) else 0 := by
  by_cases hpd : (corrMatrix r n).PosDef
  · have hpos : 0 < corrDet r (n - 1) :=
      corrDet_pos_of_posDef (corrMatrix_posDef_of_le (Nat.sub_le n 1) hpd)
    simp only [hpos, ↓reduceIte]
    exact corrIntervalWidth_eq_of_posDef hn hpd
  · have hw0 : corrIntervalWidth r n = 0 := corrIntervalWidth_eq_zero_of_not_posDef hAn hpd
    have hdetn : corrDet r n = 0 := by
      by_contra hne
      exact hpd (hAn.posDef_iff_det_ne_zero.mpr (by simpa [corrDet_def] using hne))
    split_ifs with hpos
    · simp [hw0, hdetn]
    · exact hw0

/-- For every `1 ≤ n` and positive semidefinite `A_n`, `admissibleCorrSet r n` equals the closed
interval `[r_{n,l}, r_{n,u}]`. -/
theorem admissibleCorrSet_eq_Icc_bounds {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : (corrMatrix r n).PosSemidef) :
    admissibleCorrSet r n = Set.Icc (lowerCorrBound r n) (upperCorrBound r n) := by
  by_cases hpd : (corrMatrix r n).PosDef
  · exact admissibleCorrSet_eq_Icc_bounds_of_posDef hn hpd
  · obtain ⟨x₀, hset⟩ := admissibleCorrSet_eq_singleton_of_not_posDef hAn hpd
    rw [lowerCorrBound_def, upperCorrBound_def, hset, csInf_singleton, csSup_singleton,
      Set.Icc_self]

/-- **Universal determinant step `D_{n+1} = D_{n-1} * F_n`.** Whenever `1 ≤ n` and `A_{n+1}` is
positive semidefinite, `D_{n+1} = D_{n-1} * F_n`. -/
theorem corrDet_succ_eq_mul_corrMarginProd {r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hNext : (corrMatrix r (n + 1)).PosSemidef) :
    corrDet r (n + 1) = corrDet r (n - 1) * corrMarginProd r n := by
  by_cases hpd : (corrMatrix r n).PosDef
  · exact corrDet_succ_eq_mul_corrMarginProd_of_posDef hn hpd
  · have hAn : (corrMatrix r n).PosSemidef := corrMatrix_posSemidef_of_le (Nat.le_succ n) hNext
    have hdetn : corrDet r n = 0 := by
      by_contra hne
      exact hpd (hAn.posDef_iff_det_ne_zero.mpr (by simpa [corrDet_def] using hne))
    have hdet_next : corrDet r (n + 1) = 0 :=
      corrDet_eq_zero_of_singular_le (Nat.le_succ n) hNext hdetn
    have hF0 : corrMarginProd r n = 0 := corrMarginProd_eq_zero_of_not_posDef hNext hpd
    rw [hdet_next, hF0, mul_zero]

end Collapse

end Papers.arxiv_2606_24603
