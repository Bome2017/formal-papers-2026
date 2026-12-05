module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.NuclearAndWeyl
public import Papers.arxiv_2605_12756.VonNeumannAux

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.VonNeumannTrace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rectangular von Neumann Trace Inequality and Equality Characterization

Rectangular von Neumann trace inequality and general full-SVD equality characterization
(including repeated and zero singular values).

## Main declarations

* `vonNeumann_abs_trace_le`, `vonNeumann_abs_trace_eq_iff`.

## Source correspondence

Corresponds to `\label{lem:von_neumann_rectangular}` in
`main.tex` (`arXiv:2605.12756`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace ComplexOrder

section VonNeumannRectangular

/-- **Rectangular von Neumann trace inequality**: for arbitrary real `m × n` matrices `C` and `X`,
`|(Cᵀ * X).trace| ≤ ∑ i : Fin (min m n), s_i(C) * s_i(X)`. -/
theorem vonNeumann_abs_trace_le {m n : ℕ} (C X : Matrix (Fin m) (Fin n) ℝ) :
    |(Cᵀ * X).trace| ≤ ∑ i : Fin (min m n),
      (toEuclideanLin C).singularValues i * (toEuclideanLin X).singularValues i :=
  abs_trace_transpose_mul_le_sum_mul_singularValues_fin C X


private lemma exists_shared_svd_of_trace_rectDiag_aux :
    ∀ (k m n : ℕ) (_hk : min m n = k)
      (sC sX : Fin (min m n) → ℝ) (_hsC_nn : ∀ i, 0 ≤ sC i) (_hsC_anti : Antitone sC)
      (_hsX_nn : ∀ i, 0 ≤ sX i) (_hsX_anti : Antitone sX)
      (X : Matrix (Fin m) (Fin n) ℝ)
      (_hX_sv : ∀ i : Fin (min m n), (toEuclideanLin X).singularValues i = sX i)
      (_htr : ((rectDiag sC)ᵀ * X).trace = ∑ i : Fin (min m n), sC i * sX i),
      ∃ (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        U * rectDiag sC * Vᵀ = rectDiag sC ∧
        X = U * rectDiag sX * Vᵀ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m n hk sC sX hsC_nn hsC_anti hsX_nn hsX_anti X hX_sv htr
    by_cases hk0 : k = 0
    · have hmn : m = 0 ∨ n = 0 := by omega
      refine ⟨1, 1, by simp, by simp, by simp, ?_⟩
      ext i j
      rcases hmn with rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hmin_pos : 0 < min m n := hk.symm ▸ hk_pos
      let _ : NeZero (min m n) := ⟨hmin_pos.ne'⟩
      let c₀ : ℝ := sC ⟨0, hmin_pos⟩
      by_cases hc0 : c₀ = 0
      · have hsC0 : sC = 0 := funext fun i ↦ le_antisymm
          ((hsC_anti (Fin.zero_le i)).trans_eq hc0) (hsC_nn i)
        obtain ⟨D, hD⟩ := exists_fullSVD X
        have hDU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.1
        have hDV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.2.1
        have hDs : D.s = sX := funext fun i ↦ (hD.singularValues_eq i).trans (hX_sv i)
        refine ⟨D.U, D.V, hDU, hDV,
          by rw [hsC0, rectDiag_zero, Matrix.mul_zero, Matrix.zero_mul], ?_⟩
        rw [hD.2.2.2.2, FullSVD.eval_def, ← rectDiag_eq_sigmaMatrix, hDs]
      · have hc0_pos : 0 < c₀ := lt_of_le_of_ne (hsC_nn ⟨0, hmin_pos⟩) (Ne.symm hc0)
        let S_eq := Finset.univ.filter fun i : Fin (min m n) ↦ sC i = c₀
        let a : ℕ := S_eq.card
        have ha_pos : 0 < a := Finset.card_pos.mpr ⟨⟨0, hmin_pos⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl⟩⟩
        have ha_le : a ≤ min m n := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ S_eq
        have ham : a ≤ m := ha_le.trans (min_le_left m n)
        have han : a ≤ n := ha_le.trans (min_le_right m n)
        have hfilt_eq : (Finset.univ.filter fun j : Fin (min m n) ↦ c₀ ≤ sC j) = S_eq := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq]
          exact ⟨fun h ↦ le_antisymm (hsC_anti (Fin.zero_le j)) h, fun h ↦ h.ge⟩
        have hsC_head : ∀ i : Fin (min m n), i.1 < a → sC i = c₀ := fun i hi ↦ by
          have hlt : i.1 < (Finset.univ.filter fun j : Fin (min m n) ↦ c₀ ≤ sC j).card := by
            rwa [hfilt_eq]
          have hge := (Tuple.lt_card_ge_iff_apply_ge_of_antitone hsC_anti).mp hlt
          exact le_antisymm (hsC_anti (Fin.zero_le i)) hge
        have hsC_tail_lt : ∀ i : Fin (min m n), a ≤ i.1 → sC i < c₀ := fun i hi ↦ by
          by_contra hnot; push Not at hnot
          have hlt := (Tuple.lt_card_ge_iff_apply_ge_of_antitone hsC_anti).mpr hnot
          rw [hfilt_eq] at hlt
          exact (Nat.not_lt.mpr hi) hlt
        let DX := canonicalThinSVD X
        have hDX := isOrderedThinSVD_canonicalThinSVD X
        have hDX_s : DX.s = sX := funext fun i ↦ (hDX.singularValues_eq i).trans (hX_sv i)
        let U_C : Matrix (Fin m) (Fin (min m n)) ℝ :=
          (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE (min_le_left m n))
        let V_C : Matrix (Fin n) (Fin (min m n)) ℝ :=
          (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE (min_le_right m n))
        have hUC : U_Cᵀ * U_C = 1 := submatrix_one_transpose_mul_self (min_le_left m n)
        have hVC : V_Cᵀ * V_C = 1 := submatrix_one_transpose_mul_self (min_le_right m n)
        have hrect_C : rectDiag sC = U_C * Matrix.diagonal sC * V_Cᵀ :=
          rectDiag_eq_submatrix_one_mul_diagonal sC
        have hX_svd : X = DX.U * Matrix.diagonal sX * DX.Vᵀ := by
          rw [← hDX_s]; exact hDX.1.2.2.2
        have hUX : DX.Uᵀ * DX.U = 1 := isOrthonormalCols_iff.mp hDX.1.1
        have hVX : DX.Vᵀ * DX.V = 1 := isOrthonormalCols_iff.mp hDX.1.2.1
        have heq_svd :
            ((U_C * Matrix.diagonal sC * V_Cᵀ)ᵀ * (DX.U * Matrix.diagonal sX * DX.Vᵀ)).trace =
              ∑ l : Fin (min (min m n) (min m n)),
                sC (l.castLE (min_le_left _ _)) * sX (l.castLE (min_le_right _ _)) := by
          rw [← hrect_C, ← hX_svd, htr]
          exact (Fintype.sum_equiv (Fin.castOrderIso (min_self (min m n))).toEquiv _ _
            fun _ ↦ rfl).symm
        have hpsd1 : ((rectDiag sC)ᵀ * X).PosSemidef := by
          rw [hrect_C, hX_svd]
          exact svd_trace_eq_imp_posSemidef_transpose_mul hUC hVC hUX hVX
            hsC_nn hsC_anti hsX_nn hsX_anti heq_svd
        have hpsd2 : (rectDiag sC * Xᵀ).PosSemidef := by
          rw [hrect_C, hX_svd]
          exact svd_trace_eq_imp_posSemidef_mul_transpose hUC hVC hUX hVX
            hsC_nn hsC_anti hsX_nn hsX_anti heq_svd
        have hsym1 : ((rectDiag sC)ᵀ * X)ᵀ = (rectDiag sC)ᵀ * X := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using hpsd1.isHermitian.eq
        have hsym2 : (rectDiag sC * Xᵀ)ᵀ = rectDiag sC * Xᵀ := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using hpsd2.isHermitian.eq
        have hmul1 : ∀ (x : Fin n) (y : Fin n), ((rectDiag sC)ᵀ * X) x y =
            if hx : x.1 < min m n then
              sC ⟨x.1, hx⟩ * X ⟨x.1, lt_of_lt_of_le hx (min_le_left m n)⟩ y
            else 0 := fun x y ↦ by
          rw [Matrix.mul_apply]
          split_ifs with hx
          · rw [Finset.sum_eq_single ⟨x.1, lt_of_lt_of_le hx (min_le_left m n)⟩]
            · rw [transpose_apply,
                rectDiag_apply_same (i := ⟨x.1, lt_of_lt_of_le hx (min_le_left m n)⟩) (j := x) rfl]
            · intro l _ hl
              have hne : l.1 ≠ x.1 := fun e ↦ hl (Fin.ext e)
              rw [transpose_apply, rectDiag_apply_ne hne, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · refine Finset.sum_eq_zero fun l _ ↦ ?_
            have hne : l.1 ≠ x.1 := fun e ↦ hx (Nat.lt_min.2 ⟨e ▸ l.2, x.2⟩)
            rw [transpose_apply, rectDiag_apply_ne hne, zero_mul]
        have hmul2 : ∀ (x : Fin m) (y : Fin m), (rectDiag sC * Xᵀ) x y =
            if hx : x.1 < min m n then
              sC ⟨x.1, hx⟩ * X y ⟨x.1, lt_of_lt_of_le hx (min_le_right m n)⟩
            else 0 := fun x y ↦ by
          rw [Matrix.mul_apply]
          split_ifs with hx
          · rw [Finset.sum_eq_single ⟨x.1, lt_of_lt_of_le hx (min_le_right m n)⟩]
            · rw [rectDiag_apply_same (i := x)
                (j := ⟨x.1, lt_of_lt_of_le hx (min_le_right m n)⟩) rfl, transpose_apply]
            · intro l _ hl
              have hne : x.1 ≠ l.1 := fun e ↦ hl (Fin.ext e.symm)
              rw [rectDiag_apply_ne hne, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · refine Finset.sum_eq_zero fun l _ ↦ ?_
            have hne : x.1 ≠ l.1 := fun e ↦ hx (Nat.lt_min.2 ⟨x.2, e ▸ l.2⟩)
            rw [rectDiag_apply_ne hne, zero_mul]
        have hX_off_ur : ∀ (i : Fin m) (j : Fin n), i.1 < a → a ≤ j.1 → X i j = 0 :=
          fun i j hi hj ↦ by
            have hij : ((rectDiag sC)ᵀ * X) ⟨i.1, lt_of_lt_of_le hi han⟩ j =
                ((rectDiag sC)ᵀ * X) j ⟨i.1, lt_of_lt_of_le hi han⟩ := by
              simpa only [transpose_apply] using
                congrFun (congrFun hsym1 j) ⟨i.1, lt_of_lt_of_le hi han⟩
            rw [hmul1, hmul1] at hij
            have himin : i.1 < min m n := lt_of_lt_of_le hi ha_le
            simp only [himin, ↓reduceDIte, hsC_head ⟨i.1, himin⟩ hi] at hij
            split_ifs at hij with hjmin
            · have hji : (rectDiag sC * Xᵀ) i ⟨j.1, lt_of_lt_of_le hjmin (min_le_left m n)⟩ =
                  (rectDiag sC * Xᵀ) ⟨j.1, lt_of_lt_of_le hjmin (min_le_left m n)⟩ i := by
                simpa only [transpose_apply] using
                  (congrFun (congrFun hsym2 i) ⟨j.1, lt_of_lt_of_le hjmin (min_le_left m n)⟩).symm
              rw [hmul2, hmul2] at hji
              simp only [himin, hjmin, ↓reduceDIte, hsC_head ⟨i.1, himin⟩ hi] at hji
              have hsc_lt : sC ⟨j.1, hjmin⟩ < c₀ := hsC_tail_lt ⟨j.1, hjmin⟩ hj
              have hsc_nn : 0 ≤ sC ⟨j.1, hjmin⟩ := hsC_nn ⟨j.1, hjmin⟩
              have hsq : (c₀ ^ 2 - sC ⟨j.1, hjmin⟩ ^ 2) * X i j = 0 := by
                have hji' : c₀ * X ⟨j.1, lt_of_lt_of_le hjmin (min_le_left m n)⟩
                    ⟨i.1, lt_of_lt_of_le hi han⟩ = sC ⟨j.1, hjmin⟩ * X i j := hji
                calc (c₀ ^ 2 - sC ⟨j.1, hjmin⟩ ^ 2) * X i j
                    = c₀ * (c₀ * X i j) - sC ⟨j.1, hjmin⟩ * (sC ⟨j.1, hjmin⟩ * X i j) := by ring
                  _ = c₀ * (sC ⟨j.1, hjmin⟩ * X ⟨j.1, lt_of_lt_of_le hjmin (min_le_left m n)⟩
                        ⟨i.1, lt_of_lt_of_le hi han⟩) -
                      sC ⟨j.1, hjmin⟩ * (c₀ * X ⟨j.1, lt_of_lt_of_le hjmin (min_le_left m n)⟩
                        ⟨i.1, lt_of_lt_of_le hi han⟩) := by rw [hij, hji']
                  _ = 0 := by ring
              have hdiff_pos : 0 < c₀ ^ 2 - sC ⟨j.1, hjmin⟩ ^ 2 := by nlinarith
              exact (mul_eq_zero.mp hsq).resolve_left hdiff_pos.ne'
            · exact (mul_eq_zero.mp hij).resolve_left hc0_pos.ne'
        have hX_off_ll : ∀ (i : Fin m) (j : Fin n), a ≤ i.1 → j.1 < a → X i j = 0 :=
          fun i j hi hj ↦ by
            have hji : (rectDiag sC * Xᵀ) ⟨j.1, lt_of_lt_of_le hj ham⟩ i =
                (rectDiag sC * Xᵀ) i ⟨j.1, lt_of_lt_of_le hj ham⟩ := by
              simpa only [transpose_apply] using
                congrFun (congrFun hsym2 i) ⟨j.1, lt_of_lt_of_le hj ham⟩
            rw [hmul2, hmul2] at hji
            have hjmin : j.1 < min m n := lt_of_lt_of_le hj ha_le
            simp only [hjmin, ↓reduceDIte, hsC_head ⟨j.1, hjmin⟩ hj] at hji
            split_ifs at hji with himin
            · have hij : ((rectDiag sC)ᵀ * X) ⟨i.1, lt_of_lt_of_le himin (min_le_right m n)⟩ j =
                  ((rectDiag sC)ᵀ * X) j ⟨i.1, lt_of_lt_of_le himin (min_le_right m n)⟩ := by
                simpa only [transpose_apply] using
                  congrFun (congrFun hsym1 j) ⟨i.1, lt_of_lt_of_le himin (min_le_right m n)⟩
              rw [hmul1, hmul1] at hij
              simp only [himin, hjmin, ↓reduceDIte, hsC_head ⟨j.1, hjmin⟩ hj] at hij
              have hsc_lt : sC ⟨i.1, himin⟩ < c₀ := hsC_tail_lt ⟨i.1, himin⟩ hi
              have hsc_nn : 0 ≤ sC ⟨i.1, himin⟩ := hsC_nn ⟨i.1, himin⟩
              have hsq : (c₀ ^ 2 - sC ⟨i.1, himin⟩ ^ 2) * X i j = 0 := by
                have hij' : c₀ * X ⟨j.1, lt_of_lt_of_le hj ham⟩
                    ⟨i.1, lt_of_lt_of_le himin (min_le_right m n)⟩ =
                    sC ⟨i.1, himin⟩ * X i j := hij.symm
                calc (c₀ ^ 2 - sC ⟨i.1, himin⟩ ^ 2) * X i j
                    = c₀ * (c₀ * X i j) - sC ⟨i.1, himin⟩ * (sC ⟨i.1, himin⟩ * X i j) := by ring
                  _ = c₀ * (sC ⟨i.1, himin⟩ * X ⟨j.1, lt_of_lt_of_le hj ham⟩
                        ⟨i.1, lt_of_lt_of_le himin (min_le_right m n)⟩) -
                      sC ⟨i.1, himin⟩ * (c₀ * X ⟨j.1, lt_of_lt_of_le hj ham⟩
                        ⟨i.1, lt_of_lt_of_le himin (min_le_right m n)⟩) := by rw [hji, hij']
                  _ = 0 := by ring
              have hdiff_pos : 0 < c₀ ^ 2 - sC ⟨i.1, himin⟩ ^ 2 := by nlinarith
              exact (mul_eq_zero.mp hsq).resolve_left hdiff_pos.ne'
            · exact (mul_eq_zero.mp hji).resolve_left hc0_pos.ne'
        let e_m : Fin a ⊕ Fin (m - a) ≃ Fin m :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ham))
        let e_n : Fin a ⊕ Fin (n - a) ≃ Fin n :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le han))
        let X₁₁ : Matrix (Fin a) (Fin a) ℝ := X.submatrix (e_m ∘ Sum.inl) (e_n ∘ Sum.inl)
        let X₂₂ : Matrix (Fin (m - a)) (Fin (n - a)) ℝ :=
          X.submatrix (e_m ∘ Sum.inr) (e_n ∘ Sum.inr)
        have hX_blk : X = Matrix.reindex e_m e_n (Matrix.fromBlocks X₁₁ 0 0 X₂₂) := by
          ext i j
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          rcases hi : e_m.symm i with i₁ | i₂ <;> rcases hj : e_n.symm j with j₁ | j₂
          · have hi_eq : i = e_m (Sum.inl i₁) := e_m.symm_apply_eq.mp hi
            have hj_eq : j = e_n (Sum.inl j₁) := e_n.symm_apply_eq.mp hj
            rw [fromBlocks_apply₁₁]
            simp [X₁₁, hi_eq, hj_eq]
          · have hi_eq : i = e_m (Sum.inl i₁) := e_m.symm_apply_eq.mp hi
            have hj_eq : j = e_n (Sum.inr j₂) := e_n.symm_apply_eq.mp hj
            have hia : i.1 < a := by rw [hi_eq]; simp [e_m]
            have hja : a ≤ j.1 := by rw [hj_eq]; simp [e_n]
            rw [fromBlocks_apply₁₂, Matrix.zero_apply]
            exact hX_off_ur i j hia hja
          · have hi_eq : i = e_m (Sum.inr i₂) := e_m.symm_apply_eq.mp hi
            have hj_eq : j = e_n (Sum.inl j₁) := e_n.symm_apply_eq.mp hj
            have hia : a ≤ i.1 := by rw [hi_eq]; simp [e_m]
            have hja : j.1 < a := by rw [hj_eq]; simp [e_n]
            rw [fromBlocks_apply₂₁, Matrix.zero_apply]
            exact hX_off_ll i j hia hja
          · have hi_eq : i = e_m (Sum.inr i₂) := e_m.symm_apply_eq.mp hi
            have hj_eq : j = e_n (Sum.inr j₂) := e_n.symm_apply_eq.mp hj
            rw [fromBlocks_apply₂₂]
            simp [X₂₂, hi_eq, hj_eq]
        have hX₁₁_psd : X₁₁.PosSemidef := by
          have hsub :
              (((rectDiag sC)ᵀ * X).submatrix (e_n ∘ Sum.inl) (e_n ∘ Sum.inl)).PosSemidef :=
            hpsd1.submatrix (e_n ∘ Sum.inl)
          have hsmul :
              ((rectDiag sC)ᵀ * X).submatrix (e_n ∘ Sum.inl) (e_n ∘ Sum.inl) = c₀ • X₁₁ := by
            ext i₁ j₁
            simp only [submatrix_apply, Function.comp_apply, Matrix.smul_apply, smul_eq_mul, X₁₁]
            rw [hmul1]
            have hi_eq : (e_n (Sum.inl i₁)).1 = i₁.1 := by simp [e_n]
            have himin : (e_n (Sum.inl i₁)).1 < min m n := hi_eq ▸ lt_of_lt_of_le i₁.2 ha_le
            simp only [himin, ↓reduceDIte]
            rw [hsC_head _ (hi_eq ▸ i₁.2)]
            have hidx_eq : (⟨(e_n (Sum.inl i₁)).1,
                lt_of_lt_of_le himin (min_le_left m n)⟩ : Fin m) = e_m (Sum.inl i₁) :=
              Fin.ext (by simp [e_m, hi_eq])
            rw [hidx_eq]
          rw [hsmul] at hsub
          have hinv : c₀⁻¹ • (c₀ • X₁₁) = X₁₁ := by
            rw [smul_smul, inv_mul_cancel₀ hc0_pos.ne', one_smul]
          rw [← hinv]
          exact hsub.smul (inv_nonneg.mpr hc0_pos.le)
        let b : ℕ := min (m - a) (n - a)
        have hmin_eq : a + b = min m n := by omega
        let e_min : Fin a ⊕ Fin b ≃ Fin (min m n) := finSumFinEquiv.trans (finCongr hmin_eq)
        let sC₂ : Fin b → ℝ := fun j ↦ sC (e_min (Sum.inr j))
        have hsC₂_nn : ∀ j, 0 ≤ sC₂ j := fun j ↦ hsC_nn _
        have hsC₂_anti : Antitone sC₂ := fun j₁ j₂ hj ↦ hsC_anti (by
          change (e_min (Sum.inr j₁)).1 ≤ (e_min (Sum.inr j₂)).1
          simpa [e_min] using hj)
        have hsC_blk : rectDiag sC = Matrix.reindex e_m e_n
            (Matrix.fromBlocks (c₀ • (1 : Matrix (Fin a) (Fin a) ℝ)) 0 0 (rectDiag sC₂)) := by
          rw [Matrix.smul_one_eq_diagonal]
          exact rectDiag_eq_reindex_fromBlocks ham han hmin_eq
            (fun i ↦ hsC_head _ (by simp)) (fun _ ↦ rfl)
        have htr_blk : ((rectDiag sC)ᵀ * X).trace =
            c₀ * X₁₁.trace + ((rectDiag sC₂)ᵀ * X₂₂).trace := by
          have hC_sub : (rectDiag sC)ᵀ = Matrix.reindex e_n e_m
              (Matrix.fromBlocks (c₀ • (1 : Matrix (Fin a) (Fin a) ℝ)) 0 0 (rectDiag sC₂)ᵀ) := by
            have htr_re : ∀ M : Matrix (Fin a ⊕ Fin (m - a)) (Fin a ⊕ Fin (n - a)) ℝ,
                (Matrix.reindex e_m e_n M)ᵀ = Matrix.reindex e_n e_m Mᵀ := fun _ ↦ rfl
            rw [hsC_blk, htr_re, fromBlocks_transpose, transpose_smul, transpose_one,
              transpose_zero, transpose_zero]
          have hmul_sub : Matrix.reindex e_n e_m
              (Matrix.fromBlocks (c₀ • (1 : Matrix (Fin a) (Fin a) ℝ)) 0 0 (rectDiag sC₂)ᵀ) *
              Matrix.reindex e_m e_n (Matrix.fromBlocks X₁₁ 0 0 X₂₂) =
              Matrix.reindex e_n e_n
                (Matrix.fromBlocks (c₀ • X₁₁) 0 0 ((rectDiag sC₂)ᵀ * X₂₂)) := by
            change (Matrix.fromBlocks (c₀ • (1 : Matrix (Fin a) (Fin a) ℝ)) 0 0
                (rectDiag sC₂)ᵀ).submatrix e_n.symm e_m.symm *
                (Matrix.fromBlocks X₁₁ 0 0 X₂₂).submatrix e_m.symm e_n.symm =
              (Matrix.fromBlocks (c₀ • X₁₁) 0 0 ((rectDiag sC₂)ᵀ * X₂₂)).submatrix
                e_n.symm e_n.symm
            rw [Matrix.submatrix_mul_equiv _ _ e_n.symm e_m.symm e_n.symm]
            congr 1
            rw [fromBlocks_multiply]
            simp
          rw [hC_sub, hX_blk, hmul_sub]
          have htr_re : (Matrix.reindex e_n e_n
              (Matrix.fromBlocks (c₀ • X₁₁) 0 0 ((rectDiag sC₂)ᵀ * X₂₂))).trace =
              (Matrix.fromBlocks (c₀ • X₁₁) 0 0 ((rectDiag sC₂)ᵀ * X₂₂)).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply,
              Matrix.submatrix_apply]
            exact e_n.symm.sum_comp fun k ↦
              (Matrix.fromBlocks (c₀ • X₁₁) 0 0 ((rectDiag sC₂)ᵀ * X₂₂)) k k
          rw [htr_re]
          simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
            ← Finset.mul_sum]
        let s₁ : Fin a → ℝ := fun i ↦ (toEuclideanLin X₁₁).singularValues i
        let s₂ : Fin b → ℝ := fun j ↦ (toEuclideanLin X₂₂).singularValues j
        have hmset_X :
            Finset.univ.val.map sX = Finset.univ.val.map s₁ + Finset.univ.val.map s₂ := by
          have hm1 := multiset_singularValues_blockDiag_square_top ham han X₁₁ X₂₂
          rw [← hX_blk] at hm1
          rw [← hm1]
          exact congrArg (Finset.univ.val.map) (funext fun i ↦ (hX_sv i).symm)
        have hsum_X : ∑ i : Fin a, s₁ i + ∑ j : Fin b, s₂ j =
            ∑ i : Fin a, sX (e_min (Sum.inl i)) + ∑ j : Fin b, sX (e_min (Sum.inr j)) := by
          have hs1 : ∑ k : Fin (min m n), sX k =
              ∑ i : Fin a, sX (e_min (Sum.inl i)) + ∑ j : Fin b, sX (e_min (Sum.inr j)) := by
            rw [← e_min.sum_comp, Fintype.sum_sum_type]
          rw [← hs1]
          have hm_sum := congrArg Multiset.sum hmset_X
          simpa only [Multiset.sum_add, Finset.sum_map_val, Multiset.map_id'] using hm_sum.symm
        have hX₁₁_tr_eq : X₁₁.trace = ∑ i : Fin a, s₁ i := by
          rw [← nuclearNorm_of_posSemidef hX₁₁_psd, nuclearNorm_eq_sum_singularValues]
          exact Fintype.sum_equiv (finCongr (Fintype.card_fin a)) _ _ fun _ ↦ rfl
        have htr₂_le : ((rectDiag sC₂)ᵀ * X₂₂).trace ≤ ∑ j : Fin b, sC₂ j * s₂ j := by
          have hvn := (le_abs_self _).trans (vonNeumann_abs_trace_le (rectDiag sC₂) X₂₂)
          have hC₂_sv : ∀ j : Fin b, (toEuclideanLin (rectDiag sC₂)).singularValues j = sC₂ j :=
            singularValues_eq_of_rectDiag (U := 1) (V := 1) (by simp) (by simp)
              hsC₂_nn hsC₂_anti (by simp)
          simpa only [hC₂_sv] using hvn
        have htr_rhs : ∑ i : Fin (min m n), sC i * sX i =
            c₀ * ∑ i : Fin a, sX (e_min (Sum.inl i)) +
              ∑ j : Fin b, sC₂ j * sX (e_min (Sum.inr j)) := by
          rw [← e_min.sum_comp, Fintype.sum_sum_type, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi_lt : (e_min (Sum.inl i)).1 < a := by simp [e_min]
          rw [hsC_head _ hi_lt]
        have hgap : ∑ j : Fin b, (c₀ - sC₂ j) * (s₂ j - sX (e_min (Sum.inr j))) ≤ 0 := by
          have hle1 : ((rectDiag sC)ᵀ * X).trace ≤
              c₀ * ∑ i : Fin a, s₁ i + ∑ j : Fin b, sC₂ j * s₂ j := by
            rw [htr_blk, hX₁₁_tr_eq]; linarith
          rw [htr, htr_rhs] at hle1
          have hsum_id :
              (c₀ * ∑ i : Fin a, s₁ i + ∑ j : Fin b, sC₂ j * s₂ j) -
                (c₀ * ∑ i : Fin a, sX (e_min (Sum.inl i)) +
                  ∑ j : Fin b, sC₂ j * sX (e_min (Sum.inr j))) =
              - ∑ j : Fin b, (c₀ - sC₂ j) * (s₂ j - sX (e_min (Sum.inr j))) := by
            have h1 : ∑ i : Fin a, s₁ i - ∑ i : Fin a, sX (e_min (Sum.inl i)) =
                ∑ j : Fin b, sX (e_min (Sum.inr j)) - ∑ j : Fin b, s₂ j := by linarith
            simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
            have h2 : c₀ * ∑ i : Fin a, s₁ i - c₀ * ∑ i : Fin a, sX (e_min (Sum.inl i)) =
                c₀ * ∑ j : Fin b, sX (e_min (Sum.inr j)) - c₀ * ∑ j : Fin b, s₂ j := by
              rw [← mul_sub, ← mul_sub, h1]
            simp only [Finset.mul_sum] at h2 ⊢
            linarith
          linarith
        have hle_tail : ∀ j : Fin b, sX (e_min (Sum.inr j)) ≤ s₂ j := fun j ↦ by
          have hs_cast : Antitone (sX ∘ Fin.cast hmin_eq) := fun p q hpq ↦ hsX_anti hpq
          have hmset_cast : Finset.univ.val.map (sX ∘ Fin.cast hmin_eq) =
              Finset.univ.val.map s₁ + Finset.univ.val.map s₂ := by
            have hce : Finset.univ.val.map (Fin.cast hmin_eq) =
                (Finset.univ : Finset (Fin (min m n))).val := by
              simpa using Multiset.map_univ_val_equiv (finCongr hmin_eq)
            rw [← Multiset.map_map, hce]
            exact hmset_X
          have hsub := sortDesc_sub_tail_le
            (fun j₁ j₂ hj ↦ (toEuclideanLin X₂₂).singularValues_antitone hj)
            hs_cast hmset_cast j
          have hidx : Fin.cast hmin_eq ⟨a + j.1, by omega⟩ = e_min (Sum.inr j) := by
            ext; simp [e_min]
          simpa only [Function.comp_apply, hidx] using hsub
        have hw_pos : ∀ j : Fin b, 0 < c₀ - sC₂ j := fun j ↦ by
          have hj_ge : a ≤ (e_min (Sum.inr j)).1 := by simp [e_min]
          linarith [hsC_tail_lt _ hj_ge]
        have hs₂_eq : ∀ j : Fin b, s₂ j = sX (e_min (Sum.inr j)) := fun j ↦ by
          have hterm_nn : ∀ l : Fin b, 0 ≤ (c₀ - sC₂ l) * (s₂ l - sX (e_min (Sum.inr l))) :=
            fun l ↦ mul_nonneg (hw_pos l).le (sub_nonneg.mpr (hle_tail l))
          have hsum_zero :
              ∑ l : Fin b, (c₀ - sC₂ l) * (s₂ l - sX (e_min (Sum.inr l))) = 0 :=
            le_antisymm hgap (Finset.sum_nonneg fun l _ ↦ hterm_nn l)
          have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hterm_nn l).mp hsum_zero j
            (Finset.mem_univ j)
          rcases mul_eq_zero.mp hj0 with h0 | h0
          · exact absurd h0 (hw_pos j).ne'
          · linarith
        have hs₁_eq : s₁ = fun i : Fin a ↦ sX (e_min (Sum.inl i)) := by
          have hmset_sub : Finset.univ.val.map s₁ =
              Finset.univ.val.map (fun i : Fin a ↦ sX (e_min (Sum.inl i))) := by
            have h1 := hmset_X
            rw [multiset_eq_of_sum_equiv e_min sX] at h1
            have h2 : Finset.univ.val.map s₂ =
                Finset.univ.val.map (fun j : Fin b ↦ sX (e_min (Sum.inr j))) :=
              congrArg Finset.univ.val.map (funext hs₂_eq)
            rw [h2] at h1
            exact add_right_cancel h1.symm
          exact antitone_eq_of_map_eq
            (fun i₁ i₂ hi ↦ (toEuclideanLin X₁₁).singularValues_antitone hi)
            (fun i₁ i₂ hi ↦ hsX_anti (by
              change (e_min (Sum.inl i₁)).1 ≤ (e_min (Sum.inl i₂)).1
              simpa [e_min] using hi)) hmset_sub
        have htr₂_eq : ((rectDiag sC₂)ᵀ * X₂₂).trace = ∑ j : Fin b, sC₂ j * s₂ j := by
          have h1_sum : ∑ i : Fin a, s₁ i = ∑ i : Fin a, sX (e_min (Sum.inl i)) := by
            rw [hs₁_eq]
          have h2_sum : ∑ j : Fin b, sC₂ j * s₂ j =
              ∑ j : Fin b, sC₂ j * sX (e_min (Sum.inr j)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hs₂_eq j]
          have heq1 : ((rectDiag sC)ᵀ * X).trace =
              c₀ * ∑ i : Fin a, sX (e_min (Sum.inl i)) + ((rectDiag sC₂)ᵀ * X₂₂).trace := by
            rw [htr_blk, hX₁₁_tr_eq, h1_sum]
          rw [htr, htr_rhs, ← h2_sum] at heq1
          have hge : ∑ j : Fin b, sC₂ j * s₂ j ≤ ((rectDiag sC₂)ᵀ * X₂₂).trace := by linarith
          exact le_antisymm htr₂_le hge
        let Q₁ : Matrix (Fin a) (Fin a) ℝ := hX₁₁_psd.isHermitian.eigenvectorUnitary
        let d₁ : Fin a → ℝ := hX₁₁_psd.isHermitian.eigenvalues
        have hd₁_nn : ∀ i, 0 ≤ d₁ i := hX₁₁_psd.eigenvalues_nonneg
        have hQ₁ : Q₁ᵀ * Q₁ = 1 := by
          simpa only [Q₁, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
            Matrix.mem_unitaryGroup_iff'.mp hX₁₁_psd.isHermitian.eigenvectorUnitary.2
        have hX₁₁_spec : X₁₁ = Q₁ * Matrix.diagonal d₁ * Q₁ᵀ := by
          simpa only [Q₁, d₁, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
            Function.id_comp, Unitary.coe_star, Matrix.star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial] using hX₁₁_psd.isHermitian.spectral_theorem
        let π₁ := Tuple.sortDesc d₁
        let P₁ : Matrix (Fin a) (Fin a) ℝ := Matrix.of fun i j ↦ if π₁ j = i then 1 else 0
        have hP₁ : P₁ᵀ * P₁ = 1 := by
          ext i j
          simp only [P₁, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (π₁ i)]
          · by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
          · intro l _ hl; simp [Ne.symm hl]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hdiag_perm : Matrix.diagonal d₁ = P₁ * Matrix.diagonal (d₁ ∘ π₁) * P₁ᵀ := by
          ext i j
          rw [Matrix.mul_apply, Finset.sum_eq_single (π₁.symm j)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (π₁.symm i)]
            · simp only [P₁, transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte,
                one_mul, mul_one, Matrix.diagonal_apply, Function.comp_apply]
              by_cases hij : i = j
              · subst hij; simp
              · have hij' : π₁.symm i ≠ π₁.symm j := fun e ↦ hij (π₁.symm.injective e)
                simp [hij, hij']
            · intro l _ hl
              have hne : π₁ l ≠ i := fun e ↦ hl ((π₁.symm_apply_eq).mpr e.symm).symm
              simp [P₁, hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro l _ hl
            have hne : π₁ l ≠ j := fun e ↦ hl ((π₁.symm_apply_eq).mpr e.symm).symm
            simp [P₁, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        let Q₁' := Q₁ * P₁
        have hQ₁' : Q₁'ᵀ * Q₁' = 1 := by
          rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁, Matrix.one_mul, hP₁]
        have hd₁_sv : d₁ ∘ π₁ = s₁ := by
          have hX₁₁_fsvd : X₁₁ = Q₁' * rectDiag ((d₁ ∘ π₁) ∘ Fin.cast (min_self a)) * Q₁'ᵀ := by
            rw [rectDiag_eq_diagonal]
            have hcomp : ((d₁ ∘ π₁) ∘ Fin.cast (min_self a)) ∘ Fin.cast (min_self a).symm =
                d₁ ∘ π₁ := funext fun _ ↦ rfl
            rw [hcomp, hX₁₁_spec, hdiag_perm]
            simp only [Q₁', transpose_mul, Matrix.mul_assoc]
          funext i
          have hsv := singularValues_eq_of_rectDiag hQ₁' hQ₁' (fun j ↦ hd₁_nn (π₁ _))
            (fun i₁ i₂ h ↦ Tuple.antitone_sortDesc d₁ h) hX₁₁_fsvd (Fin.cast (min_self a).symm i)
          simpa using hsv.symm
        have hX₁₁_diag :
            X₁₁ = Q₁' * Matrix.diagonal (fun i : Fin a ↦ sX (e_min (Sum.inl i))) * Q₁'ᵀ := by
          rw [hX₁₁_spec, hdiag_perm, hd₁_sv, hs₁_eq]
          simp only [Q₁', transpose_mul, Matrix.mul_assoc]
        have hb_lt : b < k := by rw [← hk]; omega
        obtain ⟨U₂, V₂, hU₂, hV₂, hC₂_comm, hX₂₂_svd⟩ :=
          ih b hb_lt (m - a) (n - a) rfl sC₂ s₂ hsC₂_nn hsC₂_anti
            (fun j ↦ (toEuclideanLin X₂₂).singularValues_nonneg j)
            (fun j₁ j₂ hj ↦ (toEuclideanLin X₂₂).singularValues_antitone hj)
            X₂₂ (fun _ ↦ rfl) htr₂_eq
        let U : Matrix (Fin m) (Fin m) ℝ :=
          (Matrix.fromBlocks Q₁' 0 0 U₂).submatrix e_m.symm e_m.symm
        let V : Matrix (Fin n) (Fin n) ℝ :=
          (Matrix.fromBlocks Q₁' 0 0 V₂).submatrix e_n.symm e_n.symm
        have hU : Uᵀ * U = 1 := block_orthogonal_submatrix (Nat.add_sub_of_le ham) hQ₁' hU₂
        have hV : Vᵀ * V = 1 := block_orthogonal_submatrix (Nat.add_sub_of_le han) hQ₁' hV₂
        refine ⟨U, V, hU, hV, ?_, ?_⟩
        · rw [hsC_blk, reindex_fromBlocks_mul e_m e_n Q₁' U₂
            (c₀ • (1 : Matrix (Fin a) (Fin a) ℝ)) (rectDiag sC₂) Q₁' V₂, hC₂_comm]
          congr 2
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.mp hQ₁']
        · have hsX_blk : rectDiag sX = Matrix.reindex e_m e_n
              (Matrix.fromBlocks (Matrix.diagonal (fun i : Fin a ↦ sX (e_min (Sum.inl i)))) 0 0
                (rectDiag s₂)) :=
            rectDiag_eq_reindex_fromBlocks ham han hmin_eq
              (fun _ ↦ rfl) (fun j ↦ (hs₂_eq j).symm)
          rw [hsX_blk, reindex_fromBlocks_mul e_m e_n Q₁' U₂
            (Matrix.diagonal (fun i : Fin a ↦ sX (e_min (Sum.inl i)))) (rectDiag s₂) Q₁' V₂,
            ← hX₁₁_diag, ← hX₂₂_svd, ← hX_blk]

/-- **Rectangular von Neumann trace equality characterization**: for arbitrary real `m × n`
matrices `C` and `X`, `|(Cᵀ * X).trace| = ∑ i, s_i(C) * s_i(X)` if and only if there exist a sign
`ε ∈ {1, -1}` and orthogonal matrices `U : Matrix (Fin m) (Fin m) ℝ`, `V : Matrix (Fin n) (Fin n) ℝ`
such that `C = U * rectDiag (s C) * Vᵀ` and `ε • X = U * rectDiag (s X) * Vᵀ`. -/
theorem vonNeumann_abs_trace_eq_iff {m n : ℕ} (C X : Matrix (Fin m) (Fin n) ℝ) :
    |(Cᵀ * X).trace| =
        ∑ i : Fin (min m n),
          (toEuclideanLin C).singularValues i * (toEuclideanLin X).singularValues i ↔
      ∃ (ε : ℝ) (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
        (ε = 1 ∨ ε = -1) ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        C = U * rectDiag (fun i : Fin (min m n) ↦ (toEuclideanLin C).singularValues i) * Vᵀ ∧
        ε • X =
          U * rectDiag (fun i : Fin (min m n) ↦ (toEuclideanLin X).singularValues i) * Vᵀ := by
  let sC : Fin (min m n) → ℝ := fun i ↦ (toEuclideanLin C).singularValues i
  let sX : Fin (min m n) → ℝ := fun i ↦ (toEuclideanLin X).singularValues i
  have hsC_nn : ∀ i, 0 ≤ sC i := fun i ↦ (toEuclideanLin C).singularValues_nonneg i
  have hsC_anti : Antitone sC := fun i j hij ↦ (toEuclideanLin C).singularValues_antitone hij
  have hsX_nn : ∀ i, 0 ≤ sX i := fun i ↦ (toEuclideanLin X).singularValues_nonneg i
  have hsX_anti : Antitone sX := fun i j hij ↦ (toEuclideanLin X).singularValues_antitone hij
  constructor
  · intro heq
    have hcase : (Cᵀ * X).trace = ∑ i : Fin (min m n), sC i * sX i ∨
        (Cᵀ * (-X)).trace = ∑ i : Fin (min m n), sC i * sX i := by
      rcases le_or_gt 0 (Cᵀ * X).trace with hnn | hneg
      · left; rwa [abs_of_nonneg hnn] at heq
      · right; rw [abs_of_neg hneg] at heq; rw [Matrix.mul_neg, trace_neg]; exact heq
    have hsolve : ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) →
        ((Cᵀ * (ε • X)).trace = ∑ i : Fin (min m n), sC i * sX i) →
        ∃ (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
          Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
          C = U * rectDiag sC * Vᵀ ∧ ε • X = U * rectDiag sX * Vᵀ := by
      intro ε hε htr_ε
      let DC := canonicalFullSVD C
      have hDC := isFullSVD_canonicalFullSVD C
      have hU₀ : DC.Uᵀ * DC.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hDC.1
      have hV₀ : DC.Vᵀ * DC.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hDC.2.1
      have hU₀r : DC.U * DC.Uᵀ = 1 := mul_eq_one_comm.mp hU₀
      have hV₀r : DC.V * DC.Vᵀ = 1 := mul_eq_one_comm.mp hV₀
      have hDC_s : DC.s = sC := funext fun i ↦ hDC.singularValues_eq i
      have hC_eq : C = DC.U * rectDiag sC * DC.Vᵀ := by
        rw [rectDiag_eq_sigmaMatrix DC.U DC.V sC, ← hDC_s]; exact hDC.2.2.2.2
      let X' : Matrix (Fin m) (Fin n) ℝ := DC.Uᵀ * (ε • X) * DC.V
      have hX'_sv : ∀ i : Fin (min m n), (toEuclideanLin X').singularValues i = sX i := by
        have hsv :
            (toEuclideanLin X').singularValues = (toEuclideanLin (ε • X)).singularValues := by
          have hVt : (DC.Vᵀ)ᵀ = DC.V := transpose_transpose DC.V
          simpa only [X', hVt] using singularValues_orth_mul_orth
            (show (DC.Uᵀ)ᵀ * DC.Uᵀ = 1 by simpa only [transpose_transpose] using hU₀r)
            (show (DC.Vᵀ)ᵀ * DC.Vᵀ = 1 by simpa only [transpose_transpose] using hV₀r) (ε • X)
        intro i
        rw [hsv]
        rcases hε with rfl | rfl
        · simp [sX]
        · have hneg_sv :
              (toEuclideanLin (-X)).singularValues = (toEuclideanLin X).singularValues :=
            LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by simp
          rw [neg_one_smul, hneg_sv]
      have htr' : ((rectDiag sC)ᵀ * X').trace = ∑ i : Fin (min m n), sC i * sX i := by
        have hmul_tr : ((rectDiag sC)ᵀ * X').trace = (Cᵀ * (ε • X)).trace := by
          have hC_tr : Cᵀ = DC.V * (rectDiag sC)ᵀ * DC.Uᵀ := by
            rw [hC_eq, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
          calc ((rectDiag sC)ᵀ * X').trace
              = ((rectDiag sC)ᵀ * DC.Uᵀ * (ε • X) * DC.V).trace := by
                simp only [X', Matrix.mul_assoc]
            _ = (DC.V * ((rectDiag sC)ᵀ * DC.Uᵀ * (ε • X))).trace := Matrix.trace_mul_comm _ _
            _ = (Cᵀ * (ε • X)).trace := by rw [hC_tr]; simp only [Matrix.mul_assoc]
        rw [hmul_tr, htr_ε]
      obtain ⟨Q_U, Q_V, hQU, hQV, hQC, hQX'⟩ :=
        exists_shared_svd_of_trace_rectDiag_aux (min m n) m n rfl sC sX hsC_nn hsC_anti
          hsX_nn hsX_anti X' hX'_sv htr'
      let U := DC.U * Q_U
      let V := DC.V * Q_V
      have hU : Uᵀ * U = 1 := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc DC.Uᵀ, hU₀, Matrix.one_mul, hQU]
      have hV : Vᵀ * V = 1 := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc DC.Vᵀ, hV₀, Matrix.one_mul, hQV]
      refine ⟨U, V, hU, hV, ?_, ?_⟩
      · calc C = DC.U * rectDiag sC * DC.Vᵀ := hC_eq
          _ = DC.U * (Q_U * rectDiag sC * Q_Vᵀ) * DC.Vᵀ := by rw [hQC]
          _ = U * rectDiag sC * Vᵀ := by simp only [U, V, transpose_mul, Matrix.mul_assoc]
      · calc ε • X = (DC.U * DC.Uᵀ) * (ε • X) * (DC.V * DC.Vᵀ) := by
              rw [hU₀r, hV₀r, Matrix.one_mul, Matrix.mul_one]
          _ = DC.U * X' * DC.Vᵀ := by simp only [X', Matrix.mul_assoc]
          _ = DC.U * (Q_U * rectDiag sX * Q_Vᵀ) * DC.Vᵀ := by rw [hQX']
          _ = U * rectDiag sX * Vᵀ := by simp only [U, V, transpose_mul, Matrix.mul_assoc]
    rcases hcase with hpos | hneg
    · obtain ⟨U, V, hU, hV, hC, hX⟩ := hsolve (Or.inl rfl) (by simpa using hpos)
      exact ⟨1, U, V, Or.inl rfl, hU, hV, hC, hX⟩
    · obtain ⟨U, V, hU, hV, hC, hX⟩ := hsolve (Or.inr rfl) (by simpa using hneg)
      exact ⟨-1, U, V, Or.inr rfl, hU, hV, hC, hX⟩
  · rintro ⟨ε, U, V, hε, hU, hV, hC, hX⟩
    have hX_eq : X = ε • (U * rectDiag sX * Vᵀ) := by
      rw [← hX, smul_smul]
      rcases hε with rfl | rfl <;> simp
    have hC_tr : Cᵀ = V * (rectDiag sC)ᵀ * Uᵀ := by
      rw [hC, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have htr_val : (Cᵀ * X).trace = ε * ∑ i : Fin (min m n), sC i * sX i := by
      rw [hC_tr, hX_eq, Matrix.mul_smul, trace_smul, smul_eq_mul]
      congr 1
      calc (V * (rectDiag sC)ᵀ * Uᵀ * (U * rectDiag sX * Vᵀ)).trace
          = (V * ((rectDiag sC)ᵀ * (Uᵀ * U) * rectDiag sX) * Vᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Vᵀ * (V * ((rectDiag sC)ᵀ * rectDiag sX))).trace := by
              rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = ((rectDiag sC)ᵀ * rectDiag sX).trace := by
              rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
        _ = ∑ i : Fin (min m n), sC i * sX i := trace_transpose_rectDiag_mul_rectDiag sC sX
    rw [htr_val, abs_mul]
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsum_nn : 0 ≤ ∑ i : Fin (min m n), sC i * sX i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hsC_nn i) (hsX_nn i)
    rw [hε_abs, one_mul, abs_of_nonneg hsum_nn]


end VonNeumannRectangular

end Papers.arxiv_2605_12756
