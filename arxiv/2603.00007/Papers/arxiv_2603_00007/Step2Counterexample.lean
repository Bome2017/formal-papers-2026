module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Local Stability and
   Quantitative Bounds for the Betke-Henk-Wills Conjecture", arXiv:2603.00007,
   https://arxiv.org/abs/2603.00007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00007.QuantitativeRadiusAndLp

/-!
# Counterexample to Step 2 of Theorem 5 When `α_d < 1 ≤ α_1`

This module provides an explicit 2-dimensional counterexample (`α_0 = 100`, `α_1 = 1 / 100`,
rotation by `sin θ = 1 / 400`) to Step 2 of Theorem 5 (`\label{thm:stability_radius}`,
`main.tex:177`) in Chao Wang's preprint *Quantitative Stability of the Betke-Henk-Wills
Conjecture* (`arXiv:2603.00007v1`, March 2026), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00007.step2_bhwProduct_counterexample`: shows `‖R - I‖ < Δ / R_{diag}`
  and `R(K_R) < R(K_0)` for `α = ![100, 1 / 100]`.
* `Papers.arxiv_2603_00007.step2_successiveMin_and_bhwProduct_counterexample`: shows that under
  all standing hypotheses of Theorem 5 (`α_0 ≥ α_1 > 0` and `0 < ‖R - I‖ < Δ / R_{diag}`),
  both `λ_1(K_0, ℤ^2) < λ_1(K_R, ℤ^2)` and `R(K_R) < R(K_0)` hold simultaneously while
  `BetkeHenkWillsHolds (stdLattice 2) K_R` remains true.
-/

public section

namespace Papers.arxiv_2603_00007

open Module Set
open scoped Pointwise Topology

private noncomputable def rotCos400 : ℝ := Real.sqrt (1 - (1 / 400 : ℝ) ^ 2)

private theorem rotCos400_sq_add : rotCos400 ^ 2 + (1 / 400 : ℝ) ^ 2 = 1 := by
  have hnonneg : 0 ≤ 1 - (1 / 400 : ℝ) ^ 2 := by norm_num
  simp only [rotCos400, Real.sq_sqrt hnonneg]
  ring

private theorem rotCos400_pos : 0 < rotCos400 := Real.sqrt_pos.2 (by norm_num)

private theorem rotCos400_gt : 159999 / 160000 < rotCos400 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 159999 / 160000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private noncomputable def smallAngleRotIso :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2
        ![rotCos400 * x 0 - (1 / 400) * x 1, (1 / 400) * x 0 + rotCos400 * x 1]
      invFun := fun x ↦ WithLp.toLp 2
        ![rotCos400 * x 0 + (1 / 400) * x 1, -(1 / 400) * x 0 + rotCos400 * x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linear_combination x 0 * rotCos400_sq_add
        · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linear_combination x 1 * rotCos400_sq_add
      right_inv := fun x ↦ by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linear_combination x 0 * rotCos400_sq_add
        · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          linear_combination x 1 * rotCos400_sq_add }
  norm_map' := fun x ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * rotCos400_sq_add

private noncomputable def smallAngleRotSO :
    TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)) := by
  let uR : unitary (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    Unitary.linearIsometryEquiv.symm smallAngleRotIso
  have huR_det : (uR.1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_conj _
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv]
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (((EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ
          (uR.1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap ∘ₗ
          ((EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.symm :
            (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) =
        !![rotCos400, -(1 / 400); 1 / 400, rotCos400] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [uR, smallAngleRotIso]
    rw [hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination rotCos400_sq_add
  exact ⟨uR, (TauCeti.mem_specialOrthogonalGroup_iff).2 huR_det⟩

private theorem smallAngleRotSO_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ((smallAngleRotSO : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x) 0 =
      rotCos400 * x 0 - (1 / 400) * x 1 := by
  simp [smallAngleRotSO, smallAngleRotIso]

private theorem smallAngleRotSO_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    ((smallAngleRotSO : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x) 1 =
      (1 / 400) * x 0 + rotCos400 * x 1 := by
  simp [smallAngleRotSO, smallAngleRotIso]

private theorem smallAngleRotSO_inv_coords (w : EuclideanSpace ℝ (Fin 2)) :
    (((smallAngleRotSO⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2))) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) w) 0 =
      rotCos400 * w 0 + (1 / 400) * w 1 ∧
    (((smallAngleRotSO⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2))) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) w) 1 =
      -(1 / 400) * w 0 + rotCos400 * w 1 := by
  set u := ((smallAngleRotSO⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) w
  have hact := so_apply_inv_apply smallAngleRotSO w
  have h0 : rotCos400 * u 0 - (1 / 400) * u 1 = w 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hact
    simpa [u, smallAngleRotSO_apply_zero] using this
  have h1 : (1 / 400) * u 0 + rotCos400 * u 1 = w 1 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hact
    simpa [u, smallAngleRotSO_apply_one] using this
  constructor
  · linear_combination rotCos400 * h0 + (1 / 400) * h1 - (u 0) * rotCos400_sq_add
  · linear_combination -(1 / 400) * h0 + rotCos400 * h1 - (u 1) * rotCos400_sq_add

private theorem smallAngleRotSO_norm_sub_id_pos :
    0 < ‖(smallAngleRotSO : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (smallAngleRotSO : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hcoord : |(T e₀) 1| = 1 / 400 := by
    have hval : (T e₀) 1 = 1 / 400 := by
      simp only [T, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
        smallAngleRotSO_apply_one]
      norm_num [e₀, EuclideanSpace.basisFun_apply]
    rw [hval, abs_of_pos (by norm_num)]
  have hle1 : |(T e₀) 1| ≤ ‖T e₀‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (T e₀) 1
  have hle2 : ‖T e₀‖ ≤ ‖T‖ * ‖e₀‖ := T.le_opNorm e₀
  rw [he₀, mul_one] at hle2
  linarith

private theorem smallAngleRotSO_norm_sub_id_le :
    ‖(smallAngleRotSO : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 150 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq : ‖((smallAngleRotSO : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x‖ ^ 2 ≤ ((1 / 150) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, sub_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply]
    rw [smallAngleRotSO_apply_zero, smallAngleRotSO_apply_one]
    have hdiff_sq : (rotCos400 - 1) ^ 2 + (1 / 400 : ℝ) ^ 2 = 2 * (1 - rotCos400) := by
      linear_combination rotCos400_sq_add
    have hcs_id : (rotCos400 * x 0 - (1 / 400) * x 1 - x 0) ^ 2 +
        ((1 / 400) * x 0 + rotCos400 * x 1 - x 1) ^ 2 =
        ((rotCos400 - 1) ^ 2 + (1 / 400) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
    rw [hcs_id, hdiff_sq]
    have h2c : 2 * (1 - rotCos400) ≤ (1 / 150 : ℝ) ^ 2 := by linarith [rotCos400_gt]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  nlinarith [norm_nonneg (((smallAngleRotSO :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x), norm_nonneg x]

private theorem smallAngleRotSO_lt_radius (α : Fin 2 → ℝ)
    (hα_eq : α = ![100, 1 / 100]) (hα : ∀ i : Fin 2, 0 < α i) :
    ‖(smallAngleRotSO : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ <
      boxIsolationDist α hα / boxCircumradius α := by
  subst hα_eq
  have hΔ_ge : 99 / 100 ≤ boxIsolationDist (![100, 1 / 100]) hα := by
    rw [boxIsolationDist_def, setDist_def]
    refine le_csInf ?_ ?_
    · refine ⟨99 / 100, ?_⟩
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 100]
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hw_box : w ∈ (axisBox (![100, 1 / 100]) hα : Set _) := by
        rw [SetLike.mem_coe, mem_axisBox_iff]
        intro i; fin_cases i <;> norm_num [w]
      have hw_front : w ∈ frontier (axisBox (![100, 1 / 100]) hα : Set _) := by
        refine ⟨subset_closure hw_box, ?_⟩
        intro h_int
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h_int)
        have hmem : WithLp.toLp 2 ![0, 1 / 100 + r / 2] ∈
            (axisBox (![100, 1 / 100]) hα : Set _) := by
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, w,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
            abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          have : (1 / 100 + r / 2) - (1 / 100 : ℝ) = r / 2 := by ring
          rw [this, abs_of_pos (by linarith), Real.sqrt_sq (by linarith)]
          linarith
        have hle := (mem_axisBox_iff.1 hmem) 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
        rw [abs_of_pos (by linarith)] at hle
        linarith
      have hyLat : y ∈ stdLattice 2 := by
        rw [mem_stdLattice_iff]
        intro i; fin_cases i
        · exact ⟨0, by simp [y]⟩
        · exact ⟨1, by simp [y]⟩
      have hyNot : y ∉ axisBox (![100, 1 / 100]) hα := by
        intro hmem
        have := (mem_axisBox_iff.1 hmem) 1
        norm_num [y] at this
      refine ⟨w, hw_front, y, ⟨hyLat, hyNot⟩, ?_⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, w, y,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
        abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have : |(1 / 100 : ℝ) - 1| = 99 / 100 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    · rintro _ ⟨w, hw, y, ⟨hyLat, hyNot⟩, rfl⟩
      have hw_box : w ∈ axisBox (![100, 1 / 100]) hα := by
        have hcl : w ∈ closure (axisBox (![100, 1 / 100]) hα : Set (EuclideanSpace ℝ (Fin 2))) :=
          hw.1
        rwa [(axisBox (![100, 1 / 100]) hα).isCompact.isClosed.closure_eq] at hcl
      obtain ⟨z₀, hz₀⟩ := mem_stdLattice_iff.1 hyLat 0
      obtain ⟨z₁, hz₁⟩ := mem_stdLattice_iff.1 hyLat 1
      have hw0 : |w 0| ≤ 100 := (mem_axisBox_iff.1 hw_box) 0
      have hw1 : |w 1| ≤ 1 / 100 := (mem_axisBox_iff.1 hw_box) 1
      by_cases hz₁0 : z₁ = 0
      · have hz₀_big : ¬ (|z₀| ≤ 100) := by
          intro hle
          apply hyNot
          change y ∈ axisBox (![100, 1 / 100]) hα
          rw [mem_axisBox_iff]
          intro i; fin_cases i
          · simp only [Fin.zero_eta]; rw [hz₀]; change |(z₀ : ℝ)| ≤ 100; exact_mod_cast hle
          · simp only [Fin.mk_one]; rw [hz₁, hz₁0]; norm_num
        have hz₀_ge : (101 : ℝ) ≤ |(z₀ : ℝ)| := by
          have : (101 : ℤ) ≤ |z₀| := by omega
          exact_mod_cast this
        have hcoord : |w 0 - y 0| ≤ dist w y := by
          rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (w - y) 0
        have htri : |y 0| ≤ |w 0| + |w 0 - y 0| := by
          simpa [add_sub_cancel, abs_sub_comm] using abs_add_le (w 0) (y 0 - w 0)
        rw [hz₀] at htri hcoord
        linarith
      · have hz₁_ge : (1 : ℝ) ≤ |(z₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hz₁0
        have hcoord : |w 1 - y 1| ≤ dist w y := by
          rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (w - y) 1
        have htri : |y 1| ≤ |w 1| + |w 1 - y 1| := by
          simpa [add_sub_cancel, abs_sub_comm] using abs_add_le (w 1) (y 1 - w 1)
        rw [hz₁] at htri hcoord
        linarith
  have hRdiag_lt : boxCircumradius (![100, 1 / 100]) < 101 := by
    rw [boxCircumradius_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 101)]
    refine Real.sqrt_lt_sqrt (by norm_num [Fin.sum_univ_two]) ?_
    simp [Fin.sum_univ_two]
    norm_num
  have hRdiag_pos : 0 < boxCircumradius (![100, 1 / 100]) := by
    rw [boxCircumradius_def]
    exact Real.sqrt_pos.2 (by simp [Fin.sum_univ_two]; norm_num)
  rw [lt_div_iff₀ hRdiag_pos]
  have hnorm_R := smallAngleRotSO_norm_sub_id_le
  nlinarith

private theorem smallAngleRotSO_successiveMin_ge (α : Fin 2 → ℝ)
    (hα_eq : α = ![100, 1 / 100]) (hα : ∀ i : Fin 2, 0 < α i)
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    1 / 4 ≤ ZLattice.successiveMin (stdLattice 2) (rotatedBox α hα smallAngleRotSO) k := by
  subst hα_eq
  have hk_lt : k.1 < 2 := by simpa [finrank_euclideanSpace_fin] using k.isLt
  rw [ZLattice.successiveMin_def]
  refine le_csInf ?_ ?_
  · refine ⟨1000, by norm_num, fun j ↦ EuclideanSpace.basisFun (Fin 2) ℝ
      ⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk_lt)⟩,
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.comp _
        (fun _ _ h ↦ Fin.ext (congr_arg (fun m : Fin 2 ↦ m.1) h)),
      fun j ↦ ⟨basisFun_mem_stdLattice _, ?_⟩⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    change (1000 : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℝ
      ⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk_lt)⟩ ∈
      rotatedBox (![100, 1 / 100]) hα smallAngleRotSO
    rw [mem_rotatedBox_iff, mem_axisBox_iff]
    intro m
    have hnorm : ‖((smallAngleRotSO⁻¹ :
          TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2))) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        ((1000 : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℝ
          ⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk_lt)⟩)‖ = 1 / 1000 := by
      rw [norm_so_apply smallAngleRotSO⁻¹ _, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num),
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1
          ⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk_lt)⟩,
        mul_one]
      norm_num
    have hm_le : |(((smallAngleRotSO⁻¹ :
          TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2))) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        ((1000 : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℝ
          ⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk_lt)⟩)) m| ≤ 1 / 1000 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ m).trans_eq hnorm
    fin_cases m <;> norm_num at hm_le ⊢ <;> linarith
  · rintro t ⟨ht, v, hv_li, hvLK⟩
    by_contra hlt
    push Not at hlt
    have hv0_ne : v 0 ≠ 0 := hv_li.ne_zero 0
    obtain ⟨y, hyKR, hy⟩ := (Set.mem_smul_set).1 (hvLK 0).2
    have hyKR' : y ∈ rotatedBox (![100, 1 / 100]) hα smallAngleRotSO := hyKR
    rw [mem_rotatedBox_iff, mem_axisBox_iff] at hyKR'
    obtain ⟨z₀, hz₀⟩ := mem_stdLattice_iff.1 (hvLK 0).1 0
    obtain ⟨z₁, hz₁⟩ := mem_stdLattice_iff.1 (hvLK 0).1 1
    let Rinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (smallAngleRotSO⁻¹ : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)))
    have hRinv_v0 : Rinv (v 0) = t • (Rinv y) := by
      rw [← hy, map_smul]
    obtain ⟨hinv0, hinv1⟩ := smallAngleRotSO_inv_coords (v 0)
    rw [hz₀, hz₁] at hinv0 hinv1
    have h0_bound : |rotCos400 * (z₀ : ℝ) + (1 / 400) * (z₁ : ℝ)| ≤ 25 := by
      have hle0 := hyKR' 0
      have hcoord0 : (Rinv (v 0)) 0 = t * (Rinv y) 0 := by
        rw [hRinv_v0, PiLp.smul_apply, smul_eq_mul]
      rw [← hinv0]
      change |(Rinv (v 0)) 0| ≤ 25
      rw [hcoord0, abs_mul, abs_of_nonneg ht]
      simp only [Matrix.cons_val_zero] at hle0
      nlinarith [abs_nonneg ((Rinv y) 0)]
    have h1_bound : |-(1 / 400) * (z₀ : ℝ) + rotCos400 * (z₁ : ℝ)| < 1 / 400 := by
      have hle1 := hyKR' 1
      have hcoord1 : (Rinv (v 0)) 1 = t * (Rinv y) 1 := by
        rw [hRinv_v0, PiLp.smul_apply, smul_eq_mul]
      rw [← hinv1]
      change |(Rinv (v 0)) 1| < 1 / 400
      rw [hcoord1, abs_mul, abs_of_nonneg ht]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle1
      have hy1_nonneg : 0 ≤ |(Rinv y) 1| := abs_nonneg _
      by_cases hy1_zero : |(Rinv y) 1| = 0
      · simp [hy1_zero]
      · have hy1_pos : 0 < |(Rinv y) 1| := lt_of_le_of_ne hy1_nonneg (Ne.symm hy1_zero)
        calc
          t * |(Rinv y) 1| < (1 / 4) * |(Rinv y) 1| := mul_lt_mul_of_pos_right hlt hy1_pos
          _ ≤ (1 / 4) * (1 / 100) := by linarith
          _ = 1 / 400 := by norm_num
    have hz_sq : (z₀ : ℝ) ^ 2 + (z₁ : ℝ) ^ 2 ≤ 626 := by
      have hcomb : (rotCos400 * (z₀ : ℝ) + (1 / 400) * (z₁ : ℝ)) ^ 2 +
          (-(1 / 400) * (z₀ : ℝ) + rotCos400 * (z₁ : ℝ)) ^ 2 =
          (rotCos400 ^ 2 + (1 / 400) ^ 2) * ((z₀ : ℝ) ^ 2 + (z₁ : ℝ) ^ 2) := by ring
      rw [rotCos400_sq_add, one_mul] at hcomb
      have h0sq : (rotCos400 * (z₀ : ℝ) + (1 / 400) * (z₁ : ℝ)) ^ 2 ≤ 625 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (rotCos400 * (z₀ : ℝ) + (1 / 400) * (z₁ : ℝ))]
      have h1sq : (-(1 / 400) * (z₀ : ℝ) + rotCos400 * (z₁ : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (-(1 / 400) * (z₀ : ℝ) + rotCos400 * (z₁ : ℝ))]
      linarith
    have hz₀_abs : |(z₀ : ℝ)| ≤ 26 := by
      have : (z₀ : ℝ) ^ 2 ≤ 26 ^ 2 := by nlinarith [sq_nonneg (z₁ : ℝ)]
      rw [← sq_abs] at this
      nlinarith [abs_nonneg (z₀ : ℝ)]
    have hz₁_zero : z₁ = 0 := by
      by_contra hz₁_ne
      have hz₁_ge1 : (1 : ℝ) ≤ |(z₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hz₁_ne
      have htri : rotCos400 * |(z₁ : ℝ)| ≤
          |-(1 / 400) * (z₀ : ℝ) + rotCos400 * (z₁ : ℝ)| + (1 / 400) * |(z₀ : ℝ)| := by
        have h1 := abs_add_le
          (-(1 / 400) * (z₀ : ℝ) + rotCos400 * (z₁ : ℝ)) ((1 / 400) * (z₀ : ℝ))
        have h2 : -(1 / 400) * (z₀ : ℝ) + rotCos400 * (z₁ : ℝ) + (1 / 400) * (z₀ : ℝ) =
            rotCos400 * (z₁ : ℝ) := by ring
        rw [h2, abs_mul, abs_of_pos rotCos400_pos, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 400)] at h1
        exact h1
      have hc_gt := rotCos400_gt
      nlinarith
    have hz₀_zero : z₀ = 0 := by
      by_contra hz₀_ne
      have hz₀_ge1 : (1 : ℝ) ≤ |(z₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hz₀_ne
      rw [hz₁_zero, Int.cast_zero, mul_zero, add_zero, abs_mul,
        abs_of_neg (by norm_num : -(1 / 400 : ℝ) < 0)] at h1_bound
      norm_num at h1_bound
      linarith
    apply hv0_ne
    ext i; fin_cases i
    · simp [hz₀, hz₀_zero]
    · simp [hz₁, hz₁_zero]

private theorem smallAngleRotSO_bhwProduct_lt (α : Fin 2 → ℝ)
    (hα_eq : α = ![100, 1 / 100]) (hα : ∀ i : Fin 2, 0 < α i) :
    bhwProduct (stdLattice 2) (rotatedBox α hα smallAngleRotSO) <
      bhwProduct (stdLattice 2) (axisBox α hα) := by
  have hanti : Antitone α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hbhw0 : bhwProduct (stdLattice 2) (axisBox α hα) = 201 := by
    rw [bhwProduct_axisBox α hα hanti, Fin.prod_univ_two]
    have hfl0' : ⌊2 * α 0 + 1⌋ = 201 := by
      simp only [hα_eq, Matrix.cons_val_zero]
      norm_num
    have hfl1' : ⌊2 * α 1 + 1⌋ = 1 := by
      rw [Int.floor_eq_iff]; norm_num [hα_eq]
    simp [hfl0', hfl1']
  have hbhwR_le : bhwProduct (stdLattice 2) (rotatedBox α hα smallAngleRotSO) ≤ 81 := by
    rw [bhwProduct_def]
    have hprod_le : ∏ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        Int.toNat ⌊2 / ZLattice.successiveMin (stdLattice 2)
          (rotatedBox α hα smallAngleRotSO) k + 1⌋ ≤
        ∏ _ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))), 9 := by
      refine Finset.prod_le_prod fun k _ ↦ ?_
      have hk := smallAngleRotSO_successiveMin_ge α hα_eq hα k
      have hdiv : 2 / ZLattice.successiveMin (stdLattice 2)
          (rotatedBox α hα smallAngleRotSO) k + 1 ≤ 9 := by
        have : 2 / ZLattice.successiveMin (stdLattice 2)
            (rotatedBox α hα smallAngleRotSO) k ≤ 2 / (1 / 4) := by
          gcongr
        linarith
      have hfl : ⌊2 / ZLattice.successiveMin (stdLattice 2)
          (rotatedBox α hα smallAngleRotSO) k + 1⌋ ≤ 9 := by
        rw [Int.floor_le_iff]
        norm_num
        linarith
      exact Int.toNat_le_toNat hfl
    simpa [finrank_euclideanSpace_fin] using hprod_le
  omega

/-- Explicit 2-dimensional counterexample (`α_0 = 100`, `α_1 = 1 / 100`, rotation by
`sin θ = 1 / 400`) showing that `‖R - I‖ < Δ / R_{diag}` does not imply `R(K_R) ≥ R(K_0)`
when `α_d < 1 ≤ α_1` (`R(K_R) ≤ 81 < 201 = R(K_0)`). -/
theorem step2_bhwProduct_counterexample :
    let α : Fin 2 → ℝ := ![100, 1 / 100]
    let hα : ∀ i : Fin 2, 0 < α i := by
      intro i; fin_cases i <;> norm_num [α]
    ∃ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)),
      ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ <
        boxIsolationDist α hα / boxCircumradius α ∧
      bhwProduct (stdLattice 2) (rotatedBox α hα R) <
        bhwProduct (stdLattice 2) (axisBox α hα) := by
  intro α hα
  exact ⟨smallAngleRotSO, smallAngleRotSO_lt_radius α rfl hα,
    smallAngleRotSO_bhwProduct_lt α rfl hα⟩

/-- Joint counterexample to both inequalities of Step 2 of Theorem 5 (`λ_1(K_R) ≤ λ_1(K_0)` and
`R(K_R) ≥ R(K_0)`) under all standing hypotheses (`α_0 ≥ α_1 > 0` and
`0 < ‖R - I‖ < Δ / R_{diag}`), while `BetkeHenkWillsHolds (stdLattice 2) K_R` remains true. -/
theorem step2_successiveMin_and_bhwProduct_counterexample :
    let α : Fin 2 → ℝ := ![100, 1 / 100]
    let hα : ∀ i : Fin 2, 0 < α i := by
      intro i; fin_cases i <;> norm_num [α]
    Antitone α ∧
    ∃ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)),
      0 < ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ <
        boxIsolationDist α hα / boxCircumradius α ∧
      ZLattice.successiveMin (stdLattice 2) (axisBox α hα) ⟨0, by simp⟩ <
        ZLattice.successiveMin (stdLattice 2) (rotatedBox α hα R) ⟨0, by simp⟩ ∧
      bhwProduct (stdLattice 2) (rotatedBox α hα R) <
        bhwProduct (stdLattice 2) (axisBox α hα) ∧
      BetkeHenkWillsHolds (stdLattice 2) (rotatedBox α hα R) := by
  intro α hα
  have hanti : Antitone α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [α]; norm_num
  have hlt_rad := smallAngleRotSO_lt_radius α rfl hα
  have hlam0_box : ZLattice.successiveMin (stdLattice 2) (axisBox α hα) ⟨0, by simp⟩ ≤ 1 / 100 := by
    refine ZLattice.successiveMin_le (t := 1 / 100) (by norm_num)
      (v := fun _ : Fin (0 + 1) ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.comp
        (fun _ : Fin (0 + 1) ↦ (0 : Fin 2)) (fun a b _ ↦ Fin.ext (by omega)))
      (fun _ ↦ basisFun_mem_stdLattice 0) ?_
    intro _
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
    change (1 / 100 : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℝ 0 ∈ axisBox α hα
    rw [mem_axisBox_iff]
    intro i
    fin_cases i <;> norm_num [α, EuclideanSpace.basisFun_apply]
  have hlam0_rot := smallAngleRotSO_successiveMin_ge α rfl hα ⟨0, by simp⟩
  refine ⟨hanti, smallAngleRotSO, smallAngleRotSO_norm_sub_id_pos, hlt_rad,
    lt_of_le_of_lt hlam0_box (by linarith),
    smallAngleRotSO_bhwProduct_lt α rfl hα,
    betkeHenkWills_rotatedBox_of_lt_radius_two α hα hanti smallAngleRotSO hlt_rad⟩

end Papers.arxiv_2603_00007
