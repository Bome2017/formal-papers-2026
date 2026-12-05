module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Karaliolios, "A note on cocycles
   in $\mathbb{T}\times SO(3)$", arXiv:2602.08514, https://arxiv.org/abs/2602.08514. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08514.GlobalRenormalization
public import Papers.arxiv_2602_08514.ErrataCounterexamples
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 1 Obstructions, Anti-Commuting Examples, and Corollaries 1 & 2

Formalizes the Section 1 structural results (`article.tex` lines 186-213) and Corollaries 1 and 2
(`article.tex` lines 281-288, 301-304) together with literal counterexamples for the published
errata in Corollary 1 and the `E_r(·)` matrix formula (`article.tex` lines 457-460).

## Main declarations
- `so3RotZ_cocycleIterate`, `so3RotZ_not_hasZeroDegree`: linear growth and nonzero degree of the
  standard non-null-homotopic loop `Dynamics.so3RotZ`.
- `anticommuting_so3RotZ_example`: explicit zero-degree non-null-homotopic cocycle
  `x ↦ C₀ * Dynamics.so3RotZ x` for any `C₀ ∈ SO(3)` anti-commuting with `Dynamics.so3RotZ`.
- `not_isSmoothAlmostReducible_of_nonhomotopic`: obstruction to `1`-periodic almost reducibility.
- `erratum_cor1_literal_counterexample`, `erratum_er_matrix_not_in_su2`,
  `erratum_homological_display_mismatch`: disproofs of the literal Corollary 1 `SU(2)`
  second-iterate display, the literal `E_r(·)` matrix display, and the homological display
  `article.tex` line 473.
- `cor1_renormalization_second_iterate`, `cor2_second_iterate_almost_reducible`: repaired
  Corollaries 1 and 2.
-/

public section

namespace Papers.arxiv_2602_08514

open PaperLib
open scoped ContDiff Topology Matrix Matrix.Norms.L2Operator

/-! ### Section 1: Structural Obstructions and Anti-Commuting Examples (`article.tex:186-213`) -/

section SectionOne

private lemma norm_coe_so3_mt (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
  have hmul : (U : Matrix (Fin 3) (Fin 3) ℝ)ᴴ * (U : Matrix (Fin 3) (Fin 3) ℝ) = 1 := U.2.1.1
  have hsq : ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ * ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]
    simp
  nlinarith [norm_nonneg (U : Matrix (Fin 3) (Fin 3) ℝ)]

private lemma trace_toSO3_eq (g : TauCeti.SU2) :
    1 + (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ).trace =
      4 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  let a : ℝ := (M 0 0).re; let b : ℝ := (M 0 0).im
  let c : ℝ := (M 0 1).re; let d : ℝ := (M 0 1).im
  let R : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.SU2.toSO3 g
  have hadj := Matrix.specialUnitaryGroup.star_eq_adjugate g
  have hg11 : M 1 1 = starRingEnd ℂ (M 0 0) := by
    simpa [M, Matrix.adjugate_fin_two, Matrix.star_apply, Complex.star_def] using
      (congrFun (congrFun hadj 0) 0).symm
  have hg10 : M 1 0 = -starRingEnd ℂ (M 0 1) := by
    have h := congrFun (congrFun hadj 0) 1
    simp only [Matrix.star_apply, Complex.star_def, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    simpa [M] using congrArg (starRingEnd ℂ) h
  have hu : M * Mᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hu 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_apply] at h00
    linarith
  have hg00 : M 0 0 = a + Complex.I * b := Complex.ext (by simp [a]) (by simp [b])
  have hg01 : M 0 1 = c + Complex.I * d := Complex.ext (by simp [c]) (by simp [d])
  have hp0 : TauCeti.pauli (Pi.single 0 1) = Matrix.of ![![0, 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hp1 : TauCeti.pauli (Pi.single 1 1) = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hp2 : TauCeti.pauli (Pi.single 2 1) = Matrix.of ![![1, 0], ![0, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hcol (i j : Fin 3) :
      R i j = (TauCeti.pauliCoord (M * TauCeti.pauli (Pi.single j 1) * Mᴴ)) i := by
    dsimp only [R, M]; rw [TauCeti.SU2.coe_toSO3]
    simpa [Matrix.star_eq_conjTranspose] using congrFun ((Matrix.mulVec_single_one _ j).symm.trans
      (TauCeti.pauliRotation_mulVec
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) (Pi.single j 1))) i
  change 1 + R.trace = 4 * a ^ 2
  rw [Matrix.trace_fin_three, hcol 0 0, hcol 1 1, hcol 2 2, hp0, hp1, hp2]
  simp [TauCeti.pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    hg11, hg10, hg00, hg01]
  linarith

private lemma so3_sq_eq_one_of_conj_so3RotZ {C₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hconj : ∀ y : ℝ, C₀ * Dynamics.so3RotZ y * C₀⁻¹ = Dynamics.so3RotZ (-y)) :
    C₀ * C₀ = 1 := by
  have hrel : (C₀ : Matrix (Fin 3) (Fin 3) ℝ) *
      (Dynamics.so3RotZ (1 / 4) : Matrix (Fin 3) (Fin 3) ℝ) =
      (Dynamics.so3RotZ (-1 / 4) : Matrix (Fin 3) (Fin 3) ℝ) *
      (C₀ : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h := congrArg (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      (g : Matrix (Fin 3) (Fin 3) ℝ)) (congrArg (· * C₀) (hconj (1 / 4)))
    simpa only [Submonoid.coe_mul, mul_assoc, inv_mul_cancel, mul_one,
      show -(1 / 4 : ℝ) = -1 / 4 by ring] using h
  have hcos_p : Real.cos (2 * Real.pi * (4⁻¹ : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (4⁻¹ : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin_p : Real.sin (2 * Real.pi * (4⁻¹ : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (4⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos_m : Real.cos (2 * Real.pi * (-1 / 4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]
  have hsin_m : Real.sin (2 * Real.pi * (-1 / 4 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]
  let M : Matrix (Fin 3) (Fin 3) ℝ := C₀
  have hmeq (i j : Fin 3) : (M * (Dynamics.so3RotZ (1 / 4) : Matrix (Fin 3) (Fin 3) ℝ)) i j =
      ((Dynamics.so3RotZ (-1 / 4) : Matrix (Fin 3) (Fin 3) ℝ) * M) i j :=
    congrFun (congrFun hrel i) j
  have h20 : M 2 1 = M 2 0 := by
    simpa [M, Dynamics.coe_so3RotZ, Matrix.mul_apply, Fin.sum_univ_three,
      hcos_p, hsin_p, hcos_m, hsin_m] using hmeq 2 0
  have h21 : -M 2 0 = M 2 1 := by
    simpa [M, Dynamics.coe_so3RotZ, Matrix.mul_apply, Fin.sum_univ_three,
      hcos_p, hsin_p, hcos_m, hsin_m] using hmeq 2 1
  have h02 : M 0 2 = M 1 2 := by
    simpa [M, Dynamics.coe_so3RotZ, Matrix.mul_apply, Fin.sum_univ_three,
      hcos_p, hsin_p, hcos_m, hsin_m] using hmeq 0 2
  have h12 : M 1 2 = -M 0 2 := by
    simpa [M, Dynamics.coe_so3RotZ, Matrix.mul_apply, Fin.sum_univ_three,
      hcos_p, hsin_p, hcos_m, hsin_m] using hmeq 1 2
  have h00 : M 0 1 = M 1 0 := by
    simpa [M, Dynamics.coe_so3RotZ, Matrix.mul_apply, Fin.sum_univ_three,
      hcos_p, hsin_p, hcos_m, hsin_m] using hmeq 0 0
  have h01 : -M 0 0 = M 1 1 := by
    simpa [M, Dynamics.coe_so3RotZ, Matrix.mul_apply, Fin.sum_univ_three,
      hcos_p, hsin_p, hcos_m, hsin_m] using hmeq 0 1
  have hm20 : M 2 0 = 0 := by change C₀.1 2 0 = 0; linarith
  have hm21 : M 2 1 = 0 := by change C₀.1 2 1 = 0; linarith
  have hm02 : M 0 2 = 0 := by change C₀.1 0 2 = 0; linarith
  have hm12 : M 1 2 = 0 := by change C₀.1 1 2 = 0; linarith
  have hm10 : M 1 0 = M 0 1 := by change C₀.1 1 0 = C₀.1 0 1; linarith
  have hm11 : M 1 1 = -M 0 0 := by change C₀.1 1 1 = -C₀.1 0 0; linarith
  have hu : Mᵀ * M = 1 := C₀.2.1.1
  have hu00 := congrFun (congrFun hu 0) 0
  have hu22 := congrFun (congrFun hu 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    hm20, hm02, hm12, hm10, mul_zero, add_zero, zero_add] at hu00 hu22
  apply Subtype.ext; ext i j
  change (M * M) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hm20, hm21, hm02, hm12, hm10, hm11] <;>
    linarith

/-- Explicit cocycle iterate formula for `Dynamics.so3RotZ` over any rotation frequency `α`. -/
theorem so3RotZ_cocycleIterate (α : ℝ) (n : ℕ) (x : ℝ) :
    Dynamics.cocycleIterate α Dynamics.so3RotZ (n : ℤ) x =
      Dynamics.so3RotZ ((n : ℝ) * x + (∑ k ∈ Finset.range n, (k : ℝ)) * α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, Dynamics.cocycleIterate_add_one, ih, ← Dynamics.so3RotZ_add,
      Finset.sum_range_succ]
    congr 1; push_cast; ring

/-- The standard non-null-homotopic loop `Dynamics.so3RotZ` has linear derivative growth and
therefore fails `Dynamics.HasZeroDegreeSO3 α Dynamics.so3RotZ` for every frequency `α`. -/
theorem so3RotZ_not_hasZeroDegree (α : ℝ) :
    ¬ Dynamics.HasZeroDegreeSO3 α Dynamics.so3RotZ := by
  intro hdeg
  rw [Dynamics.hasZeroDegreeSO3_def, Metric.tendsto_atTop] at hdeg
  obtain ⟨N, hN⟩ := hdeg Real.pi Real.pi_pos
  let n : ℕ := N + 1
  have hn1 : 1 ≤ n := Nat.succ_pos N
  have hspec := hN n (Nat.le_succ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Nat.cast_nonneg n))] at hspec
  let c : ℝ := (∑ k ∈ Finset.range n, (k : ℝ)) * α
  let e (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j
  have he_app (i j : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℝ) : e i j M = M i j := rfl
  have he_norm (i j : Fin 3) : ‖e i j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
      rw [he_app, Real.norm_eq_abs, one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j
  have hfun : (fun y : ℝ ↦
      (↑(Dynamics.cocycleIterate α Dynamics.so3RotZ (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) =
      fun y ↦ (Dynamics.so3RotZ ((n : ℝ) * y + c) : Matrix (Fin 3) (Fin 3) ℝ) :=
    funext fun y ↦ congrArg Subtype.val (so3RotZ_cocycleIterate α n y)
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun y ↦ (Dynamics.so3RotZ ((n : ℝ) * y + c) : Matrix (Fin 3) (Fin 3) ℝ)
  have hf_diff : Differentiable ℝ f :=
    Dynamics.contDiff_coe_so3RotZ.differentiable (by simp) |>.comp
      ((differentiable_const _).mul differentiable_id |>.add (differentiable_const _))
  have h00 : e 0 0 ∘ f = fun y : ℝ ↦ Real.cos (2 * Real.pi * ((n : ℝ) * y + c)) := by
    ext y; dsimp only [Function.comp_def, f]; rw [he_app]; simp [Dynamics.coe_so3RotZ]
  have h10 : e 1 0 ∘ f = fun y : ℝ ↦ Real.sin (2 * Real.pi * ((n : ℝ) * y + c)) := by
    ext y; dsimp only [Function.comp_def, f]; rw [he_app]; simp [Dynamics.coe_so3RotZ]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * ((n : ℝ) * y + c))
      (2 * Real.pi * (n : ℝ)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).add_const c).const_mul (2 * Real.pi)
    simpa only [id_eq, mul_one] using h
  have hderiv_sin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * ((n : ℝ) * y + c)))
      (2 * Real.pi * (n : ℝ) * Real.cos (2 * Real.pi * c)) 0 := by
    simpa only [Function.comp_def, mul_zero, zero_add, mul_comm] using
      (Real.hasDerivAt_sin (2 * Real.pi * ((n : ℝ) * 0 + c))).comp 0 hlin
  have hderiv_cos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * ((n : ℝ) * y + c)))
      (-(2 * Real.pi * (n : ℝ) * Real.sin (2 * Real.pi * c))) 0 := by
    have h := (Real.hasDerivAt_cos (2 * Real.pi * ((n : ℝ) * 0 + c))).comp 0 hlin
    rw [mul_zero, zero_add, neg_mul, mul_comm (Real.sin _)] at h
    exact h
  have hle_cos : 2 * Real.pi * (n : ℝ) * |Real.cos (2 * Real.pi * c)| ≤ ‖deriv f 0‖ := by
    have hcomp := (e 1 0).hasFDerivAt.comp_hasDerivAt 0 (hf_diff 0).hasDerivAt
    have hd : e 1 0 (deriv f 0) = 2 * Real.pi * (n : ℝ) * Real.cos (2 * Real.pi * c) := by
      rw [← hcomp.deriv, h10]; exact hderiv_sin.deriv
    have hnorm := (e 1 0).le_opNorm (deriv f 0)
    rw [hd, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
    exact hnorm.trans (mul_le_of_le_one_left (norm_nonneg _) (he_norm 1 0))
  have hle_sin : 2 * Real.pi * (n : ℝ) * |Real.sin (2 * Real.pi * c)| ≤ ‖deriv f 0‖ := by
    have hcomp := (e 0 0).hasFDerivAt.comp_hasDerivAt 0 (hf_diff 0).hasDerivAt
    have hd : e 0 0 (deriv f 0) = -(2 * Real.pi * (n : ℝ) * Real.sin (2 * Real.pi * c)) := by
      rw [← hcomp.deriv, h00]; exact hderiv_cos.deriv
    have hnorm := (e 0 0).le_opNorm (deriv f 0)
    rw [hd, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
    exact hnorm.trans (mul_le_of_le_one_left (norm_nonneg _) (he_norm 0 0))
  have htrig : 1 ≤ |Real.cos (2 * Real.pi * c)| + |Real.sin (2 * Real.pi * c)| := by
    have hsq : (1 : ℝ) ≤
        (|Real.cos (2 * Real.pi * c)| + |Real.sin (2 * Real.pi * c)|) ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * c), sq_abs (Real.cos (2 * Real.pi * c)),
        sq_abs (Real.sin (2 * Real.pi * c)),
        mul_nonneg (abs_nonneg (Real.cos (2 * Real.pi * c)))
          (abs_nonneg (Real.sin (2 * Real.pi * c)))]
    nlinarith [abs_nonneg (Real.cos (2 * Real.pi * c)),
      abs_nonneg (Real.sin (2 * Real.pi * c))]
  have hsum_le : 2 * Real.pi * (n : ℝ) ≤
      2 * Real.pi * (n : ℝ) * (|Real.cos (2 * Real.pi * c)| + |Real.sin (2 * Real.pi * c)|) :=
    le_mul_of_one_le_right (by positivity) htrig
  have hderiv_lb : Real.pi * (n : ℝ) ≤ ‖deriv f 0‖ := by
    have h2 : 2 * Real.pi * (n : ℝ) ≤ 2 * ‖deriv f 0‖ := by
      calc 2 * Real.pi * (n : ℝ)
          ≤ 2 * Real.pi * (n : ℝ) *
              (|Real.cos (2 * Real.pi * c)| + |Real.sin (2 * Real.pi * c)|) := hsum_le
        _ = 2 * Real.pi * (n : ℝ) * |Real.cos (2 * Real.pi * c)| +
            2 * Real.pi * (n : ℝ) * |Real.sin (2 * Real.pi * c)| := by ring
        _ ≤ ‖deriv f 0‖ + ‖deriv f 0‖ := add_le_add hle_cos hle_sin
        _ = 2 * ‖deriv f 0‖ := by ring
    linarith
  have hsup_lb : Real.pi * (n : ℝ) ≤
      ⨆ x : ℝ, ‖deriv (fun y ↦ (↑(Dynamics.cocycleIterate α Dynamics.so3RotZ (n : ℤ) y) :
        Matrix (Fin 3) (Fin 3) ℝ)) x‖ := by
    rw [hfun]
    exact hderiv_lb.trans (le_ciSup (hfun ▸ Dynamics.bddAbove_norm_deriv_cocycleIterate
      zero_lt_one α Dynamics.isSmoothPeriodicSO3_so3RotZ (n : ℤ)) 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdiv := (div_le_div_iff_of_pos_right hn_pos).mpr hsup_lb
  rw [mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
  linarith

/-- Explicit zero-degree non-null-homotopic cocycle (`article.tex` lines 208-213): for any
`C₀ : SO(3)` anti-commuting with `Dynamics.so3RotZ`, the cocycle `x ↦ C₀ * Dynamics.so3RotZ x` is
`C^∞` `1`-periodic, has zero degree over every `α : ℝ`, admits an antiperiodic `SU(2)` lift, and is
not homotopic to any constant loop. -/
theorem anticommuting_so3RotZ_example (α : ℝ)
    (C₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hanti : ∀ y : ℝ, C₀ * Dynamics.so3RotZ y * C₀⁻¹ = Dynamics.so3RotZ (-y)) :
    let F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun x ↦ C₀ * Dynamics.so3RotZ x
    Dynamics.IsSmoothPeriodicSO3 1 F ∧
      Dynamics.HasZeroDegreeSO3 α F ∧
      Dynamics.HasAntiperiodicSU2Lift F ∧
      ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ContinuousMap.Homotopic
          (Dynamics.toAddCircleMap F (Function.Periodic.mul (fun _ ↦ rfl) Dynamics.periodic_so3RotZ)
            (continuous_const.mul Dynamics.isSmoothPeriodicSO3_so3RotZ.continuous))
          (ContinuousMap.const UnitAddCircle c) := by
  intro F
  have hF_sm : Dynamics.IsSmoothPeriodicSO3 1 F :=
    (Dynamics.isSmoothPeriodicSO3_const 1 C₀).mul Dynamics.isSmoothPeriodicSO3_so3RotZ
  have hnon := Dynamics.not_homotopic_const_mul_so3RotZ C₀
  have hsq : C₀ * C₀ = 1 := so3_sq_eq_one_of_conj_so3RotZ hanti
  have hswap (y : ℝ) : Dynamics.so3RotZ y * C₀ = C₀ * Dynamics.so3RotZ (-y) := by
    have h := congrArg (· * C₀) (hanti (-y))
    rw [mul_assoc, inv_mul_cancel, mul_one, neg_neg] at h
    exact h.symm
  have htwo (x : ℝ) : F (x + α) * F x = Dynamics.so3RotZ (-α) := by
    calc (C₀ * Dynamics.so3RotZ (x + α)) * (C₀ * Dynamics.so3RotZ x)
        = C₀ * (Dynamics.so3RotZ (x + α) * C₀) * Dynamics.so3RotZ x := by simp only [mul_assoc]
      _ = (C₀ * C₀) * (Dynamics.so3RotZ (-(x + α)) * Dynamics.so3RotZ x) := by
          rw [hswap (x + α)]; simp only [mul_assoc]
      _ = Dynamics.so3RotZ (-α) := by
          rw [hsq, one_mul, ← Dynamics.so3RotZ_add]; congr 1; ring
  have hiter : ∀ k : ℕ, ∀ x : ℝ,
      Dynamics.cocycleIterate α F ((2 * k : ℕ) : ℤ) x = Dynamics.so3RotZ (-((k : ℝ) * α)) ∧
      Dynamics.cocycleIterate α F ((2 * k + 1 : ℕ) : ℤ) x =
        F (x + (k : ℝ) * α) := by
    intro k; induction k with
    | zero =>
      intro x
      simp [Dynamics.cocycleIterate_zero, Dynamics.cocycleIterate_one, Dynamics.so3RotZ_zero]
    | succ k ih =>
      intro x
      have h2k : Dynamics.cocycleIterate α F ((2 * (k + 1) : ℕ) : ℤ) x =
          Dynamics.so3RotZ (-(((k + 1 : ℕ) : ℝ) * α)) := by
        rw [show ((2 * (k + 1) : ℕ) : ℤ) = 2 + (2 * k : ℕ) by omega,
          Dynamics.cocycleIterate_add, (ih x).1, show (2 : ℤ) = (1 : ℤ) + 1 by rfl,
          Dynamics.cocycleIterate_add_one, Dynamics.cocycleIterate_one, Int.cast_one,
          one_mul, htwo, ← Dynamics.so3RotZ_add]
        congr 1; push_cast; ring
      refine ⟨h2k, ?_⟩
      rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega,
        Dynamics.cocycleIterate_succ_natCast, h2k]
      dsimp only [F]
      rw [mul_assoc, ← Dynamics.so3RotZ_add]
      congr 2; push_cast; ring
  obtain ⟨K, hK⟩ :=
    Dynamics.bddAbove_norm_deriv_cocycleIterate zero_lt_one α hF_sm 1
  have hK_bd (y : ℝ) :
      ‖deriv (fun z ↦ (F z : Matrix (Fin 3) (Fin 3) ℝ)) y‖ ≤ K := by
    simpa [Dynamics.cocycleIterate_one] using hK ⟨y, rfl⟩
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK_bd 0)
  have hdeg : Dynamics.HasZeroDegreeSO3 α F := by
    rw [Dynamics.hasZeroDegreeSO3_def]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := K)).div_atTop tendsto_natCast_atTop_atTop)
      (Filter.Eventually.of_forall fun n ↦
        div_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Nat.cast_nonneg n))
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hsup : ⨆ x : ℝ, ‖deriv (fun y ↦
        (↑(Dynamics.cocycleIterate α F (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤ K := by
      refine ciSup_le fun x ↦ ?_
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : (fun y ↦ (↑(Dynamics.cocycleIterate α F ((k + k : ℕ) : ℤ) y) :
            Matrix (Fin 3) (Fin 3) ℝ)) =
            fun _ ↦ (Dynamics.so3RotZ (-((k : ℝ) * α)) : Matrix (Fin 3) (Fin 3) ℝ) :=
          funext fun y ↦ congrArg Subtype.val (by
            simpa only [two_mul] using (hiter k y).1)
        rw [hev, deriv_const]; simpa using hK_nn
      · have hodd : (fun y ↦ (↑(Dynamics.cocycleIterate α F ((2 * k + 1 : ℕ) : ℤ) y) :
            Matrix (Fin 3) (Fin 3) ℝ)) =
            fun y ↦ (F (y + (k : ℝ) * α) : Matrix (Fin 3) (Fin 3) ℝ) :=
          funext fun y ↦ congrArg Subtype.val (hiter k y).2
        rw [hodd, deriv_comp_add_const (fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ))
          ((k : ℝ) * α) x]
        exact hK_bd _
    exact div_le_div_of_nonneg_right hsup (Nat.cast_nonneg n)
  exact ⟨hF_sm, hdeg,
    not_homotopic_const_implies_hasAntiperiodicSU2Lift hF_sm.continuous hF_sm.periodic hnon,
    hnon⟩

/-- Any smooth `1`-periodic `SO(3)` cocycle not homotopic to constants fails `1`-periodic `C^∞`
almost reducibility (`article.tex` lines 234-240). -/
theorem not_isSmoothAlmostReducible_of_nonhomotopic (α : ℝ)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hA.periodic hA.continuous)
        (ContinuousMap.const UnitAddCircle c)) :
    ¬ Dynamics.IsSmoothAlmostReducible α A := by
  intro hred
  have hantiA := not_homotopic_const_implies_hasAntiperiodicSU2Lift hA.continuous hA.periodic hnon
  rw [Dynamics.hasAntiperiodicSU2Lift_def] at hantiA
  obtain ⟨At, hcAt, hlAt, haAt⟩ := hantiA
  obtain ⟨B, C, hB, hbound⟩ := ((Dynamics.isSmoothAlmostReduciblePer_def 1 α A).mp
    ((Dynamics.isSmoothAlmostReducible_def α A).mp hred)).2.2 0 (1 / 2) (by norm_num)
  obtain ⟨Bt, s, hs, hcBt, hlBt, hstepBt⟩ :=
    Dynamics.exists_su2_lift_of_periodic hB.continuous hB.periodic
  obtain ⟨Ct, hCt⟩ := TauCeti.SU2.toSO3_surjective C
  let M : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun x ↦ C⁻¹ * Dynamics.conjugateCocycle α B A x
  let Mt_anti : ℝ → TauCeti.SU2 := fun x ↦ Ct⁻¹ * Bt (x + α) * At x * (Bt x)⁻¹
  have hBinv_step (x : ℝ) : (((Bt (x + 1))⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (if s = 1 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else -1) *
        (((Bt x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rcases hs with rfl | rfl
    · have heq : Bt (x + 1) = Bt x := Subtype.ext (by simpa using hstepBt x)
      simp [heq]
    · have heq : (Bt (x + 1) : Matrix (Fin 2) (Fin 2) ℂ) = -(Bt x : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa using hstepBt x
      change ((Bt (x + 1) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
        (-1 : Matrix (Fin 2) (Fin 2) ℂ) * ((Bt x : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
      rw [heq, Matrix.conjTranspose_neg, neg_one_mul]
  have hM_anti : Dynamics.HasAntiperiodicSU2Lift M := by
    rw [Dynamics.hasAntiperiodicSU2Lift_def]
    refine ⟨Mt_anti, ((continuous_const.mul (hcBt.comp (continuous_id.add continuous_const))).mul
      hcAt).mul hcBt.inv, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [Mt_anti, M, map_mul, map_inv, hCt, hlBt, hlAt,
        Dynamics.conjugateCocycle_apply, mul_assoc]
    · have hAx : (At (x + 1) : Matrix (Fin 2) (Fin 2) ℂ) = -(At x : Matrix (Fin 2) (Fin 2) ℂ) :=
        haAt x
      simp only [Mt_anti, Submonoid.coe_mul]
      rw [show x + 1 + α = (x + α) + 1 by ring, hstepBt (x + α), hAx, hBinv_step x]
      rcases hs with rfl | rfl <;> simp [mul_assoc]
  have hM_norm (x : ℝ) : ‖(M x : Matrix (Fin 3) (Fin 3) ℝ) - 1‖ < 1 / 2 := by
    have heq : (M x : Matrix (Fin 3) (Fin 3) ℝ) - 1 =
        ((C⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (↑(Dynamics.conjugateCocycle α B A x) - (C : Matrix (Fin 3) (Fin 3) ℝ)) := by
      have h1 : ((C⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (C : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
      rw [mul_sub, h1, ← Submonoid.coe_mul]
    rw [heq]
    have hbd := hbound 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at hbd
    exact (norm_mul_le _ _).trans_lt (by rwa [norm_coe_so3_mt C⁻¹, one_mul])
  have hM_trace (x : ℝ) : 3 / 2 < (M x : Matrix (Fin 3) (Fin 3) ℝ).trace := by
    have hdiag (i : Fin 3) : 1 / 2 < (M x : Matrix (Fin 3) (Fin 3) ℝ) i i := by
      have hle : |(M x : Matrix (Fin 3) (Fin 3) ℝ) i i - 1| ≤
          ‖(M x : Matrix (Fin 3) (Fin 3) ℝ) - 1‖ := by
        have hmat := Matrix.norm_apply_le_l2_opNorm ((M x : Matrix (Fin 3) (Fin 3) ℝ) - 1) i i
        rw [Real.norm_eq_abs, Matrix.sub_apply, Matrix.one_apply_eq] at hmat
        exact hmat
      linarith [(abs_lt.mp (hle.trans_lt (hM_norm x))).1]
    rw [Matrix.trace_fin_three]; linarith [hdiag 0, hdiag 1, hdiag 2]
  have hM_triv : Dynamics.HasTrivialSU2Lift M := by
    rw [Dynamics.hasTrivialSU2Lift_def]
    choose g₀ hg₀ using fun x : ℝ ↦ TauCeti.SU2.toSO3_surjective (M x)
    let Mt_triv : ℝ → TauCeti.SU2 := fun x ↦
      if 0 < ((g₀ x : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re then g₀ x else Dynamics.su2NegOne * g₀ x
    have hMt_lift (x : ℝ) : TauCeti.SU2.toSO3 (Mt_triv x) = M x := by
      dsimp only [Mt_triv]; split_ifs
      · exact hg₀ x
      · rw [map_mul, Dynamics.toSO3_su2NegOne, one_mul, hg₀ x]
    have hMt_pos (x : ℝ) : 0 < ((Mt_triv x : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
      have h4 : 0 < 4 * ((g₀ x : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ^ 2 := by
        rw [← trace_toSO3_eq (g₀ x), hg₀ x]; linarith [hM_trace x]
      have hne : ((g₀ x : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ≠ 0 := by nlinarith
      dsimp only [Mt_triv]; split_ifs with hp
      · exact hp
      · rw [Dynamics.su2NegOne_mul, Matrix.neg_apply, Complex.neg_re]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hne)
    have hMt_coe : (fun x : ℝ ↦ (Mt_triv x : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun x : ℝ ↦ Dynamics.so3ToSU2NearOne (M x : Matrix (Fin 3) (Fin 3) ℝ) :=
      funext fun x ↦ by
        rw [← hMt_lift x]; exact (Dynamics.so3ToSU2NearOne_toSO3 (Mt_triv x) (hMt_pos x)).symm
    have hM_cont : Continuous (fun x : ℝ ↦ (M x : Matrix (Fin 3) (Fin 3) ℝ)) :=
      continuous_const.mul (hB.conjugateCocycle α hA).contDiff.continuous
    have hM_per : Function.Periodic M 1 := fun x ↦ by
      dsimp only [M]; rw [(hB.conjugateCocycle α hA).periodic x]
    refine ⟨Mt_triv, continuous_induced_rng.mpr ?_, hMt_lift, fun x ↦ Subtype.ext ?_⟩
    · change Continuous (fun x : ℝ ↦ (Mt_triv x : Matrix (Fin 2) (Fin 2) ℂ))
      rw [hMt_coe]
      exact Dynamics.contDiffOn_so3ToSU2NearOne.continuousOn.comp_continuous hM_cont
        fun x ↦ show (-1 : ℝ) < (M x : Matrix (Fin 3) (Fin 3) ℝ).trace by linarith [hM_trace x]
    · simp only [congrFun hMt_coe, hM_per x]
  exact Dynamics.not_hasTrivialSU2Lift_and_hasAntiperiodicSU2Lift ⟨hM_triv, hM_anti⟩

end SectionOne

/-! ### Section 2: Corollaries 1 & 2 and Literal Erratum Witnesses (`article.tex:281-304`) -/

section CorollariesAndErrata

/-- Literal disproof of Corollary 1 (`article.tex` lines 281-288) in `SU(2)`: the joint witness
`(√2, x ↦ so3AntiDiag * so3RotZ x)` satisfies all standing assumptions (`IsDualRDC 16 1`,
`C^∞` `1`-periodic, zero degree, non-null-homotopic), yet at `n = 0, z = 0, x = 0` the raw `SU(2)`
second iterate differs from both `su2Geodesic (1 / 2) √2` and `su2Geodesic (1 / 2) (fract √2)`. -/
theorem erratum_cor1_literal_counterexample :
    let A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      fun x ↦ Dynamics.so3AntiDiag * Dynamics.so3RotZ x
    Dynamics.IsDualRDC 16 1 (Real.sqrt 2) ∧
      Dynamics.IsSmoothPeriodicSO3 1 A ∧
      Dynamics.HasZeroDegreeSO3 (Real.sqrt 2) A ∧
      Dynamics.HasAntiperiodicSU2Lift A ∧
      Dynamics.cocycleIterate (GenContFract.gaussMap^[0] (Int.fract (Real.sqrt 2))) su2Model 2 0 ≠
        Dynamics.su2Geodesic (1 / 2) (Real.sqrt 2) ∧
      Dynamics.cocycleIterate (GenContFract.gaussMap^[0] (Int.fract (Real.sqrt 2))) su2Model 2 0 ≠
        Dynamics.su2Geodesic (1 / 2) (GenContFract.gaussMap^[0] (Int.fract (Real.sqrt 2))) := by
  intro A
  obtain ⟨hsm, hdeg, hanti, _⟩ :=
    anticommuting_so3RotZ_example (Real.sqrt 2) Dynamics.so3AntiDiag
      Dynamics.so3AntiDiag_conj_so3RotZ
  refine ⟨Dynamics.isDualRDC_sqrt_two, hsm, hdeg, hanti, ?_, ?_⟩
  · intro heq
    have hcoe := congrArg (fun g : TauCeti.SU2 ↦ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im) heq
    rw [Function.iterate_zero_apply, show su2Model =
        fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y from funext su2Model_apply,
      erratum_cor1_raw_second_iterate_at_zero_coe, Matrix.neg_apply, Complex.neg_im] at hcoe
    simp only [Dynamics.coe_su2Geodesic, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at hcoe
    rw [show ((2 * Real.pi * (1 / 2) * (-Int.fract (Real.sqrt 2)) : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * Int.fract (Real.sqrt 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((2 * Real.pi * (1 / 2) * Real.sqrt 2 : ℝ) : ℂ) * Complex.I =
        ((Real.pi * Real.sqrt 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg,
      show Int.fract (Real.sqrt 2) = Real.sqrt 2 - (⌊Real.sqrt 2⌋ : ℤ) from
        eq_sub_of_add_eq (Int.fract_add_floor _)] at hcoe
    have hfl : (⌊Real.sqrt 2⌋ : ℤ) = 1 := Int.floor_eq_iff.mpr ⟨by norm_num [Real.le_sqrt],
      by norm_num [Real.sqrt_lt']⟩
    rw [hfl, Int.cast_one, mul_sub, mul_one, Real.sin_sub_pi] at hcoe
    have hsin : Real.sin (Real.pi * Real.sqrt 2) = 0 := by linarith
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨m, hm⟩ := hsin
    exact irrational_sqrt_two ⟨m, by
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsq : Real.sqrt 2 = (m : ℝ) := mul_left_cancel₀ hp (by linarith)
      simpa using hsq.symm⟩
  · intro heq
    have hcoe := congrArg (fun g : TauCeti.SU2 ↦ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) heq
    rw [Function.iterate_zero_apply, show su2Model =
        fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y from funext su2Model_apply,
      erratum_cor1_raw_second_iterate_at_zero_coe, Matrix.neg_apply, Complex.neg_re] at hcoe
    simp only [Dynamics.coe_su2Geodesic, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at hcoe
    rw [show ((2 * Real.pi * (1 / 2) * (-Int.fract (Real.sqrt 2)) : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * Int.fract (Real.sqrt 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((2 * Real.pi * (1 / 2) * Int.fract (Real.sqrt 2) : ℝ) : ℂ) * Complex.I =
        ((Real.pi * Int.fract (Real.sqrt 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hcoe
    have hcos : Real.cos (Real.pi * Int.fract (Real.sqrt 2)) = 0 := by linarith
    rw [Real.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    exact irrational_sqrt_two ⟨(⌊Real.sqrt 2⌋ : ℚ) + k + 1 / 2, by
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      have hfr : Int.fract (Real.sqrt 2) = (2 * (k : ℝ) + 1) / 2 := mul_left_cancel₀ hp (by
        rw [hk]; ring)
      have hall := Int.fract_add_floor (Real.sqrt 2)
      push_cast; linarith⟩

/-- Disproof of the literal `E_r(·)` matrix formula in `article.tex` lines 457-460: omitting `r`
and the sign on the `(2, 2)` entry produces matrices with determinant `-1 ≠ 1` outside `SU(2)`. -/
theorem erratum_er_matrix_not_in_su2 :
    Matrix.diagonal ![Complex.exp (2 * Real.pi * (1 / 4 : ℝ) * Complex.I),
      Complex.exp (2 * Real.pi * (1 / 4 : ℝ) * Complex.I)] ∉
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro hmem
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp hmem).2
  simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdet
  rw [← Complex.exp_add, show 2 * Real.pi * (1 / 4 : ℝ) * Complex.I +
      2 * Real.pi * (1 / 4 : ℝ) * Complex.I = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I] at hdet
  norm_num at hdet

/-- Disproof of the literal homological equation `(473)` in `article.tex` lines 472-473 under
both sign conventions: for `exp(-B)` (matching `(472)`'s `-U_t`), evaluating at `x = 1 / 4` and
constant `(0, 1)` gives opposite signs for the true adjoint residual vs `(473)`; for `exp(+B)`,
evaluating at `x = 0` and `(0, i)` likewise disagrees. -/
theorem erratum_homological_display_mismatch :
    (-((su2ModelAdInv (1 / 4) (0, (1 : ℂ))).2) + (0, (1 : ℂ)).2 ≠
      Complex.exp (-2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I) * (0, (1 : ℂ)).2 -
        starRingEnd ℂ (0, (1 : ℂ)).2) ∧
    ((su2ModelAdInv 0 (0, Complex.I)).2 - (0, Complex.I).2 ≠
      Complex.exp (-2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I) * (0, Complex.I).2 -
        starRingEnd ℂ (0, Complex.I).2) := by
  refine ⟨?_, ?_⟩
  · have hexp : Complex.exp (-2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [show -2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp only [su2ModelAdInv_apply, map_one, hexp, mul_one]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.one_re, zero_add,
      Complex.sub_re] at hre
    norm_num at hre
  · simp only [su2ModelAdInv_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_mul, Complex.conj_I]
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.neg_im, Complex.I_im] at him
    norm_num at him

/-- **Corollary 1 (`article.tex` lines 281-288, repaired)**: infinitely many renormalization steps
`n` are smoothly conjugate to the normal form `(α_n, toSO3 ∘ (su2Model * su2Exp 0 z_n))` with
`‖z_n‖ < δ`, and conjugating its `SU(2)` second iterate over `2 * α_n` by the `1`-periodic
`SO(3)`-conjugator `Dynamics.su2Geodesic (1 / 2)` yields the closed normal form with `+α_n`. -/
theorem cor1_renormalization_second_iterate (γ τ α : ℝ)
    (hdual : Dynamics.IsDualRDC γ τ α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hdeg : Dynamics.HasZeroDegreeSO3 α A)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hA.periodic hA.continuous)
        (ContinuousMap.const UnitAddCircle c))
    {δ : ℝ} (hδ : 0 < δ) :
    Dynamics.IsSmoothPeriodicSO3 1 (TauCeti.SU2.toSO3 ∘ Dynamics.su2Geodesic (1 / 2)) ∧
    ∃ᶠ n in Filter.atTop,
      Dynamics.IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) ∧
      ∃ (B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (z : ℂ),
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 3) (Fin 3) ℝ)) ∧
        ‖z‖ < δ ∧
        (Dynamics.renormalizedAction (Int.fract α) A n).conjugate B =
          Dynamics.CocycleAction.ofPeriodic (GenContFract.gaussMap^[n] (Int.fract α))
            (TauCeti.SU2.toSO3 ∘ fun y ↦ su2Model y * Dynamics.su2Exp 0 z) ∧
        ∀ x : ℝ,
          Dynamics.conjugateCocycle (2 * GenContFract.gaussMap^[n] (Int.fract α))
            (Dynamics.su2Geodesic (1 / 2))
            (Dynamics.cocycleIterate (GenContFract.gaussMap^[n] (Int.fract α))
              (fun y ↦ su2Model y * Dynamics.su2Exp 0 z) 2) x =
            Dynamics.su2Geodesic (1 / 2) 1 *
              Dynamics.su2Geodesic (1 / 2) (GenContFract.gaussMap^[n] (Int.fract α)) *
              Dynamics.su2Exp 0 (starRingEnd ℂ z) *
              Dynamics.su2Exp 0 (Complex.exp (2 * Real.pi * x * Complex.I) * z) := by
  refine ⟨erratum_cor1_conjugator_isSmoothPeriodicSO3, ?_⟩
  refine (prop1_renormalization_normalForm γ τ α hdual hA hdeg hnon hδ).mono
    fun n ⟨hn_dc, B, z, hB_cd, hz, hconj, _, _⟩ ↦ ⟨hn_dc, B, z, hB_cd, hz, hconj, fun x ↦ ?_⟩
  simpa only [show su2Model = fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y from
    funext su2Model_apply] using
    erratum_cor1_conjugated_second_iterate (GenContFract.gaussMap^[n] (Int.fract α)) x z

/-- **Corollary 2 (`article.tex` lines 301-304)**: infinitely many renormalization representatives
`M_n` have `1`-periodic `C^∞` almost reducible second iterates `(2 * α_n, M_n^{(2)})`. -/
theorem cor2_second_iterate_almost_reducible (γ τ α : ℝ)
    (hdual : Dynamics.IsDualRDC γ τ α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hdeg : Dynamics.HasZeroDegreeSO3 α A)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hA.periodic hA.continuous)
        (ContinuousMap.const UnitAddCircle c)) :
    ∃ᶠ n in Filter.atTop,
      Dynamics.IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) ∧
      ∃ (B M : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ),
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 3) (Fin 3) ℝ)) ∧
        Dynamics.IsSmoothPeriodicSO3 1 M ∧
        (Dynamics.renormalizedAction (Int.fract α) A n).conjugate B =
          Dynamics.CocycleAction.ofPeriodic (GenContFract.gaussMap^[n] (Int.fract α)) M ∧
        Dynamics.IsSmoothAlmostReducible (2 * GenContFract.gaussMap^[n] (Int.fract α))
          (Dynamics.cocycleIterate (GenContFract.gaussMap^[n] (Int.fract α)) M 2) := by
  refine (prop1_renormalization_exact_model γ τ α hdual hA hdeg hnon).mono
    fun n ⟨hn_dc, B, hB_cd, hconj⟩ ↦ ?_
  let αₙ : ℝ := GenContFract.gaussMap^[n] (Int.fract α)
  let M : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := TauCeti.SU2.toSO3 ∘ su2Model
  refine ⟨hn_dc, B, M, hB_cd, isSmoothPeriodicSO3_toSO3_su2Model, hconj, ?_⟩
  have hiter : Dynamics.cocycleIterate αₙ M 2 = fun _ ↦ Dynamics.so3RotZ αₙ := funext fun x ↦ by
    dsimp only [M]
    rw [← Dynamics.cocycleIterate_mul_toSO3]
    simpa only [show su2Model = fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y from
      funext su2Model_apply] using erratum_cor1_raw_second_iterate_at_zero_toSO3 αₙ x
  rw [Dynamics.isSmoothAlmostReducible_def, hiter]
  exact Dynamics.isSmoothAlmostReduciblePer_const zero_lt_one (2 * αₙ) (Dynamics.so3RotZ αₙ)

end CorollariesAndErrata

end Papers.arxiv_2602_08514
