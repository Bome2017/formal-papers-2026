module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2601_23244.PdeExistence

/-!
# Global Well-Posedness (Bounded Regime) and Corner Compatibility for Theorem 3

Formalization of the sharp global-versus-local scope resolution of Theorem 3 in Section 3.1
(`Geodesic_Approximation_Final.tex`, lines 436–448):
- Necessity of 0th-order corner compatibility at `t = 0, 1` and concrete counterexample
  (`pdhgPde_corner_compatibility_necessary` and `pdhgPde_corner_incompatibility_counterexample`).
- Global `[0, ∞)` classical existence when `φ` and `∇φ` are bounded and `∇φ` is globally
  Lipschitz (`pdhgPde_exists_global_classical_of_bounded` and
  `pdhgPde_exists_global_classical_of_bounded_witness`).
-/

public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace NNReal RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Necessity of 0th-order corner compatibility -/

private lemma curveVel_congr {γ₁ γ₂ : ℝ → ℝ³}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveVel γ₁ t = curveVel γ₂ t :=
  derivWithin_congr h (h t ht)

private lemma curveAccel_congr {γ₁ γ₂ : ℝ → ℝ³}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel γ₁ t = curveAccel γ₂ t :=
  derivWithin_congr (fun _ hs ↦ curveVel_congr h hs) (curveVel_congr h ht)

private lemma lineInitCurve_C2_vel_acc (p q : ℝ³) :
    ContDiff ℝ 2 (lineInitCurve p q) ∧
      (∀ t, deriv (lineInitCurve p q) t = q - p) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, curveAccel (lineInitCurve p q) t = 0) := by
  have hC2 : ContDiff ℝ 2 (lineInitCurve p q) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hvel : ∀ t, deriv (lineInitCurve p q) t = q - p := fun t ↦ by
    have hd : HasDerivAt (lineInitCurve p q) ((-1 : ℝ) • p + (1 : ℝ) • q) t :=
      (((hasDerivAt_id t).const_sub 1).smul_const p).congr_deriv (by simp) |>.add
        ((hasDerivAt_id t).smul_const q)
    rw [hd.deriv, neg_one_smul, one_smul, sub_eq_add_neg, add_comm]
  refine ⟨hC2, hvel, fun t ht ↦ ?_⟩
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht hC2, funext hvel]
  exact deriv_const t (q - p)

/-- For any `T > 0` and any solution `(lam, γ)` of `IsPdhgPdeSolution φ ε α p q (Set.Icc 0 T)`
with `φ p = 0` and `φ q = 0`, the 0th-order parabolic corner compatibility conditions at `t = 0`
and `t = 1` are mathematically necessary. -/
theorem pdhgPde_corner_compatibility_necessary
    {φ : ℝ³ → ℝ} {ε α T : ℝ} (hT : 0 < T) {p q : ℝ³} (hφp : φ p = 0) (hφq : φ q = 0)
    {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³}
    (hsol : IsPdhgPdeSolution φ ε α p q (Set.Icc 0 T) lam γ) :
    curveAccel (γ 0) 0 = ((1 - α * ε) * lam 0 0) • gradient φ p ∧
      curveAccel (γ 0) 1 = ((1 - α * ε) * lam 0 1) • gradient φ q := by
  obtain ⟨hbc, _, hpde⟩ := isPdhgPdeSolution_iff.mp hsol
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 T) 0 := uniqueDiffOn_Icc hT 0 h0_mem
  have h0_lhs : HasDerivWithinAt (fun s' ↦ γ s' 0) 0 (Set.Icc 0 T) 0 :=
    (hasDerivWithinAt_const 0 (Set.Icc 0 T) p).congr
      (fun _ hs ↦ (hbc _ hs).1) (hbc 0 h0_mem).1
  have h1_lhs : HasDerivWithinAt (fun s' ↦ γ s' 1) 0 (Set.Icc 0 T) 0 :=
    (hasDerivWithinAt_const 0 (Set.Icc 0 T) q).congr
      (fun _ hs ↦ (hbc _ hs).2) (hbc 0 h0_mem).2
  have h0_rhs := (hpde 0 h0_mem 0 ⟨le_rfl, zero_le_one⟩).2
  have h1_rhs := (hpde 0 h0_mem 1 ⟨zero_le_one, le_rfl⟩).2
  rw [(hbc 0 h0_mem).1, hφp, mul_zero, add_zero] at h0_rhs
  rw [(hbc 0 h0_mem).2, hφq, mul_zero, add_zero] at h1_rhs
  have heq0 : curveAccel (γ 0) 0 - ((1 - α * ε) * lam 0 0) • gradient φ p = 0 :=
    (h0_rhs.derivWithin hud).symm.trans (h0_lhs.derivWithin hud)
  have heq1 : curveAccel (γ 0) 1 - ((1 - α * ε) * lam 0 1) • gradient φ q = 0 :=
    (h1_rhs.derivWithin hud).symm.trans (h1_lhs.derivWithin hud)
  exact ⟨sub_eq_zero.mp heq0, sub_eq_zero.mp heq1⟩

/-- Concrete counterexample showing that without 0th-order corner compatibility, local existence
fails: for Section 4.1's `randomQuadInitCurve p q (stdBasisVec 2) 1` with `lam₀ = zeroDualInit`
on the horizontal plane `φ(x) = ⟪stdBasisVec 2, x⟫_ℝ`, all smoothness/Lipschitz/endpoint
hypotheses hold, yet no `IsPdhgPdeSolution` exists on `Set.Icc 0 T` for any `T > 0`. -/
theorem pdhgPde_corner_incompatibility_counterexample :
    let φ : ℝ³ → ℝ := fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ
    let p : ℝ³ := stdBasisVec 0
    let q : ℝ³ := stdBasisVec 1
    let γ₀ : ℝ → ℝ³ := randomQuadInitCurve p q (stdBasisVec 2) 1
    Differentiable ℝ φ ∧ LipschitzWith 0 (gradient φ) ∧ φ p = 0 ∧ φ q = 0 ∧
      LipschitzOnWith 0 zeroDualInit (Set.Icc 0 1) ∧
      ContDiffOn ℝ 2 γ₀ (Set.Icc 0 1) ∧ γ₀ 0 = p ∧ γ₀ 1 = q ∧
      ∀ T > 0, ¬ ∃ (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³),
        IsPdhgPdeSolution φ 1 (3 / 4) p q (Set.Icc 0 T) lam γ ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, lam 0 t = zeroDualInit t ∧ γ 0 t = γ₀ t) := by
  intro φ p q γ₀
  have hφ_grad : ∀ x : ℝ³, HasGradientAt φ (stdBasisVec 2) x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.mpr
      ((innerSL ℝ (stdBasisVec 2 : ℝ³)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp))
  have hgrad : gradient φ = fun _ ↦ stdBasisVec 2 := funext fun x ↦ (hφ_grad x).gradient
  have hφp : φ p = 0 := by simp [φ, p]
  have hφq : φ q = 0 := by simp [φ, q]
  have hγ₀_C2 : ContDiff ℝ 2 γ₀ :=
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_id).smul
        contDiff_const)).add (contDiff_id.smul contDiff_const)
  have hγ₀_acc0 : curveAccel γ₀ 0 = (-2 : ℝ) • stdBasisVec 2 := by
    rw [curveAccel_eq_deriv_deriv_of_contDiff ⟨le_rfl, zero_le_one⟩ hγ₀_C2]
    have hd1 : ∀ t : ℝ, HasDerivAt γ₀ ((q - p) + (1 - 2 * t) • stdBasisVec 2) t := fun t ↦ by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const p
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 * (1 - s) * s) • (stdBasisVec 2 : ℝ³))
          ((1 - 2 * t) • stdBasisVec 2) t := by
        have hp := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul (hasDerivAt_id' t)
        have hpe : (0 - 1) * t + (1 - t) * 1 = 1 - 2 * t := by ring
        simpa [one_mul] using (hp.congr_deriv hpe).smul_const (stdBasisVec 2 : ℝ³)
      have h3 := (hasDerivAt_id' t).smul_const q
      refine ((h1.add h2).add h3).congr_deriv ?_
      simp only [one_smul, sub_eq_add_neg]
      module
    rw [show deriv γ₀ = fun t ↦ (q - p) + (1 - 2 * t) • stdBasisVec 2 from
      funext fun t ↦ (hd1 t).deriv]
    have hd2 : HasDerivAt (fun t : ℝ ↦ (q - p) + (1 - 2 * t) • (stdBasisVec 2 : ℝ³))
        ((-2 : ℝ) • stdBasisVec 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2 : ℝ) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' 0).const_mul 2)).congr_deriv
          (by norm_num)
      exact (hlin.smul_const (stdBasisVec 2 : ℝ³)).const_add (q - p)
    exact hd2.deriv
  refine ⟨fun x ↦ (hφ_grad x).differentiableAt, by rw [hgrad]; exact LipschitzWith.const _,
    hφp, hφq, (LipschitzWith.const 0).lipschitzOnWith, hγ₀_C2.contDiffOn,
    randomQuadInitCurve_zero _ _ _ _, randomQuadInitCurve_one _ _ _ _, ?_⟩
  rintro T hT ⟨lam, γ, hsol, hinit⟩
  obtain ⟨hcompat0, _⟩ := pdhgPde_corner_compatibility_necessary hT hφp hφq hsol
  have hacc_eq : curveAccel (γ 0) 0 = curveAccel γ₀ 0 :=
    curveAccel_congr (fun t ht ↦ (hinit t ht).2) ⟨le_rfl, zero_le_one⟩
  have hlam0 : lam 0 0 = 0 := (hinit 0 ⟨le_rfl, zero_le_one⟩).1
  rw [hacc_eq, hγ₀_acc0, hlam0, mul_zero, zero_smul] at hcompat0
  have hnorm : ‖(-2 : ℝ) • (stdBasisVec 2 : ℝ³)‖ = 0 := by rw [hcompat0, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one] at hnorm
  norm_num at hnorm

/-! ### 2. Global `[0, ∞)` classical existence for bounded `(φ, ∇φ)` -/

private lemma one_div_mul_ge_const_div {A D X k1 : ℝ} (hA : 0 < A) (hD : 0 < D) (hk : 1 ≤ k1)
    (hX : 0 < X) (hXD : X ≤ D * k1) :
    (1 / (A * D)) / k1 ≤ 1 / (A * X) := by
  have hk_pos : 0 < k1 := lt_of_lt_of_le zero_lt_one hk
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

private lemma globalStepT_lower_bound {ε α K_val M₀ B_φ B_g gp gq : ℝ}
    (hK : 0 ≤ K_val) (hM₀ : 0 ≤ M₀) (hBφ : 0 ≤ B_φ) (hBg : 0 ≤ B_g)
    (hgp : 0 ≤ gp) (hgq : 0 ≤ gq) :
    ∃ c > 0, ∀ k : ℕ,
      let M_k := M₀ + (k : ℝ) / 2
      let R₁ := 2 * M_k + 1 / 2
      let C_c := |1 - α * ε| * R₁ + |α| * B_φ
      let M_F := C_c * B_g +
        (|1 - α * ε| * Real.exp |ε| * (M_k * gp + M_k * gq)) * (1 + |ε|)
      let L_F := (|1 - α * ε| + |α| * B_g) * B_g + C_c * K_val
      let T_k := min 1 (min (1 / (2 * (|ε| + 1))) (min (1 / (16 * (|ε| * M_k + 1)))
        (min (1 / (4 * (Real.exp |ε| * B_φ + 1))) (min (1 / (2 * (M_F + 1)))
          (min (1 / (2 * (Real.exp |ε| * B_g + 1))) (1 / (2 * (L_F + 1))))))))
      c / ((k : ℝ) + 1) ≤ T_k := by
  let C_c0 : ℝ := |1 - α * ε| * (2 * M₀ + 1) + |α| * B_φ
  let D_lam : ℝ := |ε| * (M₀ + 1) + 1
  let D_MF : ℝ := C_c0 * B_g +
    (|1 - α * ε| * Real.exp |ε| * ((M₀ + 1) * gp + (M₀ + 1) * gq)) * (1 + |ε|) + 1
  let D_LF : ℝ := (|1 - α * ε| + |α| * B_g) * B_g + C_c0 * K_val + 1
  let c : ℝ := min 1 (min (1 / (2 * (|ε| + 1))) (min (1 / (16 * D_lam))
    (min (1 / (4 * (Real.exp |ε| * B_φ + 1))) (min (1 / (2 * D_MF))
      (min (1 / (2 * (Real.exp |ε| * B_g + 1))) (1 / (2 * D_LF)))))))
  have hc_pos : 0 < c := by dsimp only [c, D_lam, D_MF, D_LF, C_c0]; positivity
  refine ⟨c, hc_pos, fun k ↦ ?_⟩
  intro M_k R₁ C_c M_F L_F T_k
  let k1 : ℝ := (k : ℝ) + 1
  have hk1_ge : 1 ≤ k1 := by dsimp only [k1]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1_pos : 0 < k1 := lt_of_lt_of_le zero_lt_one hk1_ge
  have hMk_nn : 0 ≤ M_k := by dsimp only [M_k]; positivity
  have hCc_nn : 0 ≤ C_c := by dsimp only [C_c, R₁]; positivity
  have hMk_le : M_k ≤ (M₀ + 1) * k1 := by
    dsimp only [M_k, k1]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hR₁_le : R₁ ≤ (2 * M₀ + 1) * k1 := by
    dsimp only [R₁, M_k, k1]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hCc_le : C_c ≤ C_c0 * k1 := by
    dsimp only [C_c, C_c0]
    have h1 := mul_le_mul_of_nonneg_left hR₁_le (abs_nonneg (1 - α * ε))
    have h2 : |α| * B_φ ≤ (|α| * B_φ) * k1 := le_mul_of_one_le_right (by positivity) hk1_ge
    linarith
  have h1 : c / k1 ≤ 1 :=
    (div_le_div_of_nonneg_right (min_le_left _ _) hk1_pos.le).trans
      (div_le_one_of_le₀ hk1_ge hk1_pos.le)
  have h2 : c / k1 ≤ 1 / (2 * (|ε| + 1)) :=
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hk1_pos.le).trans
      (div_le_self (by positivity) hk1_ge)
  have h3 : c / k1 ≤ 1 / (16 * (|ε| * M_k + 1)) := by
    have hc3 : c ≤ 1 / (16 * D_lam) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hX : |ε| * M_k + 1 ≤ D_lam * k1 := by
      dsimp only [D_lam]; have ha := mul_le_mul_of_nonneg_left hMk_le (abs_nonneg ε); nlinarith
    exact (div_le_div_of_nonneg_right hc3 hk1_pos.le).trans
      (one_div_mul_ge_const_div (by norm_num) (by dsimp only [D_lam]; positivity)
        hk1_ge (by positivity) hX)
  have h4 : c / k1 ≤ 1 / (4 * (Real.exp |ε| * B_φ + 1)) :=
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))) hk1_pos.le).trans
      (div_le_self (by positivity) hk1_ge)
  have h5 : c / k1 ≤ 1 / (2 * (M_F + 1)) := by
    have hc5 : c ≤ 1 / (2 * D_MF) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hX : M_F + 1 ≤ D_MF * k1 := by
      dsimp only [M_F, D_MF]
      have ha : C_c * B_g ≤ (C_c0 * B_g) * k1 :=
        (mul_le_mul_of_nonneg_right hCc_le hBg).trans_eq (by ring)
      have hm1 := mul_le_mul_of_nonneg_right hMk_le hgp
      have hm2 := mul_le_mul_of_nonneg_right hMk_le hgq
      have hc := mul_le_mul_of_nonneg_left (by linarith :
        M_k * gp + M_k * gq ≤ ((M₀ + 1) * gp + (M₀ + 1) * gq) * k1)
        (by positivity : 0 ≤ |1 - α * ε| * Real.exp |ε|)
      have hd := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 + |ε|)
      nlinarith
    exact (div_le_div_of_nonneg_right hc5 hk1_pos.le).trans
      (one_div_mul_ge_const_div (by norm_num) (by dsimp only [D_MF, C_c0]; positivity)
        hk1_ge (by positivity) hX)
  have h6 : c / k1 ≤ 1 / (2 * (Real.exp |ε| * B_g + 1)) :=
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))))) hk1_pos.le).trans (div_le_self (by positivity) hk1_ge)
  have h7 : c / k1 ≤ 1 / (2 * (L_F + 1)) := by
    have hc7 : c ≤ 1 / (2 * D_LF) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hX : L_F + 1 ≤ D_LF * k1 := by
      dsimp only [L_F, D_LF]
      have ha : (|1 - α * ε| + |α| * B_g) * B_g ≤ ((|1 - α * ε| + |α| * B_g) * B_g) * k1 :=
        le_mul_of_one_le_right (by positivity) hk1_ge
      have hb : C_c * K_val ≤ (C_c0 * K_val) * k1 :=
        (mul_le_mul_of_nonneg_right hCc_le hK).trans_eq (by ring)
      nlinarith
    exact (div_le_div_of_nonneg_right hc7 hk1_pos.le).trans
      (one_div_mul_ge_const_div (by norm_num) (by dsimp only [D_LF, C_c0]; positivity)
        hk1_ge (by positivity) hX)
  exact le_min h1 (le_min h2 (le_min h3 (le_min h4 (le_min h5 (le_min h6 h7)))))

private structure PdhgGlobalState (φ : ℝ³ → ℝ) (ε α : ℝ) (p q : ℝ³) (M₀ : ℝ) (k : ℕ) where
  lam : ℝ → ℝ
  γ : ℝ → ℝ³
  L : NNReal
  hlam_lip : LipschitzOnWith L lam (Set.Icc 0 1)
  hγ_C2 : ContDiffOn ℝ 2 γ (Set.Icc 0 1)
  hγ_0 : γ 0 = p
  hγ_1 : γ 1 = q
  hcompat0 : curveAccel γ 0 = ((1 - α * ε) * lam 0) • gradient φ p
  hcompat1 : curveAccel γ 1 = ((1 - α * ε) * lam 1) • gradient φ q
  hlam_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam t| ≤ M₀ + (k : ℝ) / 2

private structure PdhgGlobalStep (φ : ℝ³ → ℝ) (ε α : ℝ) (p q : ℝ³) (M₀ T_k : ℝ) (k : ℕ)
    (st : PdhgGlobalState φ ε α p q M₀ k) where
  next : PdhgGlobalState φ ε α p q M₀ (k + 1)
  lam_seg : ℝ → ℝ → ℝ
  γ_seg : ℝ → ℝ → ℝ³
  hsol : IsPdhgPdeSolution φ ε α p q (Set.Icc 0 T_k) lam_seg γ_seg
  hinit : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam_seg 0 t = st.lam t ∧ γ_seg 0 t = st.γ t
  hterm_lam : ∀ t ∈ Set.Icc (0 : ℝ) 1, next.lam t = lam_seg T_k t
  hterm_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, next.γ t = γ_seg T_k t

private noncomputable def buildPdhgGlobalStep
    {φ : ℝ³ → ℝ} {K : NNReal} (ε α : ℝ) {p q : ℝ³}
    (hφ : Differentiable ℝ φ) (hgrad_lip : LipschitzWith K (gradient φ))
    {B_φ B_g : ℝ} (hφ_bdd : ∀ x : ℝ³, |φ x| ≤ B_φ)
    (hgrad_bdd : ∀ x : ℝ³, ‖gradient φ x‖ ≤ B_g)
    (hφp : φ p = 0) (hφq : φ q = 0)
    (hBg_nn : 0 ≤ B_g) (hBφ_nn : 0 ≤ B_φ)
    (hφ_lip : LipschitzOnWith B_g.toNNReal φ Set.univ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (k : ℕ) (st : PdhgGlobalState φ ε α p q M₀ k) :
    let M_k : ℝ := M₀ + (k : ℝ) / 2
    let R₁ : ℝ := 2 * M_k + 1 / 2
    let C_c : ℝ := |1 - α * ε| * R₁ + |α| * B_φ
    let M_F : ℝ := C_c * B_g +
      (|1 - α * ε| * Real.exp |ε| * (M_k * ‖gradient φ p‖ + M_k * ‖gradient φ q‖)) * (1 + |ε|)
    let L_F : ℝ := (|1 - α * ε| + |α| * B_g) * B_g + C_c * (K : ℝ)
    let T_k : ℝ := min 1 (min (1 / (2 * (|ε| + 1))) (min (1 / (16 * (|ε| * M_k + 1)))
      (min (1 / (4 * (Real.exp |ε| * B_φ + 1))) (min (1 / (2 * (M_F + 1)))
        (min (1 / (2 * (Real.exp |ε| * B_g + 1))) (1 / (2 * (L_F + 1))))))))
    PdhgGlobalStep φ ε α p q M₀ T_k k st := by
  intro M_k R₁ C_c M_F L_F T_k
  have hMk_nn : 0 ≤ M_k := by dsimp only [M_k]; positivity
  let w₀ : ℝ → ℝ³ := fun t ↦ st.γ t - lineInitCurve p q t -
    ((-(1 / 6 : ℝ) * t * (1 - t) * (2 - t)) • (((1 - α * ε) * st.lam 0) • gradient φ p) +
      (-(1 / 6 : ℝ) * t * (1 - t) * (1 + t)) • (((1 - α * ε) * st.lam 1) • gradient φ q))
  have hw₀_cont : ContinuousOn w₀ (Set.Icc 0 1) := by
    have hℓ_cont : ContinuousOn (lineInitCurve p q) (Set.Icc 0 1) :=
      (lineInitCurve_C2_vel_acc p q).1.continuous.continuousOn
    have h1 : ContinuousOn (fun t : ℝ ↦ -(1 / 6 : ℝ) * t * (1 - t) * (2 - t)) (Set.Icc 0 1) := by
      fun_prop
    have h2 : ContinuousOn (fun t : ℝ ↦ -(1 / 6 : ℝ) * t * (1 - t) * (1 + t)) (Set.Icc 0 1) := by
      fun_prop
    exact (st.hγ_C2.continuousOn.sub hℓ_cont).sub
      ((h1.smul continuousOn_const).add (h2.smul continuousOn_const))
  let M_w₀ : ℝ := Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hw₀_cont)
  have hw₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w₀ t‖ ≤ M_w₀ :=
    Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn hw₀_cont)
  have hstep := pdhgPde_local_step_on_set ε α Set.univ hφ hgrad_lip hφp hφq
    st.hlam_lip st.hγ_C2 st.hγ_0 st.hγ_1 st.hcompat0 st.hcompat1 hMk_nn st.hlam_bdd hw₀_bdd
    hBg_nn hBφ_nn (fun _ _ _ ↦ Set.mem_univ _) (fun z _ ↦ hgrad_bdd z) hφ_lip
    (fun z _ ↦ hφ_bdd z)
  let lam_seg : ℝ → ℝ → ℝ := Classical.choose hstep.2.2
  have hlam_spec := Classical.choose_spec hstep.2.2
  let γ_seg : ℝ → ℝ → ℝ³ := Classical.choose hlam_spec
  have hγ_spec := Classical.choose_spec hlam_spec
  let L_next : NNReal := Classical.choose hγ_spec.2.2.2.1
  have hL_next : LipschitzOnWith L_next (lam_seg T_k) (Set.Icc 0 1) :=
    Classical.choose_spec hγ_spec.2.2.2.1
  refine
    { next :=
        { lam := lam_seg T_k
          γ := γ_seg T_k
          L := L_next
          hlam_lip := hL_next
          hγ_C2 := hγ_spec.2.2.2.2.1
          hγ_0 := hγ_spec.2.2.2.2.2.1
          hγ_1 := hγ_spec.2.2.2.2.2.2.1
          hcompat0 := hγ_spec.2.2.2.2.2.2.2.1
          hcompat1 := hγ_spec.2.2.2.2.2.2.2.2
          hlam_bdd := fun t ht ↦ by
            have h := hγ_spec.2.2.1 t ht
            have heq : M₀ + ((k + 1 : ℕ) : ℝ) / 2 = M_k + 1 / 2 := by
              dsimp only [M_k]; push_cast; ring
            linarith }
      lam_seg := lam_seg
      γ_seg := γ_seg
      hsol := hγ_spec.1
      hinit := hγ_spec.2.1
      hterm_lam := fun _ _ ↦ rfl
      hterm_γ := fun _ _ ↦ rfl }

private noncomputable def pdhgGlobalStepSeq
    {φ : ℝ³ → ℝ} {K : NNReal} (ε α : ℝ) {p q : ℝ³}
    (hφ : Differentiable ℝ φ) (hgrad_lip : LipschitzWith K (gradient φ))
    {B_φ B_g : ℝ} (hφ_bdd : ∀ x : ℝ³, |φ x| ≤ B_φ)
    (hgrad_bdd : ∀ x : ℝ³, ‖gradient φ x‖ ≤ B_g)
    (hφp : φ p = 0) (hφq : φ q = 0)
    (hBg_nn : 0 ≤ B_g) (hBφ_nn : 0 ≤ B_φ)
    (hφ_lip : LipschitzOnWith B_g.toNNReal φ Set.univ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (st₀ : PdhgGlobalState φ ε α p q M₀ 0) :
    ∀ k : ℕ, PdhgGlobalState φ ε α p q M₀ k
  | 0 => st₀
  | k + 1 => (buildPdhgGlobalStep ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
      hBg_nn hBφ_nn hφ_lip hM₀ k
      (pdhgGlobalStepSeq ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
        hBg_nn hBφ_nn hφ_lip hM₀ st₀ k)).next

private lemma pdhgGlobalStepSeq_succ
    {φ : ℝ³ → ℝ} {K : NNReal} (ε α : ℝ) {p q : ℝ³}
    (hφ : Differentiable ℝ φ) (hgrad_lip : LipschitzWith K (gradient φ))
    {B_φ B_g : ℝ} (hφ_bdd : ∀ x : ℝ³, |φ x| ≤ B_φ)
    (hgrad_bdd : ∀ x : ℝ³, ‖gradient φ x‖ ≤ B_g)
    (hφp : φ p = 0) (hφq : φ q = 0)
    (hBg_nn : 0 ≤ B_g) (hBφ_nn : 0 ≤ B_φ)
    (hφ_lip : LipschitzOnWith B_g.toNNReal φ Set.univ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (st₀ : PdhgGlobalState φ ε α p q M₀ 0) (k : ℕ) :
    pdhgGlobalStepSeq ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
      hBg_nn hBφ_nn hφ_lip hM₀ st₀ (k + 1) =
    (buildPdhgGlobalStep ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
      hBg_nn hBφ_nn hφ_lip hM₀ k
      (pdhgGlobalStepSeq ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
        hBg_nn hBφ_nn hφ_lip hM₀ st₀ k)).next := rfl

private lemma tendsto_sum_range_one_div_atTop :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹) atTop atTop := by
  have hpow : ∀ n : ℕ, (n : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ n), ((i : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.range (2 ^ (n + 1)) =
          Finset.range (2 ^ n) ∪ (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ) := by
        rw [Finset.range_eq_Ico (2 ^ (n + 1)), Finset.range_eq_Ico (2 ^ n),
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))]
      have hdisj :
          Disjoint (Finset.range (2 ^ n)) (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      have hblock : (1 / 2 : ℝ) ≤
          ∑ i ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ), ((i : ℝ) + 1)⁻¹ := by
        have hterm : ∀ i ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ),
            (1 / ((2 ^ (n + 1) : ℕ) : ℝ)) ≤ ((i : ℝ) + 1)⁻¹ := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          have h1 : ((i : ℝ) + 1) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hi.2
          have hpos : (0 : ℝ) < (i : ℝ) + 1 :=
            add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one
          rw [one_div]
          exact inv_anti₀ hpos h1
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
        have hcard : ((2 ^ (n + 1) - 2 ^ n : ℕ) : ℝ) * (1 / ((2 ^ (n + 1) : ℕ) : ℝ)) = 1 / 2 := by
          have hsub : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by rw [pow_succ]; omega
          rw [hsub]; push_cast; rw [pow_succ]; field_simp
        rw [hcard] at hsum
        exact hsum
      rw [hsplit, Finset.sum_union hdisj]
      have hcast : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
      linarith
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt B
  refine ⟨2 ^ (2 * m), fun k hk ↦ ?_⟩
  have hle : ∑ i ∈ Finset.range (2 ^ (2 * m)), ((i : ℝ) + 1)⁻¹ ≤
      ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ by positivity
  have hm_eq : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hp := hpow (2 * m)
  rw [hm_eq] at hp
  linarith [hm]

/-- Global `[0, ∞)` classical existence for the high-resolution PDHG PDE system (repaired
scope of Theorem 3): if `∇φ` is globally Lipschitz and both `φ` and `∇φ` are globally bounded on
`ℝ³`, then for any initial data `(lam₀, γ₀)` satisfying the 0th-order parabolic corner
compatibility conditions at `t = 0, 1`, there exists a global classical solution `(lam, γ)` on
`Set.Ici 0` attaining `(lam₀, γ₀)` at `s = 0`. -/
theorem pdhgPde_exists_global_classical_of_bounded
    {φ : ℝ³ → ℝ} {K : NNReal} (ε α : ℝ) {p q : ℝ³}
    (hφ : Differentiable ℝ φ) (hgrad_lip : LipschitzWith K (gradient φ))
    {B_φ B_g : ℝ} (hφ_bdd : ∀ x : ℝ³, |φ x| ≤ B_φ)
    (hgrad_bdd : ∀ x : ℝ³, ‖gradient φ x‖ ≤ B_g)
    (hφp : φ p = 0) (hφq : φ q = 0)
    {lam₀ : ℝ → ℝ} {L₀ : NNReal} (hlam₀_lip : LipschitzOnWith L₀ lam₀ (Set.Icc 0 1))
    {γ₀ : ℝ → ℝ³} (hγ₀_C2 : ContDiffOn ℝ 2 γ₀ (Set.Icc 0 1))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hcompat0 : curveAccel γ₀ 0 = ((1 - α * ε) * lam₀ 0) • gradient φ p)
    (hcompat1 : curveAccel γ₀ 1 = ((1 - α * ε) * lam₀ 1) • gradient φ q) :
    ∃ (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³),
      IsPdhgPdeSolution φ ε α p q (Set.Ici 0) lam γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, lam 0 t = lam₀ t ∧ γ 0 t = γ₀ t) := by
  classical
  have hBg_nn : 0 ≤ B_g := (norm_nonneg (gradient φ p)).trans (hgrad_bdd p)
  have hBφ_nn : 0 ≤ B_φ := (abs_nonneg (φ p)).trans (hφ_bdd p)
  have hφ_lip : LipschitzOnWith B_g.toNNReal φ Set.univ := by
    refine convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z _ ↦ (hφ z).hasGradientAt.hasFDerivAt.hasFDerivWithinAt) fun z _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact (hgrad_bdd z).trans (Real.le_coe_toNNReal B_g)
  let M₀ : ℝ := |lam₀ 0| + (L₀ : ℝ)
  have hM₀_nn : 0 ≤ M₀ := add_nonneg (abs_nonneg _) L₀.coe_nonneg
  have hlam₀_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lam₀ t| ≤ M₀ + ((0 : ℕ) : ℝ) / 2 := fun t ht ↦ by
    have h := hlam₀_lip.norm_sub_le ht ⟨le_rfl, zero_le_one⟩
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    have htri : |lam₀ t| ≤ |lam₀ 0| + |lam₀ t - lam₀ 0| := by
      simpa only [Real.norm_eq_abs] using norm_le_insert' (lam₀ t) (lam₀ 0)
    have hm := mul_le_of_le_one_right L₀.coe_nonneg ht.2
    dsimp only [M₀]
    linarith
  let st₀ : PdhgGlobalState φ ε α p q M₀ 0 :=
    { lam := lam₀
      γ := γ₀
      L := L₀
      hlam_lip := hlam₀_lip
      hγ_C2 := hγ₀_C2
      hγ_0 := hγ₀_0
      hγ_1 := hγ₀_1
      hcompat0 := hcompat0
      hcompat1 := hcompat1
      hlam_bdd := hlam₀_bdd }
  let T_fn : ℕ → ℝ := fun k ↦
    let M_k := M₀ + (k : ℝ) / 2
    let R₁ := 2 * M_k + 1 / 2
    let C_c := |1 - α * ε| * R₁ + |α| * B_φ
    let M_F := C_c * B_g +
      (|1 - α * ε| * Real.exp |ε| * (M_k * ‖gradient φ p‖ + M_k * ‖gradient φ q‖)) * (1 + |ε|)
    let L_F := (|1 - α * ε| + |α| * B_g) * B_g + C_c * (K : ℝ)
    min 1 (min (1 / (2 * (|ε| + 1))) (min (1 / (16 * (|ε| * M_k + 1)))
      (min (1 / (4 * (Real.exp |ε| * B_φ + 1))) (min (1 / (2 * (M_F + 1)))
        (min (1 / (2 * (Real.exp |ε| * B_g + 1))) (1 / (2 * (L_F + 1))))))))
  let stepRec := pdhgGlobalStepSeq ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
    hBg_nn hBφ_nn hφ_lip hM₀_nn st₀
  let stepAt : ∀ k : ℕ, PdhgGlobalStep φ ε α p q M₀ (T_fn k) k (stepRec k) := fun k ↦
    buildPdhgGlobalStep ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
      hBg_nn hBφ_nn hφ_lip hM₀_nn k (stepRec k)
  obtain ⟨c, hc_pos, hc_lb⟩ := globalStepT_lower_bound (ε := ε) (α := α)
    K.coe_nonneg hM₀_nn hBφ_nn hBg_nn (norm_nonneg (gradient φ p)) (norm_nonneg (gradient φ q))
  have hT_pos : ∀ k : ℕ, 0 < T_fn k := fun k ↦ by
    have hk := hc_lb k
    have hpos : 0 < c / ((k : ℝ) + 1) := div_pos hc_pos (by positivity)
    exact lt_of_lt_of_le hpos hk
  let s : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, T_fn i
  have hs0 : s 0 = 0 := by simp [s]
  have hs_succ : ∀ k : ℕ, s (k + 1) = s k + T_fn k := fun k ↦ Finset.sum_range_succ T_fn k
  have hs_mono : StrictMono s :=
    strictMono_nat_of_lt_succ fun k ↦ by rw [hs_succ]; linarith [hT_pos k]
  have hs_nn : ∀ k : ℕ, 0 ≤ s k := fun k ↦
    hs0 ▸ hs_mono.monotone (Nat.zero_le k)
  have hs_tend : Tendsto s atTop atTop := by
    have hharm : Tendsto (fun k : ℕ ↦ c * ∑ i ∈ Finset.range k, (1 / ((i : ℝ) + 1)))
        atTop atTop := by
      simpa [one_div] using tendsto_sum_range_one_div_atTop.const_mul_atTop hc_pos
    refine tendsto_atTop_mono (fun k ↦ ?_) hharm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_one_div]
    exact hc_lb i
  let idx : ℝ → ℕ := fun u ↦ if h : ∃ k : ℕ, u < s (k + 1) then Nat.find h else 0
  have h_exists_gt : ∀ u : ℝ, ∃ k : ℕ, u < s (k + 1) := fun u ↦ by
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp hs_tend (u + 1)).exists_forall_of_atTop
    exact ⟨k, by linarith [hk k le_rfl, hT_pos k, hs_succ k]⟩
  have hidx_spec : ∀ u ≥ 0, s (idx u) ≤ u ∧ u < s (idx u + 1) := fun u hu ↦ by
    have hex := h_exists_gt u
    have hidx_eq : idx u = Nat.find hex := dite_eq_left hex
    rw [hidx_eq]
    refine ⟨?_, Nat.find_spec hex⟩
    cases hk : Nat.find hex with
    | zero => simpa [hs0] using hu
    | succ m =>
      have hnot := Nat.find_min hex (m := m) (by omega)
      exact not_lt.mp hnot
  have hidx_eq_of_Ico : ∀ {k : ℕ} {u : ℝ}, s k ≤ u → u < s (k + 1) → idx u = k := by
    intro k u hsu1 hsu2
    have hu_nn : 0 ≤ u := (hs_nn k).trans hsu1
    obtain ⟨h1, h2⟩ := hidx_spec u hu_nn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : s (idx u + 1) ≤ s k := hs_mono.monotone (Nat.succ_le_of_lt hlt)
      linarith
    · have hle : s (k + 1) ≤ s (idx u) := hs_mono.monotone (Nat.succ_le_of_lt hgt)
      linarith
  let lam : ℝ → ℝ → ℝ := fun u t ↦
    if 0 ≤ u then (stepAt (idx u)).lam_seg (u - s (idx u)) t else lam₀ t
  let γ : ℝ → ℝ → ℝ³ := fun u t ↦
    if 0 ≤ u then (stepAt (idx u)).γ_seg (u - s (idx u)) t else γ₀ t
  have h_agree_seg : ∀ (k : ℕ), ∀ u ∈ Set.Icc (s k) (s (k + 1)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      lam u t = (stepAt k).lam_seg (u - s k) t ∧ γ u t = (stepAt k).γ_seg (u - s k) t := by
    intro k u hu t ht
    have hu_nn : 0 ≤ u := (hs_nn k).trans hu.1
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · have hlt2 : s (k + 1) < s (k + 1 + 1) := hs_mono (Nat.lt_succ_self _)
      have hidx_eq : idx (s (k + 1)) = k + 1 := hidx_eq_of_Ico le_rfl hlt2
      have hlam_init := ((stepAt (k + 1)).hinit t ht).1
      have hγ_init := ((stepAt (k + 1)).hinit t ht).2
      have hstep_succ : stepRec (k + 1) = (stepAt k).next :=
        pdhgGlobalStepSeq_succ ε α hφ hgrad_lip hφ_bdd hgrad_bdd hφp hφq
          hBg_nn hBφ_nn hφ_lip hM₀_nn st₀ k
      have hlam_term : (stepRec (k + 1)).lam t = (stepAt k).lam_seg (T_fn k) t := by
        rw [hstep_succ]; exact (stepAt k).hterm_lam t ht
      have hγ_term : (stepRec (k + 1)).γ t = (stepAt k).γ_seg (T_fn k) t := by
        rw [hstep_succ]; exact (stepAt k).hterm_γ t ht
      have hsub_eq : s (k + 1) - s k = T_fn k := by rw [hs_succ]; ring
      dsimp only [lam, γ]
      rw [ite_eq_left hu_nn, ite_eq_left hu_nn,
        hidx_eq, sub_self, hlam_init, hγ_init, hlam_term, hγ_term, hsub_eq]
      exact ⟨rfl, rfl⟩
    · have hidx_eq : idx u = k := hidx_eq_of_Ico hu.1 hlt
      dsimp only [lam, γ]
      rw [ite_eq_left hu_nn, ite_eq_left hu_nn, hidx_eq]
      exact ⟨rfl, rfl⟩
  have hsol_seg : ∀ k : ℕ, IsPdhgPdeSolution φ ε α p q (Set.Icc (s k) (s (k + 1))) lam γ := by
    intro k
    obtain ⟨hbc_k, hreg_k, hpde_k⟩ := isPdhgPdeSolution_iff.mp (stepAt k).hsol
    have h_shift_mem : ∀ {u : ℝ}, u ∈ Set.Icc (s k) (s (k + 1)) →
        u - s k ∈ Set.Icc 0 (T_fn k) := fun {u} hu ↦
      ⟨sub_nonneg.mpr hu.1, by rw [hs_succ] at hu; linarith [hu.2]⟩
    refine isPdhgPdeSolution_iff.mpr ⟨?_, ?_, ?_⟩
    · intro u hu
      have h0 := (h_agree_seg k u hu 0 ⟨le_rfl, zero_le_one⟩).2
      have h1 := (h_agree_seg k u hu 1 ⟨zero_le_one, le_rfl⟩).2
      rw [h0, h1]
      exact hbc_k (u - s k) (h_shift_mem hu)
    · intro u hu
      have hreg := hreg_k (u - s k) (h_shift_mem hu)
      refine ⟨?_, ?_⟩
      · exact hreg.1.congr fun t ht ↦ (h_agree_seg k u hu t ht).1
      · exact hreg.2.congr (fun t ht ↦ (h_agree_seg k u hu t ht).2)
    · intro u hu t ht
      have hsub := hpde_k (u - s k) (h_shift_mem hu) t ht
      have hmap : MapsTo (fun u' : ℝ ↦ u' - s k) (Set.Icc (s k) (s (k + 1))) (Set.Icc 0 (T_fn k)) :=
        fun u' hu' ↦ h_shift_mem hu'
      have hlin : HasDerivWithinAt (fun u' : ℝ ↦ u' - s k) 1 (Set.Icc (s k) (s (k + 1))) u :=
        ((hasDerivAt_id' u).sub_const (s k)).hasDerivWithinAt
      have hlam_d := (hsub.1.comp u hlin hmap).congr_deriv (mul_one _)
      have hgam_d := (hsub.2.scomp u hlin hmap).congr_deriv (one_smul _ _)
      refine ⟨?_, ?_⟩
      · have heq_t := h_agree_seg k u hu t ht
        rw [← heq_t.1, ← heq_t.2] at hlam_d
        exact hlam_d.congr (fun u' hu' ↦ (h_agree_seg k u' hu' t ht).1)
          (h_agree_seg k u hu t ht).1
      · have hacc_eq : curveAccel ((stepAt k).γ_seg (u - s k)) t = curveAccel (γ u) t :=
          curveAccel_congr (fun x hx ↦ ((h_agree_seg k u hu x hx).2).symm) ht
        have heq_t := (h_agree_seg k u hu t ht)
        rw [hacc_eq, ← heq_t.1, ← heq_t.2] at hgam_d
        exact hgam_d.congr (fun u' hu' ↦ (h_agree_seg k u' hu' t ht).2)
          (h_agree_seg k u hu t ht).2
  have hsol_Icc : ∀ N : ℕ, IsPdhgPdeSolution φ ε α p q (Set.Icc 0 (s N)) lam γ := by
    intro N
    induction N with
    | zero =>
      have hsub : Set.Icc 0 (s 0) ⊆ Set.Icc (s 0) (s 1) := fun u hu ↦
        ⟨hs0 ▸ hu.1, hu.2.trans (by rw [hs_succ, hs0, zero_add]; exact (hT_pos 0).le)⟩
      obtain ⟨hbc0, hreg0, hpde0⟩ := isPdhgPdeSolution_iff.mp (hsol_seg 0)
      exact isPdhgPdeSolution_iff.mpr ⟨fun u hu ↦ hbc0 u (hsub hu),
        fun u hu ↦ hreg0 u (hsub hu),
        fun u hu t ht ↦ ⟨(hpde0 u (hsub hu) t ht).1.mono hsub,
          (hpde0 u (hsub hu) t ht).2.mono hsub⟩⟩
    | succ N ih =>
      have h_union : Set.Icc 0 (s (N + 1)) = Set.Icc 0 (s N) ∪ Set.Icc (s N) (s (N + 1)) :=
        (Set.Icc_union_Icc_eq_Icc (hs_nn N) (by rw [hs_succ]; linarith [hT_pos N])).symm
      obtain ⟨hbc1, hreg1, hpde1⟩ := isPdhgPdeSolution_iff.mp ih
      obtain ⟨hbc2, hreg2, hpde2⟩ := isPdhgPdeSolution_iff.mp (hsol_seg N)
      refine isPdhgPdeSolution_iff.mpr ⟨?_, ?_, ?_⟩
      · intro u hu
        rw [h_union] at hu
        exact hu.elim (hbc1 u) (hbc2 u)
      · intro u hu
        rw [h_union] at hu
        exact hu.elim (hreg1 u) (hreg2 u)
      · intro u hu t ht
        rcases lt_trichotomy u (s N) with hlt | rfl | hgt
        · have h_nhds : 𝓝[Set.Icc 0 (s (N + 1))] u ≤ 𝓝[Set.Icc 0 (s N)] u :=
            nhdsWithin_le_of_mem (mem_nhdsWithin.mpr ⟨Set.Iio (s N), isOpen_Iio, hlt,
              fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩)
          have hd := hpde1 u ⟨hu.1, hlt.le⟩ t ht
          exact ⟨HasDerivAtFilter.mono hd.1 (Filter.prod_mono h_nhds le_rfl),
            HasDerivAtFilter.mono hd.2 (Filter.prod_mono h_nhds le_rfl)⟩
        · have h_left := hpde1 (s N) ⟨hs_nn N, le_rfl⟩ t ht
          have h_right := hpde2 (s N) ⟨le_rfl, by rw [hs_succ]; linarith [hT_pos N]⟩ t ht
          rw [h_union]
          exact ⟨h_left.1.union h_right.1, h_left.2.union h_right.2⟩
        · have h_nhds : 𝓝[Set.Icc 0 (s (N + 1))] u ≤ 𝓝[Set.Icc (s N) (s (N + 1))] u :=
            nhdsWithin_le_of_mem (mem_nhdsWithin.mpr ⟨Set.Ioi (s N), isOpen_Ioi, hgt,
              fun x hx ↦ ⟨hx.1.le, hx.2.2⟩⟩)
          have hd := hpde2 u ⟨hgt.le, hu.2⟩ t ht
          exact ⟨HasDerivAtFilter.mono hd.1 (Filter.prod_mono h_nhds le_rfl),
            HasDerivAtFilter.mono hd.2 (Filter.prod_mono h_nhds le_rfl)⟩
  refine ⟨lam, γ, ?_, ?_⟩
  · have hbc_all := fun N ↦ (isPdhgPdeSolution_iff.mp (hsol_Icc N)).1
    have hreg_all := fun N ↦ (isPdhgPdeSolution_iff.mp (hsol_Icc N)).2.1
    have hpde_all := fun N ↦ (isPdhgPdeSolution_iff.mp (hsol_Icc N)).2.2
    refine isPdhgPdeSolution_iff.mpr ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hs_tend (u + 1)).exists_forall_of_atTop
      exact hbc_all N u ⟨hu, by linarith [hN N le_rfl]⟩
    · intro u hu
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hs_tend (u + 1)).exists_forall_of_atTop
      exact hreg_all N u ⟨hu, by linarith [hN N le_rfl]⟩
    · intro u hu t ht
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hs_tend (u + 1)).exists_forall_of_atTop
      have hN_le : u + 1 ≤ s N := hN N le_rfl
      have hult : u < s N := by linarith
      have h_nhds : 𝓝[Set.Ici 0] u ≤ 𝓝[Set.Icc 0 (s N)] u :=
        nhdsWithin_le_of_mem (mem_nhdsWithin.mpr ⟨Set.Iio (s N), isOpen_Iio, hult,
          fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)
      have h_d := hpde_all N u ⟨hu, hult.le⟩ t ht
      exact ⟨HasDerivAtFilter.mono h_d.1 (Filter.prod_mono h_nhds le_rfl),
        HasDerivAtFilter.mono h_d.2 (Filter.prod_mono h_nhds le_rfl)⟩
  · intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Icc (s 0) (s 1) :=
      ⟨le_of_eq hs0.symm, by rw [hs_succ, hs0, zero_add]; exact (hT_pos 0).le⟩
    have hag := h_agree_seg 0 0 h0_mem t ht
    rw [hs0, sub_zero] at hag
    exact ⟨hag.1.trans ((stepAt 0).hinit t ht).1, hag.2.trans ((stepAt 0).hinit t ht).2⟩

/-- Non-degenerate global-in-time witness for `pdhgPde_exists_global_classical_of_bounded` on the
bounded smooth periodic level set `φ(x) = sin ⟪e₂, x⟫` (`|φ(x)| ≤ 1`, `‖∇φ(x)‖ ≤ 1`,
`∇φ(e₀) = e₂ ≠ 0`), with nonzero constant dual data `lam₀ ≡ 1`, matching quadratic curve `γ₀`,
`ε = 1`, and `α = 3 / 4`. -/
theorem pdhgPde_exists_global_classical_of_bounded_witness :
    ∃ (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³),
      IsPdhgPdeSolution (fun x : ℝ³ ↦ Real.sin ⟪stdBasisVec 2, x⟫_ℝ) 1 (3 / 4)
        (stdBasisVec 0) (stdBasisVec 1) (Set.Ici 0) lam γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          lam 0 t = 1 ∧
          γ 0 t = randomQuadInitCurve (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2)
            (-(1 / 8)) t) ∧
        lam 0 0 ≠ 0 ∧ lam 0 1 ≠ 0 := by
  let φ : ℝ³ → ℝ := fun x ↦ Real.sin ⟪stdBasisVec 2, x⟫_ℝ
  let γ₀ : ℝ → ℝ³ :=
    randomQuadInitCurve (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (-(1 / 8))
  have hφ_grad : ∀ x : ℝ³, HasGradientAt φ (Real.cos ⟪stdBasisVec 2, x⟫_ℝ • stdBasisVec 2) x := by
    intro x
    have hL : HasFDerivAt (fun y : ℝ³ ↦ ⟪stdBasisVec 2, y⟫_ℝ)
        (innerSL ℝ (stdBasisVec 2 : ℝ³)) x := (innerSL ℝ (stdBasisVec 2 : ℝ³)).hasFDerivAt
    have hcomp := (Real.hasDerivAt_sin ⟪stdBasisVec 2, x⟫_ℝ).comp_hasFDerivAt x hL
    refine hasGradientAt_iff_hasFDerivAt.mpr
      (hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  have hgrad : gradient φ = fun x ↦ Real.cos ⟪stdBasisVec 2, x⟫_ℝ • stdBasisVec 2 :=
    funext fun x ↦ (hφ_grad x).gradient
  have hcos_lip : LipschitzWith 1 Real.cos :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_cos fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
        Real.deriv_cos, abs_neg]
      exact Real.abs_sin_le_one x
  have hgrad_lip : LipschitzWith 1 (gradient φ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hgrad, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one,
      NNReal.coe_one, one_mul]
    have hcos : |Real.cos ⟪stdBasisVec 2, x⟫_ℝ - Real.cos ⟪stdBasisVec 2, y⟫_ℝ| ≤
        |⟪stdBasisVec 2, x⟫_ℝ - ⟪stdBasisVec 2, y⟫_ℝ| := by
      simpa [Real.dist_eq] using hcos_lip.dist_le_mul
        ⟪stdBasisVec 2, x⟫_ℝ ⟪stdBasisVec 2, y⟫_ℝ
    have hin : |⟪stdBasisVec 2, x⟫_ℝ - ⟪stdBasisVec 2, y⟫_ℝ| ≤ ‖x - y‖ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm (stdBasisVec 2) (x - y)).trans_eq
        (by rw [norm_stdBasisVec, one_mul])
    exact hcos.trans (hin.trans_eq (dist_eq_norm x y).symm)
  have hφ_bdd : ∀ x : ℝ³, |φ x| ≤ 1 := fun x ↦ Real.abs_sin_le_one _
  have hgrad_bdd : ∀ x : ℝ³, ‖gradient φ x‖ ≤ 1 := fun x ↦ by
    rw [hgrad, norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one]; exact Real.abs_cos_le_one _
  have hγ₀_eq : ∀ t, γ₀ t = lineInitCurve (stdBasisVec 0) (stdBasisVec 1) t +
      (-(1 / 8 : ℝ) * (1 - t) * t) • stdBasisVec 2 := fun t ↦ by
    simp only [γ₀, randomQuadInitCurve_apply, lineInitCurve_apply]; module
  have hγ₀_C2 : ContDiff ℝ 2 γ₀ := by
    rw [funext hγ₀_eq]
    exact (lineInitCurve_C2_vel_acc (stdBasisVec 0) (stdBasisVec 1)).1.add
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_id).smul
        contDiff_const)
  have hγ₀_acc : ∀ t ∈ Set.Icc (0 : ℝ) 1, curveAccel γ₀ t = (1 / 4 : ℝ) • stdBasisVec 2 := by
    intro t ht
    rw [curveAccel_eq_deriv_deriv_of_contDiff ht hγ₀_C2]
    have h1 : deriv γ₀ = fun x ↦
        (stdBasisVec 1 - stdBasisVec 0) + (-(1 / 8 : ℝ) * (1 - 2 * x)) • stdBasisVec 2 := by
      funext x
      have hd_poly : HasDerivAt (fun y : ℝ ↦ -(1 / 8 : ℝ) * (1 - y) * y)
          (-(1 / 8 : ℝ) * (1 - 2 * x)) x := by
        rw [show (fun y : ℝ ↦ -(1 / 8 : ℝ) * (1 - y) * y) =
            fun y : ℝ ↦ -(1 / 8 : ℝ) * (y - y ^ 2) from funext fun y ↦ by ring]
        exact (((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).const_mul (-(1 / 8 : ℝ))).congr_deriv
          (by simp)
      have hℓ_d : HasDerivAt (lineInitCurve (stdBasisVec 0) (stdBasisVec 1))
          (stdBasisVec 1 - stdBasisVec 0) x :=
        ((lineInitCurve_C2_vel_acc (stdBasisVec 0) (stdBasisVec 1)).1.differentiable
          (by norm_num) x).hasDerivAt.congr_deriv
          ((lineInitCurve_C2_vel_acc (stdBasisVec 0) (stdBasisVec 1)).2.1 x)
      rw [funext hγ₀_eq]; exact (hℓ_d.fun_add (hd_poly.smul_const (stdBasisVec 2))).deriv
    rw [h1]
    have hd_c : HasDerivAt (fun x : ℝ ↦ -(1 / 8 : ℝ) * (1 - 2 * x)) (1 / 4 : ℝ) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul
        (-(1 / 8 : ℝ))).congr_deriv (by norm_num)
    exact (((hasDerivAt_const t ((stdBasisVec 1 : ℝ³) - stdBasisVec 0)).fun_add
      (hd_c.smul_const (stdBasisVec 2 : ℝ³))).congr_deriv (zero_add _)).deriv
  obtain ⟨lam, γ, hsol, hinit⟩ := pdhgPde_exists_global_classical_of_bounded 1 (3 / 4)
    (fun x ↦ (hφ_grad x).differentiableAt) hgrad_lip hφ_bdd hgrad_bdd
    (by simp [φ]) (by simp [φ]) (LipschitzWith.const (1 : ℝ)).lipschitzOnWith
    hγ₀_C2.contDiffOn (randomQuadInitCurve_zero _ _ _ _) (randomQuadInitCurve_one _ _ _ _)
    (by rw [hγ₀_acc 0 ⟨le_rfl, zero_le_one⟩, hgrad]; simp; norm_num)
    (by rw [hγ₀_acc 1 ⟨zero_le_one, le_rfl⟩, hgrad]; simp; norm_num)
  exact ⟨lam, γ, hsol, hinit,
    by rw [(hinit 0 ⟨le_rfl, zero_le_one⟩).1]; norm_num,
    by rw [(hinit 1 ⟨zero_le_one, le_rfl⟩).1]; norm_num⟩

end Papers.arxiv_2601_23244

